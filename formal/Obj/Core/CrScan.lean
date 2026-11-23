import Obj.Core.CrModel
/-!
# M2b: model of the decimal scanning in `tobj_parse_real_bits`

Mirrors the C digit loops: leading zeros are skipped, at most 200 significant
digits are accumulated into `M` (more → reject), every fraction digit
decrements the decimal exponent.
-/
namespace Obj.Core
open Obj.C Obj.C.F64

def isDig (c : UInt8) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- Digit accumulator: value `M`, significant digits `nd`, mantissa digits seen, exponent. -/
structure CrAcc where
  M : Nat
  nd : Nat
  nmant : Nat
  e10 : Int

/-- One mantissa digit (`frac`: after the decimal point). `none` = too many digits. -/
def digStep (a : CrAcc) (d : Nat) (frac : Bool) : Option CrAcc :=
  let e' := if frac then a.e10 - 1 else a.e10
  if 0 < a.nd ∨ d ≠ 0 then
    if 200 ≤ a.nd then none else some ⟨a.M * 10 + d, a.nd + 1, a.nmant + 1, e'⟩
  else some ⟨a.M, a.nd, a.nmant + 1, e'⟩

/-- The accumulator invariant: `M` has exactly `nd` digits (leading digit nonzero). -/
def AccOK (a : CrAcc) : Prop := (a.nd = 0 ∧ a.M = 0) ∨ (1 ≤ a.nd ∧ 10 ^ (a.nd - 1) ≤ a.M ∧ a.M < 10 ^ a.nd)

theorem digStep_ok (a a' : CrAcc) (d : Nat) (frac : Bool) (hd : d < 10) (ha : AccOK a)
    (h : digStep a d frac = some a') : AccOK a' := by
  unfold digStep at h
  dsimp only at h
  split at h
  · rename_i hsig
    split at h
    · cases h
    · cases h
      rcases ha with ⟨h0, hM⟩ | ⟨h1, h2, h3⟩
      · right
        have hd0 : d ≠ 0 := by rcases hsig with h | h <;> omega
        simp only [h0, hM]
        refine ⟨by omega, by simp; omega, by simp; omega⟩
      · right
        refine ⟨show 1 ≤ a.nd + 1 by omega, ?_, ?_⟩
        · show 10 ^ (a.nd + 1 - 1) ≤ a.M * 10 + d
          have e : 10 ^ (a.nd + 1 - 1) = 10 ^ (a.nd - 1) * 10 := by
            rw [show a.nd + 1 - 1 = (a.nd - 1) + 1 by omega]; exact Nat.pow_succ 10 (a.nd - 1)
          rw [e]; omega
        · show a.M * 10 + d < 10 ^ (a.nd + 1)
          have e : 10 ^ (a.nd + 1) = 10 ^ a.nd * 10 := Nat.pow_succ 10 a.nd
          rw [e]; omega
  · cases h; exact ha

/-- The digit loop over `b[q, endp)` (fuel bounds the iterations). -/
def digLoop (b : Block) (endp : Nat) (frac : Bool) : Nat → Nat → CrAcc → Option (CrAcc × Nat)
  | 0, q, a => some (a, q)
  | fuel + 1, q, a =>
    if q < endp ∧ isDig (b.getD q 0) = true then
      match digStep a ((b.getD q 0).toNat - 48) frac with
      | none => none
      | some a' => digLoop b endp frac fuel (q + 1) a'
    else some (a, q)

theorem digLoop_ok (b : Block) (endp : Nat) (frac : Bool) :
    ∀ fuel q a a' q', AccOK a → digLoop b endp frac fuel q a = some (a', q') → AccOK a'
  | 0, q, a, a', q', ha, h => by simp [digLoop] at h; obtain ⟨rfl, -⟩ := h; exact ha
  | fuel + 1, q, a, a', q', ha, h => by
    unfold digLoop at h
    split at h
    · rename_i hc
      split at h
      · cases h
      · rename_i a1 h1
        have hd : (b.getD q 0).toNat - 48 < 10 := by
          have := hc.2; unfold isDig at this
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
        exact digLoop_ok b endp frac fuel (q + 1) a1 a' q' (digStep_ok a a1 _ frac hd ha h1) h
    · cases h; exact ha

/-- The optional exponent: value (saturated at 100000) with sign, and the position after it. -/
def expDigits (b : Block) (endp : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, r, ev => (ev, r)
  | fuel + 1, r, ev =>
    if r < endp ∧ isDig (b.getD r 0) = true then
      expDigits b endp fuel (r + 1) (if ev < 100000 then ev * 10 + ((b.getD r 0).toNat - 48) else ev)
    else (ev, r)

def expPart (b : Block) (endp q : Nat) : Int × Nat :=
  if q < endp ∧ ((b.getD q 0).toNat = 101 ∨ (b.getD q 0).toNat = 69) then
    let r0 := q + 1
    let sgn := r0 < endp ∧ ((b.getD r0 0).toNat = 43 ∨ (b.getD r0 0).toNat = 45)
    let eneg := sgn ∧ (b.getD r0 0).toNat = 45
    let r := if sgn then r0 + 1 else r0
    if r < endp ∧ isDig (b.getD r 0) = true then
      let (ev, r') := expDigits b endp (endp - r) r 0
      let ev := min ev 100000
      (if eneg then -(ev : Int) else ev, r')
    else (0, q)
  else (0, q)

/-- **Model of `tobj_parse_real_bits`**: `none` = too many digits (status −1);
`some none` = syntax error (status 0); `some (some (pend, bits))` = success. -/
def crParse (b : Block) (p endp : Nat) (neg : Bool) : Option (Option (Nat × Nat)) :=
  match digLoop b endp false (endp - p) p ⟨0, 0, 0, 0⟩ with
  | none => none
  | some (a1, q1) =>
    let fr : Option (CrAcc × Nat) :=
      if q1 < endp ∧ (b.getD q1 0).toNat = 46 then digLoop b endp true (endp - (q1 + 1)) (q1 + 1) a1
      else some (a1, q1)
    match fr with
    | none => none
    | some (a2, q2) =>
      if a2.nmant = 0 then some none
      else
        let (ex, q3) := expPart b endp q2
        let e := a2.e10 + ex
        let sgn := if neg then p2 63 else 0
        if a2.nd = 0 then some (some (q3, sgn))
        else if 309 ≤ e + a2.nd - 1 then some (some (q3, sgn + 2047 * p2 52))
        else if e + a2.nd ≤ -324 then some (some (q3, sgn))
        else
          let N := decN a2.M e
          let D := decD e
          let s := crSel N D
          some (some (q3, crBits neg (crRound (crA N s / crB D s) (decide (crA N s % crB D s ≠ 0))) s))

/-- **The model is correctly rounded** (in range, nonzero significand): the result is
`F64.ofRat (±M·10^e)` for the scanned significand `M` and exponent `e`. -/
theorem crParse_correct (b : Block) (p endp : Nat) (neg : Bool) (a1 : CrAcc) (q1 : Nat)
    (h1 : digLoop b endp false (endp - p) p ⟨0, 0, 0, 0⟩ = some (a1, q1))
    (a2 : CrAcc) (q2 : Nat)
    (h2 : (if q1 < endp ∧ (b.getD q1 0).toNat = 46 then digLoop b endp true (endp - (q1 + 1)) (q1 + 1) a1
      else some (a1, q1)) = some (a2, q2))
    (hnd : 1 ≤ a2.nd) (hr1 : -324 < a2.e10 + (expPart b endp q2).1 + a2.nd)
    (hr2 : a2.e10 + (expPart b endp q2).1 + a2.nd - 1 < 309) :
    crBits neg (crRound (crA (decN a2.M (a2.e10 + (expPart b endp q2).1))
        (crSel (decN a2.M (a2.e10 + (expPart b endp q2).1)) (decD (a2.e10 + (expPart b endp q2).1))) /
        crB (decD (a2.e10 + (expPart b endp q2).1))
        (crSel (decN a2.M (a2.e10 + (expPart b endp q2).1)) (decD (a2.e10 + (expPart b endp q2).1))))
        (decide (crA (decN a2.M (a2.e10 + (expPart b endp q2).1))
          (crSel (decN a2.M (a2.e10 + (expPart b endp q2).1)) (decD (a2.e10 + (expPart b endp q2).1))) %
          crB (decD (a2.e10 + (expPart b endp q2).1))
          (crSel (decN a2.M (a2.e10 + (expPart b endp q2).1)) (decD (a2.e10 + (expPart b endp q2).1))) ≠ 0)))
        (crSel (decN a2.M (a2.e10 + (expPart b endp q2).1)) (decD (a2.e10 + (expPart b endp q2).1))) =
      ofRat (if neg then -((a2.M : Rat) * (10:Rat) ^ (a2.e10 + (expPart b endp q2).1))
        else (a2.M : Rat) * (10:Rat) ^ (a2.e10 + (expPart b endp q2).1)) := by
  have hok1 := digLoop_ok b endp false _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) h1
  have hok2 : AccOK a2 := by
    split at h2
    · exact digLoop_ok b endp true _ _ _ _ _ hok1 h2
    · cases h2; exact hok1
  rcases hok2 with ⟨h0, -⟩ | ⟨-, hM1, hM2⟩
  · omega
  · exact cr_decimal_correct neg a2.M a2.nd _ hnd hM1 hM2 hr1 hr2

end Obj.Core
