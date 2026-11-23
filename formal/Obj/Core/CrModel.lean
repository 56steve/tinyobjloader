import Obj.C.Proofs.ObjOfRat
/-!
# Correctly-rounded decimal parsing: the rounding step (M2b, arithmetic core)

`tobj_parse_real_bits` (tobj_read_real.inc) computes `q = ⌊N·2^s / D⌋`, a sticky
bit `r ≠ 0`, rounds `q`'s low bit half-to-even and assembles
`((53 − s + 1022) << 52) + m`. This file proves that this equals the model's
correctly-rounded `F64.ofRat (N/D)`.
-/
namespace Obj.Core
open Obj.C Obj.C.F64

/-- `roundRat` scales. -/
theorem roundRat_mul (a b c : Nat) (hb : 0 < b) (hc : 0 < c) :
    roundRat (a * c) (b * c) = roundRat a b := by
  unfold roundRat
  rw [Nat.mul_div_mul_right _ _ hc, Nat.mul_mod_mul_right]
  have h1 : (2 * (a % b * c) < b * c) ↔ (2 * (a % b) < b) := by
    constructor
    · intro h; by_contra h'; push_neg at h'; nlinarith
    · intro h; nlinarith
  have h2 : (b * c < 2 * (a % b * c)) ↔ (b < 2 * (a % b)) := by
    constructor
    · intro h; by_contra h'; push_neg at h'; nlinarith
    · intro h; nlinarith
  simp only [h1, h2]

/-- `roundRat` depends only on the ratio. -/
theorem roundRat_congr (a b a' b' : Nat) (hb : 0 < b) (hb' : 0 < b') (h : a * b' = a' * b) :
    roundRat a b = roundRat a' b' := by
  rw [← roundRat_mul a b b' hb hb', ← roundRat_mul a' b' b hb' hb, h, Nat.mul_comm b b']

/-- The C rounding step. -/
def crRound (q : Nat) (st : Bool) : Nat :=
  if q % 2 = 1 ∧ (st = true ∨ q / 2 % 2 = 1) then q / 2 + 1 else q / 2

/-- `crRound` is half-to-even rounding of `(q·D' + r) / (2·D')`. -/
theorem crRound_eq (q D r : Nat) (hD : 0 < D) (hr : r < D) :
    crRound q (decide (r ≠ 0)) = roundRat (q * D + r) (2 * D) := by
  unfold crRound roundRat
  have hdiv : (q * D + r) / (2 * D) = q / 2 := by
    have : q * D + r = (q / 2) * (2 * D) + ((q % 2) * D + r) := by
      have := Nat.div_add_mod q 2; nlinarith
    rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2 * D), Nat.div_eq_of_lt (by
      rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> omega)]
    omega
  have hmod : (q * D + r) % (2 * D) = (q % 2) * D + r := by
    have : q * D + r = (q / 2) * (2 * D) + ((q % 2) * D + r) := by
      have := Nat.div_add_mod q 2; nlinarith
    rw [this, Nat.mul_add_mod_of_lt (by rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> omega)]
  rw [hdiv, hmod]
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h]
  · simp; omega
  · by_cases hr0 : r = 0
    · subst hr0
      rcases Nat.mod_two_eq_zero_or_one (q / 2) with h' | h' <;> simp [h']
    · have : D < 2 * (1 * D + r) := by omega
      simp [hr0, this]

/-- The C result: sign plus `min(((53 − s + 1022) << 52) + m, +∞)`. -/
def crBits (neg : Bool) (m : Nat) (s : Int) : Nat :=
  (if neg then p2 63 else 0) + min ((53 - s + 1022).toNat * 2 ^ 52 + m) (2047 * 2 ^ 52)

/-- `encode` at exponent `1 − s` of a normal significand is the C assembly. -/
theorem encode_cr (neg : Bool) (m : Nat) (s : Int) (hm1 : 2 ^ 52 ≤ m) (hm2 : m ≤ 2 ^ 53)
    (hs1 : s ≤ 1075) (hs2 : -1100 < s) :
    encode neg m (1 - s) = crBits neg m s := by
  unfold encode crBits
  dsimp only
  have hT : ((53 - s + 1022).toNat : Int) = 53 - s + 1022 := Int.toNat_of_nonneg (by omega)
  by_cases hcar : m = p2 53
  · rw [if_pos hcar]
    have hm : m = 2 ^ 53 := hcar
    have hlog : Nat.log2 (p2 52) = 52 := by decide
    simp only [hlog]
    have h1 : (1 - s + 1 + ((52 + 1 : Nat) : Int) - 1 : Int) ≥ -1022 := by push_cast; omega
    rw [if_pos h1]
    by_cases hinf : (1 - s + 1 + ((52 + 1 : Nat) : Int) - 1 + 1023 : Int) ≥ 2047
    · rw [if_pos hinf, infBits]
      have : 2047 * 2 ^ 52 ≤ (53 - s + 1022).toNat * 2 ^ 52 + m := by
        have : (2047 : Int) ≤ ((53 - s + 1022).toNat : Int) + 2 := by push_cast at hinf; omega
        subst hm; omega
      rw [Nat.min_eq_right this]; simp [p2]
    · rw [if_neg hinf]
      have hlt : (53 - s + 1022).toNat * 2 ^ 52 + m < 2047 * 2 ^ 52 := by
        push_cast at hinf; subst hm; omega
      rw [Nat.min_eq_left (le_of_lt hlt)]
      simp only [p2, Nat.sub_self, pow_zero, mul_one]
      have : (1 - s + 1 + ((52 + 1 : Nat) : Int) - 1 + 1023).toNat = (53 - s + 1022).toNat + 2 := by omega
      rw [this]; subst hm; ring
  · rw [if_neg hcar]
    have hm2' : m < 2 ^ 53 := lt_of_le_of_ne hm2 (fun h => hcar h)
    have hlog : Nat.log2 m = 52 := by
      rw [Nat.log2_eq_iff (by omega)]; constructor <;> omega
    simp only [hlog]
    have h1 : (1 - s + ((52 + 1 : Nat) : Int) - 1 : Int) ≥ -1022 := by push_cast; omega
    rw [if_pos h1]
    by_cases hinf : (1 - s + ((52 + 1 : Nat) : Int) - 1 + 1023 : Int) ≥ 2047
    · rw [if_pos hinf, infBits]
      have : 2047 * 2 ^ 52 ≤ (53 - s + 1022).toNat * 2 ^ 52 + m := by
        have : (2047 : Int) ≤ ((53 - s + 1022).toNat : Int) + 1 := by push_cast at hinf; omega
        omega
      rw [Nat.min_eq_right this]; simp [p2]
    · rw [if_neg hinf]
      have hlt : (53 - s + 1022).toNat * 2 ^ 52 + m < 2047 * 2 ^ 52 := by
        push_cast at hinf; omega
      rw [Nat.min_eq_left (le_of_lt hlt)]
      simp only [p2, Nat.sub_self, pow_zero, mul_one]
      have : (1 - s + ((52 + 1 : Nat) : Int) - 1 + 1023).toNat = (53 - s + 1022).toNat + 1 := by omega
      rw [this]; omega

/-- `floorLog2` from value bounds alone (the search needs only `2^-1100 ≤ p/q < 2^1100`). -/
theorem floorLog2_val (p q : Nat) (hq : 0 < q) (hlo : (2:Rat) ^ (-1100 : Int) ≤ (p:Rat) / q)
    (hhi : (p:Rat) / q < (2:Rat) ^ (1100 : Int)) :
    (2:Rat) ^ (floorLog2 p q) ≤ (p:Rat) / q ∧ (p:Rat) / q < (2:Rat) ^ (floorLog2 p q + 1) := by
  have := search_spec p q hq 12 (-1100) 1100 (by norm_num) (by norm_num) hlo hhi
  exact ⟨this.2.2.1, this.2.2.2⟩

/-- Uniqueness of the binary exponent. -/
theorem floorLog2_eq_of (ρ : Rat) (e t : Int) (h1 : (2:Rat) ^ e ≤ ρ) (h2 : ρ < (2:Rat) ^ (e + 1))
    (h3 : (2:Rat) ^ t ≤ ρ) (h4 : ρ < (2:Rat) ^ (t + 1)) : e = t := by
  have two : (1:Rat) < 2 := by norm_num
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (2:Rat) ^ (e + 1) ≤ (2:Rat) ^ t := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  · have : (2:Rat) ^ (t + 1) ≤ (2:Rat) ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith


theorem p2_rat (k : Nat) : ((p2 k : Nat) : Rat) = (2:Rat) ^ k := by simp [p2]

/-- The pair `ofRat` rounds has the same ratio as `(q·B + r, 2·B)` when `s + E = 1`. -/
theorem nd_cross (p d q r B : Nat) (ρ : Rat) (E s : Int) (hsE : s + E = 1) (hp : (p : Rat) = ρ * d)
    (hq : ((q * B + r : Nat) : Rat) = ρ * (2:Rat) ^ s * B) :
    (if 0 ≤ E then (p, d * p2 E.toNat) else (p * p2 (-E).toNat, d)).1 * (2 * B) =
      (q * B + r) * (if 0 ≤ E then (p, d * p2 E.toNat) else (p * p2 (-E).toNat, d)).2 := by
  have two : (2:Rat) ≠ 0 := by norm_num
  split
  · rename_i hE
    dsimp only
    have : ((p * (2 * B) : Nat) : Rat) = (((q * B + r) * (d * p2 E.toNat) : Nat) : Rat) := by
      push_cast
      rw [show ((q : Rat) * B + r) = ((q * B + r : Nat) : Rat) by push_cast; ring, hq, hp, p2_rat]
      have hE' : ((2:Rat) ^ E.toNat) = (2:Rat) ^ E := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hE]
      rw [hE']
      have hs : (2:Rat) ^ s * (2:Rat) ^ E = 2 := by rw [← zpow_add₀ two, hsE, zpow_one]
      calc ρ * d * (2 * B) = ρ * d * B * 2 := by ring
        _ = ρ * d * B * ((2:Rat) ^ s * (2:Rat) ^ E) := by rw [hs]
        _ = ρ * (2:Rat) ^ s * B * (d * (2:Rat) ^ E) := by ring
    exact_mod_cast this
  · rename_i hE
    dsimp only
    have : ((p * p2 (-E).toNat * (2 * B) : Nat) : Rat) = (((q * B + r) * d : Nat) : Rat) := by
      push_cast
      rw [show ((q : Rat) * B + r) = ((q * B + r : Nat) : Rat) by push_cast; ring, hq, hp, p2_rat]
      have hE' : ((2:Rat) ^ (-E).toNat) = (2:Rat) ^ (-E) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [hE']
      have hs : (2:Rat) ^ s = (2:Rat) ^ (-E) * 2 := by
        rw [show s = -E + 1 by omega, zpow_add₀ two, zpow_one]
      rw [hs]; ring
    exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- **Correct rounding of the C algorithm.** `q·B + r` over `B` is `(N/D)·2^s` with
`r < B`; in the normal case `q ∈ [2^53, 2^54)`, in the subnormal case `s = 1075`.
Then the C assembly is `F64.ofRat (±N/D)`. -/
theorem cr_correct (neg : Bool) (N D q r B : Nat) (s : Int) (hN : 0 < N) (hD : 0 < D) (hB : 0 < B)
    (hr : r < B)
    (hval : ((q * B + r : Nat) : Rat) / B = (N : Rat) / D * (2:Rat) ^ s)
    (hcase : (2 ^ 53 ≤ q ∧ q < 2 ^ 54 ∧ s ≤ 1075 ∧ -1000 < s) ∨ (s = 1075 ∧ q < 2 ^ 53))
    (hlo : (2:Rat) ^ (-1100 : Int) ≤ (N : Rat) / D) :
    crBits neg (crRound q (decide (r ≠ 0))) s = ofRat (if neg then -((N : Rat) / D) else (N : Rat) / D) := by
  set ρ : Rat := (N : Rat) / D with hρ
  have hρpos : 0 < ρ := div_pos (by exact_mod_cast hN) (by exact_mod_cast hD)
  set x : Rat := if neg then -ρ else ρ with hx
  have hxne : x ≠ 0 := by rw [hx]; split <;> [exact neg_ne_zero.mpr (ne_of_gt hρpos); exact ne_of_gt hρpos]
  have hnum : x.num ≠ 0 := Rat.num_ne_zero.mpr hxne
  have hmag : ((x.num.natAbs : Nat) : Rat) / (x.den : Rat) = ρ := by
    rw [ofRat_mag]; rw [hx]; split <;> simp [abs_of_pos hρpos]
  have hsign : decide (x.num < 0) = neg := by
    rw [hx]; cases neg
    · simp only [if_false, Bool.false_eq_true]; simp [le_of_lt hρpos]
    · simp only [if_true]; simp [Rat.num_neg, hρpos]
  rw [ofRat_unfold x hnum]
  dsimp only
  set p := x.num.natAbs with hp
  set d := x.den with hd
  have hd0 : 0 < d := x.den_pos
  -- value: ρ·2^s ∈ [q, q+1)
  have hB' : (0:Rat) < B := by exact_mod_cast hB
  have hv : ρ * (2:Rat) ^ s = (q : Rat) + (r : Rat) / B := by
    rw [← hval]; push_cast; field_simp
  have hvlo : (q : Rat) ≤ ρ * (2:Rat) ^ s := by
    rw [hv]; have : (0:Rat) ≤ (r : Rat) / B := div_nonneg (by positivity) (le_of_lt hB'); linarith
  have hvhi : ρ * (2:Rat) ^ s < (q : Rat) + 1 := by
    rw [hv]; have : (r : Rat) / B < 1 := by rw [div_lt_one hB']; exact_mod_cast hr
    linarith
  have h2s : (0:Rat) < (2:Rat) ^ s := zpow_pos (by norm_num) _
  have hρeq : ρ = ρ * (2:Rat) ^ s * (2:Rat) ^ (-s) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num : (2:Rat) ≠ 0), add_neg_cancel, zpow_zero, mul_one]
  have two : (2:Rat) ≠ 0 := by norm_num
  have hpρ : (p : Rat) = ρ * d := by
    have hd' : (0:Rat) < d := by exact_mod_cast hd0
    rw [← hmag]; field_simp
  have hqB : ((q * B + r : Nat) : Rat) = ρ * (2:Rat) ^ s * B := by
    have := hval; field_simp at this ⊢; linarith
  -- ρ < 2^1100 in both cases
  have hρhi : ρ < (2:Rat) ^ (1100 : Int) := by
    have hq54 : (q : Rat) + 1 ≤ (2:Rat) ^ (54 : Int) := by
      have : q + 1 ≤ 2 ^ 54 := by rcases hcase with h | h <;> omega
      have : ((q + 1 : Nat) : Rat) ≤ ((2 ^ 54 : Nat) : Rat) := by exact_mod_cast this
      push_cast at this; exact_mod_cast this
    have hsl : -1000 < s := by rcases hcase with h | h <;> omega
    have h1 : ρ * (2:Rat) ^ s < (2:Rat) ^ (54 : Int) := lt_of_lt_of_le hvhi hq54
    have h2 : ρ < (2:Rat) ^ (54 : Int) * (2:Rat) ^ (-s) := by
      rw [hρeq]; exact mul_lt_mul_of_pos_right h1 (zpow_pos (by norm_num) _)
    rw [← zpow_add₀ two] at h2
    exact lt_of_lt_of_le h2 (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hfl := floorLog2_val p d hd0 (by rw [hmag]; exact hlo) (by rw [hmag]; exact hρhi)
  rw [hmag] at hfl
  rcases hcase with ⟨hq1, hq2, hs1, hs2⟩ | ⟨rfl, hq2⟩
  · -- normal
    have hρlo : (2:Rat) ^ (53 - s) ≤ ρ := by
      have : (2:Rat) ^ (53 : Int) ≤ ρ * (2:Rat) ^ s := by
        refine le_trans ?_ hvlo
        have : ((2 ^ 53 : Nat) : Rat) ≤ (q : Rat) := by exact_mod_cast hq1
        push_cast at this; exact_mod_cast this
      have := mul_le_mul_of_nonneg_right this (le_of_lt (zpow_pos (by norm_num : (0:Rat) < 2) (-s)))
      rw [← zpow_add₀ two, ← hρeq] at this; simpa [sub_eq_add_neg] using this
    have hρhi' : ρ < (2:Rat) ^ (53 - s + 1) := by
      have : ρ * (2:Rat) ^ s < (2:Rat) ^ (54 : Int) := by
        refine lt_of_lt_of_le hvhi ?_
        have : ((q + 1 : Nat) : Rat) ≤ ((2 ^ 54 : Nat) : Rat) := by exact_mod_cast (by omega : q + 1 ≤ 2 ^ 54)
        push_cast at this; exact_mod_cast this
      have := mul_lt_mul_of_pos_right this (zpow_pos (by norm_num : (0:Rat) < 2) (-s))
      rw [← zpow_add₀ two, ← hρeq] at this
      rw [show (53 - s + 1 : Int) = 54 + -s by ring]; exact this
    have he : floorLog2 p d = 53 - s := floorLog2_eq_of ρ _ _ hfl.1 hfl.2 hρlo hρhi'
    rw [he]
    have hE : ¬ (53 - s - 52 < -1074) := by omega
    simp only [hE, if_false]
    have hm : roundRat (if 0 ≤ 53 - s - 52 then (p, d * p2 (53 - s - 52).toNat)
        else (p * p2 (-(53 - s - 52)).toNat, d)).1
        (if 0 ≤ 53 - s - 52 then (p, d * p2 (53 - s - 52).toNat) else (p * p2 (-(53 - s - 52)).toNat, d)).2 =
        crRound q (decide (r ≠ 0)) := by
      rw [crRound_eq q B r hB hr]
      apply roundRat_congr _ _ _ _ (by split <;> simp [p2] <;> positivity) (by omega)
      exact nd_cross p d q r B ρ (53 - s - 52) s (by ring) hpρ hqB
    rw [hm]
    have hm1 : 2 ^ 52 ≤ crRound q (decide (r ≠ 0)) := by unfold crRound; split <;> omega
    have hm2 : crRound q (decide (r ≠ 0)) ≤ 2 ^ 53 := by unfold crRound; split <;> omega
    rw [if_neg (by omega), hsign, show (53 - s - 52 : Int) = 1 - s by ring]
    exact (encode_cr neg _ s hm1 hm2 hs1 (by omega)).symm
  · -- subnormal: s = 1075
    have hρhi' : ρ < (2:Rat) ^ (-1022 : Int) := by
      have : ρ * (2:Rat) ^ (1075 : Int) < (2:Rat) ^ (53 : Int) := by
        refine lt_of_lt_of_le hvhi ?_
        have : ((q + 1 : Nat) : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast (by omega : q + 1 ≤ 2 ^ 53)
        push_cast at this; exact_mod_cast this
      have := mul_lt_mul_of_pos_right this (zpow_pos (by norm_num : (0:Rat) < 2) (-1075))
      rw [← zpow_add₀ two, ← hρeq] at this
      norm_num at this; exact this
    have he : floorLog2 p d - 52 < -1074 := by
      by_contra hc
      have : (2:Rat) ^ (-1022 : Int) ≤ (2:Rat) ^ (floorLog2 p d) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith [hfl.1]
    simp only [he, if_true]
    have hm : roundRat (if 0 ≤ (-1074 : Int) then (p, d * p2 (-1074 : Int).toNat)
        else (p * p2 (-(-1074 : Int)).toNat, d)).1
        (if 0 ≤ (-1074 : Int) then (p, d * p2 (-1074 : Int).toNat) else (p * p2 (-(-1074 : Int)).toNat, d)).2 =
        crRound q (decide (r ≠ 0)) := by
      rw [crRound_eq q B r hB hr]
      apply roundRat_congr _ _ _ _ (by simp; exact hd0) (by omega)
      exact nd_cross p d q r B ρ (-1074) 1075 (by norm_num) hpρ hqB
    rw [hm, hsign]
    have hm2 : crRound q (decide (r ≠ 0)) ≤ 2 ^ 52 := by unfold crRound; split <;> omega
    generalize crRound q (decide (r ≠ 0)) = m at hm2 ⊢
    have hT : ((53 - 1075 + 1022 : Int)).toNat = 0 := by norm_num
    unfold crBits; rw [hT, Nat.zero_mul, Nat.zero_add, Nat.min_eq_left (by omega)]
    by_cases hm0 : m = 0
    · subst hm0; simp [zeroBits]
    · rw [if_neg hm0]
      unfold encode
      dsimp only
      have hne : ¬ (m = p2 53) := by simp [p2]; omega
      rw [if_neg hne]
      by_cases h52 : m = 2 ^ 52
      · subst h52
        have hlog : Nat.log2 (2 ^ 52) = 52 := by decide
        rw [hlog]; norm_num [p2]
      · have hlt : m < 2 ^ 52 := by omega
        have hlog : Nat.log2 m < 52 := by
          rw [Nat.log2_lt (by omega)]; exact hlt
        have h1 : ¬ ((-1074 : Int) + ((Nat.log2 m + 1 : Nat) : Int) - 1 ≥ -1022) := by push_cast; omega
        rw [if_neg h1]

/-! ## The C choice of the scale `s` -/

/-- Numerator / denominator after scaling by `2^s`. -/
def crA (N : Nat) (s : Int) : Nat := if 0 ≤ s then N * 2 ^ s.toNat else N
def crB (D : Nat) (s : Int) : Nat := if 0 ≤ s then D else D * 2 ^ (-s).toNat

theorem crB_pos (D : Nat) (s : Int) (hD : 0 < D) : 0 < crB D s := by
  unfold crB; split <;> positivity

theorem crAB_val (N D : Nat) (s : Int) (hD : 0 < D) :
    ((crA N s : Nat) : Rat) / (crB D s : Nat) = (N : Rat) / D * (2:Rat) ^ s := by
  have two : (2:Rat) ≠ 0 := by norm_num
  have hD' : (D : Rat) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  unfold crA crB
  split
  · rename_i hs
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hs]; field_simp
  · rename_i hs
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [show s = -(-s) by ring, zpow_neg]; field_simp

/-- The integer quotient is the floor of the scaled value. -/
theorem crQ_floor (N D : Nat) (s : Int) (hD : 0 < D) (k : Nat) :
    (k ≤ crA N s / crB D s ↔ (k : Rat) ≤ (N : Rat) / D * (2:Rat) ^ s) := by
  have hB := crB_pos D s hD
  rw [← crAB_val N D s hD, Nat.le_div_iff_mul_le hB, le_div_iff₀ (by exact_mod_cast hB)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- Bit length (`= log2 + 1` for positive numbers). -/
def bitlen (x : Nat) : Nat := if x = 0 then 0 else Nat.log2 x + 1

theorem bitlen_bounds (x : Nat) (hx : 0 < x) :
    (2:Rat) ^ (bitlen x - 1 : Nat) ≤ x ∧ (x : Rat) < (2:Rat) ^ (bitlen x : Nat) := by
  unfold bitlen; rw [if_neg (by omega)]
  have h1 := Nat.log2_self_le (by omega : x ≠ 0)
  have h2 := Nat.lt_log2_self (n := x)
  simp only [Nat.add_sub_cancel]
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- The C scale: bit-length estimate, capped at the subnormal grid, one adjustment. -/
def crS0 (N D : Nat) : Int := 54 - ((bitlen N : Int) - (bitlen D : Int))
def crS1 (N D : Nat) : Int := min (crS0 N D) 1075
def crSel (N D : Nat) : Int :=
  let s1 := crS1 N D
  let q1 := crA N s1 / crB D s1
  if 2 ^ 54 ≤ q1 then s1 - 1 else if q1 < 2 ^ 53 ∧ s1 < 1075 then s1 + 1 else s1

set_option maxHeartbeats 4000000 in
/-- **The C scale lands in `cr_correct`'s cases.** -/
theorem crSel_case (N D : Nat) (hN : 0 < N) (hD : 0 < D)
    (hbig : (bitlen N : Int) - (bitlen D : Int) ≤ 1030) :
    (2 ^ 53 ≤ crA N (crSel N D) / crB D (crSel N D) ∧ crA N (crSel N D) / crB D (crSel N D) < 2 ^ 54 ∧
      crSel N D ≤ 1075 ∧ -1000 < crSel N D) ∨
    (crSel N D = 1075 ∧ crA N (crSel N D) / crB D (crSel N D) < 2 ^ 53) := by
  have two : (2:Rat) ≠ 0 := by norm_num
  have two0 : (0:Rat) < 2 := by norm_num
  set v : Rat := (N : Rat) / D with hv
  -- thresholds on q are thresholds on x = v·2^s
  have thr : ∀ (s : Int) (k : Nat), (2 ^ k ≤ crA N s / crB D s ↔ (2:Rat) ^ (k : Int) ≤ v * (2:Rat) ^ s) := by
    intro s k; rw [crQ_floor N D s hD]; push_cast; rw [zpow_natCast]
  obtain ⟨hN1, hN2⟩ := bitlen_bounds N hN
  obtain ⟨hD1, hD2⟩ := bitlen_bounds D hD
  have hbN : 1 ≤ bitlen N := by unfold bitlen; rw [if_neg (by omega)]; omega
  have hbD : 1 ≤ bitlen D := by unfold bitlen; rw [if_neg (by omega)]; omega
  have hDpos : (0:Rat) < D := by exact_mod_cast hD
  -- x(s0) ∈ [2^53, 2^55)
  have zN : ((2:Rat) ^ (bitlen N - 1 : Nat)) = (2:Rat) ^ ((bitlen N : Int) - 1) := by
    rw [← zpow_natCast]; congr 1; omega
  have zN2 : ((2:Rat) ^ (bitlen N : Nat)) = (2:Rat) ^ ((bitlen N : Int)) := by rw [← zpow_natCast]
  have zD : ((2:Rat) ^ (bitlen D - 1 : Nat)) = (2:Rat) ^ ((bitlen D : Int) - 1) := by
    rw [← zpow_natCast]; congr 1; omega
  have zD2 : ((2:Rat) ^ (bitlen D : Nat)) = (2:Rat) ^ ((bitlen D : Int)) := by rw [← zpow_natCast]
  have hN1' : (2:Rat) ^ ((bitlen N : Int) - 1) ≤ N := by rw [← zN]; exact hN1
  have hN2' : (N : Rat) < (2:Rat) ^ ((bitlen N : Int)) := by rw [← zN2]; exact hN2
  have hD1' : (2:Rat) ^ ((bitlen D : Int) - 1) ≤ D := by rw [← zD]; exact hD1
  have hD2' : (D : Rat) < (2:Rat) ^ ((bitlen D : Int)) := by rw [← zD2]; exact hD2
  have vlo : (2:Rat) ^ ((bitlen N : Int) - 1 - bitlen D) ≤ v := by
    rw [hv, le_div_iff₀ hDpos, show ((bitlen N : Int) - 1 - bitlen D) = ((bitlen N : Int) - 1) + -(bitlen D : Int) by ring,
      zpow_add₀ two, zpow_neg]
    calc (2:Rat) ^ ((bitlen N : Int) - 1) * ((2:Rat) ^ (bitlen D : Int))⁻¹ * D
        ≤ (2:Rat) ^ ((bitlen N : Int) - 1) * ((2:Rat) ^ (bitlen D : Int))⁻¹ * (2:Rat) ^ (bitlen D : Int) := by
          apply mul_le_mul_of_nonneg_left (le_of_lt hD2'); positivity
      _ = (2:Rat) ^ ((bitlen N : Int) - 1) := by field_simp
      _ ≤ N := hN1'
  have vhi : v < (2:Rat) ^ ((bitlen N : Int) - (bitlen D - 1)) := by
    rw [hv, div_lt_iff₀ hDpos, show ((bitlen N : Int) - (bitlen D - 1)) = (bitlen N : Int) + -((bitlen D : Int) - 1) by ring,
      zpow_add₀ two, zpow_neg]
    calc (N : Rat) < (2:Rat) ^ (bitlen N : Int) := hN2'
      _ = (2:Rat) ^ (bitlen N : Int) * ((2:Rat) ^ ((bitlen D : Int) - 1))⁻¹ * (2:Rat) ^ ((bitlen D : Int) - 1) := by
          field_simp
      _ ≤ (2:Rat) ^ (bitlen N : Int) * ((2:Rat) ^ ((bitlen D : Int) - 1))⁻¹ * D := by
          apply mul_le_mul_of_nonneg_left hD1'; positivity
  have xs : ∀ s : Int, (2:Rat) ^ ((bitlen N : Int) - 1 - bitlen D + s) ≤ v * (2:Rat) ^ s ∧
      v * (2:Rat) ^ s < (2:Rat) ^ ((bitlen N : Int) - (bitlen D - 1) + s) := by
    intro s
    rw [zpow_add₀ two, zpow_add₀ two]
    exact ⟨mul_le_mul_of_nonneg_right vlo (by positivity), mul_lt_mul_of_pos_right vhi (by positivity)⟩
  have mono : ∀ a b : Int, a ≤ b → (2:Rat) ^ a ≤ (2:Rat) ^ b := fun a b h => zpow_le_zpow_right₀ (by norm_num) h
  unfold crSel crS1
  dsimp only
  by_cases hs0 : crS0 N D ≤ 1075
  · rw [min_eq_left hs0]
    have h0 := xs (crS0 N D)
    unfold crS0 at h0 hs0 ⊢
    by_cases h54 : 2 ^ 54 ≤ crA N (54 - ((bitlen N : Int) - bitlen D)) / crB D (54 - ((bitlen N : Int) - bitlen D))
    · rw [if_pos h54]
      left
      have hx := (thr _ 54).mp h54
      have h1 := xs (54 - ((bitlen N : Int) - bitlen D) - 1)
      refine ⟨(thr _ 53).mpr ?_, ?_, by omega, by omega⟩
      · -- x(s-1) = x(s)/2 ≥ 2^53
        have : v * (2:Rat) ^ (54 - ((bitlen N : Int) - bitlen D) - 1) = v * (2:Rat) ^ (54 - ((bitlen N : Int) - bitlen D)) / 2 := by
          rw [zpow_sub₀ two, zpow_one]; ring
        rw [this]
        have : (2:Rat) ^ ((53 : Nat) : Int) = (2:Rat) ^ ((54 : Nat) : Int) / 2 := by norm_num
        rw [this]; exact div_le_div_of_nonneg_right hx (by norm_num)
      · by_contra hc; push_neg at hc
        have := (thr _ 54).mp hc
        have hlt := h1.2
        have : (2:Rat) ^ ((bitlen N : Int) - (bitlen D - 1) + (54 - ((bitlen N : Int) - bitlen D) - 1)) = (2:Rat) ^ ((54 : Nat) : Int) := by
          congr 1; push_cast; ring
        linarith
    · rw [if_neg h54]
      have h53 : 2 ^ 53 ≤ crA N (54 - ((bitlen N : Int) - bitlen D)) / crB D (54 - ((bitlen N : Int) - bitlen D)) := by
        rw [thr]; refine le_trans (le_of_eq ?_) h0.1; congr 1; push_cast; ring
      rw [if_neg (by omega)]
      left; exact ⟨h53, by omega, hs0, by omega⟩
  · push_neg at hs0
    rw [min_eq_right (le_of_lt hs0)]
    have hq54 : ¬ (2 ^ 54 ≤ crA N 1075 / crB D 1075) := by
      rw [thr]; push_neg
      have h0 := (xs 1075).2
      refine lt_of_lt_of_le h0 (mono _ _ ?_)
      unfold crS0 at hs0; push_cast; omega
    rw [if_neg hq54, if_neg (by omega)]
    by_cases h53 : 2 ^ 53 ≤ crA N 1075 / crB D 1075
    · left; exact ⟨h53, by omega, le_refl _, by norm_num⟩
    · right; exact ⟨rfl, by omega⟩

/-- **The C algorithm is correctly rounded.** With the C choice of `s`, the quotient and
remainder of `crA / crB`, the assembled bits are `F64.ofRat (±N/D)`. -/
theorem cr_alg_correct (neg : Bool) (N D : Nat) (hN : 0 < N) (hD : 0 < D)
    (hbig : (bitlen N : Int) - (bitlen D : Int) ≤ 1030)
    (hlo : (2:Rat) ^ (-1100 : Int) ≤ (N : Rat) / D) :
    crBits neg (crRound (crA N (crSel N D) / crB D (crSel N D))
        (decide (crA N (crSel N D) % crB D (crSel N D) ≠ 0))) (crSel N D) =
      ofRat (if neg then -((N : Rat) / D) else (N : Rat) / D) := by
  have hB := crB_pos D (crSel N D) hD
  have hval : (((crA N (crSel N D) / crB D (crSel N D)) * crB D (crSel N D) +
      crA N (crSel N D) % crB D (crSel N D) : Nat) : Rat) / (crB D (crSel N D) : Nat) =
      (N : Rat) / D * (2:Rat) ^ (crSel N D) := by
    rw [← crAB_val N D _ hD, Nat.div_add_mod']
  exact cr_correct neg N D _ _ _ (crSel N D) hN hD hB (Nat.mod_lt _ hB) hval
    (crSel_case N D hN hD hbig) hlo

/-! ## From the decimal: `N/D = M·10^e` and the range prefilters -/

def decN (M : Nat) (e : Int) : Nat := M * 10 ^ (max e 0).toNat
def decD (e : Int) : Nat := 10 ^ (max (-e) 0).toNat

theorem decND_val (M : Nat) (e : Int) : ((decN M e : Nat) : Rat) / (decD e : Nat) = (M : Rat) * (10:Rat) ^ e := by
  unfold decN decD
  have ten : (10:Rat) ≠ 0 := by norm_num
  by_cases h : 0 ≤ e
  · have h1 : max e 0 = e := max_eq_left h
    have h2 : max (-e) 0 = 0 := max_eq_right (by omega)
    rw [h1, h2]; push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg h]; simp
  · have h1 : max e 0 = 0 := max_eq_right (by omega)
    have h2 : max (-e) 0 = -e := max_eq_left (by omega)
    rw [h1, h2]; push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, div_eq_mul_inv, inv_inv]
    simp

set_option maxHeartbeats 4000000 in
/-- The C range checks give `cr_alg_correct`'s side conditions. -/
theorem crPre (M nd : Nat) (e : Int) (hnd : 1 ≤ nd) (hM1 : 10 ^ (nd - 1) ≤ M) (hM2 : M < 10 ^ nd)
    (h1 : -324 < e + nd) (h2 : e + nd - 1 < 309) :
    (bitlen (decN M e) : Int) - (bitlen (decD e) : Int) ≤ 1030 ∧
      (2:Rat) ^ (-1100 : Int) ≤ ((decN M e : Nat) : Rat) / (decD e : Nat) := by
  have ten : (10:Rat) ≠ 0 := by norm_num
  have two : (2:Rat) ≠ 0 := by norm_num
  rw [decND_val]
  have hM1' : (10:Rat) ^ ((nd : Int) - 1) ≤ M := by
    rw [show ((nd : Int) - 1) = ((nd - 1 : Nat) : Int) by omega, zpow_natCast]; exact_mod_cast hM1
  have hM2' : (M : Rat) < (10:Rat) ^ (nd : Int) := by rw [zpow_natCast]; exact_mod_cast hM2
  have vlo : (10:Rat) ^ ((nd : Int) - 1 + e) ≤ (M : Rat) * (10:Rat) ^ e := by
    rw [zpow_add₀ ten]; exact mul_le_mul_of_nonneg_right hM1' (by positivity)
  have vhi : (M : Rat) * (10:Rat) ^ e < (10:Rat) ^ ((nd : Int) + e) := by
    rw [zpow_add₀ ten]; exact mul_lt_mul_of_pos_right hM2' (by positivity)
  constructor
  · -- value < 10^309 < 2^1027, and value ≥ 2^(bN - 1 - bD)
    by_contra hc; push_neg at hc
    have hNpos : 0 < decN M e := by unfold decN; have : 0 < M := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hM1; positivity
    have hDpos : 0 < decD e := by unfold decD; positivity
    obtain ⟨hN1, -⟩ := bitlen_bounds _ hNpos
    obtain ⟨-, hD2⟩ := bitlen_bounds _ hDpos
    have hval := decND_val M e
    have hlow : (2:Rat) ^ (1030 : Int) ≤ (M : Rat) * (10:Rat) ^ e := by
      rw [← hval, le_div_iff₀ (by exact_mod_cast hDpos)]
      calc (2:Rat) ^ (1030 : Int) * (decD e : Nat) ≤ (2:Rat) ^ (1030 : Int) * (2:Rat) ^ (bitlen (decD e)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hD2) (by positivity)
        _ = (2:Rat) ^ ((1030 : Int) + bitlen (decD e)) := by rw [zpow_add₀ two, zpow_natCast]
        _ ≤ (2:Rat) ^ ((bitlen (decN M e) - 1 : Nat) : Int) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ ≤ (decN M e : Nat) := by rw [zpow_natCast]; exact hN1
    have : (10:Rat) ^ ((nd : Int) + e) ≤ (10:Rat) ^ (309 : Int) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h309 : (10:Rat) ^ (309 : Int) < (2:Rat) ^ (1030 : Int) := by
      rw [show (309 : Int) = ((309 : Nat) : Int) by rfl, show (1030 : Int) = ((1030 : Nat) : Int) by rfl,
        zpow_natCast, zpow_natCast]
      exact_mod_cast (show (10:Nat) ^ 309 < 2 ^ 1030 by decide +kernel)
    exact lt_irrefl _ (lt_of_le_of_lt hlow (lt_of_lt_of_le vhi (le_trans this (le_of_lt h309))))
  · have : (10:Rat) ^ (-324 : Int) ≤ (10:Rat) ^ ((nd : Int) - 1 + e) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h324 : (2:Rat) ^ (-1100 : Int) ≤ (10:Rat) ^ (-324 : Int) := by
      rw [show (-1100 : Int) = -((1100 : Nat) : Int) by rfl, show (-324 : Int) = -((324 : Nat) : Int) by rfl,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      apply inv_anti₀ (by positivity)
      exact_mod_cast (show (10:Nat) ^ 324 ≤ 2 ^ 1100 by decide +kernel)
    linarith

/-- **M2b, arithmetic core, decimal form.** For `nd ≥ 1` significant digits `M` and decimal
exponent `e` inside the C range checks, the C result is the correctly rounded
`F64.ofRat (±M·10^e)`. -/
theorem cr_decimal_correct (neg : Bool) (M nd : Nat) (e : Int) (hnd : 1 ≤ nd)
    (hM1 : 10 ^ (nd - 1) ≤ M) (hM2 : M < 10 ^ nd) (h1 : -324 < e + nd) (h2 : e + nd - 1 < 309) :
    crBits neg (crRound (crA (decN M e) (crSel (decN M e) (decD e)) / crB (decD e) (crSel (decN M e) (decD e)))
        (decide (crA (decN M e) (crSel (decN M e) (decD e)) % crB (decD e) (crSel (decN M e) (decD e)) ≠ 0)))
        (crSel (decN M e) (decD e)) =
      ofRat (if neg then -((M : Rat) * (10:Rat) ^ e) else (M : Rat) * (10:Rat) ^ e) := by
  obtain ⟨hbig, hlo⟩ := crPre M nd e hnd hM1 hM2 h1 h2
  have hM : 0 < M := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hM1
  have hN : 0 < decN M e := by unfold decN; positivity
  have hD : 0 < decD e := by unfold decD; positivity
  rw [← decND_val M e]
  exact cr_alg_correct neg _ _ hN hD hbig hlo

end Obj.Core
