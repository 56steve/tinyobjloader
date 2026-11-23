import Obj.C.Proofs.ObjBnSpec
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### W3.2 — the pure decimal-formatting specification

The formatter's mathematics, stated over `Nat` rather than over `tobj_bn`
memory.  Each function here is the specification the corresponding C routine is
refined against:

* `divmod_spec` — `tobj_bn_divmod`
* `IsDecExp`    — `tobj_dec_exp` (`floor(log10 v)`)
* `roundDigits` — `tobj_round_digits`
* `emitDigits`  — `tobj_w2_emit`

`TOBJ_FMT_DIGITS = 17`: 17 significant decimal digits identify a binary64
uniquely, the classical fact the writer relies on. -/

/-- Significant decimal digits the formatter emits. -/
def fmtDigits : Nat := 17

/-- `10 ^ k`, the scaling factor. -/
def pow10 (k : Nat) : Nat := 10 ^ k

theorem pow10_zero : pow10 0 = 1 := rfl

theorem pow10_succ (k : Nat) : pow10 (k + 1) = 10 * pow10 k := by
  simp [pow10, Nat.pow_succ, Nat.mul_comm]

theorem pow10_pos (k : Nat) : 0 < pow10 k := by
  induction k with
  | zero => decide
  | succ n ih => rw [pow10_succ]; exact Nat.mul_pos (by decide) ih

theorem pow10_mono {a b : Nat} (h : a ≤ b) : pow10 a ≤ pow10 b :=
  Nat.pow_le_pow_right (by decide) h

/-! ### `divmod_spec` — the contract of `tobj_bn_divmod` -/

/-- **`divmod_spec`.**  `a = q * b + r` with `r < b`.  This is exactly what
    `tobj_bn_divmod`'s shifted-subtraction loop must produce. -/
theorem divmod_spec (a b : Nat) (hb : 0 < b) :
    ∃ q r, a = q * b + r ∧ r < b :=
  ⟨a / b, a % b, by rw [Nat.mul_comm, Nat.div_add_mod], Nat.mod_lt a hb⟩

/-- The quotient/remainder are unique, so `tobj_bn_divmod`'s outputs are
    determined by its inputs — the C body only has to find them. -/
theorem divmod_spec_unique (a b q r q' r' : Nat) (hb : 0 < b)
    (h : a = q * b + r ∧ r < b) (h' : a = q' * b + r' ∧ r' < b) :
    q = q' ∧ r = r' := by
  obtain ⟨he, hr⟩ := h
  obtain ⟨he', hr'⟩ := h'
  have hq : q = q' := by
    have h1 : (b * q + r) / b = q := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
    have h2 : (b * q' + r') / b = q' := by
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hr', Nat.add_zero]
    have heq : b * q + r = b * q' + r' := by
      rw [Nat.mul_comm b q, Nat.mul_comm b q', ← he, ← he']
    rw [← h1, ← h2, heq]
  subst hq
  exact ⟨rfl, by omega⟩

/-! ### `IsDecExp` — `floor(log10 v)`, the contract of `tobj_dec_exp` -/

/-- `k` is the decimal exponent of `v > 0`: `10^k ≤ v < 10^(k+1)`. -/
def IsDecExp (v k : Nat) : Prop := pow10 k ≤ v ∧ v < pow10 (k + 1)

/-- **`decExp` exists**: every positive value has a decimal exponent.  This is
    the postcondition of `tobj_dec_exp`'s two correction loops. -/
theorem decExp_exists : ∀ (v : Nat), 0 < v → ∃ k, IsDecExp v k := by
  intro v
  induction v using Nat.strongRecOn with
  | _ v ih =>
    intro hv
    by_cases hlt : v < 10
    · refine ⟨0, ?_, ?_⟩
      · simpa [pow10]
      · simpa [pow10] using hlt
    · have hge : 10 ≤ v := by omega
      have hpos : 0 < v / 10 := Nat.div_pos hge (by decide)
      have hltv : v / 10 < v := Nat.div_lt_self hv (by decide)
      obtain ⟨k, hk1, hk2⟩ := ih (v / 10) hltv hpos
      refine ⟨k + 1, ?_, ?_⟩
      · rw [pow10_succ]
        calc 10 * pow10 k ≤ 10 * (v / 10) := Nat.mul_le_mul_left 10 hk1
          _ ≤ v := Nat.mul_div_le v 10
      · rw [pow10_succ, pow10_succ]
        have hmod : v % 10 < 10 := Nat.mod_lt v (by decide)
        have hdec : 10 * (v / 10) + v % 10 = v := Nat.div_add_mod v 10
        have hlt2 : 10 * (v / 10) < 10 * pow10 (k + 1) :=
          Nat.mul_lt_mul_of_pos_left hk2 (by decide)
        have hpow : 10 * pow10 (k + 1) = 10 * (10 * pow10 k) := by
          simp [pow10_succ]
        omega

/-- A decimal exponent is unique, so `tobj_dec_exp`'s "estimate then correct"
    loop terminates at a determined answer. -/
theorem pow10_lt_succ (k : Nat) : pow10 k < pow10 (k + 1) := by
  rw [pow10_succ]
  have h : 0 < pow10 k := pow10_pos k
  omega

/-- A decimal exponent is unique, so `tobj_dec_exp`'s "estimate then correct"
    loop terminates at a determined answer. -/
theorem IsDecExp_unique {v k k' : Nat} (h : IsDecExp v k) (h' : IsDecExp v k') : k = k' := by
  obtain ⟨hk1, hk2⟩ := h
  obtain ⟨hk1', hk2'⟩ := h'
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · -- k < k', so k+1 ≤ k' and pow10 (k+1) ≤ pow10 k', contradicting hk2 < hk1'
    have h1 : pow10 (k + 1) ≤ pow10 k' := pow10_mono (Nat.succ_le_of_lt hlt)
    omega
  · exact heq
  · have h1 : pow10 (k' + 1) ≤ pow10 k := pow10_mono (Nat.succ_le_of_lt hgt)
    omega

/-! ### `roundDigits` — the contract of `tobj_round_digits` -/

/-- **`roundDigits`.**  The digit string `d :: ds` (most significant first) and
    exponent `dexp` representing `v * 10^s`, rounded half up, with exactly
    `fmtDigits` significant digits unless rounding carried into an 18th.

    The C body computes `Q = round(N * 10^s / D)` in a fixed-capacity bignum;
    the specification is the mathematical statement of that result: the
    rounded integer, its decimal digits, and the normalisation when rounding
    reaches `10^fmtDigits`. -/
def roundHalfUp (num den : Nat) : Nat :=
  (num + den / 2) / den

/-- Rounding half up is within one of true division. -/
theorem roundHalfUp_le (num den : Nat) (hd : 0 < den) :
    num / den ≤ roundHalfUp num den := by
  simp only [roundHalfUp]
  exact Nat.div_le_div_right (Nat.le_add_right num (den / 2))

theorem roundHalfUp_lt (num den : Nat) (hd : 0 < den) :
    roundHalfUp num den ≤ num / den + 1 := by
  simp only [roundHalfUp]
  rw [Nat.div_le_iff_le_mul hd]
  have hdec : den * (num / den) + num % den = num := Nat.div_add_mod num den
  have hm : num % den < den := Nat.mod_lt num hd
  have hdm : den / 2 < den := Nat.div_lt_self hd (by decide)
  have h2 : (num / den + 1) * den = den * (num / den) + den := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm den (num / den)]
  omega

/-- The rounding step cannot carry past `10^(d+1)`: the digit count grows by at
    most one.  This is the `10^DIGITS` check in `tobj_round_digits`. -/
theorem roundDigits_carry (num den d : Nat) (hd : 0 < den)
    (h : num ≤ d * den) :
    roundHalfUp num den ≤ d + 1 := by
  simp only [roundHalfUp]
  rw [Nat.div_le_iff_le_mul hd]
  have hm : den / 2 < den := Nat.div_lt_self hd (by decide)
  have h2 : (d + 1) * den = d * den + den := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ### `emitDigits` — the contract of `tobj_w2_emit`

`tobj_w2_emit` pops decimal digits least-significant-first and prints them
most-significant-first, trimming trailing zeros.  The digit extraction is
exactly `decDigits` (already specified and proved in `ObjFmtUint`), so the emit
spec reuses it rather than re-deriving the loop. -/

/-! ### `emitBytes` — the contract of `tobj_w2_emit`

`tobj_w2_emit` prints `digits * 10^dexp` in `%g` style: it pops decimal digits
off `digits` least-significant first, reverses them, trims trailing zeros, and
writes plain or scientific notation depending on the resulting exponent.

`go` is that pop loop (with the `nd ≤ FMT_DIGITS+1` bound as fuel), and
`decDigitsMsd` the digits it produces.  The theorems below are the properties
the writer relies on: the digits read back as the integer, every digit is in
`0…9`, and the list is non-empty so `len` always advances. -/

/-- The digit-pop loop of `tobj_w2_emit`, with `fuel` bounding the iteration
    count and `acc` the digits popped so far (least significant first). -/
def go : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, 0, acc => if acc = [] then [0] else acc
  | fuel + 1, m + 1, acc => go fuel ((m + 1) / 10) ((m + 1) % 10 :: acc)
def digitsVal : List Nat → Nat
  | [] => 0
  | d :: ds => d * 10 ^ ds.length + digitsVal ds

/-- The digits `tobj_w2_emit` prints for a nonnegative integer, most
    significant first.  `n = 0` yields `[0]` (the `nd == 0 → '0'` branch). -/
def decDigitsMsd (n : Nat) : List Nat := go (n + 1) n []
theorem go_zero (fuel : Nat) (acc : List Nat) (hne : acc ≠ []) : go fuel 0 acc = acc := by
  cases fuel with
  | zero => rfl
  | succ k => simp only [go, if_neg hne]
theorem go_val : ∀ (fuel m : Nat) (acc : List Nat), 0 < m → m < 10 ^ fuel →
    digitsVal (go fuel m acc) = m * 10 ^ acc.length + digitsVal acc := by
  intro fuel
  induction fuel with
  | zero => intro m acc hm0 hm; omega
  | succ k ih =>
    intro m acc hm0 hm
    match m with
    | 0 => omega
    | j + 1 =>
      simp only [go]
      by_cases hj : j + 1 < 10
      · have hdiv : (j+1)/10 = 0 := Nat.div_eq_of_lt hj
        have hne : ((j+1)%10 :: acc) ≠ [] := fun h => nomatch h
        rw [hdiv, go_zero k ((j+1)%10 :: acc) hne]
        have hmod : (j+1)%10 = j+1 := Nat.mod_eq_of_lt hj
        rw [hmod]
        simp only [digitsVal]
      · have hdiv : (j+1)/10 < 10 ^ k := by
          have h1 : 10 ^ (k+1) = 10 * 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have hpos : 0 < (j+1)/10 := by omega
        rw [ih ((j+1)/10) ((j+1)%10 :: acc) hpos hdiv]
        simp only [digitsVal]
        have hdec : 10 * ((j+1)/10) + (j+1)%10 = j+1 := Nat.div_add_mod (j+1) 10
        have hp : 10 ^ (((j+1)%10 :: acc).length) = 10 * 10 ^ acc.length := by
          simp [Nat.pow_succ, Nat.mul_comm]
        rw [hp]
        -- `(j+1) = 10*((j+1)/10) + (j+1)%10`, and multiply by `10^len`
        have hexp : (j + 1) * 10 ^ acc.length =
            (10 * ((j+1)/10) + (j+1)%10) * 10 ^ acc.length := by rw [hdec]
        rw [hexp, Nat.add_mul]
        rw [Nat.mul_comm 10 ((j+1)/10), ← Nat.mul_assoc, Nat.add_assoc]

/-- **The emitted digits denote the integer.**  Reading `decDigitsMsd n` back in
    base 10 recovers `n` — so the text `tobj_w2_emit` prints is a faithful
    decimal expansion of the rounded digit value, not just some bytes. -/
theorem decDigitsMsd_val (n : Nat) : digitsVal (decDigitsMsd n) = n := by
  have h : n < 10 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ k ih =>
      have h1 : 10 ^ (k + 1 + 1) = 10 * 10 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
  cases n with
  | zero => decide
  | succ k =>
    have hk : 0 < k + 1 := by omega
    simpa [decDigitsMsd, digitsVal] using go_val (k + 1 + 1) (k + 1) [] hk h

/-- Every digit is `0 … 9`, so the emitted bytes are all ASCII `'0'`–`'9'`. -/
theorem go_digits_lt_ten : ∀ (fuel m : Nat) (acc : List Nat),
    (∀ d ∈ acc, d < 10) → ∀ d ∈ go fuel m acc, d < 10 := by
  intro fuel
  induction fuel with
  | zero => intro m acc hacc d hd; exact hacc d hd
  | succ k ih =>
    intro m acc hacc d hd
    match m with
    | 0 =>
      by_cases ha : acc = []
      · subst ha; simp only [go] at hd
        rcases List.mem_cons.mp hd with rfl | h
        · decide
        · exact absurd h (by simp)
      · simp only [go, if_neg ha] at hd; exact hacc d hd
    | j + 1 =>
      simp only [go] at hd
      apply ih ((j+1)/10) ((j+1)%10 :: acc) _ d hd
      intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact hacc x h

theorem decDigitsMsd_lt_ten (n : Nat) : ∀ d ∈ decDigitsMsd n, d < 10 :=
  go_digits_lt_ten (n + 1) n [] (by intro d hd; simp at hd)

/-! ### W3.3 — the rounding bracket

`tobj_round_digits` computes `Q = roundHalfUp (N * 10^s) D` and then emits `Q`
as the significant digits.  For that to be a valid rendering the emitted
integer must satisfy the two-sided bracket below: it is the smallest integer
whose next multiple of `den` exceeds `num`.  These two facts are what a
`RoundsTo`-style argument needs. -/

/-- Lower side: `Q * den ≤ num + den/2`. -/
theorem roundHalfUp_mul_le (num den : Nat) (hd : 0 < den) :
    roundHalfUp num den * den ≤ num + den / 2 := by
  simp only [roundHalfUp]
  exact Nat.div_mul_le_self _ _

/-- Upper side: `num < (Q + 1) * den`. Together with `roundHalfUp_mul_le` this
    characterises `Q` up to the residue, exactly the bracket the formatter's
    digit selection must land in. -/
theorem roundHalfUp_lt_mul (num den : Nat) (hd : 0 < den) :
    num < (roundHalfUp num den + 1) * den := by
  simp only [roundHalfUp]
  have hdec : den * ((num + den / 2) / den) + (num + den / 2) % den = num + den / 2 :=
    Nat.div_add_mod (num + den / 2) den
  have hmod : (num + den / 2) % den < den := Nat.mod_lt _ hd
  have hexp : ((num + den / 2) / den + 1) * den =
      den * ((num + den / 2) / den) + den := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm den ((num + den / 2) / den)]
  omega

/-! ### W3.3 — the `tobj_fmt_real` prologue

`tobj_fmt_real_bits` starts by populating the static `tobj_w2` at block 1003:
`w.buf := buf` (offset 0), `w.cap := cap` (offset 8), `w.len := 0` (offset 16).
Proved here so the entry point's refinement can start from a known writer
state: after the prologue the block is exactly `blk` with those three fields
written, and nothing else is touched. -/

def w2Setup : Stmt :=
  (.seq (.store .ptr (.field (.const (.ptr 1003 0)) 0) (.var 0))
   (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1003 0)) 8) (.var 1))
         (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1003 0)) 16)
           (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))))
theorem w2Setup_exs (m : Mem) (blk : Block) (buf cap : Nat) (hm : m 1003 = some blk)
    (hlen : 24 ≤ blk.length) :
    ∃ m', ExS Gen.prog ⟨frameLocals Gen.tobj_fmt_real_bits.params
        [.ptr buf 0, .int u64 cap, .int u64 0], m, false⟩ w2Setup .normal
        ⟨frameLocals Gen.tobj_fmt_real_bits.params
          [.ptr buf 0, .int u64 cap, .int u64 0], m', false⟩ ∧
      m' = m.upd 1003 (splice (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
              8 (encodeLE 8 cap)) 16 (encodeLE 8 0)) := by
  let s0 : State := ⟨frameLocals Gen.tobj_fmt_real_bits.params
      [.ptr buf 0, .int u64 cap, .int u64 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr buf 0) := by
    simp [s0, frameLocals, Gen.tobj_fmt_real_bits, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u64 cap) := by
    simp [s0, frameLocals, Gen.tobj_fmt_real_bits, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  -- store 1: buf
  have hf0 : EvE Gen.prog s0 (.field (.const (.ptr 1003 0)) 0) (.ptr 1003 0) :=
    fa_at s0 _ 1003 0 blk (EvE.const _) hm (by omega)
  have hst1 := store_ptr_gen m 1003 0 blk buf 0 hm (by omega)
  let m1 : Mem := m.upd 1003 (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
  have e1 : ExS Gen.prog s0 (.store .ptr (.field (.const (.ptr 1003 0)) 0) (.var 0))
      .normal ⟨s0.locals, m1, s0.ro⟩ :=
    ExS.store hf0 (EvE.var l0) rfl hst1
  -- store 2: cap at offset 8
  have hm1 : m1 1003 = some (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0)))) := Mem.upd_same _ _ _
  have hlen1 : 24 ≤ (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0)))).length := by
    rw [splice_length _ _ _ (by simp; omega)]; exact hlen
  have hf8 : EvE Gen.prog ⟨s0.locals, m1, s0.ro⟩
      (.field (.const (.ptr 1003 0)) 8) (.ptr 1003 8) :=
    fa_at ⟨s0.locals, m1, s0.ro⟩ _ 1003 8 _ (EvE.const _) hm1 (by omega)
  have hst2 : C.store m1 (.int ⟨64, false⟩) (.ptr 1003 8) (.int ⟨64, false⟩ cap)
      = .ok (m1.upd 1003 (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
          8 (encodeLE 8 cap))) := by
    have := store_int m1 1003 8 (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0)))) hm1
      ⟨64, false⟩ cap (by simp [IntTy.bytes]; omega)
    simpa [IntTy.bytes] using this
  let m2 : Mem := m1.upd 1003 (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
      8 (encodeLE 8 cap))
  have e2 : ExS Gen.prog ⟨s0.locals, m1, s0.ro⟩
      (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1003 0)) 8) (.var 1))
      .normal ⟨s0.locals, m2, s0.ro⟩ :=
    ExS.store hf8 (EvE.var l1) rfl hst2
  -- store 3: len = 0 at offset 16
  have hm2 : m2 1003 = some (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
      8 (encodeLE 8 cap)) := Mem.upd_same _ _ _
  have hlen2 : 24 ≤ (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
      8 (encodeLE 8 cap)).length := by
    rw [splice_length _ _ _ (by simp; omega)]
    exact hlen1
  have hf16 : EvE Gen.prog ⟨s0.locals, m2, s0.ro⟩
      (.field (.const (.ptr 1003 0)) 16) (.ptr 1003 16) :=
    fa_at ⟨s0.locals, m2, s0.ro⟩ _ 1003 16 _ (EvE.const _) hm2 (by omega)
  have hc0 : EvE Gen.prog ⟨s0.locals, m2, s0.ro⟩
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (by simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus])
  have hst3 : C.store m2 (.int ⟨64, false⟩) (.ptr 1003 16) (.int ⟨64, false⟩ 0)
      = .ok (m2.upd 1003 (splice (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
          8 (encodeLE 8 cap)) 16 (encodeLE 8 0))) := by
    have := store_int m2 1003 16 _ hm2 ⟨64, false⟩ 0 (by simp [IntTy.bytes]; omega)
    simpa [IntTy.bytes] using this
  let m3 : Mem := m2.upd 1003 (splice (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
      8 (encodeLE 8 cap)) 16 (encodeLE 8 0))
  have hm3 : m3 = m.upd 1003 (splice (splice (splice blk 0 (encodeLE 8 (ptrPack (.ptr buf 0))))
      8 (encodeLE 8 cap)) 16 (encodeLE 8 0)) := by simp [m3, m2, m1]
  have e3 : ExS Gen.prog ⟨s0.locals, m2, s0.ro⟩
      (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1003 0)) 16)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal ⟨s0.locals, m3, s0.ro⟩ :=
    ExS.store hf16 hc0 rfl hst3
  refine ⟨m3, ?_, hm3⟩
  exact ExS.seq e1 (ExS.seq e2 e3)

/-- The write-counter increment of `tobj_w2_byte`: `w->len := w->len + 1`. -/
def w2LenIncr : Stmt :=
  (.store (.int ⟨64, false⟩) (.field (.var 0) 16)
    (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
      (.const (.int ⟨64, false⟩ 1)))))
theorem load_u64_w2 (m : Mem) (b o : Nat) (blk : Block) (x : Nat)
    (hm : m b = some blk) (hl : o + 8 ≤ blk.length)
    (hx : (blk.drop o).take 8 = encodeLE 8 x) (hlt : x < 18446744073709551616) :
    load m (.int ⟨64, false⟩) (.ptr b o) = .ok (.int ⟨64, false⟩ x) := by
  have hrb : readBytes m b o 8 = .ok (encodeLE 8 x) := by
    simp only [readBytes, hm]
    rw [if_pos hl, hx]
  have hsz : Ty.size (.int ⟨64, false⟩) = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  have h1 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  rw [decodeLE_encodeLE, h1, Nat.mod_eq_of_lt hlt]
  rfl

theorem u64_add_w2 (a c : Nat) (h : a + c < 18446744073709551616) :
    evalBin .add (some ⟨64, false⟩) (.int u64 a) (.int u64 c) = .ok (.int u64 (a + c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, u64, IntTy.modulus, Res.bind]
  omega

theorem cast_u64_w2 (a : Nat) (h : a < 18446744073709551616) :
    evalCast ⟨64, false⟩ (.int u64 a) = .ok (.int u64 a) := by
  simp [evalCast, u64, IntTy.modulus]; omega

theorem w2LenIncr_exs (s : State) (wb : Nat) (blk : Block) (len : Nat)
    (l0 : s.locals 0 = some (.ptr wb 0)) (hm : s.mem wb = some blk)
    (hlen : 24 ≤ blk.length)
    (hcell : (blk.drop 16).take 8 = encodeLE 8 len)
    (hlt : len < 18446744073709551616)
    (hlt1 : len + 1 < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ m', ExS Gen.prog s w2LenIncr .normal { s with mem := m' } ∧
      m' wb = some (splice blk 16 (encodeLE 8 (len + 1))) := by
  -- field address
  have hf : EvE Gen.prog s (.field (.var 0) 16) (.ptr wb 16) :=
    fa_at s _ wb 16 blk (EvE.var l0) hm (by omega)
  have hld : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ len) :=
    EvE.load hf (load_u64_w2 s.mem wb 16 blk len hm (by omega) hcell hlt)
  have hc1 : EvE Gen.prog s (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
      (.int ⟨64, false⟩ len) :=
    EvE.cast hld (cast_u64_w2 len hlt)
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.const (.int ⟨64, false⟩ 1))) (.int ⟨64, false⟩ (len + 1)) :=
    EvE.bin hc1 (EvE.const _) (u64_add_w2 len 1 hlt1)
  have hcast : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.const (.int ⟨64, false⟩ 1)))) (.int ⟨64, false⟩ (len + 1)) :=
    EvE.cast hadd (cast_u64_w2 (len + 1) hlt1)
  have hst := store_int s.mem wb 16 blk hm ⟨64, false⟩ (len + 1) (by simp [IntTy.bytes]; omega)
  refine ⟨s.mem.upd wb (splice blk 16 (encodeLE 8 (len + 1))), ?_, Mem.upd_same _ _ _⟩
  exact ExS.store hf hcast hro (by simpa [IntTy.bytes] using hst)

end Obj.C.Proofs
