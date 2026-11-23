/-
  Spec-level model of the `tobj_write_real` formatter: the 17-significant-digit
  decimal nearest to a binary64 value, with the `%g` exponent layout.

  This file defines the *specification* the C formatter should satisfy.  The
  C↔model link stays empirical (`tests/write_tester`); translating the 1280-bit
  bignum arithmetic is out of scope (far outside the MiniC subset).

  Proved here:
  * `ratPow2_pos` / `ratPow10_pos` / monotonicity (via Mathlib `zpow`)
  * `ulpBits_pos`: ulp is positive
  * `RoundsToStrict` + `RoundsToStrict.unique`
  * `decExp_unique`: the decimal exponent is unique
  * `decExp_exists`: the decimal exponent exists for every nonzero `v`

  Everything is proved — including `fmtRealModel_rounds`, the 17-digit
  round-trip theorem, whose binade/decade interaction reduces to the single
  numeral `2^53 < 10^16` (`pow2_53_lt_pow10_16`).  The C↔model link for the
  1280-bit bignum formatter remains empirical (`tests/write_tester`).
-/
import Mathlib.Tactic
import Obj.Real
import Obj.C.Semantics
namespace Obj

open Obj.C

/-! ## Powers as `Rat` -/

/-- `2^k` as a `Rat`, for `k : Int` (via Mathlib's `zpow`). -/
def ratPow2 (k : Int) : Rat := (2 : Rat) ^ k

/-- `10^k` as a `Rat`, for `k : Int` (via Mathlib's `zpow`). -/
def ratPow10 (k : Int) : Rat := (10 : Rat) ^ k

theorem ratPow2_pos (k : Int) : 0 < ratPow2 k := by
  unfold ratPow2; exact zpow_pos (by norm_num) k

theorem ratPow10_pos (k : Int) : 0 < ratPow10 k := by
  unfold ratPow10; exact zpow_pos (by norm_num) k

/-- `ratPow2` is monotone in the exponent. -/
theorem ratPow2_mono {k j : Int} (h : k ≤ j) : ratPow2 k ≤ ratPow2 j := by
  unfold ratPow2
  exact (zpow_le_zpow_iff_right₀ rfl).mpr h

/-- `ratPow10` is monotone in the exponent. -/
theorem ratPow10_mono {k j : Int} (h : k ≤ j) : ratPow10 k ≤ ratPow10 j := by
  unfold ratPow10
  exact (zpow_le_zpow_iff_right₀ rfl).mpr h

/-- `ratPow10` is strictly monotone in the exponent. -/
theorem ratPow10_strictMono {k j : Int} (h : k < j) : ratPow10 k < ratPow10 j := by
  unfold ratPow10
  exact (zpow_lt_zpow_iff_right₀ rfl).mpr h

/-- `ratPow10` of a negated exponent is the inverse. -/
theorem ratPow10_neg (k : Int) : ratPow10 (-k) = (ratPow10 k)⁻¹ := by
  unfold ratPow10
  exact zpow_neg (10:Rat) k

/-- Core `Rat.abs` is zero iff the value is zero. -/
theorem RatAbsEqZero (v : Rat) : Rat.abs v = 0 ↔ v = 0 := by
  unfold Rat.abs
  split
  · exact Iff.rfl
  · constructor
    · intro h; linarith
    · intro h; simp [h]

/-- Core `Rat.abs` is positive iff the value is nonzero. -/
theorem RatAbsPos (v : Rat) : 0 < Rat.abs v ↔ v ≠ 0 := by
  constructor
  · intro h hc
    rw [(RatAbsEqZero v).mpr hc] at h
    simp at h
  · intro h
    refine lt_of_le_of_ne (Rat.abs_nonneg (x := v)) ?_
    intro hc
    exact h ((RatAbsEqZero v).mp hc.symm)

/-- Bridge between core `Rat.abs` and Mathlib's `abs` (`|·|`): they agree on
    every `Rat` though they are not definitionally equal. -/
theorem RatAbsEqAbs (v : Rat) : Rat.abs v = |v| := by
  unfold Rat.abs
  split
  · next h => rw [abs_of_nonneg h]
  · next h => rw [abs_of_neg (lt_of_not_ge h)]

/-- **Key numeral**: `2^53 < 10^16`. This single inequality is what makes 17
    significant decimal digits suffice for binary64 round-trip. -/
theorem pow2_53_lt_pow10_16 : (2:Rat)^53 < (10:Rat)^16 := by norm_num

/-- `f64Rat` is nonnegative (it decodes a nonnegative significand). -/
theorem f64Rat_nonneg (bits : Nat) : 0 ≤ f64Rat bits := by
  unfold f64Rat f64Parts
  dsimp only
  split
  · refine div_nonneg (Nat.cast_nonneg _) ?_
    positivity
  · split
    · refine mul_nonneg (Nat.cast_nonneg _) ?_
      positivity
    · refine div_nonneg (Nat.cast_nonneg _) ?_
      positivity

/-- The ulp (spacing between adjacent binary64 values) of a bit pattern. -/
def ulpBits (bits : Nat) : Rat :=
  if F64.expField bits = 0 then ratPow2 (-1074)
  else ratPow2 ((F64.expField bits : Int) - 1075)

theorem ulpBits_pos (bits : Nat) : 0 < ulpBits bits := by
  unfold ulpBits
  split <;> exact ratPow2_pos _

/-- **Binade bound**: the magnitude of any binary64 value is at most
    `(2^53 − 1)` ulps.  Together with `pow2_53_lt_pow10_16` this yields
    `grid ≤ |v|·10^(−16) < |v|·2^(−53) ≤ (1 − 2^(−53))·ulp < ulp`. -/
theorem f64Rat_ulp_bound (bits : Nat) :
    Rat.abs (f64Rat bits) ≤ ((2:Rat)^53 - 1) * ulpBits bits := by
  have hnn := f64Rat_nonneg bits
  have habs : Rat.abs (f64Rat bits) = f64Rat bits := Rat.abs_of_nonneg hnn
  rw [habs]
  by_cases he : F64.expField bits = 0
  · -- subnormal
    have he' : bits / 2 ^ 52 % 2 ^ 11 = 0 := he
    have hfp : f64Parts bits = (bits % 2^52, (-1074 : Int)) := by
      unfold f64Parts; simp only [F64.p2, he', ite_true]
    have hulp : ulpBits bits = 1 / ((2:Rat)^1074) := by
      unfold ulpBits ratPow2
      simp only [F64.expField, F64.p2, he', ite_true]
      rw [zpow_neg, inv_eq_one_div]
      rfl
    have hval : f64Rat bits = (((bits % 2^52 : Nat) : Rat)) / ((2:Rat)^1074) := by
      unfold f64Rat
      dsimp only
      rw [hfp]
      simp only [Prod.fst, Prod.snd]
      simp
    rw [hval, hulp, mul_one_div]
    have hm : bits % 2 ^ 52 ≤ 2 ^ 52 - 1 := by
      have := Nat.mod_lt bits (show 0 < 2 ^ 52 by decide)
      omega
    have hcast : (((bits % 2^52 : Nat) : Rat)) ≤ (((2^52 - 1 : Nat) : Rat)) := by
      exact_mod_cast hm
    have hX : (0:Rat) < (2:Rat)^1074 := pow_pos (show (0:Rat) < 2 by norm_num) 1074
    have hle : (((2^52 - 1 : Nat) : Rat)) ≤ ((2:Rat)^53 - 1) := by
      push_cast; norm_num
    calc (((bits % 2^52 : Nat) : Rat)) / ((2:Rat)^1074)
        ≤ (((2^52 - 1 : Nat) : Rat)) / ((2:Rat)^1074) :=
          (div_le_div_iff_of_pos_right hX).mpr hcast
      _ ≤ ((2:Rat)^53 - 1) / ((2:Rat)^1074) :=
          (div_le_div_iff_of_pos_right hX).mpr hle
  · -- normal
    have he' : ¬ (bits / 2 ^ 52 % 2 ^ 11 = 0) := he
    have hfp : f64Parts bits = (bits % 2^52 + 2^52, ((F64.expField bits : Int) - 1075)) := by
      unfold f64Parts; simp only [F64.expField, F64.p2, he', ite_false]
    have hulp : ulpBits bits = ((2:Rat) ^ ((F64.expField bits : Int) - 1075)) := by
      unfold ulpBits ratPow2
      simp only [F64.expField, F64.p2, he', ite_false]
    rw [hulp]
    unfold f64Rat
    dsimp only
    rw [hfp]
    simp only [Prod.fst, Prod.snd]
    have hm : bits % 2 ^ 52 + 2 ^ 52 ≤ 2 ^ 53 - 1 := by
      have h1 := Nat.mod_lt bits (show 0 < 2 ^ 52 by decide)
      omega
    have hcast : (((bits % 2^52 + 2^52 : Nat) : Rat)) ≤ ((2:Rat)^53 - 1) := by
      have h2 : (((bits % 2^52 + 2^52 : Nat) : Rat)) ≤ (((2^53 - 1 : Nat) : Rat)) := by
        exact_mod_cast hm
      calc (((bits % 2^52 + 2^52 : Nat) : Rat)) ≤ (((2^53 - 1 : Nat) : Rat)) := h2
        _ ≤ ((2:Rat)^53 - 1) := by push_cast; norm_num
    split
    · -- k = e − 1075 ≥ 0: value = m · 2^k, ulp = 2^k
      rename_i hk
      have hexp : (((F64.expField bits : Int) - 1075).toNat : Int) = F64.expField bits - 1075 :=
        Int.toNat_of_nonneg hk
      have hpow : ((2:Rat) ^ ((F64.expField bits : Int) - 1075))
          = (2:Rat) ^ ((F64.expField bits : Int) - 1075).toNat := by
        rw [← zpow_natCast, hexp]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hcast (by positivity)
    · -- k < 0: value = m / 2^(−k), ulp = 2^k = 1 / 2^(−k)
      rename_i hk
      have hneg0 : (0:Int) ≤ -((F64.expField bits : Int) - 1075) := by omega
      have hexp : (((-((F64.expField bits : Int) - 1075)).toNat : Int))
          = -((F64.expField bits : Int) - 1075) := Int.toNat_of_nonneg hneg0
      have hX : (0:Rat) < (2:Rat)^((-((F64.expField bits : Int) - 1075)).toNat) :=
        pow_pos (show (0:Rat) < 2 by norm_num) _
      have hpow : ((2:Rat) ^ ((F64.expField bits : Int) - 1075))
          = 1 / (2:Rat) ^ ((-((F64.expField bits : Int) - 1075)).toNat) := by
        have h1 : ((2:Rat) ^ ((F64.expField bits : Int) - 1075))
            = ((2:Rat) ^ (-(-((F64.expField bits : Int) - 1075)))) := by
          congr 1
          ring
        rw [h1, zpow_neg, inv_eq_one_div]
        have h2 : ((2:Rat) ^ (-((F64.expField bits : Int) - 1075)))
            = (2:Rat) ^ ((-((F64.expField bits : Int) - 1075)).toNat) := by
          rw [← zpow_natCast, hexp]
        rw [h2]
      rw [hpow, mul_one_div]
      exact (div_le_div_iff_of_pos_right hX).mpr hcast

/-! ## RoundsToStrict -/

/-- Strict version of `RoundsTo`: `|d.value - v| < u/2`. Uses Mathlib's `abs`
    (not core's `Rat.abs` — they are not definitionally equal). -/
def RoundsToStrict (v u : Rat) (d : DecLit) : Prop :=
  |d.value - v| < u / 2

/-- Two doubles whose separation is at least the sum of their half-ulps cannot
    both have `d` strictly within half an ulp. Simpler than the non-strict
    `RoundsTo.unique` (which needs the strict *separation* hypothesis). -/
theorem RoundsToStrict.unique {v1 v2 u : Rat} {d : DecLit}
    (hsep : u ≤ |v2 - v1|)
    (h1 : RoundsToStrict v1 u d) (h2 : RoundsToStrict v2 u d) : False := by
  unfold RoundsToStrict at h1 h2
  have h1' : |d.value - v1| < u / 2 := h1
  have h2' : |d.value - v2| < u / 2 := h2
  have h2'' : |v2 - d.value| < u / 2 := by rw [abs_sub_comm] at h2'; exact h2'
  have htri : |v2 - v1| ≤ |v2 - d.value| + |d.value - v1| := by
    have h : (v2 - v1 : Rat) = (v2 - d.value) + (d.value - v1) := by ring
    calc |v2 - v1| = |(v2 - d.value) + (d.value - v1)| := by rw [h]
      _ ≤ |v2 - d.value| + |d.value - v1| := abs_add_le _ _
  have hsum : |v2 - d.value| + |d.value - v1| < u := by
    have hhalf : (u / 2 + u / 2 : Rat) = u := by ring
    have h := add_lt_add h2'' h1'
    rwa [hhalf] at h
  have hfinal : |v2 - v1| < u := lt_of_le_of_lt htri hsum
  exact lt_irrefl _ (lt_of_le_of_lt hsep hfinal)

/-! ## Decimal exponent (spec) -/

/-- The decimal exponent predicate: `DecExpOf v k` means `10^k ≤ |v| < 10^(k+1)`.
    For `v ≠ 0` this has a unique solution (the powers of 10 are strictly
    monotone and unbounded). -/
def DecExpOf (v : Rat) (k : Int) : Prop :=
  ratPow10 k ≤ Rat.abs v ∧ Rat.abs v < ratPow10 (k + 1)

/-- The decimal exponent is unique: if both `k` and `j` satisfy
    `10^k ≤ |v| < 10^(k+1)` and `10^j ≤ |v| < 10^(j+1)`, then `k = j`.
    Proof: WLOG `k < j`, then `|v| < 10^(k+1) ≤ 10^j ≤ |v|`. -/
theorem decExp_unique (v : Rat) {k j : Int}
    (hk : DecExpOf v k) (hj : DecExpOf v j) : k = j := by
  rcases lt_trichotomy k j with h | h | h
  · -- k < j: 10^(k+1) ≤ 10^j ≤ |v|, but |v| < 10^(k+1) — contradiction
    exfalso
    have h1 : ratPow10 (k + 1) ≤ ratPow10 j := ratPow10_mono (by omega)
    have h2 := hk.2
    have h3 := hj.1
    exact absurd (le_trans h1 h3) (not_le.mpr h2)
  · exact h
  · -- j < k: symmetric
    exfalso
    have h1 : ratPow10 (j + 1) ≤ ratPow10 k := ratPow10_mono (by omega)
    have h2 := hj.2
    have h3 := hk.1
    exact absurd (le_trans h1 h3) (not_le.mpr h2)

/-- Existence of the decimal exponent for `|v| ≥ 1`: `k = Nat.log 10 ⌊|v|⌋`.
    Both bounds follow from `Nat.log_lt_iff_lt_pow`. -/
theorem decExp_exists_ge1 (v : Rat) (h1 : (1:Rat) ≤ Rat.abs v) :
    ∃ k : Int, ratPow10 k ≤ Rat.abs v ∧ Rat.abs v < ratPow10 (k + 1) := by
  have hge1 : (1:Nat) ≤ Nat.floor (Rat.abs v) := by
    have := Nat.floor_le_floor h1
    simpa using this
  have hpos : Nat.floor (Rat.abs v) ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hge1)
  refine ⟨(Nat.log 10 (Nat.floor (Rat.abs v)) : Int), ?_, ?_⟩
  · -- 10^k ≤ |v|: contrapositive of log_lt_iff_lt_pow
    have hlb : ¬ (Nat.floor (Rat.abs v) < 10 ^ (Nat.log 10 (Nat.floor (Rat.abs v)))) := by
      intro hc
      have h' := (Nat.log_lt_iff_lt_pow (show (1:Nat) < 10 by norm_num) hpos).mpr hc
      omega
    have hpow : 10 ^ (Nat.log 10 (Nat.floor (Rat.abs v))) ≤ Nat.floor (Rat.abs v) :=
      le_of_not_gt hlb
    have hz : ((10 ^ (Nat.log 10 (Nat.floor (Rat.abs v))) : Nat) : Rat) ≤
        ((Nat.floor (Rat.abs v) : Nat) : Rat) := by exact_mod_cast hpow
    calc ratPow10 ((Nat.log 10 (Nat.floor (Rat.abs v)) : Int))
        = ((10 ^ (Nat.log 10 (Nat.floor (Rat.abs v))) : Nat) : Rat) := by
          unfold ratPow10
          simp [zpow_natCast]
      _ ≤ ((Nat.floor (Rat.abs v) : Nat) : Rat) := hz
      _ ≤ Rat.abs v := Nat.floor_le Rat.abs_nonneg
  · -- |v| < 10^(k+1)
    have h1' : Nat.log 10 (Nat.floor (Rat.abs v)) < Nat.log 10 (Nat.floor (Rat.abs v)) + 1 :=
      by omega
    have hub := (Nat.log_lt_iff_lt_pow (show (1:Nat) < 10 by norm_num) hpos).mp h1'
    have hfloor : Rat.abs v < ((Nat.floor (Rat.abs v) : Nat) : Rat) + 1 :=
      Nat.lt_floor_add_one (Rat.abs v)
    have hkey : ratPow10 (((Nat.log 10 (Nat.floor (Rat.abs v)) : Int)) + 1)
        = ((10 ^ (Nat.log 10 (Nat.floor (Rat.abs v)) + 1) : Nat) : Rat) := by
      unfold ratPow10
      norm_cast
    have hcast : (((Nat.floor (Rat.abs v) : Nat) : Rat) + 1 : Rat)
        ≤ ((10 ^ (Nat.log 10 (Nat.floor (Rat.abs v)) + 1) : Nat) : Rat) := by
      have hnat : Nat.floor (Rat.abs v) + 1 ≤ 10 ^ (Nat.log 10 (Nat.floor (Rat.abs v)) + 1) := by
        omega
      exact_mod_cast hnat
    calc Rat.abs v < ((Nat.floor (Rat.abs v) : Nat) : Rat) + 1 := hfloor
      _ ≤ ((10 ^ (Nat.log 10 (Nat.floor (Rat.abs v)) + 1) : Nat) : Rat) := hcast
      _ = ratPow10 (((Nat.log 10 (Nat.floor (Rat.abs v)) : Int)) + 1) := hkey.symm

/-- The decimal exponent exists for every nonzero `v`: some `k` satisfies
    `10^k ≤ |v| < 10^(k+1)`. For `|v| < 1`, apply the `≥ 1` case to `1/|v|`
    and invert (with a case split for the endpoint). -/
theorem decExp_exists (v : Rat) (hv : v ≠ 0) : ∃ k : Int, DecExpOf v k := by
  by_cases h1 : (1:Rat) ≤ Rat.abs v
  · exact decExp_exists_ge1 v h1
  · -- |v| < 1: apply the ≥ 1 case to w = (|v|)⁻¹ and invert
    have hvpos : (0:Rat) < Rat.abs v := (RatAbsPos v).mpr hv
    have hwpos : (0:Rat) < (Rat.abs v)⁻¹ := inv_pos.mpr hvpos
    have hwabs : Rat.abs ((Rat.abs v)⁻¹) = (Rat.abs v)⁻¹ :=
      Rat.abs_of_nonneg (le_of_lt hwpos)
    have hw1 : (1:Rat) ≤ Rat.abs ((Rat.abs v)⁻¹) := by
      have hgt : (1:Rat) < (Rat.abs v)⁻¹ := by
        have h := (inv_lt_inv₀ (a := (1:Rat)) (by norm_num) hvpos).mpr (not_le.mp h1)
        simpa using h
      rw [hwabs]; linarith
    -- Apply the ≥ 1 case to w = (|v|)⁻¹ (whose Rat.abs is itself)
    obtain ⟨j, hj1, hj2⟩ := decExp_exists_ge1 ((Rat.abs v)⁻¹) hw1
    rw [hwabs] at hj1 hj2
    have hjpos : (0:Rat) < ratPow10 j := ratPow10_pos j
    have hj1pos : (0:Rat) < ratPow10 (j + 1) := ratPow10_pos (j + 1)
    -- hj1 : ratPow10 j ≤ (|v|)⁻¹  ⟹  |v| ≤ (ratPow10 j)⁻¹ = ratPow10 (-j)
    have hinv1 : Rat.abs v ≤ ratPow10 (-j) := by
      rw [ratPow10_neg]
      have h2 : ((Rat.abs v)⁻¹)⁻¹ ≤ (ratPow10 j)⁻¹ :=
        (inv_le_inv₀ hwpos hjpos).mpr hj1
      rwa [inv_inv (Rat.abs v)] at h2
    -- hj2 : (|v|)⁻¹ < ratPow10 (j+1)  ⟹  (ratPow10 (j+1))⁻¹ < |v|
    have hinv2 : ratPow10 (-j - 1) < Rat.abs v := by
      have h3 : (ratPow10 (j + 1))⁻¹ < ((Rat.abs v)⁻¹)⁻¹ :=
        (inv_lt_inv₀ hj1pos hwpos).mpr hj2
      rw [show (-j - 1 : Int) = -(j + 1) from by push_cast; ring, ratPow10_neg,
          ← inv_inv (Rat.abs v)]
      exact h3
    -- Case split: |v| < ratPow10 (-j) (take k = -j-1) or |v| = ratPow10 (-j) (take k = -j)
    rcases lt_or_eq_of_le hinv1 with hlt | heq
    · refine ⟨-j - 1, le_of_lt hinv2, ?_⟩
      rwa [show -j - 1 + 1 = -j from by push_cast; ring]
    · refine ⟨-j, heq.symm.le, ?_⟩
      rw [heq]
      exact ratPow10_strictMono (by omega)

/-! ## 17-digit rounding (spec) -/

/-- The 17-digit rounding predicate (distance form): `dd` is within `1/2` of the
    scaled significand `|v|·10^(16−k10)`, i.e. `dd = round(|v|·10^(16−k10))`
    half-up — matching the C's `2*R >= D ⇒ +1` rule. -/
def Digits17Of (v : Rat) (k10 : Int) (dd : Nat) : Prop :=
  |(dd : Rat) - Rat.abs v * ratPow10 (16 - k10)| ≤ 1 / 2

/-- The 17-significant-digit decimal representation of a binary64 bit pattern.
    `f64Rat` decodes magnitudes (it is always nonnegative), so no sign clause is
    needed: `d.value` is `digits · 10^(k10−16)`. -/
def fmtRealModelSpec (bits : Nat) (d : DecLit) : Prop :=
  ∃ k10 : Int,
    DecExpOf (f64Rat bits) k10 ∧
    Digits17Of (f64Rat bits) k10 d.digits ∧
    d.digits < 10 ^ 17 ∧
    d.value = (d.digits : Rat) * ratPow10 (k10 - 16)

/- Helpers for the 17-digit round-trip proof. -/

/-- Grid step: `10^(k−16) = 10^k · (10^16)⁻¹`. -/
theorem ratPow10_sub16 (k : Int) : ratPow10 (k - 16) = ratPow10 k * (ratPow10 16)⁻¹ := by
  unfold ratPow10
  rw [show ((k - 16 : Int)) = k + (-(16:ℤ)) from by ring, zpow_add₀ (by positivity), zpow_neg]

/-- Scaling a rounding distance by the (positive) grid step. -/
theorem abs_scaled {n v g : Rat} (hg : 0 < g) :
    |n * g - v| = |n - v * g⁻¹| * g := by
  have h1 : |n - v * g⁻¹| * g = |(n - v * g⁻¹) * g| := by
    rw [abs_mul, abs_of_pos hg]
  rw [h1]
  congr 1
  rw [sub_mul, mul_assoc, inv_mul_cancel₀ hg.ne', mul_one]

/- **The 17-digit round-trip theorem**: the nearest 17-digit decimal to a
    binary64 value is strictly within half an ulp, so reading it back yields the
    original value.

    Proof chain (with `g = 10^(k10−16)`, `v = f64Rat bits`):
    * `|d.value − v| = |n·g − v| ≤ g/2` (the rounding predicate, scaled by `g`);
    * `g = 10^k10 · 10^(−16) ≤ v·10^(−16) < v·2^(−53)` (decimal-exponent bound
      + the key numeral `2^53 < 10^16`);
    * `v·2^(−53) ≤ (2^53−1)·2^(−53)·ulp < ulp` (binade bound);
    * hence `|d.value − v| < ulp/2`. -/
set_option maxHeartbeats 800000 in
theorem fmtRealModel_rounds (bits : Nat) (d : DecLit)
    (hspec : fmtRealModelSpec bits d) :
    RoundsToStrict (f64Rat bits) (ulpBits bits) d := by
  obtain ⟨k10, hdec, hdig, hlt, hval⟩ := hspec
  have hvnn := f64Rat_nonneg bits
  -- Bridge core `Rat.abs` → Mathlib `|·|`, then drop the abs (f64Rat ≥ 0)
  have hvabs : Rat.abs (f64Rat bits) = |f64Rat bits| := RatAbsEqAbs _
  unfold DecExpOf at hdec
  unfold Digits17Of at hdig
  rw [hvabs, abs_of_nonneg hvnn] at hdec hdig
  -- hdec : ratPow10 k10 ≤ v ∧ v < ratPow10 (k10+1)
  -- hdig : |n − v·10^(16−k10)| ≤ 1/2
  have hgpos : 0 < ratPow10 (k10 - 16) := ratPow10_pos _
  have hneg16 : ratPow10 (16 - k10) = (ratPow10 (k10 - 16))⁻¹ := by
    have h16 : (16 - k10 : Int) = -(k10 - 16) := by ring
    rw [h16, ratPow10_neg]
  rw [hneg16] at hdig
  -- 1. Rounding distance: |n·g − v| ≤ g/2
  have hdist : |(d.digits : Rat) * ratPow10 (k10 - 16) - f64Rat bits|
      ≤ (1:Rat)/2 * ratPow10 (k10 - 16) := by
    rw [abs_scaled hgpos]
    exact mul_le_mul_of_nonneg_right hdig (le_of_lt hgpos)
  -- 2. Grid step: g ≤ v·(10^16)⁻¹ < v·(2^53)⁻¹
  have hg1 : ratPow10 (k10 - 16) = ratPow10 k10 * (ratPow10 16)⁻¹ := ratPow10_sub16 k10
  have hg2 : ratPow10 (k10 - 16) ≤ f64Rat bits * (ratPow10 16)⁻¹ := by
    rw [hg1]
    exact mul_le_mul_of_nonneg_right hdec.1 (inv_nonneg.mpr (le_of_lt (ratPow10_pos 16)))
  have hinv : (ratPow10 16)⁻¹ < ((2:Rat)^53)⁻¹ := by
    unfold ratPow10
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr pow2_53_lt_pow10_16
  have hvpos : 0 < f64Rat bits :=
    lt_of_lt_of_le (ratPow10_pos k10) hdec.1
  have hg3 : ratPow10 (k10 - 16) < f64Rat bits * ((2:Rat)^53)⁻¹ :=
    lt_of_le_of_lt hg2 (mul_lt_mul_of_pos_left hinv hvpos)
  -- 3. Binade: v ≤ (2^53−1)·ulp
  have hvulp : f64Rat bits ≤ ((2:Rat)^53 - 1) * ulpBits bits := by
    have h := f64Rat_ulp_bound bits
    rwa [Rat.abs_of_nonneg hvnn] at h
  have hkey : ((2:Rat)^53 - 1) * ((2:Rat)^53)⁻¹ < 1 := by norm_num
  have hprod : ((2:Rat)^53 - 1) * ((2:Rat)^53)⁻¹ * ulpBits bits < 1 * ulpBits bits :=
    mul_lt_mul_of_pos_right hkey (ulpBits_pos bits)
  -- 4. Assemble
  unfold RoundsToStrict
  rw [hval]
  calc |(d.digits : Rat) * ratPow10 (k10 - 16) - f64Rat bits|
      ≤ (1:Rat)/2 * ratPow10 (k10 - 16) := hdist
    _ < (1:Rat)/2 * (f64Rat bits * ((2:Rat)^53)⁻¹) :=
        mul_lt_mul_of_pos_left hg3 (by norm_num)
    _ ≤ (1:Rat)/2 * (((2:Rat)^53 - 1) * ((2:Rat)^53)⁻¹ * ulpBits bits) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc f64Rat bits * ((2:Rat)^53)⁻¹
            ≤ ((2:Rat)^53 - 1) * ulpBits bits * ((2:Rat)^53)⁻¹ :=
              mul_le_mul_of_nonneg_right hvulp (inv_nonneg.mpr (by positivity))
          _ = ((2:Rat)^53 - 1) * ((2:Rat)^53)⁻¹ * ulpBits bits := by ring
    _ < (1:Rat)/2 * (1 * ulpBits bits) := mul_lt_mul_of_pos_left hprod (by norm_num)
    _ = ulpBits bits / 2 := by ring

end Obj
