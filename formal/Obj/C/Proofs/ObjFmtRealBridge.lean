import Obj.C.Proofs.ObjFmtRealBits
import Obj.RealFmt
import Obj.C.Proofs.ObjOfRat
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Writer bridge: `fmtOut` to `RealFmt`

The emitted decimal literal of `tobj_fmt_real_bits`.  The `fmtRealModelSpec`
conjunct `DecExpOf (f64Rat bits) k10` is false in the rounding-carry branch, so
the target here is the strictly-separating `RoundsToStrict` bridge. -/

theorem decLit_value_rat (D : Nat) (e : Int) :
    (⟨false, D, e⟩ : Obj.DecLit).value = (D : Rat) * Obj.ratPow10 e := by
  unfold Obj.DecLit.value Obj.ratPow10
  simp only [Bool.false_eq_true, ite_false]
  by_cases h : 0 ≤ e
  · rw [if_pos h]
    have he : e = ((e.toNat : Nat) : Int) := (Int.toNat_of_nonneg h).symm
    rw [he, zpow_natCast, Int.toNat_natCast]
  · rw [if_neg h]
    have he : e = -(((-e).toNat : Nat) : Int) := by omega
    conv_rhs => rw [he]
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem ratPow10_carry (K : Int) :
    (10 : Rat) ^ (16 : Nat) * Obj.ratPow10 (K - 15)
      = (10 : Rat) ^ (17 : Nat) * Obj.ratPow10 (K - 16) := by
  unfold Obj.ratPow10
  rw [← zpow_natCast (10 : Rat) 16, ← zpow_natCast (10 : Rat) 17]
  rw [← zpow_add₀ (by norm_num : (10 : Rat) ≠ 0),
      ← zpow_add₀ (by norm_num : (10 : Rat) ≠ 0)]
  congr 1; ring

theorem dpOf_eq_f64Parts (bits : Nat) (h : (bits / 2 ^ 52) % 2048 ≠ 2047) :
    (dpOf bits).m = (Obj.f64Parts bits).1 ∧ (dpOf bits).e = (Obj.f64Parts bits).2 := by
  have h' : bits / 4503599627370496 % 2048 ≠ 2047 := by simpa using h
  unfold dpOf Obj.f64Parts
  by_cases hz : bits / 4503599627370496 % 2048 = 0
  · by_cases hf : bits % 4503599627370496 = 0 <;> simp [h', hz, hf]
  · simp [h', hz]

theorem roundHalfUp_half (num den : Nat) (hd : 0 < den) :
    |(roundHalfUp num den : Rat) - (num : Rat) / (den : Rat)| ≤ 1 / 2 := by
  have hq : num / den * den + num % den = num := by
    have := Nat.div_add_mod num den; rw [Nat.mul_comm] at this; exact this
  have hr := Nat.mod_lt num hd
  have hden : (0 : Rat) < (den : Rat) := by exact_mod_cast hd
  have hc := congrArg (fun z : Nat => (z : Rat)) hq
  push_cast at hc
  have hdiv : (num : Rat) / (den : Rat)
      = ((num / den : Nat) : Rat) + ((num % den : Nat) : Rat) / (den : Rat) := by
    rw [hc.symm]; field_simp
  rw [← roundHalfUp_eq_rem num den hd, hdiv]
  by_cases h : den ≤ 2 * (num % den)
  · rw [if_pos h]; push_cast
    have hrlt : ((num % den : Nat) : Rat) < (den : Rat) := by exact_mod_cast hr
    have hdr : (den : Rat) ≤ 2 * ((num % den : Nat) : Rat) := by exact_mod_cast h
    have hge : (1 : Rat) / 2 ≤ ((num % den : Nat) : Rat) / (den : Rat) := by
      rw [le_div_iff₀ hden]; linarith
    have hlt1 : ((num % den : Nat) : Rat) / (den : Rat) < 1 := by
      rw [div_lt_one hden]; exact hrlt
    have hval : |((num / den : Nat) : Rat) + 1 - (((num / den : Nat) : Rat)
        + ((num % den : Nat) : Rat) / (den : Rat))|
        = 1 - ((num % den : Nat) : Rat) / (den : Rat) := by
      rw [abs_of_nonneg] <;> linarith
    rw [hval]; linarith
  · rw [if_neg h]; push_cast; simp only [add_zero]
    have hr2 : 2 * ((num % den : Nat) : Rat) < (den : Rat) := by
      have : 2 * (num % den) < den := by omega
      exact_mod_cast this
    have hlt : ((num % den : Nat) : Rat) / (den : Rat) < 1 / 2 := by
      rw [div_lt_iff₀ hden]; linarith
    have hnn : 0 ≤ ((num % den : Nat) : Rat) / (den : Rat) := by positivity
    rw [show ((num / den : Nat) : Rat) - (((num / den : Nat) : Rat)
        + ((num % den : Nat) : Rat) / (den : Rat))
        = -(((num % den : Nat) : Rat) / (den : Rat)) by ring]
    rw [abs_neg, abs_of_nonneg hnn]; linarith

/-- The 17-digit rounded significand used by the formatter. -/
def fmtQ1 (bits : Nat) (K : Int) : Nat :=
  let d := dpOf bits
  roundHalfUp (rdNS d.m d.e K) (rdDS d.e K)

/-- The decimal literal emitted by `tobj_fmt_real_bits` (magnitude form). -/
def fmtLit (bits : Nat) (K : Int) : Obj.DecLit :=
  { neg := false, digits := rdQ (fmtQ1 bits K), exp := rdE K (fmtQ1 bits K) }


theorem pow2_ratio (e : Int) :
    (2 : Rat) ^ (e.toNat) / (2 : Rat) ^ ((-e).toNat) = Obj.ratPow2 e := by
  unfold Obj.ratPow2
  by_cases h : 0 ≤ e
  · have he : e = ((e.toNat : Nat) : Int) := (Int.toNat_of_nonneg h).symm
    have hn : (-e).toNat = 0 := by omega
    rw [hn, pow_zero, div_one, he, zpow_natCast, Int.toNat_natCast]
  · have he : e = -(((-e).toNat : Nat) : Int) := by omega
    have h0 : e.toNat = 0 := by omega
    rw [h0, pow_zero, one_div]
    conv_rhs => rw [he]
    rw [zpow_neg, zpow_natCast]

theorem ratPow10_neg_nat (n : Nat) :
    Obj.ratPow10 (-(n : Int)) = ((10 : Rat) ^ n)⁻¹ := by
  unfold Obj.ratPow10
  rw [zpow_neg, zpow_natCast]

theorem pow10_pos_nat (K : Int) (h : K ≤ 16) :
    Obj.ratPow10 (16 - K) = (10 : Rat) ^ ((16 - K).toNat) := by
  unfold Obj.ratPow10
  have he : 16 - K = (((16 - K).toNat : Nat) : Int) := (Int.toNat_of_nonneg (by omega)).symm
  rw [he, zpow_natCast, Int.toNat_natCast]

/-- The rational value the C formatter's `rdNS`/`rdDS` pair represents:
    `m · 2^e · 10^(16−K)`. -/
theorem rd_ratio (m : Nat) (e K : Int) :
    (rdNS m e K : Rat) / (rdDS e K : Rat)
      = (m : Rat) * Obj.ratPow2 e * Obj.ratPow10 (16 - K) := by
  by_cases hK : K ≤ 16
  · rw [rdNS, rdDS, if_pos hK, if_pos hK]
    push_cast
    rw [show ((m : Rat) * 2 ^ e.toNat * 10 ^ (16 - K).toNat) / 2 ^ (-e).toNat
          = (m : Rat) * (2 ^ e.toNat / 2 ^ (-e).toNat) * 10 ^ (16 - K).toNat by
        field_simp]
    rw [pow2_ratio e, pow10_pos_nat K hK]
  · have hgt : 16 < K := by omega
    rw [rdNS, rdDS, if_neg hK, if_neg hK]
    push_cast
    have h10 : Obj.ratPow10 (16 - K) = ((10 : Rat) ^ ((K - 16).toNat))⁻¹ := by
      have he : 16 - K = -((((K - 16).toNat : Nat)) : Int) := by omega
      rw [he, ratPow10_neg_nat]
    rw [h10]
    rw [show ((m : Rat) * 2 ^ e.toNat) / (2 ^ (-e).toNat * 10 ^ (K - 16).toNat)
          = (m : Rat) * (2 ^ e.toNat / 2 ^ (-e).toNat) * ((10 : Rat) ^ (K - 16).toNat)⁻¹ by
        field_simp]
    rw [pow2_ratio e]

theorem pow10_nonneg_nat (K : Int) (h : 0 ≤ K) :
    Obj.ratPow10 K = (10 : Rat) ^ K.toNat := by
  unfold Obj.ratPow10
  have he : K = ((K.toNat : Nat) : Int) := (Int.toNat_of_nonneg h).symm
  rw [he, zpow_natCast, Int.toNat_natCast]

theorem cmp_ratio_pos (m : Nat) (e K : Int) (hK : 0 ≤ K) :
    ((m * 2 ^ e.toNat : Nat) : Rat) / ((2 ^ (-e).toNat * 10 ^ K.toNat : Nat) : Rat)
      = ((m : Rat) * Obj.ratPow2 e) / Obj.ratPow10 K := by
  have h10 : Obj.ratPow10 K = (10 : Rat) ^ K.toNat := pow10_nonneg_nat K hK
  push_cast
  rw [h10]
  rw [show ((m : Rat) * 2 ^ e.toNat) / ((2 : Rat) ^ (-e).toNat * (10 : Rat) ^ K.toNat)
        = ((m : Rat) * (2 ^ e.toNat / (2 : Rat) ^ (-e).toNat)) / (10 : Rat) ^ K.toNat by
    field_simp]
  rw [pow2_ratio e]

theorem cmp_ratio_neg (m : Nat) (e K : Int) (hK : K < 0) :
    ((m * 2 ^ e.toNat * 10 ^ (-K).toNat : Nat) : Rat) / ((2 ^ (-e).toNat : Nat) : Rat)
      = ((m : Rat) * Obj.ratPow2 e) / Obj.ratPow10 K := by
  have he : K = -(((-K).toNat : Nat) : Int) := by omega
  have h10 : Obj.ratPow10 K = ((10 : Rat) ^ (-K).toNat)⁻¹ := by
    unfold Obj.ratPow10
    conv_lhs => rw [he]
    rw [zpow_neg, zpow_natCast]
  push_cast
  rw [h10]
  rw [show ((m : Rat) * 2 ^ e.toNat * (10 : Rat) ^ (-K).toNat) / (2 : Rat) ^ (-e).toNat
        = ((m : Rat) * (2 ^ e.toNat / (2 : Rat) ^ (-e).toNat)) * (10 : Rat) ^ (-K).toNat by
    field_simp]
  rw [pow2_ratio e, div_inv_eq_mul]

/-- `cmpPow10Spec < 0` is exactly the rational comparison `m·2^e < 10^K`. -/
theorem cmpPow10Spec_lt_iff (m : Nat) (e K : Int) :
    cmpPow10Spec m e K < 0 ↔ (m : Rat) * Obj.ratPow2 e < Obj.ratPow10 K := by
  unfold cmpPow10Spec
  by_cases hk : 0 ≤ K
  · rw [if_pos hk, bnSign_lt0_iff]
    have hratio := cmp_ratio_pos m e K hk
    have hBpos : (0 : Rat) < ((2 ^ (-e).toNat * 10 ^ K.toNat : Nat) : Rat) := by
      push_cast; positivity
    have h10pos : (0 : Rat) < Obj.ratPow10 K := Obj.ratPow10_pos K
    constructor
    · intro hlt
      have hcast : ((m * 2 ^ e.toNat : Nat) : Rat)
          < ((2 ^ (-e).toNat * 10 ^ K.toNat : Nat) : Rat) := by exact_mod_cast hlt
      have hdiv : ((m * 2 ^ e.toNat : Nat) : Rat)
          / ((2 ^ (-e).toNat * 10 ^ K.toNat : Nat) : Rat) < 1 :=
        (div_lt_one hBpos).mpr hcast
      rw [hratio] at hdiv
      exact (div_lt_one h10pos).mp hdiv
    · intro hrat
      have hdiv : ((m : Rat) * Obj.ratPow2 e) / Obj.ratPow10 K < 1 :=
        (div_lt_one h10pos).mpr hrat
      rw [← hratio] at hdiv
      have := (div_lt_one hBpos).mp hdiv
      exact_mod_cast this
  · rw [if_neg hk, bnSign_lt0_iff]
    have hratio := cmp_ratio_neg m e K (by omega)
    have hBpos : (0 : Rat) < ((2 ^ (-e).toNat : Nat) : Rat) := by push_cast; positivity
    have h10pos : (0 : Rat) < Obj.ratPow10 K := Obj.ratPow10_pos K
    constructor
    · intro hlt
      have hcast : ((m * 2 ^ e.toNat * 10 ^ (-K).toNat : Nat) : Rat)
          < ((2 ^ (-e).toNat : Nat) : Rat) := by exact_mod_cast hlt
      have hdiv : ((m * 2 ^ e.toNat * 10 ^ (-K).toNat : Nat) : Rat)
          / ((2 ^ (-e).toNat : Nat) : Rat) < 1 := (div_lt_one hBpos).mpr hcast
      rw [hratio] at hdiv
      exact (div_lt_one h10pos).mp hdiv
    · intro hrat
      have hdiv : ((m : Rat) * Obj.ratPow2 e) / Obj.ratPow10 K < 1 :=
        (div_lt_one h10pos).mpr hrat
      rw [← hratio] at hdiv
      have := (div_lt_one hBpos).mp hdiv
      exact_mod_cast this

/-- `0 ≤ cmpPow10Spec` is exactly `10^K ≤ m·2^e`. -/
theorem cmpPow10Spec_ge_iff (m : Nat) (e K : Int) :
    (0 ≤ cmpPow10Spec m e K) ↔ Obj.ratPow10 K ≤ (m : Rat) * Obj.ratPow2 e := by
  have h1 : (0 ≤ cmpPow10Spec m e K) ↔ ¬ cmpPow10Spec m e K < 0 :=
    (not_lt (a := cmpPow10Spec m e K) (b := 0)).symm
  rw [h1, cmpPow10Spec_lt_iff]
  exact not_lt

/-- The binade core of `fmtRealModel_rounds`, exposed without the
    `fmtRealModelSpec` packaging: a decimal within half a `10^(k10−16)` grid
    step of the value is strictly within half an ulp. -/
theorem roundsToStrict_of_half_grid (bits : Nat) (d : Obj.DecLit) (k10 : Int)
    (hdec : Obj.DecExpOf (Obj.f64Rat bits) k10)
    (hdist : |d.value - Obj.f64Rat bits| ≤ (1 : Rat) / 2 * Obj.ratPow10 (k10 - 16)) :
    Obj.RoundsToStrict (Obj.f64Rat bits) (Obj.ulpBits bits) d := by
  have hvnn := Obj.f64Rat_nonneg bits
  have hvabs : Rat.abs (Obj.f64Rat bits) = |Obj.f64Rat bits| := Obj.RatAbsEqAbs _
  unfold Obj.DecExpOf at hdec
  rw [hvabs, abs_of_nonneg hvnn] at hdec
  have hgpos : 0 < Obj.ratPow10 (k10 - 16) := Obj.ratPow10_pos _
  have hg1 : Obj.ratPow10 (k10 - 16) = Obj.ratPow10 k10 * (Obj.ratPow10 16)⁻¹ :=
    Obj.ratPow10_sub16 k10
  have hg2 : Obj.ratPow10 (k10 - 16) ≤ Obj.f64Rat bits * (Obj.ratPow10 16)⁻¹ := by
    rw [hg1]
    exact mul_le_mul_of_nonneg_right hdec.1 (inv_nonneg.mpr (le_of_lt (Obj.ratPow10_pos 16)))
  have hinv : (Obj.ratPow10 16)⁻¹ < ((2 : Rat) ^ 53)⁻¹ := by
    unfold Obj.ratPow10
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr Obj.pow2_53_lt_pow10_16
  have hvpos : 0 < Obj.f64Rat bits := lt_of_lt_of_le (Obj.ratPow10_pos k10) hdec.1
  have hg3 : Obj.ratPow10 (k10 - 16) < Obj.f64Rat bits * ((2 : Rat) ^ 53)⁻¹ :=
    lt_of_le_of_lt hg2 (mul_lt_mul_of_pos_left hinv hvpos)
  have hvulp : Obj.f64Rat bits ≤ ((2 : Rat) ^ 53 - 1) * Obj.ulpBits bits := by
    have h := Obj.f64Rat_ulp_bound bits
    rwa [Rat.abs_of_nonneg hvnn] at h
  have hkey : ((2 : Rat) ^ 53 - 1) * ((2 : Rat) ^ 53)⁻¹ < 1 := by norm_num
  have hprod : ((2 : Rat) ^ 53 - 1) * ((2 : Rat) ^ 53)⁻¹ * Obj.ulpBits bits
      < 1 * Obj.ulpBits bits :=
    mul_lt_mul_of_pos_right hkey (Obj.ulpBits_pos bits)
  unfold Obj.RoundsToStrict
  calc |d.value - Obj.f64Rat bits|
      ≤ (1 : Rat) / 2 * Obj.ratPow10 (k10 - 16) := hdist
    _ < (1 : Rat) / 2 * (Obj.f64Rat bits * ((2 : Rat) ^ 53)⁻¹) :=
        mul_lt_mul_of_pos_left hg3 (by norm_num)
    _ ≤ (1 : Rat) / 2 * (((2 : Rat) ^ 53 - 1) * ((2 : Rat) ^ 53)⁻¹ * Obj.ulpBits bits) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc Obj.f64Rat bits * ((2 : Rat) ^ 53)⁻¹
            ≤ ((2 : Rat) ^ 53 - 1) * Obj.ulpBits bits * ((2 : Rat) ^ 53)⁻¹ :=
              mul_le_mul_of_nonneg_right hvulp (inv_nonneg.mpr (by positivity))
          _ = ((2 : Rat) ^ 53 - 1) * ((2 : Rat) ^ 53)⁻¹ * Obj.ulpBits bits := by ring
    _ < (1 : Rat) / 2 * (1 * Obj.ulpBits bits) :=
        mul_lt_mul_of_pos_left hprod (by norm_num)
    _ = Obj.ulpBits bits / 2 := by ring

theorem decExpOf_of_cmp (bits : Nat) (K : Int)
    (hfin : (bits / 2 ^ 52) % 2048 ≠ 2047)
    (hlo : 0 ≤ cmpPow10Spec (dpOf bits).m (dpOf bits).e K)
    (hhi : cmpPow10Spec (dpOf bits).m (dpOf bits).e (K + 1) < 0) :
    Obj.DecExpOf (Obj.f64Rat bits) K := by
  have hparts := dpOf_eq_f64Parts bits hfin
  have hv : Obj.f64Rat bits = ((dpOf bits).m : Rat) * Obj.ratPow2 ((dpOf bits).e) := by
    rw [f64Rat_eq, ← hparts.1, ← hparts.2]
    rfl
  have hge := (cmpPow10Spec_ge_iff (dpOf bits).m (dpOf bits).e K).mp hlo
  have hlt := (cmpPow10Spec_lt_iff (dpOf bits).m (dpOf bits).e (K + 1)).mp hhi
  have hnonneg : (0 : Rat) ≤ ((dpOf bits).m : Rat) * Obj.ratPow2 ((dpOf bits).e) :=
    mul_nonneg (by exact_mod_cast Nat.zero_le _) (le_of_lt (Obj.ratPow2_pos _))
  unfold Obj.DecExpOf
  rw [hv, Rat.abs_of_nonneg hnonneg]
  exact ⟨hge, hlt⟩

end Obj.C.Proofs
