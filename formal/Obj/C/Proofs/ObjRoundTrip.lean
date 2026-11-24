import Mathlib.Tactic
import Obj.C.Proofs.ObjOfRat
import Obj.C.Proofs.ObjGrid
namespace Obj.C.Proofs
open Obj.C Obj F64

/-! ### Unconditional formatter → parser round trip

`ofRat_grid` sharpens `ofRat_rounds`: the result lies on the `2^E` grid of the
input's **own** binade (`E = max(⌊log₂|r|⌋ − 52, −1074)`), within half a grid
step. Combined with the 17-digit margin at binade bottoms (`2^53 < 10^16`), this
removes the `hulp` premise of `parse_round_trip`. -/

/-- **`ofRat` lands on the grid of the input's binade.** -/
theorem ofRat_grid (r : Rat) (hp : 0 < r.num.natAbs)
    (hlo1100 : (2:Rat)^(-1100:Int) ≤ (r.num.natAbs:Rat)/r.den)
    (hhi1100 : (r.num.natAbs:Rat)/r.den < (2:Rat)^(1100:Int))
    (hfin : |r| < (2:Rat)^(1024:Int)) :
    ∃ (m : Nat) (E : Int), Obj.f64Rat (ofRat r) = (m:Rat) * (2:Rat)^E ∧
      |(m:Rat) * (2:Rat)^E - (|r|)| ≤ (2:Rat)^E / 2 ∧
      ((2:Rat)^(E + 52) ≤ |r| ∨ E = -1074) ∧ |r| < (2:Rat)^(E + 53) ∧ -1074 ≤ E := by
  have hq : 0 < r.den := r.den_pos
  have hne : r.num ≠ 0 := by intro h; rw [h] at hp; simp at hp
  obtain ⟨hlo0, hhi0⟩ := floorLog2_spec' r.num.natAbs r.den hq hlo1100 hhi1100
  set e : Int := floorLog2 r.num.natAbs r.den with he
  have hlo : (2:Rat)^e ≤ |r| := by rw [← ofRat_mag r]; exact hlo0
  have hhi : |r| < (2:Rat)^(e+1) := by rw [← ofRat_mag r]; exact hhi0
  have hecap : e - 52 ≤ 971 := by
    have h2e : (2:Rat)^e < (2:Rat)^(1024:Int) := lt_of_le_of_lt hlo hfin
    have hlt : e < 1024 := by
      rwa [zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)] at h2e
    omega
  by_cases hsub : e - 52 < -1074
  · -- subnormal grid E = -1074
    have hbin : |r| < (2:Rat)^((-1074:Int) + 53) :=
      lt_of_lt_of_le hhi (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hmain := ofRat_scaled_neg r (-1074) (by norm_num)
    simp only [show (-(-1074):Int) = 1074 from by norm_num] at hmain
    have hxeq : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat) = |r| / (2:Rat)^(-1074:Int) := by
      rw [Nat.cast_mul, F64.p2, Nat.cast_pow]; push_cast; exact hmain
    have hdist := round_dist (nd1 := r.num.natAbs * p2 1074) (nd2 := r.den) hq (r := r) (E := (-1074:Int)) hxeq
    set m := roundRat (r.num.natAbs * p2 1074) r.den with hm
    by_cases hm0 : m = 0
    · have hof : ofRat r = zeroBits (r.num < 0) := by
        rw [ofRat_unfold r hne]; dsimp only; rw [← he]
        rw [ofRat_nd_sub r e hne hsub he.symm]
        rw [if_pos hm0]
      refine ⟨0, -1074, by rw [hof, f64Rat_zeroBits]; simp, by rw [hm0] at hdist; simpa using hdist,
        Or.inr rfl, hbin, le_rfl⟩
    · have hof : ofRat r = encode (r.num < 0) m (-1074) := by
        rw [ofRat_unfold r hne]; dsimp only; rw [← he]
        rw [ofRat_nd_sub r e hne hsub he.symm]
        rw [if_neg hm0]
        rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = (-1074:Int) from if_pos hsub]
      have hX : (0:Rat) < (2:Rat)^(-1074:Int) := zpow_pos (by norm_num) _
      have hxlt : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat) < (2:Rat)^(52:Int) := by
        rw [hxeq, div_lt_iff₀ hX]
        calc |r| < (2:Rat)^(e+1) := hhi
          _ ≤ (2:Rat)^(-1022:Int) := by
              apply zpow_le_zpow_right₀ (by norm_num : (1:Rat) ≤ 2); omega
          _ = (2:Rat)^(52:Int) * (2:Rat)^(-1074:Int) := by
              rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num
      have hm52 : m ≤ 2^52 := by
        have hspec := roundRat_spec_abs (r.num.natAbs * p2 1074) r.den hq
        rw [← hm] at hspec
        have hu := abs_le.mp hspec |>.2
        have hx' : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat) < ((2^52:Nat):Rat) := by
          rw [show (2:Rat)^(52:Int) = ((2^52:Nat):Rat) from Nat.cast_pow 2 52] at hxlt; exact hxlt
        have h1 : (m:Rat) < ((2^52:Nat):Rat) + 1/2 := by linarith
        have : (m:Rat) < ((2^52 + 1 : Nat) : Rat) := by push_cast; linarith
        have h2 : m < 2^52 + 1 := by exact_mod_cast this
        omega
      have hval : Obj.f64Rat (encode false m (-1074)) = (m:Rat) * (2:Rat)^(-1074:Int) := by
        by_cases hc : m = 2^52
        · exact encode_norm_neg m 1073 (by omega) (by omega) (by norm_num)
        · exact encode_sub m (Nat.pos_of_ne_zero hm0) (lt_of_le_of_ne hm52 hc)
      refine ⟨m, -1074, by rw [hof, f64Rat_encode_sgn, hval], hdist, Or.inr rfl, hbin, le_rfl⟩
  · have hnotsub : ¬ (e - 52 < -1074) := hsub
    have hgridlo : (2:Rat)^((e - 52) + 52) ≤ |r| := by rw [show e - 52 + 52 = e from by ring]; exact hlo
    have hgridhi : |r| < (2:Rat)^((e - 52) + 53) := by rw [show e - 52 + 53 = e + 1 from by ring]; exact hhi
    by_cases hovf : e - 52 = 971
    · have hE0 : (0:Int) ≤ e - 52 := by omega
      have hm0 : ¬ (roundRat (r.num.natAbs) (r.den * p2 971) = 0) := by
        have hb := (roundRat_bounds_pos r e hne hE0 hlo hhi).1
        rw [show ((e-52).toNat) = 971 from by omega] at hb
        omega
      have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs) (r.den * p2 971)) (e - 52) := by
        rw [ofRat_unfold r hne]; dsimp only; rw [← he]
        rw [ofRat_nd_pos r e hne hE0 he.symm]
        rw [show ((e - 52).toNat : Nat) = 971 from by omega]
        rw [if_neg hm0]
        rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = e - 52 from if_neg hnotsub]
      obtain ⟨hm1, hm2⟩ := roundRat_bounds_pos r e hne hE0 hlo hhi
      rw [show ((e-52).toNat) = 971 from by omega] at hm1 hm2
      set m := roundRat (r.num.natAbs) (r.den * p2 971) with hm
      have hd2 : 0 < r.den * p2 971 := Nat.mul_pos hq (F64.p2_pos _)
      have hscale : ((r.num.natAbs : Rat)) / ((r.den * p2 971 : Nat) : Rat) = |r| / (2:Rat) ^ (971:Int) := by
        rw [Nat.cast_mul]
        have h2 : ((p2 971 : Nat) : Rat) = (2:Rat) ^ (971:Int) := by
          rw [F64.p2, Nat.cast_pow]; exact (zpow_natCast 2 971).symm
        calc ((r.num.natAbs : Rat)) / ((r.den : Rat) * ((p2 971 : Nat) : Rat))
            = ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat) ^ (971:Int)) := by rw [h2]
          _ = |r| / (2:Rat) ^ (971:Int) := ofRat_scaled_pos r 971 (by norm_num)
      have hdist := round_dist (nd1 := r.num.natAbs) (nd2 := r.den * p2 971) hd2 (r := r) (E := (971:Int)) hscale
      rw [← hm] at hdist
      have hval : Obj.f64Rat (encode false m (971:Int)) = (m:Rat) * (2:Rat)^(971:Int) := by
        by_cases hc : m = 2^53
        · rw [hc, show encode false (2^53:Nat) (971:Int) = infBits false from encode_inf_carry 971 (by norm_num),
            f64Rat_infBits]
          push_cast
          rw [show (9007199254740992:Rat) = (2:Rat)^(53:Int) from by norm_num,
            ← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
          norm_num
        · exact encode_norm_971 m hm1 (lt_of_le_of_ne hm2 hc)
      refine ⟨m, e - 52, by rw [hof, f64Rat_encode_sgn, hovf, hval], by rw [hovf]; exact hdist,
        Or.inl hgridlo, hgridhi, by omega⟩
    · by_cases hE0 : 0 ≤ e - 52
      · have hEcap : e - 52 ≤ 970 := by omega
        have hm0 : ¬ (roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat)) = 0) := by
          have hb := (roundRat_bounds_pos r e hne hE0 hlo hhi).1; omega
        have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat))) (e - 52) := by
          rw [ofRat_unfold r hne]; dsimp only; rw [← he]
          rw [ofRat_nd_pos r e hne hE0 he.symm]
          rw [if_neg hm0]
          rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = e - 52 from if_neg hnotsub]
        obtain ⟨hm1, hm2⟩ := roundRat_bounds_pos r e hne hE0 hlo hhi
        set m := roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat)) with hm
        have hd2 : 0 < r.den * p2 ((e - 52).toNat) := Nat.mul_pos hq (F64.p2_pos _)
        have hnat : ((e - 52).toNat : Int) = e - 52 := Int.toNat_of_nonneg hE0
        have hscale : ((r.num.natAbs : Rat)) / ((r.den * p2 ((e - 52).toNat) : Nat) : Rat)
            = |r| / (2:Rat) ^ (e - 52) := by
          rw [Nat.cast_mul]
          have h2 : ((p2 ((e - 52).toNat) : Nat) : Rat) = (2:Rat) ^ (e - 52) := by
            rw [F64.p2, Nat.cast_pow]
            exact (zpow_natCast 2 ((e - 52).toNat)).symm.trans (by rw [hnat])
          calc ((r.num.natAbs : Rat)) / ((r.den : Rat) * ((p2 ((e - 52).toNat) : Nat) : Rat))
              = ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat) ^ (e - 52)) := by rw [h2]
            _ = |r| / (2:Rat) ^ (e - 52) := ofRat_scaled_pos r (e - 52) hE0
        have hdist := round_dist (nd1 := r.num.natAbs) (nd2 := r.den * p2 ((e - 52).toNat)) hd2
          (r := r) (E := e - 52) hscale
        rw [← hm] at hdist
        have hval : Obj.f64Rat (encode false m (e - 52)) = (m:Rat) * (2:Rat)^(e - 52) := by
          have := encode_norm_nonneg m (e - 52).toNat hm1 hm2 (by omega)
          rw [hnat] at this; exact this
        exact ⟨m, e - 52, by rw [hof, f64Rat_encode_sgn, hval], hdist, Or.inl hgridlo, hgridhi, by omega⟩
      · have hlt : e - 52 < 0 := by omega
        have hm0 : ¬ (roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den = 0) := by
          have hb := (roundRat_bounds_neg r e hne hlt hlo hhi).1; omega
        have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den) (e - 52) := by
          rw [ofRat_unfold r hne]; dsimp only; rw [← he]
          rw [ofRat_nd_neg r e hne hlt hnotsub he.symm]
          rw [if_neg hm0]
          rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = e - 52 from if_neg hnotsub]
        obtain ⟨hm1, hm2⟩ := roundRat_bounds_neg r e hne hlt hlo hhi
        set m := roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den with hm
        have hscale := scaled_neg_eq r e hlt
        have hdist := round_dist hq (r := r) (E := e - 52) hscale
        rw [← hm] at hdist
        have hEpred : e - 52 = -((((52 - e).toNat - 1 : Nat) : Int) + 1) := by omega
        have hval : Obj.f64Rat (encode false m (e - 52)) = (m:Rat) * (2:Rat)^(e - 52) := by
          rw [hEpred]; exact encode_norm_neg m ((52 - e).toNat - 1) hm1 hm2 (by omega)
        exact ⟨m, e - 52, by rw [hof, f64Rat_encode_sgn, hval], hdist, Or.inl hgridlo, hgridhi, by omega⟩

/-- **`ofRat` lands on a nearest grid point.**  `ofRat_grid` puts the result
    within half a step on the input's own binary64 grid; `grid_min` then says
    no other natural significand on that grid is closer to `|r|`. -/
theorem ofRat_nearest (r : Rat) (hp : 0 < r.num.natAbs)
    (hlo1100 : (2:Rat)^(-1100:Int) ≤ (r.num.natAbs:Rat)/r.den)
    (hhi1100 : (r.num.natAbs:Rat)/r.den < (2:Rat)^(1100:Int))
    (hfin : |r| < (2:Rat)^(1024:Int)) (n : Nat) :
    ∃ (m : Nat) (E : Int), Obj.f64Rat (ofRat r) = (m:Rat) * (2:Rat)^E ∧
      |(m:Rat) * (2:Rat)^E - (|r|)| ≤ |(n:Rat) * (2:Rat)^E - (|r|)| := by
  obtain ⟨m, E, hy, hd, -, -, -⟩ := ofRat_grid r hp hlo1100 hhi1100 hfin
  exact ⟨m, E, hy, grid_min m n E |r| hd⟩

/-- The 17-digit decimal is within `x / 2^54` of `x` (this is the `2^53 < 10^16` margin). -/
theorem fmt_margin (bits : Nat) (d : Obj.DecLit) (hspec : Obj.fmtRealModelSpec bits d) :
    0 < Obj.f64Rat bits ∧ |d.value - Obj.f64Rat bits| < Obj.f64Rat bits / (2:Rat)^54 := by
  obtain ⟨k10, hdec, hdig, _, hval⟩ := hspec
  have hvnn := Obj.f64Rat_nonneg bits
  have hvabs : Rat.abs (Obj.f64Rat bits) = |Obj.f64Rat bits| := Obj.RatAbsEqAbs _
  unfold Obj.DecExpOf at hdec
  unfold Obj.Digits17Of at hdig
  rw [hvabs, abs_of_nonneg hvnn] at hdec hdig
  have hgpos : 0 < Obj.ratPow10 (k10 - 16) := Obj.ratPow10_pos _
  have hneg16 : Obj.ratPow10 (16 - k10) = (Obj.ratPow10 (k10 - 16))⁻¹ := by
    have h16 : (16 - k10 : Int) = -(k10 - 16) := by ring
    rw [h16, Obj.ratPow10_neg]
  rw [hneg16] at hdig
  have hdist : |(d.digits : Rat) * Obj.ratPow10 (k10 - 16) - Obj.f64Rat bits|
      ≤ (1:Rat)/2 * Obj.ratPow10 (k10 - 16) := by
    rw [Obj.abs_scaled hgpos]
    exact mul_le_mul_of_nonneg_right hdig (le_of_lt hgpos)
  have hg1 : Obj.ratPow10 (k10 - 16) = Obj.ratPow10 k10 * (Obj.ratPow10 16)⁻¹ := Obj.ratPow10_sub16 k10
  have hg2 : Obj.ratPow10 (k10 - 16) ≤ Obj.f64Rat bits * (Obj.ratPow10 16)⁻¹ := by
    rw [hg1]
    exact mul_le_mul_of_nonneg_right hdec.1 (inv_nonneg.mpr (le_of_lt (Obj.ratPow10_pos 16)))
  have hinv : (Obj.ratPow10 16)⁻¹ < ((2:Rat)^53)⁻¹ := by
    unfold Obj.ratPow10
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr Obj.pow2_53_lt_pow10_16
  have hvpos : 0 < Obj.f64Rat bits := lt_of_lt_of_le (Obj.ratPow10_pos k10) hdec.1
  have hg3 : Obj.ratPow10 (k10 - 16) < Obj.f64Rat bits * ((2:Rat)^53)⁻¹ :=
    lt_of_le_of_lt hg2 (mul_lt_mul_of_pos_left hinv hvpos)
  refine ⟨hvpos, ?_⟩
  rw [hval]
  calc |(d.digits : Rat) * Obj.ratPow10 (k10 - 16) - Obj.f64Rat bits|
      ≤ (1:Rat)/2 * Obj.ratPow10 (k10 - 16) := hdist
    _ < (1:Rat)/2 * (Obj.f64Rat bits * ((2:Rat)^53)⁻¹) := mul_lt_mul_of_pos_left hg3 (by norm_num)
    _ = Obj.f64Rat bits / (2:Rat)^54 := by rw [pow_succ]; field_simp

/-- Two points of the same `2^E` grid closer than `2^E` coincide. -/
theorem grid_eq (m n : Nat) (E : Int) (h : |(m:Rat) * (2:Rat)^E - (n:Rat) * (2:Rat)^E| < (2:Rat)^E) :
    m = n := by
  have hE : (0:Rat) < (2:Rat)^E := zpow_pos (by norm_num) E
  rw [← sub_mul, abs_mul, abs_of_pos hE] at h
  have h1 : |(m:Rat) - (n:Rat)| < 1 := by
    by_contra hc; push_neg at hc
    have := mul_le_mul_of_nonneg_right hc (le_of_lt hE); linarith
  have h2 : |((m:Int) - (n:Int) : Int)| < 1 := by
    have : ((|((m:Int) - (n:Int))| : Int) : Rat) < 1 := by push_cast; exact h1
    exact_mod_cast this
  have := abs_lt.mp h2
  omega

/-- **Parse round trip, unconditional.** The 17-digit decimal of any finite
    binary64 value reads back (via `ofRat`) to that same value. -/
theorem parse_round_trip' (bits : Nat) (d : Obj.DecLit)
    (hspec : Obj.fmtRealModelSpec bits d) (hfb : (bits / 2 ^ 52) % 2 ^ 11 ≠ 2047) :
    Obj.f64Rat (ofRat d.value) = Obj.f64Rat bits := by
  have hfmt := Obj.fmtRealModel_rounds bits d hspec
  unfold Obj.RoundsToStrict at hfmt
  obtain ⟨hxpos, hmar⟩ := fmt_margin bits d hspec
  set x := Obj.f64Rat bits with hx
  set v := d.value with hv
  set mx := (Obj.f64Parts bits).1 with hmx
  set Ex := (Obj.f64Parts bits).2 with hEx
  have hxv : x = (mx:Rat) * (2:Rat)^Ex := by rw [hx, f64Rat_eq]
  have hul : Obj.ulpBits bits = (2:Rat)^Ex := ulpBits_eq bits
  rw [hul] at hfmt
  have hmx53 : mx < 2^53 := Obj.f64Parts_fst_lt bits
  have hpE : (0:Rat) < (2:Rat)^Ex := zpow_pos (by norm_num) _
  -- the exponent range of a finite pattern
  have hExr : -1074 ≤ Ex ∧ Ex ≤ 971 := by
    rw [hEx]; unfold Obj.f64Parts; dsimp only
    have : (bits / 2 ^ 52) % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
    split <;> simp <;> omega
  have hnorm : -1074 < Ex → 2^52 ≤ mx := by
    intro h
    rw [hmx]; rw [hEx] at h; unfold Obj.f64Parts at h ⊢; dsimp only at h ⊢
    split
    · rename_i h0; rw [if_pos h0] at h; simp at h
    · simp
  have hmx1 : 1 ≤ mx := by
    by_contra h0; push_neg at h0
    have : mx = 0 := by omega
    rw [hxv, this] at hxpos; simp at hxpos
  -- v is positive and in ofRat's domain
  have hx_hi : x + (2:Rat)^Ex / 2 < (2:Rat)^(Ex + 53) := by
    rw [hxv, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
    have : (mx:Rat) ≤ (2:Rat)^(53:Int) - 1 := by
      have : (mx:Rat) + 1 ≤ ((2^53 : Nat) : Rat) := by exact_mod_cast hmx53
      push_cast at this; rw [show (2:Rat)^(53:Int) = (2:Rat)^(53:Nat) from by norm_num]; linarith
    nlinarith
  have hx_lo : (2:Rat)^Ex ≤ x := by
    rw [hxv]; have : (1:Rat) ≤ mx := by exact_mod_cast hmx1
    nlinarith
  have habs := abs_lt.mp hfmt
  have hvpos : 0 < v := by linarith
  have hvhi : v < (2:Rat)^(Ex + 53) := by linarith
  have h1024 : (2:Rat)^(Ex + 53) ≤ (2:Rat)^(1024:Int) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hvlo : (2:Rat)^(Ex - 1) ≤ v := by
    have : (2:Rat)^(Ex - 1) = (2:Rat)^Ex / 2 := by
      rw [show Ex = (Ex - 1) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; simp
    linarith
  have hmag : (v.num.natAbs : Rat) / v.den = v := by rw [ofRat_mag v, abs_of_pos hvpos]
  have hp : 0 < v.num.natAbs := by
    have : v.num ≠ 0 := Rat.num_ne_zero.mpr (ne_of_gt hvpos)
    omega
  obtain ⟨m, E, hy, hyd, hEb, hvE, hE1074⟩ := ofRat_grid v hp
    (by rw [hmag]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hvlo)
    (by rw [hmag]; exact lt_of_lt_of_le hvhi (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    (by rw [abs_of_pos hvpos]; exact lt_of_lt_of_le hvhi h1024)
  rw [abs_of_pos hvpos] at hyd hvE hEb
  rw [hy, hxv]
  -- compare grids
  rcases lt_trichotomy E Ex with hlt | heq | hgt
  · -- v sits just below x's binade: x = 2^(Ex+52), E = Ex - 1
    have hEx1 : -1074 < Ex := by omega
    have hmx52 := hnorm hEx1
    have hv_lt : v < (2:Rat)^(Ex + 52) := lt_of_lt_of_le hvE (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hx52 : (2:Rat)^(Ex + 52) ≤ x := by
      rw [hxv, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
      have : ((2:Rat)^(52:Int)) ≤ (mx:Rat) := by
        rw [show (2:Rat)^(52:Int) = ((2^52 : Nat) : Rat) from by norm_num]; exact_mod_cast hmx52
      nlinarith
    have hmxe : mx = 2^52 := by
      by_contra hne
      have h53 : 2^52 + 1 ≤ mx := by omega
      have : (2:Rat)^(Ex + 52) + (2:Rat)^Ex ≤ x := by
        rw [hxv, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
        have : ((2:Rat)^(52:Int)) + 1 ≤ (mx:Rat) := by
          rw [show (2:Rat)^(52:Int) = ((2^52 : Nat) : Rat) from by norm_num]; exact_mod_cast h53
        nlinarith
      linarith
    have hxe : x = (2:Rat)^(Ex + 52) := by
      rw [hxv, hmxe, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; push_cast; norm_num; ring
    have hEe : E = Ex - 1 := by
      have hh : (2:Rat)^(Ex + 52) / 2 = (2:Rat)^(Ex + 51) := by
        rw [show Ex + 52 = (Ex + 51) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; ring
      have hh2 : (2:Rat)^Ex / 2 = (2:Rat)^(Ex - 1) := by
        rw [show Ex = (Ex - 1) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; simp
      have hle : (2:Rat)^(Ex - 1) ≤ (2:Rat)^(Ex + 51) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h51 : (2:Rat)^(Ex + 51) ≤ v := by
        have : x - (2:Rat)^Ex / 2 < v := by linarith
        rw [hxe] at this
        linarith
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)).mp (lt_of_le_of_lt h51 hvE)
      omega
    -- the decimal margin: |v - x| < x / 2^54 = 2^E / 2
    have hmar' : |v - x| < (2:Rat)^E / 2 := by
      have : x / (2:Rat)^54 = (2:Rat)^E / 2 := by
        rw [hxe, hEe, show (2:Rat)^(54:Nat) = (2:Rat)^(54:Int) from by norm_num,
          ← zpow_sub₀ (by norm_num : (2:Rat) ≠ 0)]
        rw [show Ex + 52 - 54 = (Ex - 1) - 1 from by ring, zpow_sub₀ (by norm_num : (2:Rat) ≠ 0)]
        simp [div_eq_mul_inv]
      linarith
    have hfin : |(m:Rat) * (2:Rat)^E - ((2^53 : Nat) : Rat) * (2:Rat)^E| < (2:Rat)^E := by
      have hx53 : x = ((2^53 : Nat) : Rat) * (2:Rat)^E := by
        rw [hxe, hEe]; push_cast
        rw [show (Ex + 52 : Int) = 53 + (Ex - 1) from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num
      rw [← hx53]
      calc |(m:Rat) * (2:Rat)^E - x| ≤ |(m:Rat) * (2:Rat)^E - v| + |v - x| := abs_sub_le _ _ _
        _ < (2:Rat)^E / 2 + (2:Rat)^E / 2 := by linarith
        _ = (2:Rat)^E := by ring
    have hm := grid_eq m (2^53) E hfin
    rw [hm, hmxe, hEe]; push_cast
    rw [show Ex = (Ex - 1) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; ring_nf
  · -- same grid
    rw [heq] at hyd ⊢
    have : |(m:Rat) * (2:Rat)^Ex - (mx:Rat) * (2:Rat)^Ex| < (2:Rat)^Ex := by
      rw [← hxv]
      calc |(m:Rat) * (2:Rat)^Ex - x| ≤ |(m:Rat) * (2:Rat)^Ex - v| + |v - x| := abs_sub_le _ _ _
        _ < (2:Rat)^Ex / 2 + (2:Rat)^Ex / 2 := by linarith
        _ = (2:Rat)^Ex := by ring
    rw [grid_eq m mx Ex this]
  · -- v would lie in a higher binade than x: impossible
    exfalso
    rcases hEb with h | h
    · have : (2:Rat)^(Ex + 53) ≤ (2:Rat)^(E + 52) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    · omega

/-- **Parse round trip with a fine grid margin.**  The naive
    `RoundsToStrict`-only statement is false: for `x = 1.0` the decimal `7/10`
    is strictly within half an ulp yet `ofRat (7/10) ≠ 1` (a binade-bottom
    float has a neighbour only `ulp/2` away).  If instead the decimal is within
    `step/2` of `x`, where `step ≤ ulp(x)/2` — the writer's grid
    `10^(K−16)` satisfies this — the round trip holds, including the writer's
    carry branch. -/
theorem parse_round_trip_fine (bits : Nat) (d : Obj.DecLit) (step : Rat)
    (hfb : (bits / 2 ^ 52) % 2 ^ 11 ≠ 2047)
    (hpos : 0 < Obj.f64Rat bits) (hsteppos : 0 < step)
    (hstep : step ≤ Obj.ulpBits bits / 2)
    (hmar : |d.value - Obj.f64Rat bits| < step / 2) :
    Obj.f64Rat (ofRat d.value) = Obj.f64Rat bits := by
  set x := Obj.f64Rat bits with hx
  set v := d.value with hv
  set mx := (Obj.f64Parts bits).1 with hmx
  set Ex := (Obj.f64Parts bits).2 with hEx
  have hxv : x = (mx:Rat) * (2:Rat)^Ex := by rw [hx, f64Rat_eq]
  have hul : Obj.ulpBits bits = (2:Rat)^Ex := by rw [hEx]; exact ulpBits_eq bits
  have hstepE : step ≤ (2:Rat)^Ex / 2 := by rwa [hul] at hstep
  have hquarter : (2:Rat)^Ex / 4 = (2:Rat)^(Ex - 2) := by
    rw [show Ex = (Ex - 2) + 2 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
    norm_num
  have hmarq : |v - x| < (2:Rat)^Ex / 4 := by
    rw [hv]
    exact lt_of_lt_of_le hmar (by linarith)
  have hmx53 : mx < 2^53 := by rw [hmx]; exact Obj.f64Parts_fst_lt bits
  have hpE : (0:Rat) < (2:Rat)^Ex := zpow_pos (by norm_num) _
  have hExr : -1074 ≤ Ex ∧ Ex ≤ 971 := by
    rw [hEx]; unfold Obj.f64Parts; dsimp only
    have : (bits / 2 ^ 52) % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by norm_num)
    split <;> simp <;> omega
  have hnorm : -1074 < Ex → 2^52 ≤ mx := by
    intro h
    rw [hmx]; rw [hEx] at h; unfold Obj.f64Parts at h ⊢; dsimp only at h ⊢
    split
    · rename_i h0; rw [if_pos h0] at h; simp at h
    · simp
  have hmx1 : 1 ≤ mx := by
    by_contra h0; push_neg at h0
    have : mx = 0 := by omega
    rw [hxv, this] at hpos; simp at hpos
  have hx_hi : x + (2:Rat)^Ex / 2 < (2:Rat)^(Ex + 53) := by
    rw [hxv, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
    have : (mx:Rat) ≤ (2:Rat)^(53:Int) - 1 := by
      have : (mx:Rat) + 1 ≤ ((2^53 : Nat) : Rat) := by exact_mod_cast hmx53
      push_cast at this; rw [show (2:Rat)^(53:Int) = (2:Rat)^(53:Nat) from by norm_num]; linarith
    nlinarith
  have hx_lo : (2:Rat)^Ex ≤ x := by
    rw [hxv]; have : (1:Rat) ≤ mx := by exact_mod_cast hmx1
    nlinarith
  have habs := abs_lt.mp hmarq
  have hvpos : 0 < v := by linarith
  have hvhi : v < (2:Rat)^(Ex + 53) := by linarith
  have h1024 : (2:Rat)^(Ex + 53) ≤ (2:Rat)^(1024:Int) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hvlo : (2:Rat)^(Ex - 1) ≤ v := by
    have heqhalf : (2:Rat)^(Ex - 1) = (2:Rat)^Ex / 2 := by
      rw [show Ex = (Ex - 1) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; simp
    linarith
  have hmag : (v.num.natAbs : Rat) / v.den = v := by rw [ofRat_mag v, abs_of_pos hvpos]
  have hp : 0 < v.num.natAbs := by
    have : v.num ≠ 0 := Rat.num_ne_zero.mpr (ne_of_gt hvpos)
    omega
  obtain ⟨m, E, hy, hyd, hEb, hvE, hE1074⟩ := ofRat_grid v hp
    (by rw [hmag]; exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) hvlo)
    (by rw [hmag]; exact lt_of_lt_of_le hvhi (zpow_le_zpow_right₀ (by norm_num) (by omega)))
    (by rw [abs_of_pos hvpos]; exact lt_of_lt_of_le hvhi h1024)
  rw [abs_of_pos hvpos] at hyd hvE hEb
  rw [hy, hxv]
  rcases lt_trichotomy E Ex with hlt | heq | hgt
  · -- E < Ex: v sits just below x's binade, so x = 2^(Ex+52) and E = Ex-1
    have hEx1 : -1074 < Ex := by omega
    have hmx52 := hnorm hEx1
    have hv_lt : v < (2:Rat)^(Ex + 52) := lt_of_lt_of_le hvE (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hx52 : (2:Rat)^(Ex + 52) ≤ x := by
      rw [hxv, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
      have : ((2:Rat)^(52:Int)) ≤ (mx:Rat) := by
        rw [show (2:Rat)^(52:Int) = ((2^52 : Nat) : Rat) from by norm_num]; exact_mod_cast hmx52
      nlinarith
    have hmxe : mx = 2^52 := by
      by_contra hne
      have h53 : 2^52 + 1 ≤ mx := by omega
      have hxstep : (2:Rat)^(Ex + 52) + (2:Rat)^Ex ≤ x := by
        rw [hxv, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
        have : ((2:Rat)^(52:Int)) + 1 ≤ (mx:Rat) := by
          rw [show (2:Rat)^(52:Int) = ((2^52 : Nat) : Rat) from by norm_num]; exact_mod_cast h53
        nlinarith
      linarith
    have hxe : x = (2:Rat)^(Ex + 52) := by
      rw [hxv, hmxe, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; push_cast; norm_num; ring
    have hEe : E = Ex - 1 := by
      have hhalf52 : (2:Rat)^(Ex + 52) = 2 * (2:Rat)^(Ex + 51) := by
        rw [show Ex + 52 = 1 + (Ex + 51) from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num
      have hsmall : (2:Rat)^Ex / 4 ≤ (2:Rat)^(Ex + 51) := by
        rw [hquarter]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h51 : (2:Rat)^(Ex + 51) ≤ v := by linarith
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)).mp (lt_of_le_of_lt h51 hvE)
      omega
    -- with E = Ex-1 the grid step is 2^E, and |v-x| < 2^E/2
    have hmarE : |v - x| < (2:Rat)^E / 2 := by
      rw [hEe]
      rw [show Ex - 1 = (Ex - 2) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
      rw [hquarter] at hmarq
      norm_num at *
      linarith
    have hfin : |(m:Rat) * (2:Rat)^E - ((2^53 : Nat) : Rat) * (2:Rat)^E| < (2:Rat)^E := by
      have hx53 : x = ((2^53 : Nat) : Rat) * (2:Rat)^E := by
        rw [hxe, hEe]; push_cast
        rw [show (Ex + 52 : Int) = 53 + (Ex - 1) from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num
      rw [← hx53]
      calc |(m:Rat) * (2:Rat)^E - x| ≤ |(m:Rat) * (2:Rat)^E - v| + |v - x| := abs_sub_le _ _ _
        _ < (2:Rat)^E / 2 + (2:Rat)^E / 2 := by linarith
        _ = (2:Rat)^E := by ring
    have hm := grid_eq m (2^53) E hfin
    rw [hm, hmxe, hEe]; push_cast
    rw [show Ex = (Ex - 1) + 1 from by ring, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; ring_nf
  · -- same grid
    rw [heq] at hyd ⊢
    have : |(m:Rat) * (2:Rat)^Ex - (mx:Rat) * (2:Rat)^Ex| < (2:Rat)^Ex := by
      rw [← hxv]
      calc |(m:Rat) * (2:Rat)^Ex - x| ≤ |(m:Rat) * (2:Rat)^Ex - v| + |v - x| := abs_sub_le _ _ _
        _ < (2:Rat)^Ex / 2 + (2:Rat)^Ex / 4 := by linarith
        _ < (2:Rat)^Ex := by linarith
    rw [grid_eq m mx Ex this]
  · -- v would lie in a higher binade than x: impossible
    exfalso
    rcases hEb with h | h
    · have : (2:Rat)^(Ex + 53) ≤ (2:Rat)^(E + 52) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    · omega

end Obj.C.Proofs
