import Obj.Core.ScanD
/-! `tobj_core_scan_num` and `tobj_core_scan_double`. -/
namespace Obj.Core
open Obj.C

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)
  (qb qo : Nat) (qblk : Block) (hq : m qb = some qblk) (hqo : qo + 8 ≤ qblk.length)
  (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk) (hoo : oo + 8 ≤ oblk.length)
  (hdis : vb ≠ qb ∧ vb ≠ ob ∧ qb ≠ ob ∧ qb ≠ 1001 ∧ qb ≠ 1002 ∧ ob ≠ 1001 ∧ ob ≠ 1002 ∧
    vb ≠ 1001 ∧ vb ≠ 1002)

/-- Post-state of a successful scan: the two output cells written, the
    scratch cells changed, everything else unchanged. -/
def ScanPost (m' : Mem) (pe v : Nat) : Prop :=
  m' ob = some (splice oblk oo (encodeLE 8 v)) ∧ m' qb = some (splice qblk qo (encodeLE 8 pe)) ∧
  (∀ b, b ≠ ob → b ≠ qb → b ≠ 1001 → b ≠ 1002 → m' b = m b) ∧ Scr8 m'

include hq ho hdis in
theorem scanPost_mk (s1m : Mem) (hfr : ∀ b, b ≠ 1001 → b ≠ 1002 → s1m b = m b) (hscr : Scr8 s1m)
    (V pe : Nat) : ScanPost m qb qo qblk ob oo oblk
      ((s1m.upd ob (splice oblk oo (encodeLE 8 V))).upd qb (splice qblk qo (encodeLE 8 pe))) pe V := by
  obtain ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩ := hdis
  refine ⟨by simp [Mem.upd, Ne.symm hqob], by simp [Mem.upd], fun b b1 b2 b3 b4 => ?_, ?_⟩
  · simp [Mem.upd, b1, b2]; exact hfr b b3 b4
  · obtain ⟨⟨D, hD, hDl⟩, ⟨B, hB, hBl⟩⟩ := hscr
    exact ⟨⟨D, by simp [Mem.upd, Ne.symm hq1, Ne.symm ho1, hD], hDl⟩,
      ⟨B, by simp [Mem.upd, Ne.symm hq2, Ne.symm ho2, hB], hBl⟩⟩

set_option maxHeartbeats 4000000 in
include hm hq hqo ho hoo hdis in
theorem scan_num_run (p e : Nat) (neg : Bool) (hs : Scr8 m) (hp : p ≤ e) (he : e ≤ blk.length)
    (he64 : e < 2 ^ 60) :
    ∃ K, match scanNumM blk p e with
    | none => ∃ l, ∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .int u64 p, .int u64 e,
          .int ⟨8, false⟩ (if neg then 1 else 0), .ptr qb qo, .ptr ob oo], m, false⟩
        Gen.tobj_core_scan_num.body = .ok (.ret (some (.int ⟨8, false⟩ 0)), ⟨l, m, false⟩)
    | some (pe, v) => ∃ s', (∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .int u64 p, .int u64 e,
          .int ⟨8, false⟩ (if neg then 1 else 0), .ptr qb qo, .ptr ob oo], m, false⟩
        Gen.tobj_core_scan_num.body = .ok (.ret (some (.int ⟨8, false⟩ 1)), s')) ∧
        ScanPost m qb qo qblk ob oo oblk s'.mem pe (if neg then F64.negBits v else v) := by
  obtain ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩ := hdis
  -- integer digits
  have hd1 := digend_run blk m vb hm p e true he (by omega) hp
  have hd1le := digendM_le blk p e hp
  have hd1ge := digendM_ge blk p e
  generalize hD1 : digendM blk p e = d1 at hd1 hd1le hd1ge
  have hdi : ∀ x, p ≤ x → x < d1 → isDg (bAt blk x) = true := by
    intro x a b; rw [← hD1] at b; exact upTo_all _ _ _ x a b
  -- fraction start
  obtain ⟨lf, hfs⟩ := frac_start_run blk m vb hm d1 e true hd1le he (by omega)
  have hf0ge := fracStartM_ge blk d1 e
  have hf0le := fracStartM_le blk d1 e hd1le
  generalize hF0 : fracStartM blk d1 e = f0 at hfs hf0ge hf0le
  have hd2 := digend_run blk m vb hm f0 e true he (by omega) hf0le
  have hd2le := digendM_le blk f0 e hf0le
  have hd2ge := digendM_ge blk f0 e
  generalize hD2 : digendM blk f0 e = d2 at hd2 hd2le hd2ge
  have hdf : ∀ x, f0 ≤ x → x < d2 → isDg (bAt blk x) = true := by
    intro x a b; rw [← hD2] at b; exact upTo_all _ _ _ x a b
  by_cases hnd : d1 = p ∧ d2 = f0
  · have hM : scanNumM blk p e = none := by
      simp only [scanNumM, hD1, hF0, hD2]; rw [if_pos hnd]
    rw [hM]
    obtain ⟨rfl, rfl⟩ := hnd
    refine ⟨3 * e + 500, ?_⟩
    apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 500 := ⟨n - 3 * e - 500, by omega⟩
    mc_simp [Gen.tobj_core_scan_num, hd1, hfs, hd2]
    rfl
  · have hM : scanNumM blk p e = some (expEndM blk d2 e, scalePartsM (f64BitsM (mantM blk p d1 f0 d2))
        (expPosM blk p d1 d2 e) (expNegpM blk p d1 f0 d2 e)) := by
      simp only [scanNumM, hD1, hF0, hD2]; rw [if_neg hnd]
    rw [hM]
    obtain ⟨lm, hmt⟩ := mantissa_run blk m vb hm p d1 f0 d2 true hd1ge hd2ge (by omega) (by omega)
      (by omega) (by omega) hdi hdf
    obtain ⟨lp, hpos⟩ := exp_pos_run blk m vb hm p d1 d2 e true hd1ge hd2le he (by omega) (by omega)
    obtain ⟨lq, hneg⟩ := exp_negp_run blk m vb hm p d1 f0 d2 e true hd1ge hd2ge hd2le he (by omega) (by omega)
    obtain ⟨le', hend⟩ := exp_end_run blk m vb hm d2 e true hd2le he (by omega)
    have hmlt : mantM blk p d1 f0 d2 < 2 ^ 64 := by
      unfold mantM; exact digvalU64_lt blk _ _ _ (digvalU64_lt blk _ _ _ (by decide))
    obtain ⟨Ku, s1, hu, hfr, hscr⟩ := u64_to_double_run (mantM blk p d1 f0 d2) m hmlt hs
    have hposle : expPosM blk p d1 d2 e ≤ 999999 + e := by
      have := expValM_le blk d2 e; unfold expPosM; split <;> split <;> omega
    have hnegle : expNegpM blk p d1 f0 d2 e ≤ 999999 + 19 := by
      have := expValM_le blk d2 e; dsimp only [expNegpM]; split <;> (try split) <;> (try split) <;> omega
    obtain ⟨ls, hsc⟩ := scale_parts_run (f64BitsM (mantM blk p d1 f0 d2)) (expPosM blk p d1 d2 e)
      (expNegpM blk p d1 f0 d2 e) s1.mem false (by omega) (by omega)
    generalize hV : scalePartsM (f64BitsM (mantM blk p d1 f0 d2)) (expPosM blk p d1 d2 e)
      (expNegpM blk p d1 f0 d2 e) = v at hsc
    have hpe := expEndM_le blk d2 e hd2le
    generalize hPE : expEndM blk d2 e = pe at hend hpe
    have h1o : s1.mem ob = some oblk := by rw [hfr ob ho1 ho2]; exact ho
    have h1q : s1.mem qb = some qblk := by rw [hfr qb hq1 hq2]; exact hq
    refine ⟨Ku + 8 * e + 2100000, ?_⟩
    have hnd' : d1 = p → ¬ d2 = f0 := fun h1 h2 => hnd ⟨h1, h2⟩
    cases neg
    · by_cases hx : d1 = p
      · subst hx
        have hx2 := hnd' rfl
        have hst1 := fun V => store_f64_cell s1.mem ob oo V oblk h1o hoo
        have h2q : ∀ V, (s1.mem.upd ob (splice oblk oo (encodeLE 8 V))) qb = some qblk := by
          intro V; simp [Mem.upd, hqob, h1q]
        have hst2 := fun V => store_int_cell _ qb qo pe ⟨64, false⟩ qblk (h2q V) (by simpa [IntTy.bytes] using hqo)
        simp only [IntTy.bytes] at hst2
        apply Exists.intro
        constructor
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + Ku + 8 * e + 2100000 := ⟨n - Ku - 8 * e - 2100000, by omega⟩
          mc_simp [Gen.tobj_core_scan_num, hd1, hfs, hd2, hx2, hmt, hpos, hneg, hend, hu, hsc, hst1, hst2]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := s1.mem) (hfr := hfr) (hscr := hscr) (V := _) (pe := pe)
      · have hst1 := fun V => store_f64_cell s1.mem ob oo V oblk h1o hoo
        have h2q : ∀ V, (s1.mem.upd ob (splice oblk oo (encodeLE 8 V))) qb = some qblk := by
          intro V; simp [Mem.upd, hqob, h1q]
        have hst2 := fun V => store_int_cell _ qb qo pe ⟨64, false⟩ qblk (h2q V) (by simpa [IntTy.bytes] using hqo)
        simp only [IntTy.bytes] at hst2
        apply Exists.intro
        constructor
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + Ku + 8 * e + 2100000 := ⟨n - Ku - 8 * e - 2100000, by omega⟩
          mc_simp [Gen.tobj_core_scan_num, hd1, hfs, hd2, hx, hmt, hpos, hneg, hend, hu, hsc, hst1, hst2]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := s1.mem) (hfr := hfr) (hscr := hscr) (V := _) (pe := pe)
    · by_cases hx : d1 = p
      · subst hx
        have hx2 := hnd' rfl
        have hst1 := fun V => store_f64_cell s1.mem ob oo V oblk h1o hoo
        have h2q : ∀ V, (s1.mem.upd ob (splice oblk oo (encodeLE 8 V))) qb = some qblk := by
          intro V; simp [Mem.upd, hqob, h1q]
        have hst2 := fun V => store_int_cell _ qb qo pe ⟨64, false⟩ qblk (h2q V) (by simpa [IntTy.bytes] using hqo)
        simp only [IntTy.bytes] at hst2
        apply Exists.intro
        constructor
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + Ku + 8 * e + 2100000 := ⟨n - Ku - 8 * e - 2100000, by omega⟩
          mc_simp [Gen.tobj_core_scan_num, hd1, hfs, hd2, hx2, hmt, hpos, hneg, hend, hu, hsc, hst1, hst2]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := s1.mem) (hfr := hfr) (hscr := hscr) (V := _) (pe := pe)
      · have hst1 := fun V => store_f64_cell s1.mem ob oo V oblk h1o hoo
        have h2q : ∀ V, (s1.mem.upd ob (splice oblk oo (encodeLE 8 V))) qb = some qblk := by
          intro V; simp [Mem.upd, hqob, h1q]
        have hst2 := fun V => store_int_cell _ qb qo pe ⟨64, false⟩ qblk (h2q V) (by simpa [IntTy.bytes] using hqo)
        simp only [IntTy.bytes] at hst2
        apply Exists.intro
        constructor
        · intro n hn
          obtain ⟨n, rfl⟩ : ∃ j, n = j + Ku + 8 * e + 2100000 := ⟨n - Ku - 8 * e - 2100000, by omega⟩
          mc_simp [Gen.tobj_core_scan_num, hd1, hfs, hd2, hx, hmt, hpos, hneg, hend, hu, hsc, hst1, hst2]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := s1.mem) (hfr := hfr) (hscr := hscr) (V := _) (pe := pe)

def F_DMAX : Nat := 9218868437227405311

/-- `tobj_core_scan_double` model: `(new cursor, IEEE bits of the value)`. -/
def scanDM (p00 e : Nat) : Option (Nat × Nat) :=
  let p0 := skipM blk p00 e
  if e ≤ p0 then none else
  let p := if bAt blk p0 = 43 ∨ bAt blk p0 = 45 then p0 + 1 else p0
  let neg := decide (bAt blk p0 = 45)
  if nanEndM blk p e ≠ 0 then some (nanEndM blk p e, 0) else
  if infEndM blk p e ≠ 0 then some (infEndM blk p e, if neg then F64.negBits F_DMAX else F_DMAX) else
  match scanNumM blk p e with
  | none => none
  | some (pe, v) => some (pe, if neg then F64.negBits v else v)
end

end Obj.Core
