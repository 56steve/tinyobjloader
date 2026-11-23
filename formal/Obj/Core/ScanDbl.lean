import Obj.Core.ScanNum
/-! `tobj_core_scan_double`. -/
namespace Obj.Core
open Obj.C

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk) (hL : m 4096 = some Gen.literals)
  (qb qo : Nat) (qblk : Block) (hq : m qb = some qblk) (hqo : qo + 8 ≤ qblk.length)
  (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk) (hoo : oo + 8 ≤ oblk.length)
  (hdis : vb ≠ qb ∧ vb ≠ ob ∧ qb ≠ ob ∧ qb ≠ 1001 ∧ qb ≠ 1002 ∧ ob ≠ 1001 ∧ ob ≠ 1002 ∧
    vb ≠ 1001 ∧ vb ≠ 1002)

set_option maxHeartbeats 4000000 in
include hm hL hq hqo ho hoo hdis in
/-- **`tobj_core_scan_double` refines `scanDM`.** `*pp` is the 8-byte cell `qb:qo`
    holding the cursor, `*out` the 8-byte cell `ob:oo`. -/
theorem scan_double_run (p00 e : Nat) (hcq : Cell qblk qo 8 p00) (hs : Scr8 m) (hp : p00 ≤ e)
    (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K, match scanDM blk p00 e with
    | none => ∃ l, ∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr ob oo], m, false⟩
        Gen.tobj_core_scan_double.body = .ok (.ret (some (.int ⟨8, false⟩ 0)), ⟨l, m, false⟩)
    | some (pe, v) => ∃ s', (∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr ob oo], m, false⟩
        Gen.tobj_core_scan_double.body = .ok (.ret (some (.int ⟨8, false⟩ 1)), s')) ∧
        ScanPost m qb qo qblk ob oo oblk s'.mem pe v := by
  obtain ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩ := hdis
  have hld := load_int_cell m qb qo p00 ⟨64, false⟩ qblk hq hcq
  have hsk := skip_run blk m vb hm p00 e true he (by omega) hp
  have hp0le := skipM_le blk p00 e hp
  generalize hP0 : skipM blk p00 e = p0 at hsk hp0le
  by_cases hA : e ≤ p0
  · have hM : scanDM blk p00 e = none := by simp only [scanDM, hP0]; rw [if_pos hA]
    rw [hM]
    refine ⟨e + 100, ?_⟩
    apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA]
    rfl
  have hlt : p0 < e := by omega
  have hc := bAt_lt blk p0
  have hl := load_u8 m vb p0 blk hm (by omega)
  by_cases h45 : bAt blk p0 = 45
  · have h43' : bAt blk p0 = 43 ∨ bAt blk p0 = 45 := Or.inr h45
    have hPe : p0 + 1 ≤ e := by omega
    obtain ⟨ln, hn⟩ := nan_end_run blk m vb hm hL (p0 + 1) e true hPe he (by omega)
    obtain ⟨li, hi⟩ := inf_end_run blk m vb hm hL (p0 + 1) e true hPe he (by omega)
    have hst2 := fun V W => store_int_cell (m.upd ob (splice oblk oo (encodeLE 8 V))) qb qo W ⟨64, false⟩ qblk
      (by simp [Mem.upd, hqob, hq]) (by simpa [IntTy.bytes] using hqo)
    simp only [IntTy.bytes] at hst2
    have hst1 := fun V => store_f64_cell m ob oo V oblk ho hoo
    by_cases hN : nanEndM blk (p0 + 1) e ≠ 0
    · have hM : scanDM blk p00 e = some (nanEndM blk (p0 + 1) e, 0) := by
        simp only [scanDM, hP0, if_neg hA, h45, h43']; simp [hN]
      rw [hM]
      refine ⟨e + 200, ?_⟩
      apply Exists.intro
      constructor
      · intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43', hn, hN, hst1, hst2]
        rfl
      · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := m) (hfr := fun _ _ _ => rfl) (hscr := hs) (V := _) (pe := _)
    by_cases hI : infEndM blk (p0 + 1) e ≠ 0
    · have hM : scanDM blk p00 e = some (infEndM blk (p0 + 1) e,
          if true then F64.negBits F_DMAX else F_DMAX) := by
        simp only [scanDM, hP0, if_neg hA, h45, h43']; simp [hN, hI]
      rw [hM]
      refine ⟨e + 200, ?_⟩
      apply Exists.intro
      constructor
      · intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43', hn, hN, hi, hI, hst1, hst2, F_DMAX]
        rfl
      · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := m) (hfr := fun _ _ _ => rfl) (hscr := hs) (V := _) (pe := _)
    obtain ⟨K, hK⟩ := scan_num_run blk m vb hm qb qo qblk hq hqo ob oo oblk ho hoo
      ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩ (p0 + 1) e true hs hPe he he64
    simp only [↓reduceIte, Bool.false_eq_true] at hK
    cases hS : scanNumM blk (p0 + 1) e with
    | none =>
      have hM : scanDM blk p00 e = none := by
        simp only [scanDM, hP0, if_neg hA, h45, h43']; simp [hN, hI, hS]
      rw [hM]
      rw [hS] at hK
      obtain ⟨l, hl'⟩ := hK
      refine ⟨K + e + 200, ?_⟩
      apply Exists.intro; intro n hn'
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 200 := ⟨n - K - e - 200, by omega⟩
      mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43', hn, hN, hi, hI, hl']
      rfl
    | some pv =>
      obtain ⟨pe, v⟩ := pv
      have hM : scanDM blk p00 e = some (pe, if true then F64.negBits v else v) := by
        simp only [scanDM, hP0, if_neg hA, h45, h43']; simp [hN, hI, hS]
      rw [hM]
      rw [hS] at hK
      obtain ⟨s', hs1, hpost⟩ := hK
      refine ⟨K + e + 200, ?_⟩
      apply Exists.intro
      constructor
      · intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 200 := ⟨n - K - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43', hn, hN, hi, hI, hs1]
        rfl
      · exact hpost

  · by_cases h43 : bAt blk p0 = 43
    · have h43' : bAt blk p0 = 43 ∨ bAt blk p0 = 45 := Or.inl h43
      have hPe : p0 + 1 ≤ e := by omega
      obtain ⟨ln, hn⟩ := nan_end_run blk m vb hm hL (p0 + 1) e true hPe he (by omega)
      obtain ⟨li, hi⟩ := inf_end_run blk m vb hm hL (p0 + 1) e true hPe he (by omega)
      have hst2 := fun V W => store_int_cell (m.upd ob (splice oblk oo (encodeLE 8 V))) qb qo W ⟨64, false⟩ qblk
        (by simp [Mem.upd, hqob, hq]) (by simpa [IntTy.bytes] using hqo)
      simp only [IntTy.bytes] at hst2
      have hst1 := fun V => store_f64_cell m ob oo V oblk ho hoo
      by_cases hN : nanEndM blk (p0 + 1) e ≠ 0
      · have hM : scanDM blk p00 e = some (nanEndM blk (p0 + 1) e, 0) := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN]
        rw [hM]
        refine ⟨e + 200, ?_⟩
        apply Exists.intro
        constructor
        · intro n hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
          mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hst1, hst2]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := m) (hfr := fun _ _ _ => rfl) (hscr := hs) (V := _) (pe := _)
      by_cases hI : infEndM blk (p0 + 1) e ≠ 0
      · have hM : scanDM blk p00 e = some (infEndM blk (p0 + 1) e,
            if false then F64.negBits F_DMAX else F_DMAX) := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN, hI]
        rw [hM]
        refine ⟨e + 200, ?_⟩
        apply Exists.intro
        constructor
        · intro n hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
          mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hi, hI, hst1, hst2, F_DMAX]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := m) (hfr := fun _ _ _ => rfl) (hscr := hs) (V := _) (pe := _)
      obtain ⟨K, hK⟩ := scan_num_run blk m vb hm qb qo qblk hq hqo ob oo oblk ho hoo
        ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩ (p0 + 1) e false hs hPe he he64
      simp only [↓reduceIte, Bool.false_eq_true] at hK
      cases hS : scanNumM blk (p0 + 1) e with
      | none =>
        have hM : scanDM blk p00 e = none := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN, hI, hS]
        rw [hM]
        rw [hS] at hK
        obtain ⟨l, hl'⟩ := hK
        refine ⟨K + e + 200, ?_⟩
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 200 := ⟨n - K - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hi, hI, hl']
        rfl
      | some pv =>
        obtain ⟨pe, v⟩ := pv
        have hM : scanDM blk p00 e = some (pe, if false then F64.negBits v else v) := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN, hI, hS]
        rw [hM]
        rw [hS] at hK
        obtain ⟨s', hs1, hpost⟩ := hK
        refine ⟨K + e + 200, ?_⟩
        apply Exists.intro
        constructor
        · intro n hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 200 := ⟨n - K - e - 200, by omega⟩
          mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hi, hI, hs1]
          rfl
        · exact hpost

    · have h43' : ¬ (bAt blk p0 = 43 ∨ bAt blk p0 = 45) := by omega
      have hPe : p0 ≤ e := by omega
      obtain ⟨ln, hn⟩ := nan_end_run blk m vb hm hL (p0) e true hPe he (by omega)
      obtain ⟨li, hi⟩ := inf_end_run blk m vb hm hL (p0) e true hPe he (by omega)
      have hst2 := fun V W => store_int_cell (m.upd ob (splice oblk oo (encodeLE 8 V))) qb qo W ⟨64, false⟩ qblk
        (by simp [Mem.upd, hqob, hq]) (by simpa [IntTy.bytes] using hqo)
      simp only [IntTy.bytes] at hst2
      have hst1 := fun V => store_f64_cell m ob oo V oblk ho hoo
      by_cases hN : nanEndM blk (p0) e ≠ 0
      · have hM : scanDM blk p00 e = some (nanEndM blk (p0) e, 0) := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN]
        rw [hM]
        refine ⟨e + 200, ?_⟩
        apply Exists.intro
        constructor
        · intro n hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
          mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hst1, hst2]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := m) (hfr := fun _ _ _ => rfl) (hscr := hs) (V := _) (pe := _)
      by_cases hI : infEndM blk (p0) e ≠ 0
      · have hM : scanDM blk p00 e = some (infEndM blk (p0) e,
            if false then F64.negBits F_DMAX else F_DMAX) := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN, hI]
        rw [hM]
        refine ⟨e + 200, ?_⟩
        apply Exists.intro
        constructor
        · intro n hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
          mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hi, hI, hst1, hst2, F_DMAX]
          rfl
        · exact scanPost_mk (m := m) (vb := vb) (qb := qb) (qo := qo) (qblk := qblk) (hq := hq) (ob := ob) (oo := oo) (oblk := oblk) (ho := ho) (hdis := ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩) (s1m := m) (hfr := fun _ _ _ => rfl) (hscr := hs) (V := _) (pe := _)
      obtain ⟨K, hK⟩ := scan_num_run blk m vb hm qb qo qblk hq hqo ob oo oblk ho hoo
        ⟨hvq, hvo, hqob, hq1, hq2, ho1, ho2, hv1, hv2⟩ (p0) e false hs hPe he he64
      simp only [↓reduceIte, Bool.false_eq_true] at hK
      cases hS : scanNumM blk (p0) e with
      | none =>
        have hM : scanDM blk p00 e = none := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN, hI, hS]
        rw [hM]
        rw [hS] at hK
        obtain ⟨l, hl'⟩ := hK
        refine ⟨K + e + 200, ?_⟩
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 200 := ⟨n - K - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hi, hI, hl']
        rfl
      | some pv =>
        obtain ⟨pe, v⟩ := pv
        have hM : scanDM blk p00 e = some (pe, if false then F64.negBits v else v) := by
          simp only [scanDM, hP0, if_neg hA, h45, h43, h43']; simp [hN, hI, hS]
        rw [hM]
        rw [hS] at hK
        obtain ⟨s', hs1, hpost⟩ := hK
        refine ⟨K + e + 200, ?_⟩
        apply Exists.intro
        constructor
        · intro n hn'
          obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 200 := ⟨n - K - e - 200, by omega⟩
          mc_simp [Gen.tobj_core_scan_double, hld, hsk, hA, hl, h45, h43, h43', hn, hN, hi, hI, hs1]
          rfl
        · exact hpost

end

end Obj.Core
