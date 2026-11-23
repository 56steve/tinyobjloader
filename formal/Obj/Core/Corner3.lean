import Obj.Core.Corner2
/-! `tobj_core_corner`. -/
namespace Obj.Core
open Obj.C

def NEG1 : Nat := 4294967295
def cornerScr : List (Nat × Nat) := [(1005, 8), (1006, 1), (1007, 8), (1107, 8), (1108, 1), (1109, 8)]

/-- `tobj_index` block after the three `-1` initialisations. -/
def cornerInit (oblk : Block) (oo : Nat) : Block :=
  splice (splice (splice oblk oo (encodeLE 4 NEG1)) (oo + 4) (encodeLE 4 NEG1)) (oo + 8) (encodeLE 4 NEG1)

/-- `tobj_core_corner` model: (vertex index resolved?, final `tobj_index` block). -/
def cornerM (blk : Block) (p e numv numvt numvn : Nat) (oblk : Block) (oo : Nat) : Bool × Block :=
  match scanIdxM blk p e with
  | none => (false, cornerInit oblk oo)
  | some (q, neg, mag) =>
    ((fixM neg mag numv).1,
      applyOpt (applyOpt (splice (cornerInit oblk oo) oo (encodeLE 4 (fixM neg mag numv).2)) (oo + 8)
        (cornerTailM blk q e numvt numvn).1) (oo + 4) (cornerTailM blk q e numvt numvn).2)

theorem cornerInit_length (oblk : Block) (oo : Nat) (h : oo + 12 ≤ oblk.length) :
    (cornerInit oblk oo).length = oblk.length := by
  unfold cornerInit
  rw [splice_length' _ _ 4 _ (by rw [splice_length' _ _ 4 _ (by rw [splice_length' _ _ 4 _ (by omega)]; omega),
    splice_length' _ _ 4 _ (by omega)]; omega)]
  rw [splice_length' _ _ 4 _ (by rw [splice_length' _ _ 4 _ (by omega)]; omega), splice_length' _ _ 4 _ (by omega)]

theorem mem_upd_upd (m : Mem) (b : Nat) (x y : Block) : (m.upd b x).upd b y = m.upd b y := by
  funext k; simp only [Mem.upd]; split <;> rfl

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)
  (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk) (hoo : oo + 12 ≤ oblk.length)
  (hdis : ∀ x ∈ [1005, 1006, 1007, 1107, 1108, 1109], vb ≠ x ∧ ob ≠ x) (hvo : vb ≠ ob)

set_option maxHeartbeats 4000000 in
include hm ho hoo hdis hvo in
/-- **`tobj_core_corner` refines `cornerM`** (`out` = the `tobj_index` at `ob:oo`). -/
theorem corner_run (p e numv numvt numvn : Nat) (hs : ScrOK cornerScr m) (hp : p ≤ e) (he : e ≤ blk.length)
    (he64 : e < 2 ^ 63) (h1 : numv < 2 ^ 64) (h2 : numvt < 2 ^ 64) (h3 : numvn < 2 ^ 64) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 p, .int u64 e, .int u64 numv, .int u64 numvt,
        .int u64 numvn, .ptr ob oo], m, false⟩ Gen.tobj_core_corner.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (cornerM blk p e numv numvt numvn oblk oo).1 then 1 else 0))), s')) ∧
      s'.mem ob = some (cornerM blk p e numv numvt numvn oblk oo).2 ∧
      (∀ b, b ≠ ob → b ∉ cornerScr.map Prod.fst → s'.mem b = m b) ∧ ScrOK cornerScr s'.mem := by
  have d5 := hdis 1005 (by simp); have d6 := hdis 1006 (by simp); have d7 := hdis 1007 (by simp)
  have d17 := hdis 1107 (by simp); have d18 := hdis 1108 (by simp); have d19 := hdis 1109 (by simp)
  obtain ⟨⟨P5, hP5, hP5l⟩, ⟨P6, hP6, hP6l⟩, ⟨P7, hP7, hP7l⟩, ⟨B7, hB7, hB7l⟩, ⟨B8, hB8, hB8l⟩,
      ⟨B9, hB9, hB9l⟩⟩ :
      (∃ b, m 1005 = some b ∧ 8 ≤ b.length) ∧ (∃ b, m 1006 = some b ∧ 1 ≤ b.length) ∧
      (∃ b, m 1007 = some b ∧ 8 ≤ b.length) ∧ (∃ b, m 1107 = some b ∧ 8 ≤ b.length) ∧
      (∃ b, m 1108 = some b ∧ 1 ≤ b.length) ∧ (∃ b, m 1109 = some b ∧ 8 ≤ b.length) :=
    ⟨hs (1005, 8) (by simp [cornerScr]), hs (1006, 1) (by simp [cornerScr]), hs (1007, 8) (by simp [cornerScr]),
     hs (1107, 8) (by simp [cornerScr]), hs (1108, 1) (by simp [cornerScr]), hs (1109, 8) (by simp [cornerScr])⟩
  -- the three -1 stores into the tobj_index
  let O1 := splice oblk oo (encodeLE 4 NEG1)
  let O2 := splice O1 (oo + 4) (encodeLE 4 NEG1)
  let O3 := splice O2 (oo + 8) (encodeLE 4 NEG1)
  have hO1l : O1.length = oblk.length := splice_length' _ _ 4 _ (by omega)
  have hO2l : O2.length = oblk.length := by rw [splice_length' _ _ 4 _ (by omega)]; exact hO1l
  have hO3 : O3 = cornerInit oblk oo := rfl
  have hO3l : O3.length = oblk.length := by rw [hO3, cornerInit_length _ _ hoo]
  have hw1 : store m (.int ⟨32, true⟩) (.ptr ob oo) (.int ⟨32, true⟩ NEG1) = .ok (m.upd ob O1) :=
    store_int_cell m ob oo _ ⟨32, true⟩ oblk ho (by simp [IntTy.bytes]; omega)
  have hw2 : store (m.upd ob O1) (.int ⟨32, true⟩) (.ptr ob (oo + 4)) (.int ⟨32, true⟩ NEG1) =
      .ok ((m.upd ob O1).upd ob O2) :=
    store_int_cell _ ob (oo + 4) _ ⟨32, true⟩ O1 (by simp [Mem.upd]) (by simp [IntTy.bytes]; omega)
  have hw3 : store (m.upd ob O2) (.int ⟨32, true⟩) (.ptr ob (oo + 8)) (.int ⟨32, true⟩ NEG1) =
      .ok ((m.upd ob O2).upd ob O3) :=
    store_int_cell _ ob (oo + 8) _ ⟨32, true⟩ O2 (by simp [Mem.upd]) (by simp [IntTy.bytes]; omega)
  rw [mem_upd_upd] at hw2 hw3
  have hf0 := ptrAddN_ptr m ob oo 0 oblk ho (by omega)
  have hf4 := ptrAddN_ptr (m.upd ob O1) ob oo 4 O1 (by simp [Mem.upd]) (by omega)
  have hf8 := ptrAddN_ptr (m.upd ob O2) ob oo 8 O2 (by simp [Mem.upd]) (by omega)
  let Mc := m.upd ob O3
  simp only [NEG1] at hw1 hw2 hw3
  -- scratch stores
  let Md := ((Mc.upd 1107 (splice B7 0 (encodeLE 8 p))).upd 1108 (splice B8 0 (encodeLE 1 0))).upd 1109
    (splice B9 0 (encodeLE 8 0))
  have hs1 : store Mc (.int ⟨64, false⟩) (.ptr 1107 0) (.int ⟨64, false⟩ p) =
      .ok (Mc.upd 1107 (splice B7 0 (encodeLE 8 p))) :=
    store_int_cell Mc 1107 0 p ⟨64, false⟩ B7 (by simp [Mc, Mem.upd, d17.2.symm, hB7]) (by simpa [IntTy.bytes] using hB7l)
  have hs2 : store (Mc.upd 1107 (splice B7 0 (encodeLE 8 p))) (.int ⟨8, false⟩) (.ptr 1108 0) (.int ⟨8, false⟩ 0) =
      .ok ((Mc.upd 1107 (splice B7 0 (encodeLE 8 p))).upd 1108 (splice B8 0 (encodeLE 1 0))) :=
    store_int_cell _ 1108 0 0 ⟨8, false⟩ B8 (by simp [Mc, Mem.upd, d18.2.symm, hB8]) (by simpa [IntTy.bytes] using hB8l)
  have hs3 : store ((Mc.upd 1107 (splice B7 0 (encodeLE 8 p))).upd 1108 (splice B8 0 (encodeLE 1 0)))
      (.int ⟨64, false⟩) (.ptr 1109 0) (.int ⟨64, false⟩ 0) = .ok Md :=
    store_int_cell _ 1109 0 0 ⟨64, false⟩ B9 (by simp [Mc, Mem.upd, d19.2.symm, hB9]) (by simpa [IntTy.bytes] using hB9l)
  have hMdv : Md vb = some blk := by simp [Md, Mc, Mem.upd, d17.1, d18.1, d19.1, hvo, hm]
  have hMdo : Md ob = some O3 := by simp [Md, Mc, Mem.upd, d17.2, d18.2, d19.2]
  have hcq := cell_splice_same B7 0 8 p (by omega) (by simpa using (show p < 2 ^ 64 by omega))
  obtain ⟨K, hK⟩ := scan_idx_run blk Md vb hMdv 1107 0 p (splice B7 0 (encodeLE 8 p)) (by simp [Md, Mem.upd]) hcq
    1108 0 (splice B8 0 (encodeLE 1 0))
    (by simp [Md, Mem.upd]) (by rw [splice_length' B8 0 1 0 (by omega)]; omega) 1109 0 (splice B9 0 (encodeLE 8 0))
    (by simp [Md, Mem.upd])
    (by rw [splice_length' B9 0 8 0 (by omega)]; omega)
    ⟨d17.1, d18.1, d19.1, by decide, by decide, by decide⟩ e he he64 hp
  have hscrMd : ScrOK cornerScr Md := by
    intro bk hbk; simp [cornerScr] at hbk
    rcases hbk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨P5, by simp [Md, Mc, Mem.upd, d5.2.symm, hP5], hP5l⟩
    · exact ⟨P6, by simp [Md, Mc, Mem.upd, d6.2.symm, hP6], hP6l⟩
    · exact ⟨P7, by simp [Md, Mc, Mem.upd, d7.2.symm, hP7], hP7l⟩
    · exact ⟨splice B7 0 (encodeLE 8 p), by simp [Md, Mem.upd], by rw [splice_length' B7 0 8 p (by omega)]; exact hB7l⟩
    · exact ⟨splice B8 0 (encodeLE 1 0), by simp [Md, Mem.upd], by rw [splice_length' B8 0 1 0 (by omega)]; exact hB8l⟩
    · exact ⟨splice B9 0 (encodeLE 8 0), by simp [Md, Mem.upd], by rw [splice_length' B9 0 8 0 (by omega)]; exact hB9l⟩
  have hfrMd : ∀ b, b ≠ ob → b ∉ cornerScr.map Prod.fst → Md b = m b := by
    intro b b1 b2; simp [cornerScr] at b2; simp [Md, Mc, Mem.upd, b1, b2.2.2.2.1, b2.2.2.2.2.1, b2.2.2.2.2.2]
  cases hS : scanIdxM blk p e with
  | none =>
    rw [hS] at hK
    obtain ⟨l, hl'⟩ := hK
    have hC : cornerM blk p e numv numvt numvn oblk oo = (false, cornerInit oblk oo) := by simp [cornerM, hS]
    rw [hC]
    refine ⟨K + 100, ⟨(frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 p, .int u64 e, .int u64 numv,
      .int u64 numvt, .int u64 numvn, .ptr ob oo]).upd 10 (.int ⟨8, false⟩ 0), Md, false⟩, ?_, hMdo, hfrMd, hscrMd⟩
    intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 100 := ⟨n - K - 100, by omega⟩
    simp only [Md, Mc] at hs1 hs2 hs3 hl'
    mc_simp [Gen.tobj_core_corner, hw1, hw2, hw3, hf0, hf4, hf8, hs1, hs2, hs3, hl', NEG1]
    try rfl
  | some qnm =>
    obtain ⟨q, neg, mag⟩ := qnm
    obtain ⟨hneg1, hmag, hqe⟩ := scanIdxM_bounds blk p e q neg mag hS hp
    rw [hS] at hK
    obtain ⟨l, hl'⟩ := hK
    simp only [idxMem] at hl'
    let Me := ((Md.upd 1108 (splice (splice B8 0 (encodeLE 1 0)) 0 (encodeLE 1 neg))).upd 1109
      (splice (splice B9 0 (encodeLE 8 0)) 0 (encodeLE 8 mag))).upd 1107
      (splice (splice B7 0 (encodeLE 8 p)) 0 (encodeLE 8 q))
    have hMeo : Me ob = some O3 := by simp [Me, Mem.upd, d17.2, d18.2, d19.2, hMdo]
    have hl8 := load_int_cell Me 1108 0 neg ⟨8, false⟩ (splice (splice B8 0 (encodeLE 1 0)) 0 (encodeLE 1 neg))
      (by simp [Me, Mem.upd])
      (cell_splice_same _ 0 1 neg (by rw [splice_length' B8 0 1 0 (by omega)]; omega) (by simp; omega))
    have hl9 := load_int_cell Me 1109 0 mag ⟨64, false⟩ (splice (splice B9 0 (encodeLE 8 0)) 0 (encodeLE 8 mag))
      (by simp [Me, Mem.upd])
      (cell_splice_same _ 0 8 mag (by rw [splice_length' B9 0 8 0 (by omega)]; omega) (by simp; omega))
    obtain ⟨lf, hf⟩ := fix_index_run neg mag numv Me ob oo O3 hMeo (by rw [hO3l]; omega) (by omega) (by omega) h1
    let O4 := splice O3 oo (encodeLE 4 (fixM neg mag numv).2)
    have hO4l : O4.length = oblk.length := by rw [splice_length' _ _ 4 _ (by rw [hO3l]; omega), hO3l]
    let Mf := Me.upd ob O4
    have hl7 := load_int_cell Mf 1107 0 q ⟨64, false⟩ (splice (splice B7 0 (encodeLE 8 p)) 0 (encodeLE 8 q))
      (by simp [Mf, Me, Mem.upd, d17.2.symm])
      (cell_splice_same _ 0 8 q (by rw [splice_length' B7 0 8 p (by omega)]; omega) (by simp; omega))
    have hMfv : Mf vb = some blk := by
      simp [Mf, Me, Md, Mc, Mem.upd, hvo, d17.1, d18.1, d19.1, hm]
    have hscrF : ScrOK partScr Mf := by
      intro bk hbk; simp [partScr] at hbk
      rcases hbk with rfl | rfl | rfl
      · exact ⟨P5, by simp [Mf, Me, Md, Mc, Mem.upd, d5.2.symm, hP5], hP5l⟩
      · exact ⟨P6, by simp [Mf, Me, Md, Mc, Mem.upd, d6.2.symm, hP6], hP6l⟩
      · exact ⟨P7, by simp [Mf, Me, Md, Mc, Mem.upd, d7.2.symm, hP7], hP7l⟩
    obtain ⟨K2, o2, s2, ht, ho2, hto, htf, hts⟩ := corner_tail_run blk Mf vb hMfv ob oo O4 (by simp [Mf, Mem.upd])
      (by rw [hO4l]; omega) ⟨hvo, d5.1, d6.1, d7.1, d5.2, d6.2, d7.2⟩ q e numvt numvn hscrF hqe he he64 h2 h3
    have hC : cornerM blk p e numv numvt numvn oblk oo = ((fixM neg mag numv).1,
        applyOpt (applyOpt O4 (oo + 8) (cornerTailM blk q e numvt numvn).1) (oo + 4)
          (cornerTailM blk q e numvt numvn).2) := by simp [cornerM, hS, O4, O3, O2, O1, cornerInit]
    rw [hC]
    refine ⟨K + K2 + 200, ⟨((frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 p, .int u64 e, .int u64 numv,
      .int u64 numvt, .int u64 numvn, .ptr ob oo]).upd 10 (.int ⟨8, false⟩ 1)).upd 11
      (.int ⟨8, false⟩ (if (fixM neg mag numv).1 then 1 else 0)), s2.mem, false⟩, ?_, hto, ?_, ?_⟩
    · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K + K2 + 200 := ⟨n - K - K2 - 200, by omega⟩
      simp only [Mf, Me, Md, Mc, O4] at hf hl7 ht hl8 hl9 hs1 hs2 hs3 hl'
      rcases ho2 with rfl | rfl
      all_goals mc_simp [Gen.tobj_core_corner, hw1, hw2, hw3, hf0, hf4, hf8, hs1, hs2, hs3, hl', NEG1,
        hl8, hl9, hf, hl7, ht]
    · intro b b1 b2
      have b2' := b2; simp [cornerScr] at b2'
      rw [htf b b1 b2'.1 b2'.2.1 b2'.2.2.1]
      simp [Mf, Me, Mem.upd, b1, b2'.2.2.2.1, b2'.2.2.2.2.1, b2'.2.2.2.2.2]
      exact hfrMd b b1 b2
    · intro bk hbk; simp [cornerScr] at hbk
      rcases hbk with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hts (1005, 8) (by simp [partScr])
      · exact hts (1006, 1) (by simp [partScr])
      · exact hts (1007, 8) (by simp [partScr])
      · exact ⟨splice (splice B7 0 (encodeLE 8 p)) 0 (encodeLE 8 q), by
          rw [htf 1107 d17.2.symm (by decide) (by decide) (by decide)]; simp [Mf, Me, Mem.upd, d17.2.symm], by
          rw [splice_length' _ 0 8 q (by rw [splice_length' B7 0 8 p (by omega)]; omega),
            splice_length' B7 0 8 p (by omega)]; exact hB7l⟩
      · exact ⟨splice (splice B8 0 (encodeLE 1 0)) 0 (encodeLE 1 neg), by
          rw [htf 1108 d18.2.symm (by decide) (by decide) (by decide)]; simp [Mf, Me, Mem.upd, d18.2.symm], by
          rw [splice_length' _ 0 1 neg (by rw [splice_length' B8 0 1 0 (by omega)]; omega),
            splice_length' B8 0 1 0 (by omega)]; exact hB8l⟩
      · exact ⟨splice (splice B9 0 (encodeLE 8 0)) 0 (encodeLE 8 mag), by
          rw [htf 1109 d19.2.symm (by decide) (by decide) (by decide)]; simp [Mf, Me, Mem.upd, d19.2.symm], by
          rw [splice_length' _ 0 8 mag (by rw [splice_length' B9 0 8 0 (by omega)]; omega),
            splice_length' B9 0 8 0 (by omega)]; exact hB9l⟩
end

end Obj.Core
