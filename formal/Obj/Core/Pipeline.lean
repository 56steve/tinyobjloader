import Obj.Core.ParseTop
import Obj.Core.GlueCells
import Obj.Core.TessFinal
import Obj.Core.TessFinalD
/-!
# The verified pipeline: parse → glue → batch tessellation

`parse_then_glue` chains the three verified C runs that turn an `.obj` buffer into
the tessellator's input arrays:

1. `tobj_core_parse` writes the records `recs = (parseM …).2.1` (`parse_run`);
2. `tobj_core_face_input` reads them into the corner / arity / pos-ok arrays (`face_input_run`);
3. `tobj_core_point_input_f` reads them into the float point array (`point_input_run_f`).

`glue_cells_for_faces` shows the resulting arrays are exactly the cell hypotheses
(`hAc`, `hQc`, `hCc`, `hP`) of `faces_capstone`, so the batch tessellation theorem
applies to the glue's output (`pipeline_faces`).

Every theorem here has a `_d` twin for the double-precision build: `parse_then_glue_d`
uses `tobj_core_point_input_d` / `encD` in step 3 (steps 1–2 are precision-independent),
and `pipeline_faces_d` applies `faces_capstone_d`.
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

theorem outAt_glue (OB : Block) (cap : Nat) (recs : List Rec) (h : OutAt OB cap recs) (hcap : recs.length ≤ cap) :
    112 * recs.length ≤ OB.length ∧ ∀ j (hj : j < recs.length), (OB.drop (112 * j)).take 112 = encRec recs[j] :=
  ⟨by have := h.1; omega, fun j hj => h.2 j hj (by omega)⟩

set_option maxHeartbeats 4000000 in
/-- **Parse, then glue.**  After `tobj_core_parse` (records into `ob`), `tobj_core_face_input`
and `tobj_core_point_input_f` run on the parse's output memory and fill the tessellator
inputs with the glue model of the parsed records. -/
theorem parse_then_glue (m : Mem) (blk : Block) (vb lb lo nb eb len cap LV LA LL : Nat) (LB SB0 NB EB : Block)
    (ob : Nat) (OB : Block)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals) (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length) (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hOB : m ob = some OB) (hOBl : 112 * cap ≤ OB.length) (hob : ob ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds)
    (hob32 : ob < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧ [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧ len < 2 ^ 56 ∧
      blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1.length ≤ cap)
    (cb ab qb pb : Nat) (C A Q P : Block) (hC : m cb = some C) (hA : m ab = some A) (hQ : m qb = some Q)
    (hP : m pb = some P)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).ic ≤ C.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).jf ≤ A.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).jf ≤ Q.length)
    (hPl : 3 * 4 * (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).1 ≤ P.length)
    (hd : ob ≠ cb ∧ ob ≠ ab ∧ ob ≠ qb ∧ ob ≠ pb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hdp : pb ≠ cb ∧ pb ≠ ab ∧ pb ≠ qb) (hn : cap < 2 ^ 40) :
    ∃ s1 s2 s3,
      (∃ K, ∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr ob 0, .int u64 cap, .ptr nb 0,
          .ptr eb 0], m, false⟩ Gen.tobj_core_parse.body =
          .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).1)), s1)) ∧
      (∃ K, ∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4] [.ptr ob 0, .int u64 (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1.length,
          .ptr cb 0, .ptr ab 0, .ptr qb 0], s1.mem, false⟩ Gen.tobj_core_face_input.body = .ok (.normal, s2)) ∧
      (∃ K, ∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2] [.ptr ob 0, .int u64 (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1.length,
          .ptr pb 0], s2.mem, false⟩ Gen.tobj_core_point_input_f.body = .ok (.normal, s3)) ∧
      ∃ C' A' Q' P', C'.length = C.length ∧ A'.length = A.length ∧ Q'.length = Q.length ∧ P'.length = P.length ∧
        s3.mem cb = some (spliceB C' (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).cw) ∧
        s3.mem ab = some (spliceB A' (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).aw) ∧
        s3.mem qb = some (spliceB Q' (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).pw) ∧
        s3.mem pb = some (spliceB P' (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).2) := by
  set recs := (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1 with hrecs
  obtain ⟨K1, s1, hrun1, -, -, -, hout⟩ := parse_run m blk vb lb lo nb eb len cap LV LA LL LB SB0 NB EB (.ptr ob 0)
    hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl (Or.inr ⟨ob, OB, rfl, hOB, hOBl, hob, hob32⟩) hdis hbd
  have hsh1 : Obj.C.Shape m s1.mem := exec_shape _ _ _ _ _ _ (hrun1 K1 (le_refl _))
  obtain ⟨OB', hOB', hout'⟩ := hout ob rfl
  obtain ⟨hRl, hrec⟩ := outAt_glue OB' cap recs hout' hcap
  obtain ⟨C1, hC1, hC1l⟩ := shape_get hsh1 hC
  obtain ⟨A1, hA1, hA1l⟩ := shape_get hsh1 hA
  obtain ⟨Q1, hQ1, hQ1l⟩ := shape_get hsh1 hQ
  obtain ⟨P1, hP1, hP1l⟩ := shape_get hsh1 hP
  obtain ⟨K2, s2, hrun2, hm2⟩ := face_input_run s1.mem ob cb ab qb OB' C1 A1 Q1 recs
    hOB' hRl hrec hC1 hA1 hQ1 (by omega) (by omega) (by omega) ⟨hd.1, hd.2.1, hd.2.2.1⟩ hd2
    (by have := hout'.1; omega)
  have hOB2 : s2.mem ob = some OB' := by
    rw [hm2, Mem.upd_ne _ _ hd.2.2.1, Mem.upd_ne _ _ hd.2.1, Mem.upd_ne _ _ hd.1]; exact hOB'
  have hP2 : s2.mem pb = some P1 := by
    rw [hm2, Mem.upd_ne _ _ hdp.2.2, Mem.upd_ne _ _ hdp.2.1, Mem.upd_ne _ _ hdp.1]; exact hP1
  obtain ⟨K3, s3, hrun3, hm3⟩ := point_input_run_f s2.mem ob pb OB' P1 recs hOB2 hRl hrec hP2
    (by omega) hd.2.2.2 (by have := hout'.1; omega)
  refine ⟨s1, s2, s3, ⟨K1, hrun1⟩, ⟨K2, hrun2⟩, ⟨K3, hrun3⟩, C1, A1, Q1, P1, hC1l, hA1l, hQ1l, hP1l, ?_, ?_, ?_, ?_⟩
  · rw [hm3, Mem.upd_ne _ _ (Ne.symm hdp.1), hm2, Mem.upd_ne _ _ hd2.2.1, Mem.upd_ne _ _ hd2.1]; exact Mem.upd_same _ _ _
  · rw [hm3, Mem.upd_ne _ _ (Ne.symm hdp.2.1), hm2, Mem.upd_ne _ _ hd2.2.2]; exact Mem.upd_same _ _ _
  · rw [hm3, Mem.upd_ne _ _ (Ne.symm hdp.2.2), hm2]; exact Mem.upd_same _ _ _
  · rw [hm3]; exact Mem.upd_same _ _ _

/-- **The glue's output satisfies the batch tessellator's cell hypotheses.**  With the
arity / pos-ok / corner functions read off the parsed records (corner stride 3), the
arrays written by the glue have exactly the cells `faces_capstone` assumes (`hAc`, `hQc`,
`hCc`), so those hypotheses are not vacuous for parsed input. -/
theorem glue_cells_for_faces (rs : List Rec) (C A Q : Block)
    (hCl : 12 * (gRun rs).ic ≤ C.length) (hAl : 4 * (gRun rs).jf ≤ A.length) (hQl : (gRun rs).jf ≤ Q.length) :
    (∀ j, j < (gRun rs).jf → Cell (spliceB A (gRun rs).aw) (j * 4) 4 ((fun j => (arities rs).getD j 0) j)) ∧
    (∀ j, j < (gRun rs).jf → Cell (spliceB Q (gRun rs).pw) j 1 ((fun j => (posoks rs).getD j 0) j)) ∧
    (∀ i, i < (gRun rs).ic → Cell (spliceB C (gRun rs).cw) ((i * 3) * 4) 4 ((fun i => (cornerList rs).getD (3 * i) 0) i)) :=
  glue_cells rs C A Q hCl hAl hQl

/-- **Pipeline → tessellation.**  For a tessellator context `Y` whose memory is the glue's output
and whose cell functions are the glue model of the parsed records, the batch tessellation
theorem holds (all polygon faces triangulated validly, `TessValid`). -/
theorem pipeline_faces (Y : FCtx) (h : Y.CapHyp) (CNT : Block) (hCN : Y.m0 Y.cntb = some CNT) (hCNl : 8 ≤ CNT.length)
    (hcd : Y.cntb ≠ Y.pb ∧ Y.cntb ≠ Y.cb ∧ Y.cntb ≠ Y.ab ∧ Y.cntb ≠ Y.qb) :
    ∃ K s' r, (∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] Y.args, Y.m0, false⟩
        Gen.tobj_tess_faces_f.body = .ok (.ret (some (.int ⟨32, true⟩ r)), s')) ∧
      (r = 0 → ∃ rs : List FaceRes, rs.length = Y.nf ∧ ∀ j (hj : j < rs.length), 4 ≤ Y.a j → Y.q j ≠ 0 → ∃ F ts,
          rs[j].ws = [(kOf (rs.take j) * 4, F.take (12 * rs[j].ntri))] ∧ OutCells F 0 ts ∧ TessValid (Y.a j) ts) ∧
      (r ≠ 0 → r = 4294967295) := by
  obtain ⟨K, s', r, hex, hok, herr⟩ := Y.faces_capstone h CNT hCN hCNl hcd
  refine ⟨K, s', r, hex, fun hr => ?_, herr⟩
  obtain ⟨rs, hlen, -, -, -, -, -, -, -, hv⟩ := hok hr
  exact ⟨rs, hlen, hv⟩

set_option maxHeartbeats 4000000 in
/-- **Parse, then glue (double precision).**  The `_d` twin of `parse_then_glue`:
`tobj_core_parse` + `tobj_core_face_input` followed by `tobj_core_point_input_d`
(double-width point records). -/
theorem parse_then_glue_d (m : Mem) (blk : Block) (vb lb lo nb eb len cap LV LA LL : Nat) (LB SB0 NB EB : Block)
    (ob : Nat) (OB : Block)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals) (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length) (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hOB : m ob = some OB) (hOBl : 112 * cap ≤ OB.length) (hob : ob ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds)
    (hob32 : ob < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧ [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧ len < 2 ^ 56 ∧
      blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1.length ≤ cap)
    (cb ab qb pb : Nat) (C A Q P : Block) (hC : m cb = some C) (hA : m ab = some A) (hQ : m qb = some Q)
    (hP : m pb = some P)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).ic ≤ C.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).jf ≤ A.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).jf ≤ Q.length)
    (hPl : 3 * 8 * (pRun 8 encD (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).1 ≤ P.length)
    (hd : ob ≠ cb ∧ ob ≠ ab ∧ ob ≠ qb ∧ ob ≠ pb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hdp : pb ≠ cb ∧ pb ≠ ab ∧ pb ≠ qb) (hn : cap < 2 ^ 40) :
    ∃ s1 s2 s3,
      (∃ K, ∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr ob 0, .int u64 cap, .ptr nb 0,
          .ptr eb 0], m, false⟩ Gen.tobj_core_parse.body =
          .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).1)), s1)) ∧
      (∃ K, ∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4] [.ptr ob 0, .int u64 (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1.length,
          .ptr cb 0, .ptr ab 0, .ptr qb 0], s1.mem, false⟩ Gen.tobj_core_face_input.body = .ok (.normal, s2)) ∧
      (∃ K, ∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2] [.ptr ob 0, .int u64 (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1.length,
          .ptr pb 0], s2.mem, false⟩ Gen.tobj_core_point_input_d.body = .ok (.normal, s3)) ∧
      ∃ C' A' Q' P', C'.length = C.length ∧ A'.length = A.length ∧ Q'.length = Q.length ∧ P'.length = P.length ∧
        s3.mem cb = some (spliceB C' (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).cw) ∧
        s3.mem ab = some (spliceB A' (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).aw) ∧
        s3.mem qb = some (spliceB Q' (gRun (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).pw) ∧
        s3.mem pb = some (spliceB P' (pRun 8 encD (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1).2) := by
  set recs := (parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap).2.1 with hrecs
  obtain ⟨K1, s1, hrun1, -, -, -, hout⟩ := parse_run m blk vb lb lo nb eb len cap LV LA LL LB SB0 NB EB (.ptr ob 0)
    hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl (Or.inr ⟨ob, OB, rfl, hOB, hOBl, hob, hob32⟩) hdis hbd
  have hsh1 : Obj.C.Shape m s1.mem := exec_shape _ _ _ _ _ _ (hrun1 K1 (le_refl _))
  obtain ⟨OB', hOB', hout'⟩ := hout ob rfl
  obtain ⟨hRl, hrec⟩ := outAt_glue OB' cap recs hout' hcap
  obtain ⟨C1, hC1, hC1l⟩ := shape_get hsh1 hC
  obtain ⟨A1, hA1, hA1l⟩ := shape_get hsh1 hA
  obtain ⟨Q1, hQ1, hQ1l⟩ := shape_get hsh1 hQ
  obtain ⟨P1, hP1, hP1l⟩ := shape_get hsh1 hP
  obtain ⟨K2, s2, hrun2, hm2⟩ := face_input_run s1.mem ob cb ab qb OB' C1 A1 Q1 recs
    hOB' hRl hrec hC1 hA1 hQ1 (by omega) (by omega) (by omega) ⟨hd.1, hd.2.1, hd.2.2.1⟩ hd2
    (by have := hout'.1; omega)
  have hOB2 : s2.mem ob = some OB' := by
    rw [hm2, Mem.upd_ne _ _ hd.2.2.1, Mem.upd_ne _ _ hd.2.1, Mem.upd_ne _ _ hd.1]; exact hOB'
  have hP2 : s2.mem pb = some P1 := by
    rw [hm2, Mem.upd_ne _ _ hdp.2.2, Mem.upd_ne _ _ hdp.2.1, Mem.upd_ne _ _ hdp.1]; exact hP1
  obtain ⟨K3, s3, hrun3, hm3⟩ := point_input_run_d s2.mem ob pb OB' P1 recs hOB2 hRl hrec hP2
    (by omega) hd.2.2.2 (by have := hout'.1; omega)
  refine ⟨s1, s2, s3, ⟨K1, hrun1⟩, ⟨K2, hrun2⟩, ⟨K3, hrun3⟩, C1, A1, Q1, P1, hC1l, hA1l, hQ1l, hP1l, ?_, ?_, ?_, ?_⟩
  · rw [hm3, Mem.upd_ne _ _ (Ne.symm hdp.1), hm2, Mem.upd_ne _ _ hd2.2.1, Mem.upd_ne _ _ hd2.1]; exact Mem.upd_same _ _ _
  · rw [hm3, Mem.upd_ne _ _ (Ne.symm hdp.2.1), hm2, Mem.upd_ne _ _ hd2.2.2]; exact Mem.upd_same _ _ _
  · rw [hm3, Mem.upd_ne _ _ (Ne.symm hdp.2.2), hm2]; exact Mem.upd_same _ _ _
  · rw [hm3]; exact Mem.upd_same _ _ _

/-- **Pipeline → tessellation (double precision).**  The `_d` twin of `pipeline_faces`. -/
theorem pipeline_faces_d (Y : FCtx) (h : Y.CapHypD) (CNT : Block) (hCN : Y.m0 Y.cntb = some CNT) (hCNl : 8 ≤ CNT.length)
    (hcd : Y.cntb ≠ Y.pb ∧ Y.cntb ≠ Y.cb ∧ Y.cntb ≠ Y.ab ∧ Y.cntb ≠ Y.qb) :
    ∃ K s' r, (∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] Y.args, Y.m0, false⟩
        Gen.tobj_tess_faces_d.body = .ok (.ret (some (.int ⟨32, true⟩ r)), s')) ∧
      (r = 0 → ∃ rs : List FaceRes, rs.length = Y.nf ∧ ∀ j (hj : j < rs.length), 4 ≤ Y.a j → Y.q j ≠ 0 → ∃ F ts,
          rs[j].ws = [(kOf (rs.take j) * 4, F.take (12 * rs[j].ntri))] ∧ OutCells F 0 ts ∧ TessValid (Y.a j) ts) ∧
      (r ≠ 0 → r = 4294967295) := by
  obtain ⟨K, s', r, hex, hok, herr⟩ := Y.faces_capstone_d h CNT hCN hCNl hcd
  refine ⟨K, s', r, hex, fun hr => ?_, herr⟩
  obtain ⟨rs, hlen, -, -, -, -, -, -, -, hv⟩ := hok hr
  exact ⟨rs, hlen, hv⟩

end Obj.Core
