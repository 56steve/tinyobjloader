import Obj.Core.ParseTop
import Obj.Core.GlueCells
import Obj.Core.Pipeline
import Obj.Core.FacesFlat
/-!
# Refinement of the flat parse+faces entry point
-/
namespace Obj.Core
open Obj.C

set_option maxHeartbeats 2000000 in
theorem tobj_core_load_flat_f_run (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 4 * (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_f.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).cw) ∧
        s'.mem ab = some (spliceB A1 (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).aw) ∧
        s'.mem qb = some (spliceB Q1 (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).pw) ∧
        s'.mem pb = some (spliceB P1 (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).2)) := by
  let rs := (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1
  let s0 : State := ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
    [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
     .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
  -- (1) parse via parse_run
  have hpr := parse_run m blk vb lb lo nb eb len cap LV LA LL LB SB0 NB EB
    (.ptr rb 0) hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl
    (Or.inr ⟨rb, RB, rfl, hRB, hrbl, hrbnot, hrb32⟩) hdis hbd
  obtain ⟨K1, s1, hparse, hnrec, hnbcell, hebcell, hrec⟩ := hpr
  -- (2) wrap as ExS.call_dst
  have hcall1 : ExS Gen.prog s0
      (.call (some 11) 153 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 9, .var 10]) .normal
      (⟨s0.locals.upd 11 (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1), s1.mem, false⟩ : State) := by
    apply ExS.call_dst (p := Gen.prog) (d := 11) (f := 153)
      (vs := [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap, .ptr nb 0, .ptr eb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr vb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .int u64 len) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr lb lo) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .int u64 cap) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr nb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr eb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        EvArgs.nil))))))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_parse] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_parse.params
          [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_parse.body
        (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1))) s1 from ⟨K1, hparse⟩)
  let s10 : State := ⟨s0.locals.upd 11 (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1), s1.mem, false⟩
  -- (3) face_input on s1.mem
  obtain ⟨NB', hNB', hNBcell'⟩ := hnbcell
  have cNB : Cell NB' 0 8 rs.length := by
    rw [← hnrec]
    simpa [rs] using hNBcell'

  have hsh1 : Obj.C.Shape m s1.mem := exec_shape _ _ _ _ _ _ (hparse K1 (le_refl _))
  obtain ⟨CB1, hCB1, hCB1l⟩ := shape_get hsh1 hCB
  obtain ⟨AB1, hAB1, hAB1l⟩ := shape_get hsh1 hAB
  obtain ⟨QB1, hQB1, hQB1l⟩ := shape_get hsh1 hQB
  obtain ⟨RB1, hRB1, hout'⟩ := hrec rb rfl
  obtain ⟨hRl', hrec'⟩ := outAt_glue RB1 cap rs hout' hcap
  obtain ⟨K2, s2, hfi, hmfi⟩ := face_input_run s1.mem rb cb ab qb RB1 CB1 AB1 QB1 rs
    hRB1 hRl' hrec' hCB1 hAB1 hQB1 (by simpa [hCB1l] using hCl) (by simpa [hAB1l] using hAl)
    (by simpa [hQB1l] using hQl) hcbnd hd2 (by exact lt_of_le_of_lt hcap hn)
  have hv9 : s10.locals 9 = some (.ptr nb 0) := by
    dsimp [s10, s0]
    simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hload : EvE Gen.prog s10 (.load (.int u64) (.var 9)) (.int u64 rs.length) := by
    apply EvE.load (EvE.var (v := .ptr nb 0) hv9)
    simpa [s10] using (load_int_cell s1.mem nb 0 rs.length u64 NB' hNB' cNB)
  have hcall2 : ExS Gen.prog s10
      (.call none 163 [.var 3, .load (.int u64) (.var 9), .var 5, .var 6, .var 7]) .normal
      (⟨s10.locals, s2.mem, false⟩ : State) := by
    apply ExS.call (p := Gen.prog) (f := 163)
      (vs := [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons hload
        (EvArgs.cons (EvE.var (v := .ptr cb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr ab 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr qb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        EvArgs.nil))))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_face_input] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_face_input.params
          [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0], s1.mem, false⟩
        Gen.tobj_core_face_input.body .normal s2 from ⟨K2, hfi⟩)
    · exact Or.inl rfl
  -- (4) final ret and composition
  have hret : ExS Gen.prog (⟨s10.locals, s2.mem, false⟩ : State)
      (.ret (some (.var 11))) (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)))
      (⟨s10.locals, s2.mem, false⟩ : State) := by
    refine ⟨10, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 10 := ⟨f - 10, by omega⟩
    have hv11 : s10.locals 11 = some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1) := by
      dsimp [s10]
      simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    simp [execStmt, evalExpr, hv11, Res.bind_eq, Res.bind_ok]
  -- (4) point_input_f on s2.mem
  obtain ⟨PB1, hPB1, hPB1l⟩ := shape_get hsh1 hPB
  have hfrcb (b : Nat) (hb : b ≠ cb) (ha : b ≠ ab) (hq : b ≠ qb) : s2.mem b = s1.mem b := by
    rw [hmfi, Mem.upd_ne _ _ hq, Mem.upd_ne _ _ ha, Mem.upd_ne _ _ hb]
  have hRBs2 : s2.mem rb = some RB1 := by rw [hfrcb rb hcbnd.1 hcbnd.2.1 hcbnd.2.2]; exact hRB1
  have hPBs2 : s2.mem pb = some PB1 := by rw [hfrcb pb (Ne.symm hcpb.1) (Ne.symm hcpb.2.1) (Ne.symm hcpb.2.2)]; exact hPB1
  have hnbs2 : s2.mem nb = some NB' := by rw [hfrcb nb hncb.1 hncb.2.1 hncb.2.2]; exact hNB' 
  obtain ⟨K3, s3, hpi, hmpi⟩ := point_input_run_f (m := s2.mem) (rb := rb) (pb := pb) (RB := RB1) (P := PB1) (rs := rs)
    hRBs2 (by exact hRl') hrec'
    hPBs2 (by simpa [hPB1l] using hPl) hrbpb (by exact lt_of_le_of_lt hcap hn)
  have hcall3 : ExS Gen.prog (⟨s10.locals, s2.mem, false⟩ : State)
      (.call none 164 [.var 3, .load (.int u64) (.var 9), .var 8]) .normal
      (⟨s10.locals, s3.mem, false⟩ : State) := by
    apply ExS.call (p := Gen.prog) (f := 164)
      (vs := [.ptr rb 0, .int u64 rs.length, .ptr pb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.load (EvE.var (v := .ptr nb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
          (by simpa [s10] using (load_int_cell s2.mem nb 0 rs.length u64 NB' hnbs2 cNB)))
        (EvArgs.cons (EvE.var (v := .ptr pb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])) EvArgs.nil))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_point_input_f] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_point_input_f.params
          [.ptr rb 0, .int u64 rs.length, .ptr pb 0], s2.mem, false⟩
        Gen.tobj_core_point_input_f.body .normal s3 from ⟨K3, hpi⟩)
    · exact Or.inl rfl
  have hret' : ExS Gen.prog (⟨s10.locals, s3.mem, false⟩ : State)
      (.ret (some (.var 11))) (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)))
      (⟨s10.locals, s3.mem, false⟩ : State) := by
    refine ⟨10, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 10 := ⟨f - 10, by omega⟩
    have hv11' : s10.locals 11 = some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1) := by
      dsimp [s10]
      simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    simp [execStmt, evalExpr, hv11', Res.bind_eq, Res.bind_ok]
  have hseq := ExS.seq hcall1 (ExS.seq hcall2 (ExS.seq hcall3 hret'))
  obtain ⟨Kseq, hseqf⟩ := hseq
  have hrb_final : s3.mem rb = some RB1 := by
    rw [hmpi, Mem.upd_ne _ _ hrbpb, hmfi,
      Mem.upd_ne _ _ hcbnd.2.2, Mem.upd_ne _ _ hcbnd.2.1, Mem.upd_ne _ _ hcbnd.1]
    exact hRB1
  have hcb_final : s3.mem cb = some (spliceB CB1 (gRun rs).cw) := by
    rw [hmpi, Mem.upd_ne _ _ hcpb.1, hmfi,
      Mem.upd_ne _ _ hd2.2.1, Mem.upd_ne _ _ hd2.1, Mem.upd_same]
  have hab_final : s3.mem ab = some (spliceB AB1 (gRun rs).aw) := by
    rw [hmpi, Mem.upd_ne _ _ hcpb.2.1, hmfi,
      Mem.upd_ne _ _ hd2.2.2, Mem.upd_same]
  have hqb_final : s3.mem qb = some (spliceB QB1 (gRun rs).pw) := by
    rw [hmpi, Mem.upd_ne _ _ hcpb.2.2, hmfi, Mem.upd_same]
  have hpb_final : s3.mem pb = some (spliceB PB1 (pRun 4 encF rs).2) := by
    rw [hmpi, Mem.upd_same]
  refine ⟨Kseq, (⟨s10.locals, s3.mem, false⟩ : State), ?_, ?_, ?_⟩
  · intro f hf
    simpa only [Gen.tobj_core_load_flat_f, s0] using hseqf f hf
  · exact ⟨RB1, hrb_final, hout'⟩
  · exact ⟨CB1, AB1, QB1, PB1, hCB1l, hAB1l, hQB1l, hPB1l,
      hcb_final, hab_final, hqb_final, hpb_final⟩

set_option maxHeartbeats 2000000 in
theorem tobj_core_load_flat_d_run (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 8 * (pRun 8 encD (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_d.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).cw) ∧
        s'.mem ab = some (spliceB A1 (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).aw) ∧
        s'.mem qb = some (spliceB Q1 (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).pw) ∧
        s'.mem pb = some (spliceB P1 (pRun 8 encD (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).2)) := by
  let rs := (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1
  let s0 : State := ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
    [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
     .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
  -- (1) parse via parse_run
  have hpr := parse_run m blk vb lb lo nb eb len cap LV LA LL LB SB0 NB EB
    (.ptr rb 0) hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl
    (Or.inr ⟨rb, RB, rfl, hRB, hrbl, hrbnot, hrb32⟩) hdis hbd
  obtain ⟨K1, s1, hparse, hnrec, hnbcell, hebcell, hrec⟩ := hpr
  -- (2) wrap as ExS.call_dst
  have hcall1 : ExS Gen.prog s0
      (.call (some 11) 153 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 9, .var 10]) .normal
      (⟨s0.locals.upd 11 (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1), s1.mem, false⟩ : State) := by
    apply ExS.call_dst (p := Gen.prog) (d := 11) (f := 153)
      (vs := [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap, .ptr nb 0, .ptr eb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr vb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .int u64 len) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr lb lo) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .int u64 cap) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr nb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr eb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        EvArgs.nil))))))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_parse] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_parse.params
          [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_parse.body
        (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1))) s1 from ⟨K1, hparse⟩)
  let s10 : State := ⟨s0.locals.upd 11 (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1), s1.mem, false⟩
  -- (3) face_input on s1.mem
  obtain ⟨NB', hNB', hNBcell'⟩ := hnbcell
  have cNB : Cell NB' 0 8 rs.length := by
    rw [← hnrec]
    simpa [rs] using hNBcell'

  have hsh1 : Obj.C.Shape m s1.mem := exec_shape _ _ _ _ _ _ (hparse K1 (le_refl _))
  obtain ⟨CB1, hCB1, hCB1l⟩ := shape_get hsh1 hCB
  obtain ⟨AB1, hAB1, hAB1l⟩ := shape_get hsh1 hAB
  obtain ⟨QB1, hQB1, hQB1l⟩ := shape_get hsh1 hQB
  obtain ⟨RB1, hRB1, hout'⟩ := hrec rb rfl
  obtain ⟨hRl', hrec'⟩ := outAt_glue RB1 cap rs hout' hcap
  obtain ⟨K2, s2, hfi, hmfi⟩ := face_input_run s1.mem rb cb ab qb RB1 CB1 AB1 QB1 rs
    hRB1 hRl' hrec' hCB1 hAB1 hQB1 (by simpa [hCB1l] using hCl) (by simpa [hAB1l] using hAl)
    (by simpa [hQB1l] using hQl) hcbnd hd2 (by exact lt_of_le_of_lt hcap hn)
  have hv9 : s10.locals 9 = some (.ptr nb 0) := by
    dsimp [s10, s0]
    simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hload : EvE Gen.prog s10 (.load (.int u64) (.var 9)) (.int u64 rs.length) := by
    apply EvE.load (EvE.var (v := .ptr nb 0) hv9)
    simpa [s10] using (load_int_cell s1.mem nb 0 rs.length u64 NB' hNB' cNB)
  have hcall2 : ExS Gen.prog s10
      (.call none 163 [.var 3, .load (.int u64) (.var 9), .var 5, .var 6, .var 7]) .normal
      (⟨s10.locals, s2.mem, false⟩ : State) := by
    apply ExS.call (p := Gen.prog) (f := 163)
      (vs := [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons hload
        (EvArgs.cons (EvE.var (v := .ptr cb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr ab 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr qb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        EvArgs.nil))))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_face_input] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_face_input.params
          [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0], s1.mem, false⟩
        Gen.tobj_core_face_input.body .normal s2 from ⟨K2, hfi⟩)
    · exact Or.inl rfl
  -- (4) final ret and composition
  have hret : ExS Gen.prog (⟨s10.locals, s2.mem, false⟩ : State)
      (.ret (some (.var 11))) (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)))
      (⟨s10.locals, s2.mem, false⟩ : State) := by
    refine ⟨10, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 10 := ⟨f - 10, by omega⟩
    have hv11 : s10.locals 11 = some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1) := by
      dsimp [s10]
      simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    simp [execStmt, evalExpr, hv11, Res.bind_eq, Res.bind_ok]
  -- (4) point_input_f on s2.mem
  obtain ⟨PB1, hPB1, hPB1l⟩ := shape_get hsh1 hPB
  have hfrcb (b : Nat) (hb : b ≠ cb) (ha : b ≠ ab) (hq : b ≠ qb) : s2.mem b = s1.mem b := by
    rw [hmfi, Mem.upd_ne _ _ hq, Mem.upd_ne _ _ ha, Mem.upd_ne _ _ hb]
  have hRBs2 : s2.mem rb = some RB1 := by rw [hfrcb rb hcbnd.1 hcbnd.2.1 hcbnd.2.2]; exact hRB1
  have hPBs2 : s2.mem pb = some PB1 := by rw [hfrcb pb (Ne.symm hcpb.1) (Ne.symm hcpb.2.1) (Ne.symm hcpb.2.2)]; exact hPB1
  have hnbs2 : s2.mem nb = some NB' := by rw [hfrcb nb hncb.1 hncb.2.1 hncb.2.2]; exact hNB' 
  obtain ⟨K3, s3, hpi, hmpi⟩ := point_input_run_d (m := s2.mem) (rb := rb) (pb := pb) (RB := RB1) (P := PB1) (rs := rs)
    hRBs2 (by exact hRl') hrec'
    hPBs2 (by simpa [hPB1l] using hPl) hrbpb (by exact lt_of_le_of_lt hcap hn)
  have hcall3 : ExS Gen.prog (⟨s10.locals, s2.mem, false⟩ : State)
      (.call none 165 [.var 3, .load (.int u64) (.var 9), .var 8]) .normal
      (⟨s10.locals, s3.mem, false⟩ : State) := by
    apply ExS.call (p := Gen.prog) (f := 165)
      (vs := [.ptr rb 0, .int u64 rs.length, .ptr pb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.load (EvE.var (v := .ptr nb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
          (by simpa [s10] using (load_int_cell s2.mem nb 0 rs.length u64 NB' hnbs2 cNB)))
        (EvArgs.cons (EvE.var (v := .ptr pb 0) (by dsimp [s10, s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])) EvArgs.nil))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_point_input_d] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_point_input_d.params
          [.ptr rb 0, .int u64 rs.length, .ptr pb 0], s2.mem, false⟩
        Gen.tobj_core_point_input_d.body .normal s3 from ⟨K3, hpi⟩)
    · exact Or.inl rfl
  have hret' : ExS Gen.prog (⟨s10.locals, s3.mem, false⟩ : State)
      (.ret (some (.var 11))) (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)))
      (⟨s10.locals, s3.mem, false⟩ : State) := by
    refine ⟨10, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 10 := ⟨f - 10, by omega⟩
    have hv11' : s10.locals 11 = some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1) := by
      dsimp [s10]
      simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    simp [execStmt, evalExpr, hv11', Res.bind_eq, Res.bind_ok]
  have hseq := ExS.seq hcall1 (ExS.seq hcall2 (ExS.seq hcall3 hret'))
  obtain ⟨Kseq, hseqf⟩ := hseq
  have hrb_final : s3.mem rb = some RB1 := by
    rw [hmpi, Mem.upd_ne _ _ hrbpb, hmfi,
      Mem.upd_ne _ _ hcbnd.2.2, Mem.upd_ne _ _ hcbnd.2.1, Mem.upd_ne _ _ hcbnd.1]
    exact hRB1
  have hcb_final : s3.mem cb = some (spliceB CB1 (gRun rs).cw) := by
    rw [hmpi, Mem.upd_ne _ _ hcpb.1, hmfi,
      Mem.upd_ne _ _ hd2.2.1, Mem.upd_ne _ _ hd2.1, Mem.upd_same]
  have hab_final : s3.mem ab = some (spliceB AB1 (gRun rs).aw) := by
    rw [hmpi, Mem.upd_ne _ _ hcpb.2.1, hmfi,
      Mem.upd_ne _ _ hd2.2.2, Mem.upd_same]
  have hqb_final : s3.mem qb = some (spliceB QB1 (gRun rs).pw) := by
    rw [hmpi, Mem.upd_ne _ _ hcpb.2.2, hmfi, Mem.upd_same]
  have hpb_final : s3.mem pb = some (spliceB PB1 (pRun 8 encD rs).2) := by
    rw [hmpi, Mem.upd_same]
  refine ⟨Kseq, (⟨s10.locals, s3.mem, false⟩ : State), ?_, ?_, ?_⟩
  · intro f hf
    simpa only [Gen.tobj_core_load_flat_d, s0] using hseqf f hf
  · exact ⟨RB1, hrb_final, hout'⟩
  · exact ⟨CB1, AB1, QB1, PB1, hCB1l, hAB1l, hQB1l, hPB1l,
      hcb_final, hab_final, hqb_final, hpb_final⟩

end Obj.Core
