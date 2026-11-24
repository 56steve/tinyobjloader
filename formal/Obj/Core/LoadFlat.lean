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
theorem tobj_core_load_flat_run (m : Mem) (blk LB NB EB RB CB AB QB : Block)
    (vb lb lo nb eb len cap rb cb ab qb : Nat) (LV LA LL : Nat)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB)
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
    (hn : cap < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) := by
  let rs := (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1
  let s0 : State := ⟨frameLocals [0,1,2,3,4,5,6,7,8,9]
    [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
     .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr nb 0, .ptr eb 0], m, false⟩
  -- (1) parse via parse_run
  have hpr := parse_run m blk vb lb lo nb eb len cap LV LA LL LB SB0 NB EB
    (.ptr rb 0) hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl
    (Or.inr ⟨rb, RB, rfl, hRB, hrbl, hrbnot, hrb32⟩) hdis hbd
  obtain ⟨K1, s1, hparse, hnrec, hnbcell, hebcell, hrec⟩ := hpr
  -- (2) wrap as ExS.call_dst
  have hcall1 : ExS Gen.prog s0
      (.call (some 10) 153 [.var 0, .var 1, .var 2, .var 3, .var 4, .var 8, .var 9]) .normal
      (⟨s0.locals.upd 10 (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1), s1.mem, false⟩ : State) := by
    apply ExS.call_dst (p := Gen.prog) (d := 10) (f := 153)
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
  let s10 : State := ⟨s0.locals.upd 10 (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1), s1.mem, false⟩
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
  have hv8 : s10.locals 8 = some (.ptr nb 0) := by
    dsimp [s10, s0]
    simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hload : EvE Gen.prog s10 (.load (.int u64) (.var 8)) (.int u64 rs.length) := by
    apply EvE.load (EvE.var (v := .ptr nb 0) hv8)
    simpa [s10] using (load_int_cell s1.mem nb 0 rs.length u64 NB' hNB' cNB)
  have hcall2 : ExS Gen.prog s10
      (.call none 163 [.var 3, .load (.int u64) (.var 8), .var 5, .var 6, .var 7]) .normal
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
      (.ret (some (.var 10))) (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)))
      (⟨s10.locals, s2.mem, false⟩ : State) := by
    refine ⟨10, ?_⟩
    intro f hf
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 10 := ⟨f - 10, by omega⟩
    have hv10 : s10.locals 10 = some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1) := by
      dsimp [s10]
      simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    simp [execStmt, evalExpr, hv10, Res.bind_eq, Res.bind_ok]
  have hseq := ExS.seq hcall1 (ExS.seq hcall2 hret)
  obtain ⟨Kseq, hseqf⟩ := hseq
  refine ⟨Kseq, (⟨s10.locals, s2.mem, false⟩ : State), ?_⟩
  intro f hf
  simpa only [Gen.tobj_core_load_flat, s0] using hseqf f hf

end Obj.Core
