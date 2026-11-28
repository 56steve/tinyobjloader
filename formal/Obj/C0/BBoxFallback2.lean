import Obj.C0.BBoxFallback
import Obj.C0.Newell

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! Call-shaped helpers for bbox span/drop and fallback writes. -/

def bboxSpan (mx mn : Nat) : Nat := nwSub mx mn

def bboxSpanFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .sub .f64 0 1, .ret (some 2)].toArray
  ]

def bboxLtFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    [.fbin 2 .lt .f64 0 1, .ret (some 2)].toArray
  ]

def bboxRefFunc : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.const 3 (.int IntTy.u32 0), .bin 4 .eq (some IntTy.u32) 0 3,
     .branch 4 1 2].toArray,
    [.ret (some 1)].toArray,
    [.ret (some 2)].toArray
  ]

def bboxProg2 : Prog := prog ++
  #[bboxSpanFunc, bboxLtFunc, bboxRefFunc]
def fid_span : Nat := prog.size
def fid_lt : Nat := prog.size + 1
def fid_ref : Nat := prog.size + 2

theorem span_call_summary (s : State) (dst mxreg mnreg : Reg) (mx mn : Nat)
    (hmx : s.locals mxreg = some (.f64 mx))
    (hmn : s.locals mnreg = some (.f64 mn)) :
    StepCall bboxProg2 s (.call (some dst) fid_span #[mxreg, mnreg]) .normal
      { s with locals := s.locals.upd dst (.f64 (bboxSpan mx mn)) } := by
  let vs : Array Val := #[.f64 mx, .f64 mn]
  let frame : State := ⟨frameLocals bboxSpanFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 mx) := by
    simp [frame, vs, bboxSpanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 mn) := by
    simp [frame, vs, bboxSpanFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hbin : StepF bboxProg2 frame (.fbin 2 .sub .f64 0 1) .normal
      { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) } := by
    apply StepF.fbin (va := .f64 mx) (vb := .f64 mn) (v := .f64 (bboxSpan mx mn))
    · exact h0
    · exact h1
    · simp [bboxSpan, Memory.evalFBin, nwSub]
  have hret : StepF bboxProg2 { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) }
      (.ret (some 2)) (.ret (some (.f64 (bboxSpan mx mn))))
      { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) } := by
    apply StepF.retSome
    simp [Locals.upd]
  have hrun : BlockRuns bboxProg2 frame bboxSpanFunc 0 (.ret (some (.f64 (bboxSpan mx mn))))
      { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) } := by
    unfold bboxSpanFunc
    exact BlockRuns.ret (RunsF.step hbin (RunsF.stop hret (by simp)))
  have hstep := StepCall.callSome (dst := dst) (f := fid_span) (args := #[mxreg, mnreg])
    (vs := vs) (fn := bboxSpanFunc) (v := .f64 (bboxSpan mx mn))
    (s' := { frame with locals := frame.locals.upd 2 (.f64 (bboxSpan mx mn)) })
    (readArgs_pair hmx hmn) (by simp [bboxProg2, fid_span, Prog.getFunc]) rfl
    (BlockRuns.toCall hrun)
  simpa [frame, vs, bboxSpan] using hstep

theorem lt_call_summary (s : State) (dst areg breg : Reg) (a b : Nat)
    (ha : s.locals areg = some (.f64 a))
    (hb : s.locals breg = some (.f64 b)) :
    StepCall bboxProg2 s (.call (some dst) fid_lt #[areg, breg]) .normal
      { s with locals := s.locals.upd dst (.int IntTy.i32 (if Float.lt (Memory.f64Of a) (Memory.f64Of b) then 1 else 0)) } := by
  let vs : Array Val := #[.f64 a, .f64 b]
  let frame : State := ⟨frameLocals bboxLtFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.f64 a) := by
    simp [frame, vs, bboxLtFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 b) := by
    simp [frame, vs, bboxLtFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases h : Float.lt (Memory.f64Of a) (Memory.f64Of b) = true
  · have hbin : StepF bboxProg2 frame (.fbin 2 .lt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.fbin (va := .f64 a) (vb := .f64 b) (v := .int IntTy.i32 1)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hret : StepF bboxProg2 { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) }
        (.ret (some 2)) (.ret (some (.int IntTy.i32 1)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      apply StepF.retSome
      simp [Locals.upd]
    have hrun : BlockRuns bboxProg2 frame bboxLtFunc 0 (.ret (some (.int IntTy.i32 1)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) } := by
      unfold bboxLtFunc
      exact BlockRuns.ret (RunsF.step hbin (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_lt) (args := #[areg, breg])
      (vs := vs) (fn := bboxLtFunc) (v := .int IntTy.i32 1)
      (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 1) })
      (readArgs_pair ha hb) (by simp [bboxProg2, fid_lt, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, h] using hstep
  · have hbin : StepF bboxProg2 frame (.fbin 2 .lt .f64 0 1) .normal
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.fbin (va := .f64 a) (vb := .f64 b) (v := .int IntTy.i32 0)
      · exact h0
      · exact h1
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, h]
    have hret : StepF bboxProg2 { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) }
        (.ret (some 2)) (.ret (some (.int IntTy.i32 0)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      apply StepF.retSome
      simp [Locals.upd]
    have hrun : BlockRuns bboxProg2 frame bboxLtFunc 0 (.ret (some (.int IntTy.i32 0)))
        { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) } := by
      unfold bboxLtFunc
      exact BlockRuns.ret (RunsF.step hbin (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_lt) (args := #[areg, breg])
      (vs := vs) (fn := bboxLtFunc) (v := .int IntTy.i32 0)
      (s' := { frame with locals := frame.locals.upd 2 (.int IntTy.i32 0) })
      (readArgs_pair ha hb) (by simp [bboxProg2, fid_lt, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, h] using hstep



theorem ref_call_summary (s : State) (dst dreg s0reg s1reg : Reg) (d s0 s1 : Nat)
    (hd : s.locals dreg = some (.int IntTy.u32 d))
    (hs0 : s.locals s0reg = some (.f64 s0))
    (hs1 : s.locals s1reg = some (.f64 s1)) :
    StepCall bboxProg2 s (.call (some dst) fid_ref #[dreg, s0reg, s1reg]) .normal
      { s with locals := s.locals.upd dst (.f64 (if d = 0 then s0 else s1)) } := by
  let vs : Array Val := #[.int IntTy.u32 d, .f64 s0, .f64 s1]
  let frame : State := ⟨frameLocals bboxRefFunc.params vs, s.mem, s.ro⟩
  have h0 : frame.locals 0 = some (.int IntTy.u32 d) := by
    simp [frame, vs, bboxRefFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1 : frame.locals 1 = some (.f64 s0) := by
    simp [frame, vs, bboxRefFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h2 : frame.locals 2 = some (.f64 s1) := by
    simp [frame, vs, bboxRefFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  by_cases hd0 : d = 0
  · let c1 : State := { frame with locals := frame.locals.upd 3 (.int IntTy.u32 0) }
    have hc3 : StepF bboxProg2 frame (.const 3 (.int IntTy.u32 0)) .normal c1 := StepF.const
    have heq : StepF bboxProg2 c1 (.bin 4 .eq (some IntTy.u32) 0 3) .normal
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      apply StepF.bin (va := .int IntTy.u32 d) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
      · simpa [c1, Locals.upd, hd0] using h0
      · simp [c1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd0]
    have hbr : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) }
        (.branch 4 1 2) (.jump 1) { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) }
        (.ret (some 1)) (.ret (some (.f64 s0)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      apply StepF.retSome
      simp [c1, Locals.upd, h1]
    have hrun : BlockRuns bboxProg2 frame bboxRefFunc 0 (.ret (some (.f64 s0)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) } := by
      unfold bboxRefFunc
      exact BlockRuns.jump (RunsF.step hc3 (RunsF.step heq (RunsF.stop hbr (by simp))))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_ref)
      (args := #[dreg, s0reg, s1reg]) (vs := vs) (fn := bboxRefFunc)
      (v := .f64 s0) (s' := { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 1) })
      (by simp [readArgs, vs, hd, hs0, hs1]) (by simp [bboxProg2, fid_ref, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, hd0] using hstep
  · let c1 : State := { frame with locals := frame.locals.upd 3 (.int IntTy.u32 0) }
    have hc3 : StepF bboxProg2 frame (.const 3 (.int IntTy.u32 0)) .normal c1 := StepF.const
    have heq : StepF bboxProg2 c1 (.bin 4 .eq (some IntTy.u32) 0 3) .normal
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      apply StepF.bin (va := .int IntTy.u32 d) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
      · simpa [c1, Locals.upd, hd0] using h0
      · simp [c1, Locals.upd]
      · simp [Memory.evalBin, Memory.boolVal, Memory.arith, IntTy.toInt, IntTy.i32, hd0]
    have hbr : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) }
        (.branch 4 1 2) (.jump 2) { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [Locals.upd]
      · simp [Memory.truthy]
    have hret : StepF bboxProg2 { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) }
        (.ret (some 2)) (.ret (some (.f64 s1)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      apply StepF.retSome
      simp [c1, Locals.upd, h2]
    have hrun : BlockRuns bboxProg2 frame bboxRefFunc 0 (.ret (some (.f64 s1)))
        { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) } := by
      unfold bboxRefFunc
      exact BlockRuns.jump (RunsF.step hc3 (RunsF.step heq (RunsF.stop hbr (by simp))))
        (BlockRuns.ret (RunsF.stop hret (by simp)))
    have hstep := StepCall.callSome (dst := dst) (f := fid_ref)
      (args := #[dreg, s0reg, s1reg]) (vs := vs) (fn := bboxRefFunc)
      (v := .f64 s1) (s' := { c1 with locals := c1.locals.upd 4 (.int IntTy.i32 0) })
      (by simp [readArgs, vs, hd, hs0, hs1]) (by simp [bboxProg2, fid_ref, Prog.getFunc]) rfl
      (BlockRuns.toCall hrun)
    simpa [frame, vs, hd0] using hstep
end Obj.C0
