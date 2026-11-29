import Obj.C0.PolyTop
import Obj.C0.PolyN3Wire
import Obj.C0.PolyN4Wire
import Obj.C0.N3Compose

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

theorem getFunc_append_shift {p q : Prog} {f : Nat} {fn : Func}
    (hf : q.getFunc f = some fn) : (p ++ q).getFunc (p.size + f) = some fn := by
  rw [Prog.getFunc] at hf ⊢
  rw [Array.getElem?_append_right (by omega)]
  simpa using hf

theorem getFunc_append_left {p q : Prog} {f : Nat} {fn : Func}
    (hl : f < p.size) (hf : p.getFunc f = some fn) : (p ++ q).getFunc f = some fn := by
  rw [Prog.getFunc] at hf ⊢
  rw [Array.getElem?_append_left hl]
  exact hf

def fid_n3CallableU : Nat := n4CallableProg.size + fid_n3Callable

def n3ComputeNoRetU : List Instr :=
  loadP2d6 ++
  [.call (some 16) (n4CallableProg.size + fid_orient2d_full) #[10, 11, 12, 13, 14, 15],
   .call (some 17) 9 #[16],
   .call (some 18) (n4CallableProg.size + fid_scale6_full) #[10, 11, 12, 13, 14, 15],
   .fbin 19 .mul .f64 18 18,
   .const 20 (.f64 relBits),
   .fbin 21 .mul .f64 19 20]

def n3FullFuncU : Func where
  params := #[0, 1, 2, 30]
  entry := 0
  blocks := #[
    ((n3ComputeNoRetU ++
      [.mov 6 17, .mov 7 21,
       .const 2 (.int IntTy.u32 0), .const 3 (.int IntTy.u32 1),
       .const 4 (.int IntTy.u32 2), .mov 5 30, .jump 1]) : List Instr).toArray,
    ([.call none 8 #[0, 1, 2, 3, 4], .jump 2] : List Instr).toArray,
    ([.fbin 31 .lt .f64 7 6, .branch 31 3 4] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusOK), .jump 5] : List Instr).toArray,
    ([.const 32 (.int IntTy.i32 polyStatusDeg), .jump 5] : List Instr).toArray,
    ([.field 33 5 12, .store (.int IntTy.i32) 33 32, .ret none] : List Instr).toArray
  ]

def scale6FuncU : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.call (some 6) 9 #[0], .call (some 7) 9 #[1], .call (some 8) 9 #[2],
     .call (some 9) 9 #[3], .call (some 10) 9 #[4], .call (some 11) 9 #[5],
     .call (some 12) (n4CallableProg.size + fid_flatFmax) #[6, 7],
     .call (some 13) (n4CallableProg.size + fid_flatFmax) #[12, 8],
     .call (some 14) (n4CallableProg.size + fid_flatFmax) #[13, 9],
     .call (some 15) (n4CallableProg.size + fid_flatFmax) #[14, 10],
     .call (some 16) (n4CallableProg.size + fid_flatFmax) #[15, 11],
     .ret (some 16)].toArray]

def flatScaleProg2U : Prog := flatScaleProg1 ++ #[scale6FuncU]
def n3FullProgU : Prog := flatScaleProg2U ++ #[orient2dFunc, n3Func]
def n3CallableProgU : Prog := n3FullProgU ++ #[n3FullFuncU]

theorem flatScaleProg2U_size : flatScaleProg2U.size = flatScaleProg2.size := rfl
theorem n3FullProgU_size : n3FullProgU.size = n3FullProg.size := rfl

def fid_run2dTopU : Nat := n4CallableProg.size + n3CallableProgU.size + fid_run2dTop

def polyTopUFunc : Func where
  params := polyTopFunc.params
  entry := 0
  blocks := ((polyTopFunc.blocks.set 5
    ([.call none fid_n3CallableU #[0, 1, 2, 30], .ret none].toArray)).set 3
    ([.call none fid_n4Callable n4TopFunc.params, .ret none].toArray)).set 6
    ([.call none fid_run2dTopU
      #[0, 1, 2, 3, 4, 5, 6, 26, 27, 28, 31, 32, 12, 13, 14, 15, 60, 61, 62, 63, 65, 66, 67, 68],
      .ret none].toArray)

def unifiedTail : Prog := run2dFullProg ++ #[polyDispatchFunc, polyTopUFunc]
def unifiedProg : Prog := n4CallableProg ++ (n3CallableProgU ++ unifiedTail)
def fid_polyTopU : Nat := n4CallableProg.size + (n3CallableProgU.size + (run2dFullProg.size + 1))

theorem n3CallableU_getFunc :
    n3CallableProgU.getFunc fid_n3Callable = some n3FullFuncU := by
  unfold fid_n3Callable
  rw [← n3FullProgU_size]
  simp [n3CallableProgU, Prog.getFunc]

theorem tail_run2d_getFunc : unifiedTail.getFunc fid_run2dTop = some run2dTopFunc := by
  apply getFunc_append_left
  · simp [fid_run2dTop, run2dFullProg]
  · simp [fid_run2dTop, run2dFullProg, Prog.getFunc]

theorem tail_polyTop_getFunc :
    unifiedTail.getFunc (run2dFullProg.size + 1) = some polyTopUFunc := by
  simp [unifiedTail, Prog.getFunc, Array.getElem?_append_right]

theorem fid_n4CallableU_correct :
    unifiedProg.getFunc fid_n4Callable = some n4TopFunc := by
  apply getFunc_append_left
  · simp [fid_n4Callable, unifiedProg, n4CallableProg]
  · simp [unifiedProg, n4CallableProg, fid_n4Callable, Prog.getFunc]

theorem fid_n3CallableU_correct :
    unifiedProg.getFunc fid_n3CallableU = some n3FullFuncU := by
  have h : (n3CallableProgU ++ unifiedTail).getFunc fid_n3Callable = some n3FullFuncU :=
    getFunc_append_left (by unfold fid_n3Callable; rw [← n3FullProgU_size]; simp [n3CallableProgU]) n3CallableU_getFunc
  simpa [unifiedProg, fid_n3CallableU, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h)

theorem fid_run2dTopU_correct :
    unifiedProg.getFunc fid_run2dTopU = some run2dTopFunc := by
  have h1 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + fid_run2dTop) = some run2dTopFunc :=
    getFunc_append_shift tail_run2d_getFunc
  simpa [unifiedProg, fid_run2dTopU, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h1)

theorem fid_orient2dU_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_orient2d_full) = some orient2dFunc := by
  have h0 : n3FullProgU.getFunc fid_orient2d_full = some orient2dFunc := by
    unfold fid_orient2d_full
    rw [← flatScaleProg2U_size]
    simp [n3FullProgU, Prog.getFunc, Array.getElem?_append_right]
  have hl0 : fid_orient2d_full < n3FullProgU.size := by
    simp [fid_orient2d_full, flatScaleProg2, flatScaleProg1, n3CallableProgU, n3FullProgU, flatScaleProg2U] <;> omega
  have h1 : n3CallableProgU.getFunc fid_orient2d_full = some orient2dFunc :=
    getFunc_append_left hl0 h0
  have hl1 : fid_orient2d_full < n3CallableProgU.size := by
    simp [fid_orient2d_full, flatScaleProg2, flatScaleProg1, n3CallableProgU, n3FullProgU, flatScaleProg2U] <;> omega
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc fid_orient2d_full = some orient2dFunc :=
    getFunc_append_left hl1 h1
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h2)

theorem fid_scale6U_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_scale6_full) = some scale6FuncU := by
  have h0 : n3FullProgU.getFunc fid_scale6_full = some scale6FuncU := by
    simp [n3FullProgU, flatScaleProg2U, flatScaleProg1, fid_scale6_full, fid_scale6, Prog.getFunc, Array.getElem?_append_right]
  have hl0 : fid_scale6_full < n3FullProgU.size := by
    simp [fid_scale6_full, n3CallableProgU, n3FullProgU, flatScaleProg2U, flatScaleProg1] <;> omega
  have h1 : n3CallableProgU.getFunc fid_scale6_full = some scale6FuncU :=
    getFunc_append_left hl0 h0
  have hl1 : fid_scale6_full < n3CallableProgU.size := by
    simp [fid_scale6_full, n3CallableProgU, n3FullProgU, flatScaleProg2U, flatScaleProg1] <;> omega
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc fid_scale6_full = some scale6FuncU :=
    getFunc_append_left hl1 h1
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h2)

theorem blockRunsCall_prog_to_unified {s fn l o s'}
    (h : BlockRunsCall prog s fn l o s') : BlockRunsCall unifiedProg s fn l o s' := by
  have h1 : BlockRunsCall gtProg s fn l o s' :=
    blockRunsCall_weaken_append (p := prog) (q := #[gtFunc]) h
  have h2 : BlockRunsCall n4DecisionProg s fn l o s' :=
    blockRunsCall_weaken_append (p := gtProg) (q := #[combineFunc]) h1
  have h3 : BlockRunsCall d02Prog s fn l o s' :=
    blockRunsCall_weaken_append (p := n4DecisionProg) (q := #[d02Func]) h2
  have h4 : BlockRunsCall n4SplitProg s fn l o s' :=
    blockRunsCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc]) h3
  have h5 : BlockRunsCall n4BridgeProg s fn l o s' :=
    blockRunsCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc]) h4
  have h6 : BlockRunsCall n4TopProg s fn l o s' :=
    blockRunsCall_weaken_append (p := n4BridgeProg)
      (q := #[orient2dFunc, n4BridgeFunc, diagTieFunc]) h5
  have h7 : BlockRunsCall n4CallableProg s fn l o s' :=
    blockRunsCall_weaken_append (p := n4TopProg) (q := #[n4TopFunc]) h6
  exact blockRunsCall_weaken_append (p := n4CallableProg)
    (q := n3CallableProgU ++ unifiedTail) h7

theorem orient2d_full_call_summaryU (s : State) (dst r0 r1 r2 r3 r4 r5 : Reg)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0))
    (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0))
    (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0))
    (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall unifiedProg s
      (.call (some dst) (n4CallableProg.size + fid_orient2d_full) #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hrun2 : BlockRunsCall unifiedProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF :=
    blockRunsCall_prog_to_unified hrun
  have hstep := StepCall.callSome (p := unifiedProg) (dst := dst)
    (f := n4CallableProg.size + fid_orient2d_full)
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := orient2dFunc)
    (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) fid_orient2dU_correct rfl hrun2
  simpa [frame, hmem] using hstep

theorem fid_polyTopU_correct :
    unifiedProg.getFunc fid_polyTopU = some polyTopUFunc := by
  have h1 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + run2dFullProg.size + 1) = some polyTopUFunc :=
    getFunc_append_shift tail_polyTop_getFunc
  simpa [unifiedProg, fid_polyTopU, unifiedTail, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h1)

end Obj.C0
