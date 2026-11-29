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

def n3CallableProgU : Prog := n3FullProg ++ #[n3FullFuncU]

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
  simp [n3CallableProgU, fid_n3Callable, Prog.getFunc]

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
    getFunc_append_left (by simp [fid_n3Callable, n3CallableProgU]) n3CallableU_getFunc
  simpa [unifiedProg, fid_n3CallableU, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h)

theorem fid_run2dTopU_correct :
    unifiedProg.getFunc fid_run2dTopU = some run2dTopFunc := by
  have h1 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + fid_run2dTop) = some run2dTopFunc :=
    getFunc_append_shift tail_run2d_getFunc
  simpa [unifiedProg, fid_run2dTopU, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h1)

theorem fid_orient2dU_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_orient2d_full) = some orient2dFunc := by
  have h0 : n3FullProg.getFunc fid_orient2d_full = some orient2dFunc := by
    simp [n3FullProg, fid_orient2d_full, Prog.getFunc, Array.getElem?_append_right]
  have hl0 : fid_orient2d_full < n3FullProg.size := by
    simp [fid_orient2d_full, n3CallableProgU, n3FullProg] <;> omega
  have h1 : n3CallableProgU.getFunc fid_orient2d_full = some orient2dFunc :=
    getFunc_append_left hl0 h0
  have hl1 : fid_orient2d_full < n3CallableProgU.size := by
    simp [fid_orient2d_full, n3CallableProgU, n3FullProg] <;> omega
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc fid_orient2d_full = some orient2dFunc :=
    getFunc_append_left hl1 h1
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h2)

theorem fid_scale6U_correct :
    unifiedProg.getFunc (n4CallableProg.size + fid_scale6_full) = some scale6Func := by
  have h0 : n3FullProg.getFunc fid_scale6_full = some scale6Func := by
    simp [n3FullProg, flatScaleProg2, flatScaleProg1, fid_scale6_full, fid_scale6, Prog.getFunc, Array.getElem?_append_right]
  have hl0 : fid_scale6_full < n3FullProg.size := by
    simp [fid_scale6_full, n3CallableProgU, n3FullProg, flatScaleProg2, flatScaleProg1] <;> omega
  have h1 : n3CallableProgU.getFunc fid_scale6_full = some scale6Func :=
    getFunc_append_left hl0 h0
  have hl1 : fid_scale6_full < n3CallableProgU.size := by
    simp [fid_scale6_full, n3CallableProgU, n3FullProg, flatScaleProg2, flatScaleProg1] <;> omega
  have h2 : (n3CallableProgU ++ unifiedTail).getFunc fid_scale6_full = some scale6Func :=
    getFunc_append_left hl1 h1
  simpa [unifiedProg] using (getFunc_append_shift (p := n4CallableProg) h2)

theorem fid_polyTopU_correct :
    unifiedProg.getFunc fid_polyTopU = some polyTopUFunc := by
  have h1 : (n3CallableProgU ++ unifiedTail).getFunc
      (n3CallableProgU.size + run2dFullProg.size + 1) = some polyTopUFunc :=
    getFunc_append_shift tail_polyTop_getFunc
  simpa [unifiedProg, fid_polyTopU, unifiedTail, Nat.add_assoc] using (getFunc_append_shift (p := n4CallableProg) h1)

end Obj.C0
