import Obj.C0.ProjectionLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Bounding-box fallback slice

First step: load one point coordinate and update its min/max pair.
-/

def bboxV0Init : List Instr :=
  [.const 5 (.int IntTy.u32 3),
   .bin 4 .mul (some IntTy.u32) 1 5,
   .index 6 0 4 4,
   .load 7 .f32 6,
   .fcast 8 .f64 7,
   .jump 1]

def bboxV0TestMin : List Instr :=
  [.fbin 9 .lt .f64 8 2, .branch 9 2 3]

def bboxV0SetMin : List Instr := [.mov 2 8, .jump 3]

def bboxV0TestMax : List Instr :=
  [.fbin 9 .gt .f64 8 3, .branch 9 4 5]

def bboxV0SetMax : List Instr := [.mov 3 8, .jump 5]

def bboxV0Ret : List Instr := [.ret none]

def bboxUpdateV0 : Func where
  params := #[0, 1, 2, 3]
  entry := 0
  blocks := #[
    bboxV0Init.toArray,
    bboxV0TestMin.toArray,
    bboxV0SetMin.toArray,
    bboxV0TestMax.toArray,
    bboxV0SetMax.toArray,
    bboxV0Ret.toArray
  ]

theorem bboxUpdateV0_eq0 : bboxUpdateV0.block 0 = bboxV0Init := rfl
theorem bboxUpdateV0_eq1 : bboxUpdateV0.block 1 = bboxV0TestMin := rfl
theorem bboxUpdateV0_eq2 : bboxUpdateV0.block 2 = bboxV0SetMin := rfl
theorem bboxUpdateV0_eq3 : bboxUpdateV0.block 3 = bboxV0TestMax := rfl
theorem bboxUpdateV0_eq4 : bboxUpdateV0.block 4 = bboxV0SetMax := rfl
theorem bboxUpdateV0_eq5 : bboxUpdateV0.block 5 = bboxV0Ret := rfl

def bboxMin (v mn : Nat) : Nat :=
  if Float.lt (Memory.f64Of v) (Memory.f64Of mn) then v else mn

def bboxMax (v mx : Nat) : Nat :=
  if Float.lt (Memory.f64Of mx) (Memory.f64Of v) then v else mx

end Obj.C0
