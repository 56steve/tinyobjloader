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

theorem bbox_update_v0_refines
    (s : State) (pb po k mn mx : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 k))
    (h2 : s.locals 2 = some (.f64 mn))
    (h3 : s.locals 3 = some (.f64 mx))
    (hP : s.mem pb = some P)
    (hlen : po + 3 * k * 4 + 4 ≤ P.length)
    (hk32 : 3 * k < 2 ^ 32)
    (hro : s.ro = false) :
    let v := pf64 P po (3 * k * 4)
    ∃ sF, BlockRunsCall prog s bboxUpdateV0 0 (.ret none) sF ∧
      sF.locals 2 = some (.f64 (bboxMin v mn)) ∧
      sF.locals 3 = some (.f64 (bboxMax v mx)) ∧
      sF.mem = s.mem := by
  dsimp only
  let v := pf64 P po (3 * k * 4)
  let u1 : State := { s with locals := s.locals.upd 5 (.int IntTy.u32 3) }
  let u2 : State := { u1 with locals := u1.locals.upd 4 (.int IntTy.u32 (3 * k)) }
  let u3 : State := { u2 with locals := u2.locals.upd 6 (.ptr pb (po + 3 * k * 4)) }
  let u4 : State := { u3 with locals := u3.locals.upd 7 (.f32 (pf32 P po (3 * k * 4))) }
  let u5 : State := { u4 with locals := u4.locals.upd 8 (.f64 v) }
  have hi3 : (↑k * 3 % (4294967296 : Int)).toNat = 3 * k := by
    simpa [projI3, IntTy.wrap, IntTy.modulus, IntTy.u32] using projI3_eq k hk32
  have hc5 : StepCall prog s (.const 5 (.int IntTy.u32 3)) .normal u1 := StepCall.lift StepF.const
  have hmul : StepCall prog u1 (.bin 4 .mul (some IntTy.u32) 1 5) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (3 * k))
    · simpa [u1, Locals.upd] using h1
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus, hi3]
  have hidx : StepCall prog u2 (.index 6 0 4 4) .normal u3 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := 3 * k)
      (p' := .ptr pb (po + 3 * k * 4))
    · simpa [u2, u1, Locals.upd] using h0
    · simp [u2, Locals.upd]
    · simp [Memory.ptrAddN, u2, u1, hP]
      omega
  have hload : StepCall prog u3 (.load 7 .f32 6) .normal u4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + 3 * k * 4))
      (v := .f32 (pf32 P po (3 * k * 4)))
    · simp [u4, u3, Locals.upd]
    · simp [Memory.load, readBytes, pf32, u3, u2, u1, hP, hlen]
  have hcast : StepCall prog u4 (.fcast 8 .f64 7) .normal u5 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (3 * k * 4))) (v := .f64 v)
    · simp [u5, u4, u3, u2, u1, Locals.upd, v]
    · simp [Memory.evalFCast, pf64, v]
  have hjump0 : StepCall prog u5 (.jump 1) (.jump 1) u5 := StepCall.lift (StepF.jump (target := 1))
  have hrun0 : RunsCall prog s (bboxUpdateV0.block 0) (.jump 1) u5 := by
    unfold bboxUpdateV0
    exact RunsCall.step hc5 (RunsCall.step hmul (RunsCall.step hidx
      (RunsCall.step hload (RunsCall.step hcast (RunsCall.stop hjump0 (by simp))))))
  have h5mem : u5.mem = s.mem := by simp [u5, u4, u3, u2, u1]
  by_cases hmin : Float.lt (Memory.f64Of v) (Memory.f64Of mn) = true
  · let c1 : State := { u5 with locals := u5.locals.upd 9 (.int IntTy.i32 1) }
    let c2 : State := { c1 with locals := c1.locals.upd 2 (.f64 v) }
    have hlt : StepCall prog u5 (.fbin 9 .lt .f64 8 2) .normal c1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 v) (vb := .f64 mn) (v := .int IntTy.i32 1)
      · simp [u5, u4, u3, u2, u1, Locals.upd]
      · simpa [u5, u4, u3, u2, u1, Locals.upd] using h2
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmin]
    have hbr : StepCall prog c1 (.branch 9 2 3) (.jump 2) c1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
      · simp [Memory.truthy]
    have hrun1 : RunsCall prog u5 (bboxUpdateV0.block 1) (.jump 2) c1 := by
      unfold bboxUpdateV0
      exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
    have hmov : StepCall prog c1 (.mov 2 8) .normal c2 := by
      apply StepCall.lift
      apply StepF.mov
      simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd]
    have hj2 : StepCall prog c2 (.jump 3) (.jump 3) c2 := StepCall.lift (StepF.jump (target := 3))
    have hrun2 : RunsCall prog c1 (bboxUpdateV0.block 2) (.jump 3) c2 := by
      unfold bboxUpdateV0
      exact RunsCall.step hmov (RunsCall.stop hj2 (by simp))
    by_cases hmax : Float.lt (Memory.f64Of mx) (Memory.f64Of v) = true
    · let c3 : State := { c2 with locals := c2.locals.upd 9 (.int IntTy.i32 1) }
      let c4 : State := { c3 with locals := c3.locals.upd 3 (.f64 v) }
      have hgt : StepCall prog c2 (.fbin 9 .gt .f64 8 3) .normal c3 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 1)
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c3 (.branch 9 4 5) (.jump 4) c3 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c3, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c2 (bboxUpdateV0.block 3) (.jump 4) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hmov3 : StepCall prog c3 (.mov 3 8) .normal c4 := by
        apply StepCall.lift
        apply StepF.mov
        simp [c4, c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd]
      have hj4 : StepCall prog c4 (.jump 5) (.jump 5) c4 := StepCall.lift (StepF.jump (target := 5))
      have hrun4 : RunsCall prog c3 (bboxUpdateV0.block 4) (.jump 5) c4 := by
        unfold bboxUpdateV0
        exact RunsCall.step hmov3 (RunsCall.stop hj4 (by simp))
      have hret : StepCall prog c4 (.ret none) (.ret none) c4 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c4 (bboxUpdateV0.block 5) (.ret none) c4 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c4, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3
        (BlockRunsCall.jump hrun4 (BlockRunsCall.ret hrun5))))), ?_, ?_, ?_⟩
      · simp [c4, c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c4, c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c4, c3, c2, c1, h5mem]
    · let c3 : State := { c2 with locals := c2.locals.upd 9 (.int IntTy.i32 0) }
      have hgt : StepCall prog c2 (.fbin 9 .gt .f64 8 3) .normal c3 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 0)
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c3 (.branch 9 4 5) (.jump 5) c3 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c3, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c2 (bboxUpdateV0.block 3) (.jump 5) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hret : StepCall prog c3 (.ret none) (.ret none) c3 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c3 (bboxUpdateV0.block 5) (.ret none) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c3, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun2 (BlockRunsCall.jump hrun3 (BlockRunsCall.ret hrun5)))), ?_, ?_, ?_⟩
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c3, c2, c1, h5mem]
  · let c1 : State := { u5 with locals := u5.locals.upd 9 (.int IntTy.i32 0) }
    have hlt : StepCall prog u5 (.fbin 9 .lt .f64 8 2) .normal c1 := by
      apply StepCall.lift
      apply StepF.fbin (va := .f64 v) (vb := .f64 mn) (v := .int IntTy.i32 0)
      · simp [u5, u4, u3, u2, u1, Locals.upd]
      · simpa [u5, u4, u3, u2, u1, Locals.upd] using h2
      · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmin]
    have hbr : StepCall prog c1 (.branch 9 2 3) (.jump 3) c1 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
      · simp [Memory.truthy]
    have hrun1 : RunsCall prog u5 (bboxUpdateV0.block 1) (.jump 3) c1 := by
      unfold bboxUpdateV0
      exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
    by_cases hmax : Float.lt (Memory.f64Of mx) (Memory.f64Of v) = true
    · let c2 : State := { c1 with locals := c1.locals.upd 9 (.int IntTy.i32 1) }
      let c3 : State := { c2 with locals := c2.locals.upd 3 (.f64 v) }
      have hgt : StepCall prog c1 (.fbin 9 .gt .f64 8 3) .normal c2 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 1)
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c2 (.branch 9 4 5) (.jump 4) c2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · simp [c2, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c1 (bboxUpdateV0.block 3) (.jump 4) c2 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hmov3 : StepCall prog c2 (.mov 3 8) .normal c3 := by
        apply StepCall.lift
        apply StepF.mov
        simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd]
      have hj4 : StepCall prog c3 (.jump 5) (.jump 5) c3 := StepCall.lift (StepF.jump (target := 5))
      have hrun4 : RunsCall prog c2 (bboxUpdateV0.block 4) (.jump 5) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.step hmov3 (RunsCall.stop hj4 (by simp))
      have hret : StepCall prog c3 (.ret none) (.ret none) c3 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c3 (bboxUpdateV0.block 5) (.ret none) c3 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c3, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun3 (BlockRunsCall.jump hrun4 (BlockRunsCall.ret hrun5)))), ?_, ?_, ?_⟩
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c3, c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c3, c2, c1, h5mem]
    · let c2 : State := { c1 with locals := c1.locals.upd 9 (.int IntTy.i32 0) }
      have hgt : StepCall prog c1 (.fbin 9 .gt .f64 8 3) .normal c2 := by
        apply StepCall.lift
        apply StepF.fbin (va := .f64 v) (vb := .f64 mx) (v := .int IntTy.i32 0)
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd]
        · simp [c1, u5, u4, u3, u2, u1, Locals.upd, h3]
        · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hmax]
      have hbr3 : StepCall prog c2 (.branch 9 4 5) (.jump 5) c2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [c2, Locals.upd]
        · simp [Memory.truthy]
      have hrun3 : RunsCall prog c1 (bboxUpdateV0.block 3) (.jump 5) c2 := by
        unfold bboxUpdateV0
        exact RunsCall.step hgt (RunsCall.stop hbr3 (by simp))
      have hret : StepCall prog c2 (.ret none) (.ret none) c2 := StepCall.lift StepF.retNone
      have hrun5 : RunsCall prog c2 (bboxUpdateV0.block 5) (.ret none) c2 := by
        unfold bboxUpdateV0
        exact RunsCall.stop hret (by simp)
      refine ⟨c2, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
        (BlockRunsCall.jump hrun3 (BlockRunsCall.ret hrun5))), ?_, ?_, ?_⟩
      · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h2, bboxMin, hmin]
      · simp [c2, c1, u5, u4, u3, u2, u1, Locals.upd, v, h3, bboxMax, hmax]
      · simp [c2, c1, h5mem]



/-! Three-coordinate bbox update scaffold. -/

def bboxTripleInit : List Instr :=
  [.const 23 (.int IntTy.u32 3),
   .bin 22 .mul (some IntTy.u32) 1 23,
   .index 20 0 22 4,
   .load 21 .f32 20, .fcast 17 .f64 21,
   .field 21 20 4,
   .load 21 .f32 21, .fcast 18 .f64 21,
   .field 21 20 8,
   .load 21 .f32 21, .fcast 19 .f64 21,
   .jump 1]

def bboxTripleBlocks : Array (Array Instr) := #[
  bboxTripleInit.toArray,
  [.fbin 24 .lt .f64 17 2, .branch 24 2 3].toArray,
  [.mov 2 17, .jump 3].toArray,
  [.fbin 24 .gt .f64 17 3, .branch 24 4 5].toArray,
  [.mov 3 17, .jump 5].toArray,
  [.fbin 24 .lt .f64 18 4, .branch 24 6 7].toArray,
  [.mov 4 18, .jump 7].toArray,
  [.fbin 24 .gt .f64 18 5, .branch 24 8 9].toArray,
  [.mov 5 18, .jump 9].toArray,
  [.fbin 24 .lt .f64 19 6, .branch 24 10 11].toArray,
  [.mov 6 19, .jump 11].toArray,
  [.fbin 24 .gt .f64 19 7, .branch 24 12 13].toArray,
  [.mov 7 19, .jump 13].toArray,
  [.ret none].toArray
]

def bboxUpdateTriple : Func where
  params := #[0, 1, 2, 3, 4, 5, 6, 7]
  entry := 0
  blocks := bboxTripleBlocks

theorem bboxUpdateTriple_eq0 : bboxUpdateTriple.block 0 = bboxTripleInit := rfl
theorem bboxUpdateTriple_eq13 : bboxUpdateTriple.block 13 = [.ret none] := rfl
end Obj.C0
