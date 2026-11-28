import Obj.C0.Dabs
import Obj.C0.Newell

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

def basisSx (nx ny nz : Nat) : Nat :=
  if Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) &&
     Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz)) then
    Memory.f64Bits (1.0 : Float) else 0

def basisSy (nx ny nz : Nat) : Nat :=
  if !(Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) &&
       Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) &&
     Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) then
    Memory.f64Bits (1.0 : Float) else 0

def basisSz (nx ny nz : Nat) : Nat :=
  if !(Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM ny)) &&
       Float.le (Memory.f64Of (dabsM nx)) (Memory.f64Of (dabsM nz))) &&
     !Float.le (Memory.f64Of (dabsM ny)) (Memory.f64Of (dabsM nz)) then
    Memory.f64Bits (1.0 : Float) else 0

def basisUx (ny nz sy sz : Nat) : Nat := nwSub (nwMul ny sz) (nwMul nz sy)
def basisUy (nx nz sx sz : Nat) : Nat := nwSub (nwMul nz sx) (nwMul nx sz)
def basisUz (nx ny sx sy : Nat) : Nat := nwSub (nwMul nx sy) (nwMul ny sx)
def basisVx (ny nz ux uy uz : Nat) : Nat := nwSub (nwMul ny uz) (nwMul nz uy)
def basisVy (nz nx ux uz : Nat) : Nat := nwSub (nwMul nz ux) (nwMul nx uz)
def basisVz (nx ny ux uy : Nat) : Nat := nwSub (nwMul nx uy) (nwMul ny ux)

def basisB0 : List Instr := [
  .call (some 3) 9 #[0],
  .call (some 4) 9 #[1],
  .call (some 5) 9 #[2],
  .jump 1
]

def basisB1 : List Instr := [
  .fbin 6 .le .f64 3 4,
  .fbin 7 .le .f64 3 5,
  .bin 8 .band (some IntTy.i32) 6 7,
  .branch 8 2 3
]

def basisB2 : List Instr := [
  .const 10 (.f64 (Memory.f64Bits (1.0 : Float))),
  .const 11 (.f64 0),
  .const 12 (.f64 0),
  .jump 4
]

def basisB3 : List Instr := [
  .fbin 6 .le .f64 4 5,
  .branch 6 5 6
]

def basisB5 : List Instr := [
  .const 10 (.f64 0),
  .const 11 (.f64 (Memory.f64Bits (1.0 : Float))),
  .const 12 (.f64 0),
  .jump 4
]

def basisB6 : List Instr := [
  .const 10 (.f64 0),
  .const 11 (.f64 0),
  .const 12 (.f64 (Memory.f64Bits (1.0 : Float))),
  .jump 4
]

def basisB4 : List Instr := [
  .fbin 19 .mul .f64 1 12,
  .fbin 20 .mul .f64 2 11,
  .fbin 13 .sub .f64 19 20,
  .fbin 21 .mul .f64 2 10,
  .fbin 22 .mul .f64 0 12,
  .fbin 14 .sub .f64 21 22,
  .fbin 23 .mul .f64 0 11,
  .fbin 24 .mul .f64 1 10,
  .fbin 15 .sub .f64 23 24,
  .fbin 25 .mul .f64 1 15,
  .fbin 26 .mul .f64 2 14,
  .fbin 16 .sub .f64 25 26,
  .fbin 27 .mul .f64 2 13,
  .fbin 28 .mul .f64 0 15,
  .fbin 17 .sub .f64 27 28,
  .fbin 29 .mul .f64 0 14,
  .fbin 30 .mul .f64 1 13,
  .fbin 18 .sub .f64 29 30,
  .ret none
]

def projectBasis : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    basisB0.toArray,
    basisB1.toArray,
    basisB2.toArray,
    basisB3.toArray,
    basisB4.toArray,
    basisB5.toArray,
    basisB6.toArray
  ]

theorem basisB0_eq : projectBasis.block 0 = basisB0 := rfl
theorem basisB1_eq : projectBasis.block 1 = basisB1 := rfl
theorem basisB2_eq : projectBasis.block 2 = basisB2 := rfl
theorem basisB3_eq : projectBasis.block 3 = basisB3 := rfl
theorem basisB4_eq : projectBasis.block 4 = basisB4 := rfl
theorem basisB5_eq : projectBasis.block 5 = basisB5 := rfl
theorem basisB6_eq : projectBasis.block 6 = basisB6 := rfl


theorem basis_b4_refines
    (u : State) (nx ny nz sx sy sz : Nat)
    (h0 : u.locals 0 = some (.f64 nx))
    (h1 : u.locals 1 = some (.f64 ny))
    (h2 : u.locals 2 = some (.f64 nz))
    (h10 : u.locals 10 = some (.f64 sx))
    (h11 : u.locals 11 = some (.f64 sy))
    (h12 : u.locals 12 = some (.f64 sz))
    (hro : u.ro = false) :
    ∃ sF, RunsCall prog u basisB4 (.ret none) sF ∧
      sF.locals 10 = some (.f64 sx) ∧
      sF.locals 11 = some (.f64 sy) ∧
      sF.locals 12 = some (.f64 sz) ∧
      sF.locals 13 = some (.f64 (basisUx ny nz sy sz)) ∧
      sF.locals 14 = some (.f64 (basisUy nx nz sx sz)) ∧
      sF.locals 15 = some (.f64 (basisUz nx ny sx sy)) ∧
      sF.locals 16 = some (.f64 (basisVx ny nz (basisUx ny nz sy sz) (basisUy nx nz sx sz) (basisUz nx ny sx sy))) ∧
      sF.locals 17 = some (.f64 (basisVy nz nx (basisUx ny nz sy sz) (basisUz nx ny sx sy))) ∧
      sF.locals 18 = some (.f64 (basisVz nx ny (basisUx ny nz sy sz) (basisUy nx nz sx sz))) ∧
      sF.mem = u.mem := by
  let a1 : State := { u with locals := u.locals.upd 19 (.f64 (nwMul ny sz)) }
  let a2 : State := { a1 with locals := a1.locals.upd 20 (.f64 (nwMul nz sy)) }
  let a3 : State := { a2 with locals := a2.locals.upd 13 (.f64 (basisUx ny nz sy sz)) }
  let a4 : State := { a3 with locals := a3.locals.upd 21 (.f64 (nwMul nz sx)) }
  let a5 : State := { a4 with locals := a4.locals.upd 22 (.f64 (nwMul nx sz)) }
  let a6 : State := { a5 with locals := a5.locals.upd 14 (.f64 (basisUy nx nz sx sz)) }
  let a7 : State := { a6 with locals := a6.locals.upd 23 (.f64 (nwMul nx sy)) }
  let a8 : State := { a7 with locals := a7.locals.upd 24 (.f64 (nwMul ny sx)) }
  let a9 : State := { a8 with locals := a8.locals.upd 15 (.f64 (basisUz nx ny sx sy)) }
  let a10 : State := { a9 with locals := a9.locals.upd 25 (.f64 (nwMul ny (basisUz nx ny sx sy))) }
  let a11 : State := { a10 with locals := a10.locals.upd 26 (.f64 (nwMul nz (basisUy nx nz sx sz))) }
  let a12 : State := { a11 with locals := a11.locals.upd 16 (.f64 (basisVx ny nz (basisUx ny nz sy sz) (basisUy nx nz sx sz) (basisUz nx ny sx sy))) }
  let a13 : State := { a12 with locals := a12.locals.upd 27 (.f64 (nwMul nz (basisUx ny nz sy sz))) }
  let a14 : State := { a13 with locals := a13.locals.upd 28 (.f64 (nwMul nx (basisUz nx ny sx sy))) }
  let a15 : State := { a14 with locals := a14.locals.upd 17 (.f64 (basisVy nz nx (basisUx ny nz sy sz) (basisUz nx ny sx sy))) }
  let a16 : State := { a15 with locals := a15.locals.upd 29 (.f64 (nwMul nx (basisUy nx nz sx sz))) }
  let a17 : State := { a16 with locals := a16.locals.upd 30 (.f64 (nwMul ny (basisUx ny nz sy sz))) }
  let a18 : State := { a17 with locals := a17.locals.upd 18 (.f64 (basisVz nx ny (basisUx ny nz sy sz) (basisUy nx nz sx sz))) }
  have hs19 : StepCall prog u (.fbin 19 .mul .f64 1 12) .normal a1 := by
    apply nw_mul_step <;> simp [a1, Locals.upd, h1, h12]
  have hs20 : StepCall prog a1 (.fbin 20 .mul .f64 2 11) .normal a2 := by
    apply nw_mul_step <;> simp [a2, a1, Locals.upd, h2, h11]
  have hs13 : StepCall prog a2 (.fbin 13 .sub .f64 19 20) .normal a3 := by
    apply nw_sub_step <;> simp [a3, a2, a1, Locals.upd]
  have hs21 : StepCall prog a3 (.fbin 21 .mul .f64 2 10) .normal a4 := by
    apply nw_mul_step <;> simp [a4, a3, a2, a1, Locals.upd, h2, h10]
  have hs22 : StepCall prog a4 (.fbin 22 .mul .f64 0 12) .normal a5 := by
    apply nw_mul_step <;> simp [a5, a4, a3, a2, a1, Locals.upd, h0, h12]
  have hs14 : StepCall prog a5 (.fbin 14 .sub .f64 21 22) .normal a6 := by
    apply nw_sub_step <;> simp [a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs23 : StepCall prog a6 (.fbin 23 .mul .f64 0 11) .normal a7 := by
    apply nw_mul_step <;> simp [a7, a6, a5, a4, a3, a2, a1, Locals.upd, h0, h11]
  have hs24 : StepCall prog a7 (.fbin 24 .mul .f64 1 10) .normal a8 := by
    apply nw_mul_step <;> simp [a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h1, h10]
  have hs15 : StepCall prog a8 (.fbin 15 .sub .f64 23 24) .normal a9 := by
    apply nw_sub_step <;> simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs25 : StepCall prog a9 (.fbin 25 .mul .f64 1 15) .normal a10 := by
    apply nw_mul_step <;> simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h1]
  have hs26 : StepCall prog a10 (.fbin 26 .mul .f64 2 14) .normal a11 := by
    apply nw_mul_step <;> simp [a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h2]
  have hs16 : StepCall prog a11 (.fbin 16 .sub .f64 25 26) .normal a12 := by
    apply nw_sub_step <;> simp [a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs27 : StepCall prog a12 (.fbin 27 .mul .f64 2 13) .normal a13 := by
    apply nw_mul_step <;> simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h2]
  have hs28 : StepCall prog a13 (.fbin 28 .mul .f64 0 15) .normal a14 := by
    apply nw_mul_step <;> simp [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h0]
  have hs17 : StepCall prog a14 (.fbin 17 .sub .f64 27 28) .normal a15 := by
    apply nw_sub_step <;> simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hs29 : StepCall prog a15 (.fbin 29 .mul .f64 0 14) .normal a16 := by
    apply nw_mul_step <;> simp [a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h0]
  have hs30 : StepCall prog a16 (.fbin 30 .mul .f64 1 13) .normal a17 := by
    apply nw_mul_step <;> simp [a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h1]
  have hs18 : StepCall prog a17 (.fbin 18 .sub .f64 29 30) .normal a18 := by
    apply nw_sub_step <;> simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  have hret : StepCall prog a18 (.ret none) (.ret none) a18 := StepCall.lift StepF.retNone
  have hrun : RunsCall prog u basisB4 (.ret none) a18 := by
    unfold basisB4
    exact RunsCall.step hs19 (RunsCall.step hs20 (RunsCall.step hs13
      (RunsCall.step hs21 (RunsCall.step hs22 (RunsCall.step hs14
      (RunsCall.step hs23 (RunsCall.step hs24 (RunsCall.step hs15
      (RunsCall.step hs25 (RunsCall.step hs26 (RunsCall.step hs16
      (RunsCall.step hs27 (RunsCall.step hs28 (RunsCall.step hs17
      (RunsCall.step hs29 (RunsCall.step hs30 (RunsCall.step hs18
      (RunsCall.stop hret (by simp)))))))))))))))))))
  refine ⟨a18, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h10]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h11]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd, h12]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, Locals.upd]
  · simp [a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]


end Obj.C0
