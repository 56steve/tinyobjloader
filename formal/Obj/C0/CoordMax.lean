import Obj.C0.ProjectPrefix

set_option linter.unusedSimpArgs false

/-!
# Coordinate-max loop of `tobj_tess_project_f` (loop-body blocks)
-/
namespace Obj.C0

open Obj.C0.Gen

def cmInc (i : Nat) : Nat := IntTy.wrap IntTy.u32 ((i : Int) + 1)

def cmB0 : List Instr :=
  [.const 2 (.int IntTy.u32 3),
   .bin 3 .mul (some IntTy.u32) 1 2,
   .const 5 (.int IntTy.u32 0),
   .const 4 (.f64 0),
   .jump 1]
def cmB1 : List Instr :=
  [.bin 6 .lt (some IntTy.u32) 5 3, .branch 6 2 3]
def cmB2 : List Instr :=
  [.index 7 0 5 4,
   .load 8 .f32 7,
   .fcast 9 .f64 8,
   .call (some 10) 9 #[9],
   .fbin 11 .gt .f64 10 4,
   .branch 11 4 5]
def cmB3 : List Instr := [.ret (some 4)]
def cmB4 : List Instr := [.mov 4 10, .jump 5]
def cmB5 : List Instr :=
  [.const 12 (.int IntTy.u32 1),
   .bin 5 .add (some IntTy.u32) 5 12,
   .jump 1]

def coordMaxFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[cmB0.toArray, cmB1.toArray, cmB2.toArray,
    cmB3.toArray, cmB4.toArray, cmB5.toArray]

theorem cmB1_eq : coordMaxFunc.block 1 = cmB1 := rfl
theorem cmB2_eq : coordMaxFunc.block 2 = cmB2 := rfl
theorem cmB4_eq : coordMaxFunc.block 4 = cmB4 := rfl
theorem cmB5_eq : coordMaxFunc.block 5 = cmB5 := rfl

theorem coordmax_block1_jump2
    (s : State) (i limit : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (hi : i < limit) :
    let u := { s with locals := s.locals.upd 6 (.int IntTy.i32 1) }
    RunsCall prog s cmB1 (.jump 2) u := by
  dsimp only
  let u : State := { s with locals := s.locals.upd 6 (.int IntTy.i32 1) }
  have hlt : StepCall prog s (.bin 6 .lt (some IntTy.u32) 5 3) .normal u := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 limit)
      (v := .int IntTy.i32 1)
    · simpa [u, Locals.upd] using h5
    · simpa [u, Locals.upd] using h3
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      omega
  have hbr : StepCall prog u (.branch 6 2 3) (.jump 2) u := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u, Locals.upd]
    · simp [Memory.truthy]
  unfold cmB1
  exact RunsCall.step hlt (RunsCall.stop hbr (by simp))

theorem coordmax_block2_jump4
    (s : State) (pb po i : Nat) (P : Block) (m : Nat)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (h4 : s.locals 4 = some (.f64 m))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 4 ≤ P.length)
    (hgt : Float.lt (Memory.f64Of m) (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true)
    (hro : s.ro = false) :
    let u2 := { s with locals := s.locals.upd 7 (.ptr pb (po + i * 4)) }
    let u3 := { u2 with locals := u2.locals.upd 8 (.f32 (pf32 P po (i * 4))) }
    let u4 := { u3 with locals := u3.locals.upd 9 (.f64 (pf64 P po (i * 4))) }
    let u5 := { u4 with locals := u4.locals.upd 10 (.f64 (dabsM (pf64 P po (i * 4)))) }
    let u6 := { u5 with locals := u5.locals.upd 11 (.int IntTy.i32 1) }
    RunsCall prog s cmB2 (.jump 4) u6 := by
  dsimp only
  let u2 : State := { s with locals := s.locals.upd 7 (.ptr pb (po + i * 4)) }
  let u3 : State := { u2 with locals := u2.locals.upd 8 (.f32 (pf32 P po (i * 4))) }
  let u4 : State := { u3 with locals := u3.locals.upd 9 (.f64 (pf64 P po (i * 4))) }
  let u5 : State := { u4 with locals := u4.locals.upd 10 (.f64 (dabsM (pf64 P po (i * 4)))) }
  let u6 : State := { u5 with locals := u5.locals.upd 11 (.int IntTy.i32 1) }
  have hidx : StepCall prog s (.index 7 0 5 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := i)
      (p' := .ptr pb (po + i * 4))
    · simpa [u2, Locals.upd] using h0
    · simpa [u2, Locals.upd] using h5
    · simp [u2, Memory.ptrAddN, hP, hlen]
      omega
  have hload : StepCall prog u2 (.load 8 .f32 7) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + i * 4)) (v := .f32 (pf32 P po (i * 4)))
    · simp [u3, u2, Locals.upd]
    · simp [Memory.load, readBytes, pf32, u2, hP, hlen]
  have hcast : StepCall prog u3 (.fcast 9 .f64 8) .normal u4 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (i * 4))) (v := .f64 (pf64 P po (i * 4)))
    · simp [u4, u3, u2, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hcall : StepCall prog u4 (.call (some 10) 9 #[9]) .normal u5 := by
    simpa [u5] using tobj_dabs_call_summary u4 10 9 (pf64 P po (i * 4))
      (by simp [u4, u3, u2, Locals.upd]) (by simp [u4, u3, u2, hro])
  have hgtstep : StepCall prog u5 (.fbin 11 .gt .f64 10 4) .normal u6 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM (pf64 P po (i * 4)))) (vb := .f64 m)
      (v := .int IntTy.i32 1)
    · simp [u5, u4, u3, u2, Locals.upd]
    · simpa [u5, u4, u3, u2, Locals.upd] using h4
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hgt]
  have hbr : StepCall prog u6 (.branch 11 4 5) (.jump 4) u6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u6, u5, u4, u3, u2, Locals.upd]
    · simp [Memory.truthy]
  unfold cmB2
  exact RunsCall.step hidx (RunsCall.step hload (RunsCall.step hcast
    (RunsCall.step hcall (RunsCall.step hgtstep (RunsCall.stop hbr (by simp))))))

theorem coordmax_block2_jump5
    (s : State) (pb po i : Nat) (P : Block) (m : Nat)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (h4 : s.locals 4 = some (.f64 m))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 4 ≤ P.length)
    (hgt : Float.lt (Memory.f64Of m) (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false)
    (hro : s.ro = false) :
    let u2 := { s with locals := s.locals.upd 7 (.ptr pb (po + i * 4)) }
    let u3 := { u2 with locals := u2.locals.upd 8 (.f32 (pf32 P po (i * 4))) }
    let u4 := { u3 with locals := u3.locals.upd 9 (.f64 (pf64 P po (i * 4))) }
    let u5 := { u4 with locals := u4.locals.upd 10 (.f64 (dabsM (pf64 P po (i * 4)))) }
    let u6 := { u5 with locals := u5.locals.upd 11 (.int IntTy.i32 0) }
    RunsCall prog s cmB2 (.jump 5) u6 := by
  dsimp only
  let u2 : State := { s with locals := s.locals.upd 7 (.ptr pb (po + i * 4)) }
  let u3 : State := { u2 with locals := u2.locals.upd 8 (.f32 (pf32 P po (i * 4))) }
  let u4 : State := { u3 with locals := u3.locals.upd 9 (.f64 (pf64 P po (i * 4))) }
  let u5 : State := { u4 with locals := u4.locals.upd 10 (.f64 (dabsM (pf64 P po (i * 4)))) }
  let u6 : State := { u5 with locals := u5.locals.upd 11 (.int IntTy.i32 0) }
  have hidx : StepCall prog s (.index 7 0 5 4) .normal u2 := by
    apply StepCall.lift
    apply StepF.index (pb := .ptr pb po) (t := IntTy.u32) (n := i)
      (p' := .ptr pb (po + i * 4))
    · simpa [u2, Locals.upd] using h0
    · simpa [u2, Locals.upd] using h5
    · simp [u2, Memory.ptrAddN, hP, hlen]
      omega
  have hload : StepCall prog u2 (.load 8 .f32 7) .normal u3 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr pb (po + i * 4)) (v := .f32 (pf32 P po (i * 4)))
    · simp [u3, u2, Locals.upd]
    · simp [Memory.load, readBytes, pf32, u2, hP, hlen]
  have hcast : StepCall prog u3 (.fcast 9 .f64 8) .normal u4 := by
    apply StepCall.lift
    apply StepF.fcast (va := .f32 (pf32 P po (i * 4))) (v := .f64 (pf64 P po (i * 4)))
    · simp [u4, u3, u2, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hcall : StepCall prog u4 (.call (some 10) 9 #[9]) .normal u5 := by
    simpa [u5] using tobj_dabs_call_summary u4 10 9 (pf64 P po (i * 4))
      (by simp [u4, u3, u2, Locals.upd]) (by simp [u4, u3, u2, hro])
  have hgtstep : StepCall prog u5 (.fbin 11 .gt .f64 10 4) .normal u6 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM (pf64 P po (i * 4)))) (vb := .f64 m)
      (v := .int IntTy.i32 0)
    · simp [u5, u4, u3, u2, Locals.upd]
    · simpa [u5, u4, u3, u2, Locals.upd] using h4
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, hgt]
  have hbr : StepCall prog u6 (.branch 11 4 5) (.jump 5) u6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · simp [u6, u5, u4, u3, u2, Locals.upd]
    · simp [Memory.truthy]
  unfold cmB2
  exact RunsCall.step hidx (RunsCall.step hload (RunsCall.step hcast
    (RunsCall.step hcall (RunsCall.step hgtstep (RunsCall.stop hbr (by simp))))))

theorem coordmax_block4_jump5
    (s : State) (m : Nat)
    (h10 : s.locals 10 = some (.f64 m)) :
    let u := { s with locals := s.locals.upd 4 (.f64 m) }
    RunsCall prog s cmB4 (.jump 5) u := by
  dsimp only
  let u : State := { s with locals := s.locals.upd 4 (.f64 m) }
  have hmov : StepCall prog s (.mov 4 10) .normal u := by
    apply StepCall.lift
    apply StepF.mov (v := .f64 m)
    exact h10
  unfold cmB4
  exact RunsCall.step hmov
    (RunsCall.stop (StepCall.lift (StepF.jump (target := 5))) (by simp))

theorem coordmax_block5_jump1
    (s : State) (i : Nat)
    (h5 : s.locals 5 = some (.int IntTy.u32 i)) :
    let u1 := { s with locals := s.locals.upd 12 (.int IntTy.u32 1) }
    let u2 := { u1 with locals := u1.locals.upd 5 (.int IntTy.u32 (cmInc i)) }
    RunsCall prog s cmB5 (.jump 1) u2 := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 12 (.int IntTy.u32 1) }
  let u2 : State := { u1 with locals := u1.locals.upd 5 (.int IntTy.u32 (cmInc i)) }
  have hc : StepCall prog s (.const 12 (.int IntTy.u32 1)) .normal u1 :=
    StepCall.lift StepF.const
  have hadd : StepCall prog u1 (.bin 5 .add (some IntTy.u32) 5 12) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (cmInc i))
    · simpa [u1, Locals.upd] using h5
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, cmInc]
  unfold cmB5
  exact RunsCall.step hc (RunsCall.step hadd
    (RunsCall.stop (StepCall.lift (StepF.jump (target := 1))) (by simp)))

end Obj.C0
