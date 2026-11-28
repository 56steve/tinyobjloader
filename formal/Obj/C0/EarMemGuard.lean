import Obj.C0.EarMemFinish

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! Guard of the memory-bearing ear loop: `while (remaining > 3)`. -/

theorem ear_mem_guard_continue (s : State) (rem : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hgt : 3 < rem) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 1) sD ∧
      sD.locals 12 = s.locals 12 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 30 → r ≠ 31 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 3) }
  have hc : StepCall earMemLoopProg s (.const 30 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.i32 1) }
  have hbin : StepCall earMemLoopProg u1 (.bin 31 .gt (some IntTy.u32) 12 30) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using h12
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hgt] <;> omega
  have hbr : StepCall earMemLoopProg u2 (.branch 31 1 2) (.jump 1) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hlocP : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 30 → r ≠ 31 →
      u2.locals r = s.locals r := by
    intro r h20 h21 h30 h31
    simp [u2, u1, Locals.upd, h20, h21, h30, h31]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hbin
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, hlocP, rfl, rfl⟩

theorem ear_mem_guard_exit (s : State) (rem : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hle : rem ≤ 3) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 2) sD ∧
      sD.locals 12 = s.locals 12 ∧
      (∀ r, r ≠ 20 → r ≠ 21 → r ≠ 30 → r ≠ 31 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 3) }
  have hc : StepCall earMemLoopProg s (.const 30 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.i32 0) }
  have hbin : StepCall earMemLoopProg u1 (.bin 31 .gt (some IntTy.u32) 12 30) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using h12
    · rfl
    · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hle] <;> omega
  have hbr : StepCall earMemLoopProg u2 (.branch 31 1 2) (.jump 2) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hlocP : ∀ r, r ≠ 20 → r ≠ 21 → r ≠ 30 → r ≠ 31 →
      u2.locals r = s.locals r := by
    intro r h20 h21 h30 h31
    simp [u2, u1, Locals.upd, h20, h21, h30, h31]
  exact ⟨u2, RunsCall.step hc (RunsCall.step hbin
    (RunsCall.stop (rest := []) hbr (by simp))), rfl, hlocP, rfl, rfl⟩

end Obj.C0
