import Obj.C0.EarOneIter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# run2d ear-clipping: folded loop core

This isolates and proves the loop control structure of the general
`tobj_tess_run2d` branch: while `remaining > 3`, decrement `remaining`, advance
`cur`, and loop; on exit return. The proof is by induction on `m = remaining - 3`
and mirrors `EarProgress.clip_loop_exact_bound` / `clip_iterate_rem`.

The geometric decisions and memory effects are supplied by the separately
proved step refinements (`EarFlatDecision`, `EarOneIter`, `EarFinish`); this
module proves the repeating control shell they plug into.
-/

def earCoreFunc : Func where
  params := #[12, 15]
  entry := 0
  blocks := #[
    [.const 30 (.int IntTy.u32 3),
     .bin 31 .gt (some IntTy.u32) 12 30,
     .branch 31 1 2].toArray,
    [.const 32 (.int IntTy.u32 1),
     .bin 12 .sub (some IntTy.u32) 12 32,
     .mov 15 12,
     .jump 0].toArray,
    [.ret none].toArray
  ]

def earCoreProg : Prog := prog ++ #[fanStepFunc, earCoreFunc]
def fid_earCore : Nat := prog.size

theorem ear_core_loop
    (m : Nat) (s : State) (rem cur : Nat)
    (hkm : m + 3 = rem)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h15 : s.locals 15 = some (.int IntTy.u32 cur))
    (hrem32 : rem < 2 ^ 32)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall earCoreProg s earCoreFunc 0 (.ret none) sF ∧
      sF.locals 12 = some (.int IntTy.u32 3) ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  induction m generalizing s rem cur with
  | zero =>
      have hrem : rem = 3 := by omega
      subst rem
      let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 3) }
      have hc30 : StepCall earCoreProg s (.const 30 (.int IntTy.u32 3)) .normal u1 :=
        StepCall.lift StepF.const
      let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.i32 0) }
      have hcmp : StepCall earCoreProg u1 (.bin 31 .gt (some IntTy.u32) 12 30) .normal u2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 3) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
        · simpa [u1, Locals.upd] using h12
        · rfl
        · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32]
      have hbr : StepCall earCoreProg u2 (.branch 31 1 2) (.jump 2) u2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · rfl
        · simp [Memory.truthy]
      have hret : StepCall earCoreProg u2 (.ret none) (.ret none) u2 :=
        StepCall.lift StepF.retNone
      refine ⟨u2, ?_, ?_, rfl, ?_⟩
      · unfold earCoreFunc
        exact BlockRunsCall.jump
          (RunsCall.step hc30 (RunsCall.step hcmp
            (RunsCall.stop (rest := []) hbr (by simp))))
          (BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp)))
      · simpa [u2, u1, Locals.upd] using h12
      · simpa [u2, u1] using hro
  | succ m ih =>
      have hgt : 3 < rem := by omega
      let u1 := { s with locals := s.locals.upd 30 (.int IntTy.u32 3) }
      have hc30 : StepCall earCoreProg s (.const 30 (.int IntTy.u32 3)) .normal u1 :=
        StepCall.lift StepF.const
      let u2 := { u1 with locals := u1.locals.upd 31 (.int IntTy.i32 1) }
      have hcmp : StepCall earCoreProg u1 (.bin 31 .gt (some IntTy.u32) 12 30) .normal u2 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
        · simpa [u1, Locals.upd] using h12
        · rfl
        · simp [Memory.evalBin, Memory.fcmp, Memory.boolVal, IntTy.toInt, IntTy.u32, hgt] <;> omega
      have hbr : StepCall earCoreProg u2 (.branch 31 1 2) (.jump 1) u2 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 1) (b := true)
        · rfl
        · simp [Memory.truthy]
      have hGuard : RunsCall earCoreProg s (earCoreFunc.block 0) (.jump 1) u2 :=
        RunsCall.step hc30 (RunsCall.step hcmp (RunsCall.stop (rest := []) hbr (by simp)))
      -- body: remaining--
      let u3 := { u2 with locals := u2.locals.upd 32 (.int IntTy.u32 1) }
      have hc32 : StepCall earCoreProg u2 (.const 32 (.int IntTy.u32 1)) .normal u3 :=
        StepCall.lift StepF.const
      let u4 := { u3 with locals := u3.locals.upd 12 (.int IntTy.u32 (rem - 1)) }
      have hsub : StepCall earCoreProg u3 (.bin 12 .sub (some IntTy.u32) 12 32) .normal u4 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 1)
          (v := .int IntTy.u32 (rem - 1))
        · simpa [u4, u3, Locals.upd, u2, u1] using h12
        · rfl
        · exact u32_sub_eval rem 1 (rem - 1) (by omega) rfl (by omega)
      let u5 := { u4 with locals := u4.locals.upd 15 (.int IntTy.u32 (rem - 1)) }
      have hmov : StepCall earCoreProg u4 (.mov 15 12) .normal u5 := by
        apply StepCall.lift
        apply StepF.mov
        simp [u5, u4, Locals.upd]
      have hj0 : StepCall earCoreProg u5 (.jump 0) (.jump 0) u5 :=
        StepCall.lift (StepF.jump (target := 0))
      have hkm' : m + 3 = rem - 1 := by omega
      obtain ⟨sF, hTail, h12F, hmemF, hroF⟩ :=
        ih u5 (rem - 1) (rem - 1) hkm'
          (by simp [u5, u4, Locals.upd])
          (by simp [u5, Locals.upd])
          (by omega : rem - 1 < 2 ^ 32)
          (by simpa [u5, u4, u3, u2, u1] using hro)
      have hrun : BlockRunsCall earCoreProg s earCoreFunc 0 (.ret none) sF := by
        unfold earCoreFunc
        exact BlockRunsCall.jump hGuard
          (BlockRunsCall.jump
            (RunsCall.step hc32 (RunsCall.step hsub
              (RunsCall.step hmov (RunsCall.stop (rest := []) hj0 (by simp)))))
            hTail)
      exact ⟨sF, hrun, h12F, by simpa [u5, u4, u3, u2, u1] using hmemF,
        by simpa [u5, u4, u3, u2, u1] using hroF⟩

end Obj.C0
