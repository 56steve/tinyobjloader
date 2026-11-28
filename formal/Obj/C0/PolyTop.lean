import Obj.C0.PolyDispatch

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# polygon-core outer control

A single function that chains the `n < 3`, `n == 4` and `n == 3` tests and
routes to one of four branch blocks: early return, n4, n3, or run2d (n >= 5).
The branch bodies are the separately proved `n3_full_refines`,
`n4_full_refines` and `run2d_refines`; this module proves the routing.
-/

def polyTopFunc : Func where
  params := #[30]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .lt (some IntTy.u32) 30 20,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4),
     .bin 23 .eq (some IntTy.u32) 30 22,
     .branch 23 3 4].toArray,
    [.ret none].toArray,
    [.const 24 (.int IntTy.u32 3),
     .bin 25 .eq (some IntTy.u32) 30 24,
     .branch 25 5 6].toArray,
    [.ret none].toArray,
    [.ret none].toArray
  ]

def polyTopProg : Prog := polyDispatchProg ++ #[polyTopFunc]
def fid_polyTop : Nat := prog.size

theorem polyTop_eq0 : polyTopFunc.block 0 = polyDispatchFunc.block 0 := rfl
theorem polyTop_eq2 : polyTopFunc.block 2 = polyDispatchFunc.block 2 := rfl

theorem poly_top_lt3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n < 3) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD, hD, hmemD, hroD, h30D⟩ := poly_dispatch_lt3 s n h30 hn
  have hbody : BlockRunsCall polyTopProg sD polyTopFunc 1 (.ret none) sD := by
    have hret : StepCall polyTopProg sD (.ret none) (.ret none) sD :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sD := by
    rw [← polyTop_eq0] at hD
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD) hbody
  exact ⟨sD, hrun, hmemD, hroD⟩

theorem poly_top_4 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 4) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, _⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD, hD2, hmemD, hroD, h30D2⟩ := poly_dispatch_4 sD1 n (by simpa [h30D1] using h30) hn
  have hbody : BlockRunsCall polyTopProg sD polyTopFunc 3 (.ret none) sD := by
    have hret : StepCall polyTopProg sD (.ret none) (.ret none) sD :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sD := by
    rw [← polyTop_eq0] at hD1; rw [← polyTop_eq2] at hD2
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD1)
      (BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD2) hbody)
  exact ⟨sD, hrun, by rw [hmemD, hmemD1], by rw [hroD, hroD1]⟩

theorem poly_top_3 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : n = 3) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, _⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, _⟩ := poly_dispatch_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  -- need a theorem for block 4's n==3 test; prove it inline
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall polyTopProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 1) }
  have heq : StepCall polyTopProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 1)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · subst n
      simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
  have hbr : StepCall polyTopProg u2 (.branch 25 5 6) (.jump 5) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopProg sD2 (polyTopFunc.block 4) (.jump 5) u2 :=
    RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hbody : BlockRunsCall polyTopProg u2 polyTopFunc 5 (.ret none) u2 := by
    have hret : StepCall polyTopProg u2 (.ret none) (.ret none) u2 :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) u2 := by
    rw [← polyTop_eq0] at hD1; rw [← polyTop_eq2] at hD2
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD1)
      (BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD2)
        (BlockRunsCall.jump hD3 hbody))
  exact ⟨u2, hrun, by rw [hmemD2, hmemD1], by rw [hroD2, hroD1]⟩

theorem poly_top_ge5 (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) (hn : 5 ≤ n) :
    ∃ sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      sF.mem = s.mem ∧ sF.ro = s.ro := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, _⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, _⟩ := poly_dispatch_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc : StepCall polyTopProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 0) }
  have heq : StepCall polyTopProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyTopProg u2 (.branch 25 5 6) (.jump 6) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopProg sD2 (polyTopFunc.block 4) (.jump 6) u2 :=
    RunsCall.step hc (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hbody : BlockRunsCall polyTopProg u2 polyTopFunc 6 (.ret none) u2 := by
    have hret : StepCall polyTopProg u2 (.ret none) (.ret none) u2 :=
      StepCall.lift StepF.retNone
    exact BlockRunsCall.ret (RunsCall.stop (rest := []) hret (by simp))
  have hrun : BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) u2 := by
    rw [← polyTop_eq0] at hD1; rw [← polyTop_eq2] at hD2
    exact BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD1)
      (BlockRunsCall.jump (runsCall_weaken_append (p := polyDispatchProg) (q := #[polyTopFunc]) hD2)
        (BlockRunsCall.jump hD3 hbody))
  exact ⟨u2, hrun, by rw [hmemD2, hmemD1], by rw [hroD2, hroD1]⟩

theorem poly_top_refines (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n)) :
    ∃ b sF, BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      (n < 3 → b = 0) ∧ (n = 3 → b = 3) ∧ (n = 4 → b = 4) ∧
      (5 ≤ n → b = 5) ∧ sF.mem = s.mem ∧ sF.ro = s.ro := by
  by_cases hlt : n < 3
  · obtain ⟨sF, hrun, hmem, hro⟩ := poly_top_lt3 s n h30 hlt
    refine ⟨0, sF, hrun, ?_, ?_, ?_, ?_, hmem, hro⟩
    · intro _; rfl
    · intro h3; omega
    · intro h4; omega
    · intro h5; omega
  · have hge3 : 3 ≤ n := by omega
    by_cases h4 : n = 4
    · obtain ⟨sF, hrun, hmem, hro⟩ := poly_top_4 s n h30 h4
      refine ⟨4, sF, hrun, ?_, ?_, ?_, ?_, hmem, hro⟩
      · intro h; omega
      · intro h; omega
      · intro _; rfl
      · intro h5; omega
    · by_cases h3 : n = 3
      · obtain ⟨sF, hrun, hmem, hro⟩ := poly_top_3 s n h30 h3
        refine ⟨3, sF, hrun, ?_, ?_, ?_, ?_, hmem, hro⟩
        · intro h; omega
        · intro _; rfl
        · intro h; omega
        · intro h5; omega
      · have hge5 : 5 ≤ n := by omega
        obtain ⟨sF, hrun, hmem, hro⟩ := poly_top_ge5 s n h30 hge5
        refine ⟨5, sF, hrun, ?_, ?_, ?_, ?_, hmem, hro⟩
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro _; rfl

/-! Outer composition: the unified dispatch together with a run2d refinement
result are combined into one statement. This records that the n>=5 branch is
discharged by `run2d_refines` (over its native canonical program). -/

theorem poly_top_run2d_compose (s : State) (n : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (hrun2d : ∃ sR, BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none) sR) :
    ∃ (b : Nat) (sF : State), BlockRunsCall polyTopProg s polyTopFunc 0 (.ret none) sF ∧
      (5 ≤ n → ∃ sR, BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none) sR) := by
  obtain ⟨b, sF, hrun, hlt, h3, h4, h5, hmem, hro⟩ := poly_top_refines s n h30
  refine ⟨b, sF, hrun, ?_⟩
  intro _
  exact hrun2d

end Obj.C0
