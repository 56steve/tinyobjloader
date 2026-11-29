import Obj.C0.EarGuardCounterRun

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Canonical ear-loop guard: first execute the guard/relax counter chain,
then the `remaining > 3` branch. No new function ids are needed. -/

theorem ear_mem_guard_continue_canon (s : State) (rem over under g relax : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hgt : 3 < rem)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 1) sD ∧
      sD.locals 12 = s.locals 12 ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sG, hChain, hG72, hG77, hmemG, hroG, hlocG⟩ :=
    ear_guard_counter_run s g over under relax h60 h61 h62 h63 hover hunder hg32 hrl hro
  have h12G : sG.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_continue sG rem h12G hgt
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hChain hGuard
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]

theorem ear_mem_guard_exit_canon (s : State) (rem over under g relax : Nat)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem)) (hle : rem ≤ 3)
    (h60 : s.locals 60 = some (.int IntTy.u32 over))
    (h61 : s.locals 61 = some (.int IntTy.u32 under))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 relax))
    (hover : over = 0 ∨ over = 1) (hunder : under = 0 ∨ under = 1)
    (hg32 : g < 2 ^ 32) (hrl : relax ≤ 2) (hro : s.ro = false) :
    ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 2) sD ∧
      sD.locals 12 = s.locals 12 ∧
      (∀ r, r ≠ 30 → r ≠ 31 → r ≠ 32 → r ≠ 33 → r ≠ 34 → r ≠ 35 → r ≠ 36 → r ≠ 37 →
        r ≠ 50 → r ≠ 51 → sD.locals r = s.locals r) ∧
      sD.mem = s.mem ∧ sD.ro = s.ro := by
  obtain ⟨sG, hChain, hG72, hG77, hmemG, hroG, hlocG⟩ :=
    ear_guard_counter_run s g over under relax h60 h61 h62 h63 hover hunder hg32 hrl hro
  have h12G : sG.locals 12 = some (.int IntTy.u32 rem) := by
    rw [hlocG 12 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    exact h12
  obtain ⟨sD, hGuard, h12D, hlocD, hmemD, hroD⟩ :=
    ear_mem_guard_exit sG rem h12G hle
  refine ⟨sD, ?_, h12D.trans (h12G.trans h12.symm), ?_, ?_, ?_⟩
  · unfold earMemLoopFunc
    exact RunsCall.append_normal hChain hGuard
  · intro r h30 h31 h32 h33 h34 h35 h36 h37 h50 h51
    rw [hlocD.get r h50 h51]
    exact hlocG r h30 h31 h32 h33 h34 h35 h36 h37
  · rw [hmemD, hmemG]
  · rw [hroD, hroG]

end Obj.C0
