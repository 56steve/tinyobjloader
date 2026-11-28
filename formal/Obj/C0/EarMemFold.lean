import Obj.C0.EarMemGuard

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

/-!
# Abstract fold of the memory-bearing ear loop

The induction depends only on three ingredients: the guard, a body step that
decreases `remaining`, and the finish block. The concrete ingredients are the
already-proved `ear_mem_guard_*`, `ear_mem_body_step` and
`ear_mem_finish_step`. Keeping the induction abstract avoids carrying the
large memory-hypothesis context through every recursive call.
-/

theorem ear_mem_fold
    (m : Nat) (s : State) (rem : Nat) (hkm : m + 3 = rem)
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (hguard : ∀ (st : State) (r : Nat),
      st.locals 12 = some (.int IntTy.u32 r) → 3 < r →
      ∃ stD, RunsCall earMemLoopProg st (earMemLoopFunc.block 0) (.jump 1) stD ∧
        stD.locals 12 = st.locals 12)
    (hbody : ∀ (stD : State) (r : Nat),
      stD.locals 12 = some (.int IntTy.u32 r) → 3 < r →
      ∃ stB, RunsCall earMemLoopProg stD (earMemLoopFunc.block 1) (.jump 0) stB ∧
        stB.locals 12 = some (.int IntTy.u32 (r - 1)))
    (hexit : ∀ (st : State) (r : Nat),
      st.locals 12 = some (.int IntTy.u32 r) → r ≤ 3 →
      ∃ stD, RunsCall earMemLoopProg st (earMemLoopFunc.block 0) (.jump 2) stD)
    (hfinish : ∀ (stD : State),
      ∃ sF, BlockRunsCall earMemLoopProg stD earMemLoopFunc 2 (.ret none) sF) :
    ∃ sF, BlockRunsCall earMemLoopProg s earMemLoopFunc 0 (.ret none) sF := by
  induction m generalizing s rem with
  | zero =>
      have hrem : rem = 3 := by omega
      obtain ⟨sD, hG⟩ := hexit s rem h12 (by omega)
      obtain ⟨sF, hF⟩ := hfinish sD
      exact ⟨sF, BlockRunsCall.jump hG hF⟩
  | succ m ih =>
      have hgt : 3 < rem := by omega
      obtain ⟨sD, hG, hloc⟩ := hguard s rem h12 hgt
      obtain ⟨sB, hBody, hlocB⟩ := hbody sD rem (by rw [hloc]; exact h12) hgt
      have hkm' : m + 3 = rem - 1 := by omega
      obtain ⟨sF, hTail⟩ := ih sB (rem - 1) hkm' hlocB
      exact ⟨sF, BlockRunsCall.jump hG
        (BlockRunsCall.jump hBody hTail)⟩

end Obj.C0
