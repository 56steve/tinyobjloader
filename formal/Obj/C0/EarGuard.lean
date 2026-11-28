import Obj.C0.EarProgress

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

/-!
# run2d ear-clipping: guard/relax control outcome

The C loop advances `guard` on each non-clipping iteration; when
`guard > remaining` it raises `relax` (0 -> 1 -> 2) and resets `guard`, and at
level 2 forces a clip as a progress backstop. `guardOutcome` is the pure
control spec used by the FlatC wrapper; the lemmas below connect it to the
`Ear.step_*` progress invariants.
-/

def guardOutcome (rem guard relax : Nat) : Nat × Nat × Nat :=
  if guard + 1 ≤ rem then (guard + 1, relax, 0)
  else if relax < 2 then (0, relax + 1, 0)
  else (0, 0, 1)

theorem guardOutcome_noClip (rem guard relax : Nat) (hg : guard + 1 ≤ rem) :
    guardOutcome rem guard relax = (guard + 1, relax, 0) := by
  simp [guardOutcome, hg]

theorem guardOutcome_escalate (rem guard relax : Nat)
    (hg : ¬ guard + 1 ≤ rem) (hr : relax < 2) :
    guardOutcome rem guard relax = (0, relax + 1, 0) := by
  simp [guardOutcome, hg, hr]

theorem guardOutcome_backstop (rem guard relax : Nat)
    (hg : ¬ guard + 1 ≤ rem) (hrl : relax ≤ 2) (hr : ¬ relax < 2) :
    guardOutcome rem guard relax = (0, 0, 1) := by
  have hr2 : relax = 2 := by omega
  simp [guardOutcome, hg, hr2]

theorem guardOutcome_relax_le_two (rem guard relax : Nat) (hrl : relax ≤ 2) :
    (guardOutcome rem guard relax).2.1 ≤ 2 := by
  unfold guardOutcome
  by_cases hg : guard + 1 ≤ rem
  · simp [hg, hrl]
  · by_cases hr : relax < 2
    · simp [hg, hr]
      omega
    · simp [hg, hr]

end Obj.C0
