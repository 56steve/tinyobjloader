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

/-! Pure bit-level form used by the branch-free FlatC wrapper. -/
def guardBits (rem guard relax : Nat) : Nat × Nat × Nat :=
  let over := if guard + 1 > rem then 1 else 0
  let under := if relax < 2 then 1 else 0
  ((guard + 1) * (1 - over),
   ((relax + 1) * (over &&& under)) ||| (relax * (1 - over)),
   over &&& (1 - under))

theorem guardBits_eq_outcome (rem guard relax : Nat) (hrl : relax ≤ 2) :
    guardBits rem guard relax = guardOutcome rem guard relax := by
  dsimp [guardBits]
  unfold guardOutcome
  by_cases hg : guard + 1 ≤ rem
  · have hnlt : ¬ rem < guard + 1 := by omega
    simp [hg, hnlt]
  · have hlt : rem < guard + 1 := by omega
    by_cases hr : relax < 2
    · simp [hg, hlt, hr]
    · have hr2 : relax = 2 := by omega
      simp [hg, hlt, hr, hr2]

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
