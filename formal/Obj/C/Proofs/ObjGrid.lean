import Mathlib.Tactic
/-!
# Nearest point of a binary64 grid

Small standalone module: the kernel-normalization cost of `Rat` absolute values
with a symbolic `2^E` is kept in one small file, and every theorem application
uses explicit arguments (metavariable inference here is what caused the
previous timeouts).
-/
namespace Obj.C.Proofs

/-- If a point of the `2^E` grid is within half a grid step of `s`, it is a
    nearest grid point to `s`: no other grid point is closer. -/
theorem grid_min (m n : Nat) (E : Int) (s : Rat)
    (hm : |(m:Rat) * (2:Rat)^E - s| ≤ (2:Rat)^E / 2) :
    |(m:Rat) * (2:Rat)^E - s| ≤ |(n:Rat) * (2:Rat)^E - s| := by
  by_cases hmn : m = n
  · subst n; rfl
  · have hE : (0:Rat) < (2:Rat)^E := zpow_pos (by norm_num) E
    let A : Rat := (m:Rat) * (2:Rat)^E
    let B : Rat := (n:Rat) * (2:Rat)^E
    have hmnR : (1:Rat) ≤ |(m:Rat) - (n:Rat)| := by
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hs : (m:Rat) + 1 ≤ (n:Rat) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hs : (n:Rat) + 1 ≤ (m:Rat) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hsep : (2:Rat)^E ≤ |A - B| := by
      dsimp [A, B]
      rw [← sub_mul, abs_mul, abs_of_pos hE]
      nlinarith
    have htri : |A - B| ≤ |A - s| + |B - s| := by
      have h := abs_sub_le A s B
      rwa [abs_sub_comm s B] at h
    dsimp [A, B] at htri ⊢
    linarith

end Obj.C.Proofs
