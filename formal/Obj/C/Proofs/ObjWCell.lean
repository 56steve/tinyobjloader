import Obj.C.Semantics
import Obj.C.Splice
namespace Obj.C.Proofs
open Obj.C Obj

/-- The `w` block's cell 0 holds the pointer `(pb, po)` (`w->p2d`); the tail is arbitrary. -/
def WCell (m : Mem) (wb pb po : Nat) : Prop :=
  ∃ t, m wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ t)

theorem splice_prefix8 (blk bs : Block) (o : Nat) (h8 : 8 ≤ o) (hlen : 8 ≤ blk.length) :
    (splice blk o bs).take 8 = blk.take 8 := by
  unfold splice
  have hl : 8 ≤ (blk.take o).length := by simp [List.length_take]; omega
  rw [List.append_assoc, List.take_append_of_le_length hl, List.take_take]
  congr 1
  omega

theorem splice2_prefix8 (blk a b : Block) (o1 o2 : Nat) (h1 : 8 ≤ o1) (h2 : 8 ≤ o2)
    (h : 8 ≤ blk.length) (hl : o1 + a.length ≤ blk.length) :
    (splice (splice blk o1 a) o2 b).take 8 = blk.take 8 := by
  rw [splice_prefix8 _ _ _ h2 (by rw [splice_length _ _ _ hl]; exact h),
    splice_prefix8 _ _ _ h1 h]

/-- One memory step that rewrites only block `pb`, at offsets that keep the first 8 bytes
    (needed only when `w` and the p2d buffer share a block). -/
theorem WCell_step {m m' : Mem} {wb pb po : Nat} {Y X : Block}
    (hw : WCell m wb pb po) (hal : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po))
    (hfr : ∀ b, b ≠ pb → m' b = m b) (hY : m pb = some Y) (hX : m' pb = some X)
    (hpre : 8 ≤ po → X.take 8 = Y.take 8) : WCell m' wb pb po := by
  obtain ⟨t, ht⟩ := hw
  rcases hal with hne | ⟨heq, h8⟩
  · exact ⟨t, by rw [hfr wb hne]; exact ht⟩
  · subst heq
    have hYe : Y = encodeLE 8 (ptrPack (.ptr wb po)) ++ t := by
      rw [hY] at ht; exact Option.some.inj ht
    have hcell : (encodeLE 8 (ptrPack (.ptr wb po)) ++ t).take 8
        = encodeLE 8 (ptrPack (.ptr wb po)) := by
      rw [List.take_left' (by simp)]
    refine ⟨X.drop 8, ?_⟩
    rw [hX]
    congr 1
    have h1 := hpre h8
    rw [hYe, hcell] at h1
    rw [← h1]
    exact (List.take_append_drop 8 X).symm

end Obj.C.Proofs
