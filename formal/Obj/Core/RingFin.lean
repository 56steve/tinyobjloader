import Obj.Core.TessBatch
import Obj.C.Proofs.ObjIsFinite
/-!
# Finite ring cells

The polygon core's refinement theorem needs every f32 cell of the ring block
to be a finite float (its `hfinAll`), including cells past the current face.
`RingFin` states that; `gather` preserves it when the point cells are finite.
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-- The `t`-th aligned 4-byte cell. -/
def cell4 (B : Block) (t : Nat) : Block := (B.drop (t * 4)).take 4

/-- The widened value of an f32 cell is a finite double. -/
def FinCell (c : Block) : Prop := isFiniteBits (F32.toF64 (decodeLE c)) = true

/-- Every aligned f32 cell of `B` is finite. -/
def RingFin (B : Block) : Prop := ∀ t, t * 4 + 4 ≤ B.length → FinCell (cell4 B t)

theorem read_mid (blk : Block) (o : Nat) (bs : Block) (h : o + bs.length ≤ blk.length)
    (j n : Nat) (hj1 : o ≤ j) (hj2 : j + n ≤ o + bs.length) :
    List.take n ((splice blk o bs).drop j) = List.take n (bs.drop (j - o)) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, splice_getElem? _ _ _ h, if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi, if_neg hi]

/-- Aligned cells of an aligned splice. -/
theorem cell4_splice (B bs : Block) (u w t : Nat) (h : 4 * u + bs.length ≤ B.length)
    (hw : bs.length = 4 * w) :
    cell4 (splice B (4 * u) bs) t = if u ≤ t ∧ t < u + w then cell4 bs (t - u) else cell4 B t := by
  unfold cell4
  split
  · rename_i ht
    rw [read_mid B (4 * u) bs h (t * 4) 4 (by omega) (by omega)]
    congr 2; omega
  · rename_i ht
    rcases Nat.lt_or_ge t u with h' | h'
    · exact read_prefix B (4 * u) bs h (t * 4) 4 (by omega)
    · exact read_suffix B (4 * u) bs h (t * 4) 4 (by omega)

theorem ringFin_splice (B bs : Block) (u w : Nat) (h : 4 * u + bs.length ≤ B.length)
    (hw : bs.length = 4 * w) (hB : RingFin B) (hbs : ∀ t, t < w → FinCell (cell4 bs t)) :
    RingFin (splice B (4 * u) bs) := by
  intro t ht
  have hl : (splice B (4 * u) bs).length = B.length := splice_length _ _ _ h
  rw [cell4_splice B bs u w t h hw]
  split
  · rename_i h'; exact hbs _ (by omega)
  · exact hB t (by omega)

/-- The 12 gathered bytes of a valid corner are three finite point cells. -/
theorem gather_cells_fin (P : Block) (v : Nat) (hv : (3 * v) * 4 + 12 ≤ P.length) (hP : RingFin P) :
    ∀ t, t < 3 → FinCell (cell4 ((P.drop ((3 * v) * 4)).take (3 * 4)) t) := by
  intro t ht
  have e : cell4 ((P.drop ((3 * v) * 4)).take (3 * 4)) t = cell4 P (3 * v + t) := by
    unfold cell4
    rw [List.drop_take, List.take_take, List.drop_drop]
    congr 2
    · omega
    · omega
  rw [e]; exact hP _ (by omega)

/-- `gather` keeps the ring finite when every corner is valid and the points are finite. -/
theorem ringFin_gather (P R : Block) (cv : Nat → Nat) (hP : RingFin P) :
    ∀ t, (∀ j, j < t → (3 * cv j) * 4 + 12 ≤ P.length) → 12 * t ≤ R.length → RingFin R →
      RingFin (spliceB R (gatherW P cv t))
  | 0, _, _, hR => hR
  | t + 1, hv, hl, hR => by
    rw [gatherW, spliceB_append]
    have ih := ringFin_gather P R cv hP t (fun j hj => hv j (by omega)) (by omega) hR
    have hlen := spliceB_len R (gatherW P cv t) (fun w hw => by
      have := gatherW_bound P cv t (fun j hj => hv j (by omega)) w hw; omega)
    have hv' := hv t (by omega)
    have hbl : ((P.drop ((3 * cv t) * 4)).take (3 * 4)).length = 4 * 3 := by
      simp only [List.length_take, List.length_drop]; omega
    simp only [spliceB]
    have e : (3 * t) * 4 = 4 * (3 * t) := by omega
    rw [e]
    exact ringFin_splice _ _ (3 * t) 3 (by rw [hbl, hlen]; omega) hbl ih
      (gather_cells_fin P (cv t) hv' hP)

end Obj.Core
