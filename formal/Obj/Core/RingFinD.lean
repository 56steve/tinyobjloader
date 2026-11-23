import Obj.Core.RingFin
import Obj.Core.TessBatchD
/-! # Finite ring cells, double precision -/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-- The `t`-th aligned 8-byte cell. -/
def cell8 (B : Block) (t : Nat) : Block := (B.drop (t * 8)).take 8

/-- The widened value of an f32 cell is a finite double. -/
def FinCell8 (c : Block) : Prop := isFiniteBits (decodeLE c) = true

/-- Every aligned f32 cell of `B` is finite. -/
def RingFinD (B : Block) : Prop := ∀ t, t * 8 + 8 ≤ B.length → FinCell8 (cell8 B t)

/-- Aligned cells of an aligned splice. -/
theorem cell8_splice (B bs : Block) (u w t : Nat) (h : 8 * u + bs.length ≤ B.length)
    (hw : bs.length = 8 * w) :
    cell8 (splice B (8 * u) bs) t = if u ≤ t ∧ t < u + w then cell8 bs (t - u) else cell8 B t := by
  unfold cell8
  split
  · rename_i ht
    rw [read_mid B (8 * u) bs h (t * 8) 8 (by omega) (by omega)]
    congr 2; omega
  · rename_i ht
    rcases Nat.lt_or_ge t u with h' | h'
    · exact read_prefix B (8 * u) bs h (t * 8) 8 (by omega)
    · exact read_suffix B (8 * u) bs h (t * 8) 8 (by omega)

theorem ringFinD_splice (B bs : Block) (u w : Nat) (h : 8 * u + bs.length ≤ B.length)
    (hw : bs.length = 8 * w) (hB : RingFinD B) (hbs : ∀ t, t < w → FinCell8 (cell8 bs t)) :
    RingFinD (splice B (8 * u) bs) := by
  intro t ht
  have hl : (splice B (8 * u) bs).length = B.length := splice_length _ _ _ h
  rw [cell8_splice B bs u w t h hw]
  split
  · rename_i h'; exact hbs _ (by omega)
  · exact hB t (by omega)

/-- The 12 gathered bytes of a valid corner are three finite point cells. -/
theorem gather_cells_fin_d (P : Block) (v : Nat) (hv : (3 * v) * 8 + 24 ≤ P.length) (hP : RingFinD P) :
    ∀ t, t < 3 → FinCell8 (cell8 ((P.drop ((3 * v) * 8)).take (3 * 8)) t) := by
  intro t ht
  have e : cell8 ((P.drop ((3 * v) * 8)).take (3 * 8)) t = cell8 P (3 * v + t) := by
    unfold cell8
    rw [List.drop_take, List.take_take, List.drop_drop]
    congr 2
    · omega
    · omega
  rw [e]; exact hP _ (by omega)

/-- `gather` keeps the ring finite when every corner is valid and the points are finite. -/
theorem ringFinD_gather (P R : Block) (cv : Nat → Nat) (hP : RingFinD P) :
    ∀ t, (∀ j, j < t → (3 * cv j) * 8 + 24 ≤ P.length) → 24 * t ≤ R.length → RingFinD R →
      RingFinD (spliceB R (gatherWd P cv t))
  | 0, _, _, hR => hR
  | t + 1, hv, hl, hR => by
    rw [gatherWd, spliceB_append]
    have ih := ringFinD_gather P R cv hP t (fun j hj => hv j (by omega)) (by omega) hR
    have hlen := spliceB_len R (gatherWd P cv t) (fun w hw => by
      have := gatherWd_bound P cv t (fun j hj => hv j (by omega)) w hw; omega)
    have hv' := hv t (by omega)
    have hbl : ((P.drop ((3 * cv t) * 8)).take (3 * 8)).length = 8 * 3 := by
      simp only [List.length_take, List.length_drop]; omega
    simp only [spliceB]
    have e : (3 * t) * 8 = 8 * (3 * t) := by omega
    rw [e]
    exact ringFinD_splice _ _ (3 * t) 3 (by rw [hbl, hlen]; omega) hbl ih
      (gather_cells_fin_d P (cv t) hv' hP)

end Obj.Core
