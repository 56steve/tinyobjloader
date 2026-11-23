import Obj.C.Splice
import Obj.C.Lemmas
import Obj.Tess
/-! Output-cell predicate shared by the d/f projection and run2d proofs. -/
namespace Obj.C.Proofs
open Obj.C Obj

/-- The output cells: slots `oo + 12i` hold the triple `ts[i]`. -/
def OutCells (blk : Block) (oo : Nat) (ts : List Tri) : Prop :=
  ∀ i, i < ts.length →
    (blk.drop (oo + 12 * i)).take 4 = encodeLE 4 (ts.getD i (0, 0, 0)).1 ∧
    (blk.drop (oo + 12 * i + 4)).take 4 = encodeLE 4 (ts.getD i (0, 0, 0)).2.1 ∧
    (blk.drop (oo + 12 * i + 8)).take 4 = encodeLE 4 (ts.getD i (0, 0, 0)).2.2

/-- The three nested cell splices of one triangle are one splice of the triple. -/
theorem triple_splice (blk : Block) (o a b c : Nat) (h : o + 12 ≤ blk.length) :
    splice (splice (splice blk o (encodeLE 4 a)) (o + 4) (encodeLE 4 b)) (o + 8) (encodeLE 4 c)
      = splice blk o (encodeLE 4 a ++ encodeLE 4 b ++ encodeLE 4 c) := by
  have ha : (encodeLE 4 a).length = 4 := encodeLE_length 4 a
  have hb : (encodeLE 4 b).length = 4 := encodeLE_length 4 b
  have hc : (encodeLE 4 c).length = 4 := encodeLE_length 4 c
  have hin : splice (splice blk o (encodeLE 4 a)) (o + (encodeLE 4 a).length) (encodeLE 4 b)
      = splice blk o (encodeLE 4 a ++ encodeLE 4 b) :=
    splice_append blk o (encodeLE 4 a) (encodeLE 4 b) (by rw [ha, hb]; omega)
  rw [show o + 4 = o + (encodeLE 4 a).length from by rw [ha], hin]
  rw [show o + 8 = o + (encodeLE 4 a ++ encodeLE 4 b).length from by
    rw [List.length_append, ha, hb]]
  rw [splice_append blk o (encodeLE 4 a ++ encodeLE 4 b) (encodeLE 4 c) (by
    rw [List.length_append, ha, hb, hc]; omega)]

/-- Reading inside the written range of a `splice`. -/
theorem splice_inside_at (blk : Block) (o : Nat) (bs : Block)
    (h : o + bs.length ≤ blk.length) (c : Nat) (hc : c + 4 ≤ bs.length) :
    List.take 4 (List.drop (o + c) (splice blk o bs)) = List.take 4 (List.drop c bs) := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
  by_cases hj : j < 4
  · rw [if_pos hj, if_pos hj, splice_getElem? blk o bs h]
    rw [if_neg (by omega : ¬ o + c + j < o), if_pos (by omega : o + c + j < o + bs.length)]
    rw [show o + c + j - o = c + j from by omega]

  · rw [if_neg hj, if_neg hj]

/-- Appending one written triple. -/
theorem OutCells_append (blk : Block) (oo : Nat) (ts : List Tri) (t : Tri)
    (h : OutCells blk oo ts) (hb : oo + 12 * ts.length + 12 ≤ blk.length) :
    OutCells
      (splice (splice (splice blk (oo + 12 * ts.length) (encodeLE 4 t.1))
        (oo + 12 * ts.length + 4) (encodeLE 4 t.2.1))
        (oo + 12 * ts.length + 8) (encodeLE 4 t.2.2)) oo (ts ++ [t]) := by
  intro i hi
  have hlen : (ts ++ [t]).length = ts.length + 1 := List.length_append ..
  rw [triple_splice blk (oo + 12 * ts.length) t.1 t.2.1 t.2.2 (by omega)]
  have hget : (ts ++ [t]).getD i (0, 0, 0)
      = if i < ts.length then ts.getD i (0, 0, 0) else t := by
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt : i < ts.length
    · rw [if_pos hlt, List.getElem?_append_left hlt, List.getD_eq_getElem?_getD]
    · have hieq : i = ts.length := by omega
      rw [if_neg hlt, hieq, List.getElem?_append_right (Nat.le_refl _)]
      simp
  have hbs : (encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2).length = 12 := by
    rw [List.length_append, List.length_append, encodeLE_length, encodeLE_length, encodeLE_length]
  have hO : (oo + 12 * ts.length) + (encodeLE 4 t.1 ++ encodeLE 4 t.2.1
      ++ encodeLE 4 t.2.2).length ≤ blk.length := by rw [hbs]; omega
  rw [hget]
  by_cases hlt : i < ts.length
  · rw [if_pos hlt]
    obtain ⟨h0, h1, h2⟩ := h i hlt
    have hpre : ∀ c, c ≤ 8 → oo + 12 * i + c + 4 ≤ oo + 12 * ts.length := by
      intro c hc
      have h12 : 12 * i + 12 ≤ 12 * ts.length := by
        have h := Nat.mul_le_mul_left 12 (show i + 1 ≤ ts.length by omega)
        simpa [Nat.mul_add, Nat.mul_one] using h
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [read_prefix blk (oo + 12 * ts.length)
        (encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2) hO (oo + 12 * i) 4 (hpre 0 (by omega))]
      exact h0
    · rw [read_prefix blk (oo + 12 * ts.length)
        (encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2) hO (oo + 12 * i + 4) 4 (hpre 4 (by omega))]
      exact h1
    · rw [read_prefix blk (oo + 12 * ts.length)
        (encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2) hO (oo + 12 * i + 8) 4 (hpre 8 (by omega))]
      exact h2
  · have hieq : i = ts.length := by omega
    rw [if_neg hlt, hieq]
    have h1 : List.take 4 (List.drop (oo + 12 * ts.length)
        (splice blk (oo + 12 * ts.length)
          (encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2)))
        = List.take 4 (encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2) :=
      splice_inside_at blk (oo + 12 * ts.length) _ hO 0 (by rw [hbs]; omega)
    have hassoc : encodeLE 4 t.1 ++ encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2
        = encodeLE 4 t.1 ++ (encodeLE 4 t.2.1 ++ encodeLE 4 t.2.2) := by rw [List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, hassoc, List.take_left' (encodeLE_length 4 t.1)]
    · rw [splice_inside_at blk (oo + 12 * ts.length) _ hO 4 (by rw [hbs]; omega), hassoc,
        List.drop_left' (encodeLE_length 4 t.1), List.take_left' (encodeLE_length 4 t.2.1)]
    · rw [splice_inside_at blk (oo + 12 * ts.length) _ hO 8 (by rw [hbs]; omega), hassoc,
        show (8 : Nat) = 4 + 4 from by decide]
      rw [← List.drop_drop]
      rw [List.drop_left' (encodeLE_length 4 t.1), List.drop_left' (encodeLE_length 4 t.2.1),
        List.take_of_length_le (by simp [encodeLE_length])]

end Obj.C.Proofs
