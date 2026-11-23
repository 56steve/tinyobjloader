import Obj.C.Proofs.ObjTessProject
namespace Obj.C.Proofs
open Obj.C Obj

/-- The common shape of `ipBlock` and `fbBlock`: write point `t` as two `f64` cells at `po + 16 t`. -/
def stepBlock (oblk : Block) (po : Nat) (v : Nat → Nat × Nat) : Nat → Block
  | 0 => oblk
  | t + 1 =>
    splice (splice (stepBlock oblk po v t) (po + 16 * t) (encodeLE 8 (v t).1))
      (po + 16 * t + 8) (encodeLE 8 (v t).2)

theorem ipBlock_eq_step (oblk : Block) (po : Nat) (g : Nat → Nat) (c u v : Nat × Nat × Nat)
    (t : Nat) :
    ipBlock oblk po g c u v t = stepBlock oblk po
      (fun k => projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    show splice (splice (ipBlock oblk po g c u v k) _ _) _ _ = splice (splice (stepBlock _ _ _ k) _ _) _ _
    rw [ih]

theorem fbBlock_eq_step (oblk : Block) (po d : Nat) (g : Nat → Nat) (c : Nat × Nat × Nat)
    (t : Nat) :
    fbBlock oblk po d g c t = stepBlock oblk po (fun k => fallbackStep d g k c) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    show splice (splice (fbBlock oblk po d g c k) _ _) _ _ = splice (splice (stepBlock _ _ _ k) _ _) _ _
    rw [ih]

theorem stepBlock_length (oblk : Block) (po : Nat) (v : Nat → Nat × Nat) (n t : Nat)
    (h : po + 16 * n + 16 ≤ oblk.length) (ht : t ≤ n) :
    (stepBlock oblk po v t).length = oblk.length := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have ihk := ih (by omega)
    show (splice (splice (stepBlock oblk po v k) (po + 16 * k) (encodeLE 8 (v k).1))
      (po + 16 * k + 8) (encodeLE 8 (v k).2)).length = oblk.length
    have hl1 : (splice (stepBlock oblk po v k) (po + 16 * k) (encodeLE 8 (v k).1)).length
        = oblk.length := by
      rw [splice_length _ _ _ (by rw [ihk, encodeLE_length]; omega), ihk]
    rw [splice_length _ _ _ (by rw [hl1, encodeLE_length]; omega), hl1]

/-- Cell `i` of the written block holds point `i`'s two coordinates. -/
theorem stepBlock_cell (oblk : Block) (po : Nat) (v : Nat → Nat × Nat) (n : Nat)
    (h : po + 16 * n + 16 ≤ oblk.length) (i : Nat) (hi : i < n) :
    ((stepBlock oblk po v n).drop (po + 16 * i)).take 8 = encodeLE 8 (v i).1 ∧
    ((stepBlock oblk po v n).drop (po + 16 * i + 8)).take 8 = encodeLE 8 (v i).2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlk : (stepBlock oblk po v k).length = oblk.length := stepBlock_length oblk po v k k (by omega) (Nat.le_refl k)
    have hl1 : (splice (stepBlock oblk po v k) (po + 16 * k) (encodeLE 8 (v k).1)).length = oblk.length := by
      rw [splice_length _ _ _ (by rw [hlk, encodeLE_length]; omega), hlk]
    show ((splice (splice (stepBlock oblk po v k) (po + 16 * k) (encodeLE 8 (v k).1))
        (po + 16 * k + 8) (encodeLE 8 (v k).2)).drop (po + 16 * i)).take 8 = encodeLE 8 (v i).1 ∧
      ((splice (splice (stepBlock oblk po v k) (po + 16 * k) (encodeLE 8 (v k).1))
        (po + 16 * k + 8) (encodeLE 8 (v k).2)).drop (po + 16 * i + 8)).take 8 = encodeLE 8 (v i).2
    have hs1 : po + 16 * k + (encodeLE 8 (v k).1).length ≤ (stepBlock oblk po v k).length := by
      rw [hlk, encodeLE_length]; omega
    have hs2 : po + 16 * k + 8 + (encodeLE 8 (v k).2).length
        ≤ (splice (stepBlock oblk po v k) (po + 16 * k) (encodeLE 8 (v k).1)).length := by
      rw [hl1, encodeLE_length]; omega
    by_cases hik : i = k
    · subst hik
      refine ⟨?_, ?_⟩
      · rw [read_prefix _ _ _ hs2 _ _ (by omega)]
        have := splice_inside (stepBlock oblk po v i) (po + 16 * i) (encodeLE 8 (v i).1) hs1
        rwa [encodeLE_length] at this
      · have := splice_inside (splice (stepBlock oblk po v i) (po + 16 * i) (encodeLE 8 (v i).1))
          (po + 16 * i + 8) (encodeLE 8 (v i).2) hs2
        rwa [encodeLE_length] at this
    · have hik' : i < k := by omega
      have hih := ih (by omega) hik'
      refine ⟨?_, ?_⟩
      · rw [read_prefix _ _ _ hs2 _ _ (by omega), read_prefix _ _ _ hs1 _ _ (by omega)]
        exact hih.1
      · rw [read_prefix _ _ _ hs2 _ _ (by omega), read_prefix _ _ _ hs1 _ _ (by omega)]
        exact hih.2

/-- The in-plane basis vectors of `tobj_tess_project_d`. -/
def projU (n1 n2 n3 : Nat) : Nat × Nat × Nat :=
  crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))
def projV (n1 n2 n3 : Nat) : Nat × Nat × Nat :=
  crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))

/-- The dropped axis of the fallback (bounding-box) projection. -/
def projDrop (g : Nat → Nat) (n : Nat) : Nat :=
  drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2
      (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)
    (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
      (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)
    (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
      (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)
    (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)
      (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))

/-- The projected 2D point `i` (in-plane if `B`, else the bounding-box fallback). -/
def projPt (g : Nat → Nat) (n1 n2 n3 n : Nat) (B : Bool) (i : Nat) : Nat × Nat :=
  if B then projXY g i (g 0) (g 1) (g 2) (projU n1 n2 n3).1 (projU n1 n2 n3).2.1 (projU n1 n2 n3).2.2
      (projV n1 n2 n3).1 (projV n1 n2 n3).2.1 (projV n1 n2 n3).2.2
  else fallbackStep (projDrop g n) g i (g 0, g 1, g 2)

/-- The p2d block written by `tobj_tess_project_d`, as `proj_call_d_exs` states it. -/
def projBlock (blk : Block) (po : Nat) (g : Nat → Nat) (n1 n2 n3 n : Nat) (B : Bool) : Block :=
  if B then ipBlock blk po g (g 0, g 1, g 2) (projU n1 n2 n3) (projV n1 n2 n3) n
  else fbBlock blk po (projDrop g n) g (g 0, g 1, g 2) n

theorem projBlock_eq_step (blk : Block) (po : Nat) (g : Nat → Nat) (n1 n2 n3 n : Nat) (B : Bool) :
    projBlock blk po g n1 n2 n3 n B = stepBlock blk po (projPt g n1 n2 n3 n B) n := by
  cases B
  · simp only [projBlock, projPt, Bool.false_eq_true, if_false]
    exact fbBlock_eq_step blk po _ g _ n
  · simp only [projBlock, projPt, if_true]
    exact ipBlock_eq_step blk po g _ _ _ n

theorem projBlock_length (blk : Block) (po : Nat) (g : Nat → Nat) (n1 n2 n3 n : Nat) (B : Bool)
    (h : po + 16 * n + 16 ≤ blk.length) :
    (projBlock blk po g n1 n2 n3 n B).length = blk.length := by
  rw [projBlock_eq_step]
  exact stepBlock_length blk po _ n n h (Nat.le_refl n)

theorem projBlock_cell (blk : Block) (po : Nat) (g : Nat → Nat) (n1 n2 n3 n : Nat) (B : Bool)
    (h : po + 16 * n + 16 ≤ blk.length) (i : Nat) (hi : i < n) :
    ((projBlock blk po g n1 n2 n3 n B).drop (po + 16 * i)).take 8
        = encodeLE 8 (projPt g n1 n2 n3 n B i).1 ∧
    ((projBlock blk po g n1 n2 n3 n B).drop (po + 16 * i + 8)).take 8
        = encodeLE 8 (projPt g n1 n2 n3 n B i).2 := by
  rw [projBlock_eq_step]
  exact stepBlock_cell blk po _ n h i hi

end Obj.C.Proofs
