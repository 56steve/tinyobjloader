import Obj.FullScene
import Obj.Core.Glue
/-!
# Projection: flat tessellator-input arrays from the decoded full scene

The refined flat loader writes three arrays derived from the record stream by
`gRun` (corners, arities, position-ok flags) and one by `pRun` (point
coordinates).  This module shows that these arrays are pure functions of the
decoded `FullScene`, so the loader's observable output is a projection of
`loadObjSpecFull`.
-/
namespace Obj.Core
open Obj.C

/-- Pair each element with its zero-based index. -/
def indexed {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, a :: as => (i, a) :: indexed (i + 1) as

theorem indexed_append_singleton {α : Type} (l : List α) (a : α) (i : Nat) :
    indexed i (l ++ [a]) = indexed i l ++ [(i + l.length, a)] := by
  induction l generalizing i with
  | nil => simp [indexed]
  | cons b bs ih => simpa [indexed, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (i + 1)

/-- The `GS` state predicted from a decoded full scene. -/
def fsGS (fs : FullScene) : GS :=
  { ic := fs.corners.length
    jf := fs.faces.length
    cw := (indexed 0 fs.corners).flatMap (fun ic =>
      [((3 * ic.1 + 0) * 4, encodeLE 4 ic.2.1),
       ((3 * ic.1 + 1) * 4, encodeLE 4 ic.2.2.1),
       ((3 * ic.1 + 2) * 4, encodeLE 4 ic.2.2.2)])
    aw := (indexed 0 fs.faces).map (fun jf => (jf.1 * 4, encodeLE 4 jf.2.arity))
    pw := (indexed 0 fs.faces).map (fun jf => (jf.1, encodeLE 1 jf.2.posok)) }

theorem faceMetas_append (rs : List Rec) (r : Rec) :
    faceMetas (rs ++ [r]) =
      faceMetas rs ++ (if r.kind % 4294967296 = RecKind.f then
        [{ arity := r.code % 4294967296, posok := if r.i0 % 4294967296 ≠ 0 then 1 else 0,
           mat := -1, sg := r.u1 % 4294967296 }] else []) := by
  simp [faceMetas, List.filterMap_append]
  by_cases h : r.kind % 4294967296 = RecKind.f <;> simp [h]

theorem cornerTriples_append (rs : List Rec) (r : Rec) :
    cornerTriples (rs ++ [r]) =
      cornerTriples rs ++ (if r.kind % 4294967296 = RecKind.fc then
        [(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] else []) := by
  simp [cornerTriples, List.filterMap_append]
  by_cases h : r.kind % 4294967296 = RecKind.fc <;> simp [h]

theorem decodeFullScene_faces_append (rs : List Rec) (r : Rec) :
    (decodeFullScene (rs ++ [r])).faces =
      (decodeFullScene rs).faces ++ (if r.kind % 4294967296 = RecKind.f then
        [{ arity := r.code % 4294967296, posok := if r.i0 % 4294967296 ≠ 0 then 1 else 0,
           mat := -1, sg := r.u1 % 4294967296 }] else []) := by
  simp [decodeFullScene, faceMetas_append]

theorem decodeFullScene_corners_append (rs : List Rec) (r : Rec) :
    (decodeFullScene (rs ++ [r])).corners =
      (decodeFullScene rs).corners ++ (if r.kind % 4294967296 = RecKind.fc then
        [(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] else []) := by
  simp [decodeFullScene, cornerTriples_append]

theorem fsGS_append (rs : List Rec) (r : Rec) :
    fsGS (decodeFullScene (rs ++ [r])) = gStep (fsGS (decodeFullScene rs)) r := by
  simp only [fsGS, gStep, decodeFullScene_faces_append, decodeFullScene_corners_append,
    indexed_append_singleton, List.length_append, List.length_singleton]
  by_cases hz : r.i0 % 4294967296 = 0 <;>
  by_cases hf5 : r.kind % 4294967296 = 5 <;>
  by_cases hc4 : r.kind % 4294967296 = 4 <;>
    simp [RecKind.f, RecKind.fc, hf5, hc4, hz, indexed_append_singleton,
      List.flatMap_append, List.map_append]

theorem gRun_eq_fsGS (rs : List Rec) : gRun rs = fsGS (decodeFullScene rs) := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih => rw [gRun_snoc, ih, fsGS_append]

/-- The point array predicted from a decoded full scene, for word width `W`
    and element encoding `enc`. -/
def fsPts (W : Nat) (enc : Nat → Block) (fs : FullScene) : Nat × List (Nat × Block) :=
  (fs.verts.length, (indexed 0 fs.verts).flatMap (fun iv =>
    [((3 * iv.1 + 0) * W, enc (iv.2.getD 0 0 % 18446744073709551616)),
     ((3 * iv.1 + 1) * W, enc (iv.2.getD 1 0 % 18446744073709551616)),
     ((3 * iv.1 + 2) * W, enc (iv.2.getD 2 0 % 18446744073709551616))]))

set_option maxHeartbeats 1600000 in
theorem fsStep_verts (fs : FullScene) (r : Rec) :
    (fsStep fs r).verts = fs.verts ++ (if r.kind % 4294967296 = 1 then
      [[r.d0, r.d1, r.d2, r.d3, r.d4, r.d5, r.d6, r.d7]] else []) := by
  by_cases h1 : r.kind % 4294967296 = 1 <;>
  by_cases h2 : r.kind % 4294967296 = 2 <;>
  by_cases h3 : r.kind % 4294967296 = 3 <;>
  by_cases h4 : r.kind % 4294967296 = 4 <;>
  by_cases h5 : r.kind % 4294967296 = 5 <;>
  by_cases h6 : r.kind % 4294967296 = 6 <;>
  by_cases h7 : r.kind % 4294967296 = 7 <;>
  by_cases h8 : r.kind % 4294967296 = 8 <;>
  by_cases h9 : r.kind % 4294967296 = 9 <;>
  by_cases h10 : r.kind % 4294967296 = 10 <;>
  by_cases h11 : r.kind % 4294967296 = 11 <;>
  by_cases h12 : r.kind % 4294967296 = 12 <;>
  by_cases h13 : r.kind % 4294967296 = 13 <;>
  simp [fsStep, *]

theorem decodeFullScene_verts_append (rs : List Rec) (r : Rec) :
    (decodeFullScene (rs ++ [r])).verts =
      (decodeFullScene rs).verts ++ (if r.kind % 4294967296 = RecKind.v then
        [[r.d0, r.d1, r.d2, r.d3, r.d4, r.d5, r.d6, r.d7]] else []) := by
  simp [decodeFullScene, List.foldl_append, fsStep_verts, RecKind.v] <;> rfl

theorem fsPts_append (W : Nat) (enc : Nat → Block) (rs : List Rec) (r : Rec) :
    fsPts W enc (decodeFullScene (rs ++ [r])) = pStep W enc (fsPts W enc (decodeFullScene rs)) r := by
  simp only [fsPts, pStep, decodeFullScene_verts_append, indexed_append_singleton,
    List.length_append, List.length_singleton]
  by_cases hv : r.kind % 4294967296 = 1 <;>
    simp [RecKind.v, hv, indexed_append_singleton, List.flatMap_append]

theorem pRun_eq_fsPts (W : Nat) (enc : Nat → Block) (rs : List Rec) :
    pRun W enc rs = fsPts W enc (decodeFullScene rs) := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih => rw [pRun_snoc, ih, fsPts_append]

end Obj.Core
