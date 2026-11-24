import Obj.Core.FullSceneProjection
import Obj.LoaderSpec
/-!
# Topology projection of a decoded full scene

A `FullScene` carries the raw per-face metadata and the flat corner stream.
`toShape` regroups the corners by face arity and builds the `Shape` topology
that the loader specification compares (without group splitting or material
name resolution, which need the original byte offsets).  The non-triangulated
projection is proved to retain exactly the decoded arities, material ids,
smoothing groups and corner indices.
-/
namespace Obj
open Obj.Core

/-- Split a flat corner stream into faces using their arities. -/
def splitCorners : List Nat → List Idx → List (List Idx)
  | [], _ => []
  | n :: ns, xs => xs.take n :: splitCorners ns (xs.drop n)

theorem splitCorners_length (as : List Nat) (xs : List Idx) :
    (splitCorners as xs).length = as.length := by
  induction as generalizing xs with
  | nil => rfl
  | cons n ns ih => simp [splitCorners, ih]

theorem splitCorners_map_length (as : List Nat) (xs : List Idx) (h : as.sum ≤ xs.length) :
    (splitCorners as xs).map List.length = as := by
  induction as generalizing xs with
  | nil => rfl
  | cons n ns ih =>
      have hn : n ≤ xs.length := by simp only [List.sum_cons] at h; omega
      have hd : ns.sum ≤ (xs.drop n).length := by
        simp only [List.sum_cons, List.length_drop] at h ⊢
        omega
      simp only [splitCorners, List.map_cons, List.length_take, Nat.min_eq_left hn, ih _ hd]

theorem splitCorners_flatten (as : List Nat) (xs : List Idx) (h : xs.length = as.sum) :
    (splitCorners as xs).flatten = xs := by
  induction as generalizing xs with
  | nil =>
      have hx : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      simp [hx, splitCorners]
  | cons n ns ih =>
      have hn : n ≤ xs.length := by simp only [List.length_cons, List.sum_cons] at h; omega
      simp only [splitCorners, List.flatten_cons]
      have hd : (xs.drop n).length = ns.sum := by
        simp only [List.length_drop, List.sum_cons] at h ⊢
        omega
      rw [ih (xs.drop n) hd]
      rw [List.take_append_drop]

/-- The topology of a decoded full scene.  Material/group names are not resolved
    here (they live in the byte slices of `FullScene.segments/events`). -/
def FullScene.toShape (fs : FullScene) (triangulate : Bool) : Shape :=
  let cs := splitCorners fs.arities fs.idxList
  let faces := if triangulate then
      cs.map (fun c => if 3 < c.length then (fanTris c.length).flatMap (fun t => triFace c t) else c)
    else cs
  { name := []
    idx := faces.flatten
    fv := faces.map List.length
    mid := fs.faces.map FaceMeta.mat
    sg := fs.faces.map FaceMeta.sg }

theorem FullScene.toShape_mid (fs : FullScene) (t : Bool) :
    (fs.toShape t).mid = fs.faces.map FaceMeta.mat := by rfl

theorem FullScene.toShape_sg (fs : FullScene) (t : Bool) :
    (fs.toShape t).sg = fs.faces.map FaceMeta.sg := by rfl

theorem FullScene.toShape_fv_raw (fs : FullScene) (h : fs.arities.sum ≤ fs.idxList.length) :
    (fs.toShape false).fv = fs.arities := by
  simp [FullScene.toShape, splitCorners_map_length _ _ h]

theorem FullScene.toShape_idx_raw (fs : FullScene)
    (h : fs.idxList.length = fs.arities.sum) :
    (fs.toShape false).idx = fs.idxList := by
  simp [FullScene.toShape]
  exact splitCorners_flatten fs.arities fs.idxList h

end Obj
