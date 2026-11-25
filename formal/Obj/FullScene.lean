import Obj.LoaderSpec
import Obj.Core.Rec
import Obj.Core.GlueCells
/-!
# Full-scene loader specification (M0a)

`LoaderSpec` fixes the topology target.  This module adds the remaining
full-scene components (attributes, face metadata, lines, points, materials,
segments, warnings, skin weights) and a decoder from the verified `Rec` stream.

The decoder is deliberately a single left fold so its extension lemma is by
`List.foldl_append`; the topology projection is the next milestone (M0b).
-/
namespace Obj
open Obj.Core

/-
Record kinds of the verified core stream (`tobj_core_rec_kind`).
-/
namespace RecKind
def v : Nat := 1
def vt : Nat := 2
def vn : Nat := 3
def fc : Nat := 4
def f : Nat := 5
def lc : Nat := 6
def l : Nat := 7
def pc : Nat := 8
def seg : Nat := 9
def ev : Nat := 10
def w : Nat := 11
def jw : Nat := 12
def vw : Nat := 13

/-- Event sub-kinds. -/
def evMtllib : Nat := 1
def evUsemtl : Nat := 2
end RecKind

/-- One face's metadata after record decoding. -/
structure FaceMeta where
  arity : Nat
  posok : Nat
  mat : Int
  sg : Nat
  deriving DecidableEq, Repr

/-- Accumulator of the full-scene decoder.  Every list is in record order. -/
structure FullScene where
  /-- Vertex payload numbers (bit patterns of `d0..d7`), one entry per `v`. -/
  verts : List (List Nat)
  /-- `VF_*` flags of each vertex. -/
  vflags : List Nat
  /-- Texcoord payload numbers (`d0..d2`), one entry per `vt`. -/
  tex : List (List Nat)
  /-- Normal payload numbers (`d0..d2`), one entry per `vn`. -/
  norms : List (List Nat)
  /-- Face corners `(vertex, normal, texcoord)`, one entry per `fc`. -/
  corners : List (Nat × Nat × Nat)
  /-- Face metadata, one entry per `f`. -/
  faces : List FaceMeta
  /-- Polyline corners, grouped by their `l` end record. -/
  lines : List (List (Nat × Nat × Nat))
  /-- Point corners, one entry per `pc`. -/
  points : List (Nat × Nat × Nat)
  /-- `g`/`o` name slices `(offset, length)`. -/
  segments : List (Nat × Nat)
  /-- Material events `(kind, offset, length, line)`. -/
  events : List (Nat × Nat × Nat × Nat)
  /-- Warnings `(code, line)`. -/
  warnings : List (Nat × Nat)
  /-- Joint/weight records `(joint, weight bits)`. -/
  joints : List (Nat × Nat)
  /-- Vertex/skin-weight group records `(negative, vertex id, pair count)`. -/
  skins : List (Nat × Nat × Nat)
  /-- Ordered original record stream, retained for order-sensitive topology
      (shape boundaries, material changes and face/corner grouping). -/
  stream : List Rec
  deriving DecidableEq, Repr

def FullScene.empty : FullScene :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

/-- Decode one record into the accumulator.  All indices are the unsigned
    representations stored in the record, matching the C side. -/
def fsStep (fs : FullScene) (r : Rec) : FullScene :=
  let k := r.kind % 4294967296
  let fs' : FullScene := match k with
  | 1 => { fs with
      verts := fs.verts ++ [[r.d0, r.d1, r.d2, r.d3, r.d4, r.d5, r.d6, r.d7]],
      vflags := fs.vflags ++ [r.code % 4294967296] }
  | 2 => { fs with tex := fs.tex ++ [[r.d0, r.d1, r.d2]] }
  | 3 => { fs with norms := fs.norms ++ [[r.d0, r.d1, r.d2]] }
  | 4 => { fs with corners := fs.corners ++ [(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] }
  | 5 => { fs with faces := fs.faces ++ [{ arity := r.code % 4294967296, posok := if r.i0 % 4294967296 ≠ 0 then 1 else 0, mat := -1, sg := r.u1 % 4294967296 }] }
  | 6 => { fs with lines := fs.lines ++ [[(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)]] }
  | 7 => fs
  | 8 => { fs with points := fs.points ++ [(r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] }
  | 9 => { fs with segments := fs.segments ++ [(r.u0, r.u1)] }
  | 10 => { fs with events := fs.events ++ [(r.code % 4294967296, r.u0, r.u1, r.u2)] }
  | 11 => { fs with warnings := fs.warnings ++ [(r.code % 4294967296, r.u0)] }
  | 12 => { fs with joints := fs.joints ++ [(r.i0 % 4294967296, r.d1)] }
  | 13 => { fs with skins := fs.skins ++ [(r.code % 4294967296, r.u0, r.u1)] }
  | _ => fs
  { fs' with stream := fs.stream ++ [r] }

/-- Filtered face metadata, the pure counterpart of the decoded `faces`. -/
def faceMetas (rs : List Rec) : List FaceMeta := rs.filterMap fun r =>
  if r.kind % 4294967296 = RecKind.f then
    some { arity := r.code % 4294967296, posok := if r.i0 % 4294967296 ≠ 0 then 1 else 0, mat := -1, sg := r.u1 % 4294967296 }
  else none

/-- Filtered corner triples. -/
def cornerTriples (rs : List Rec) : List (Nat × Nat × Nat) := rs.filterMap fun r =>
  if r.kind % 4294967296 = RecKind.fc then
    some (r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)
  else none

/-- Decode a whole record stream.  `faces` and `corners` are computed by
    filtering the whole stream (so their projections are immediate); the other
    fields come from the fold. -/
def decodeFullScene (rs : List Rec) : FullScene :=
  let fs := rs.foldl fsStep FullScene.empty
  { fs with faces := faceMetas rs, corners := cornerTriples rs }

theorem decodeFullScene_faces (rs : List Rec) :
    (decodeFullScene rs).faces = faceMetas rs := by rfl
theorem decodeFullScene_corners (rs : List Rec) :
    (decodeFullScene rs).corners = cornerTriples rs := by rfl

/-- The decoded face arities and corner triples. -/
def FullScene.arities (fs : FullScene) : List Nat := fs.faces.map FaceMeta.arity
def FullScene.cornerList (fs : FullScene) : List Nat :=
  fs.corners.flatMap (fun c => [c.1, c.2.1, c.2.2])

/-- Errors of the C loader, mirrored in the specification.  `ok` is not an
    error; the rest correspond to the `tobj_result` codes the verified core
    can return. -/
inductive SceneErr where
  | parse
  | limit
  | invalidArg
  deriving DecidableEq, Repr

/-- Full loader specification over a record stream.  The record stream is the
    output of the verified `tobj_core_parse`; the entry point that composes it
    with the parser is the E2E capstone. -/
def loadObjSpecFull (rs : List Rec) (ok : Bool) : Except SceneErr FullScene :=
  if ok then .ok (decodeFullScene rs) else .error SceneErr.parse

theorem loadObjSpecFull_ok (rs : List Rec) :
    loadObjSpecFull rs true = .ok (decodeFullScene rs) := by rfl
theorem loadObjSpecFull_err (rs : List Rec) :
    loadObjSpecFull rs false = .error SceneErr.parse := by rfl



/-- Convert a 32-bit record index representation to the signed `Idx` field
    (`0xFFFFFFFF` means "absent", stored as `-1`). -/
def signed32 (x : Nat) : Int := if x < 2147483648 then (x : Int) else (x : Int) - 4294967296

def cornerToIdx (c : Nat × Nat × Nat) : Idx :=
  ⟨signed32 c.1, signed32 c.2.2, signed32 c.2.1⟩

/-- The decoded corner indices. -/
def FullScene.idxList (fs : FullScene) : List Idx := fs.corners.map cornerToIdx

theorem signed32_negone : signed32 (4294967295) = -1 := by
  simp [signed32]

theorem cornerToIdx_none : cornerToIdx (4294967295, 4294967295, 4294967295) = Idx.none := by
  simp [cornerToIdx, signed32_negone, Idx.none]

end Obj
