import Obj.Mesh
import Obj.EmitFace
import Obj.Polygon
import Obj.Records
import Obj.Mtl
import Obj.RecordBridge
import Obj.FlatC
import Obj.CFull
import Obj.CCall
import Obj.Alloc
import Obj.Extras
import Obj.CExec

/-!
# Kernel-checked regression examples for the efficient rewrite

These are intentionally small. They exercise the parser, the pure
`emit_face_f` branches, the polygon status contract, and the inductive C0
`Runs` relation without importing a generated AST.
-/
namespace Obj

open Obj.C0

def tessFan : List Idx → List Tri := fun cs => fanTris cs.length

/-- A concrete `v`/`f` parse: three vertices, one triangle. -/
example :
    (parseObj tessFan [] false (kw "v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n")).map
      (fun s => (s.fv, s.idx.map Idx.v)) = [([3], [0, 1, 2])] := by
  decide

/-- Relative negative indices count back from the current vertex count. -/
example :
    (parseObj tessFan [] false (kw "v 0 0 0\nv 1 0 0\nv 0 1 0\nf -3 -2 -1\n")).map
      (fun s => s.idx.map Idx.v) = [[0, 1, 2]] := by
  decide

/-- CRLF input has the same topology as LF input. -/
example :
    (parseObj tessFan [] false (kw "v 0 0 0\r\nv 1 0 0\r\nv 0 1 0\r\nf 1 2 3\r\n")).map
      (fun s => (s.fv, s.idx.map Idx.v)) = [([3], [0, 1, 2])] := by
  decide

/-- A UTF-8 BOM is stripped before line/token parsing. -/
example :
    (parseObj tessFan [] false
      ([239, 187, 191] ++ kw "v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n")).map
        (fun s => (s.fv, s.idx.map Idx.v)) = [([3], [0, 1, 2])] := by
  decide

/-- Non-triangulated face emission copies the corners and writes one metadata row. -/
example :
    (emitFaceF [⟨0, -1, -1⟩, ⟨1, -1, -1⟩, ⟨2, -1, -1⟩] 3 false [] (-1) 0).m_idx.map
      Idx.v = [0, 1, 2] := by
  decide

/-- A valid quad triangulation emits two faces and six indices. -/
example :
    let p := emitFaceTri [⟨0, -1, -1⟩, ⟨1, -1, -1⟩, ⟨2, -1, -1⟩, ⟨3, -1, -1⟩]
      [(0, 1, 2), (0, 2, 3)] (-1) 0
    (p.m_fv, p.m_idx.length) = ([3, 3], 6) := by
  decide

/-- Invalid polygon arity is rejected. -/
example : (tessPolygon 2 true true []).status = .invalid := by
  decide

/-- Line and point directives resolve through the same corner parser. -/
example :
    let e := parseObjExtras (kw "v 0 0 0\nv 1 0 0\nv 0 1 0\nl 1 2 3\np -1\n")
    (e.lines.map (fun cs => cs.map Idx.v), e.points.map Idx.v) =
      ([[0, 1, 2]], [2]) := by
  decide

/-- CRLF and BOM do not change the extras topology. -/
example :
    let e := parseObjExtras ([239, 187, 191] ++ kw "v 0 0 0\r\nv 1 0 0\r\np 1\r\n")
    e.points.map Idx.v = [0] := by
  decide

/-- The executable C0 interpreter returns through a constant return. -/
example :
    let s : State := { locals := fun _ => none, mem := fun _ => none }
    let s1 : State := { s with locals := s.locals.upd 0 (.int IntTy.u32 3) }
    runList 3 #[] s [.const 0 (.int IntTy.u32 3), .ret (some 0)] =
      .ok (.ret (some (.int IntTy.u32 3)), s1) := by
  rfl

/-- A true branch becomes an explicit jump outcome. -/
example :
    let s : State := { locals := fun _ => none, mem := fun _ => none }
    let s1 : State := { s with locals := s.locals.upd 0 (.int IntTy.u32 1) }
    runList 3 #[] s [.const 0 (.int IntTy.u32 1), .branch 0 7 8, .ret none] =
      .ok (.jump 7, s1) := by
  rfl

/-- Allocator failure is the C `TOBJ_TESS_OOM` result, not a Lean failure. -/
example : (tessPolygon 4 true false []).status = .oom := by
  decide

/-- Successful polygon output keeps the `n - 2` contract. -/
example :
    let r := tessPolygon 4 true true [(0, 1, 2), (0, 2, 3)]
    (r.status, r.numTriangles, r.indices.length) = (.ok, 2, 6) := by
  decide

/-- Record stream decoding keeps one vertex and one face/corner record. -/
example :
    let v : Rec := { (default : Rec) with kind := 1, d0 := 1, d1 := 2, d2 := 3 }
    let fc : Rec := { (default : Rec) with kind := 4, i0 := 0, i1 := 1, i2 := 2 }
    let f : Rec := { (default : Rec) with kind := 5, code := 3, i0 := 1, u1 := 7 }
    let fs := decodeFullScene [v, fc, f]
    (fs.verts.length, fs.corners, fs.faces.map (fun m => (m.arity, m.posok, m.sg))) =
      (1, [(0, 1, 2)], [(3, 1, 7)]) := by
  decide

/-- The full-scene loader specification is the decoder on a successful parse. -/
example :
    loadObjSpecFull [] true = .ok (decodeFullScene []) := by
  rfl

/-- MTL grouping: `newmtl` starts a material; later params attach to it. -/
example :
    (parseMtlBytes (kw "newmtl a\nKd 1 0 0\nnewmtl b\nNs 5\n")).map
      (fun m => (m.name, m.params.length)) = [(kw "a", 1), (kw "b", 1)] := by
  decide

/-- Parsed corners feed the full-scene record decoder. -/
example :
    let s : Shape := ⟨[], [⟨0, -1, -1⟩, ⟨1, -1, -1⟩, ⟨2, -1, -1⟩], [3], [-1], [0]⟩
    (decodeFullScene (shapeRecords s)).corners =
      [(0, 4294967295, 4294967295),
       (1, 4294967295, 4294967295),
       (2, 4294967295, 4294967295)] := by
  decide

/-- Line and point directives resolve through the same corner parser. -/
example :
    let e := parseObjExtras (kw "v 0 0 0\nv 1 0 0\nv 0 1 0\nl 1 2 3\np -1\n")
    (e.lines.map (fun cs => cs.map Idx.v), e.points.map Idx.v) =
      ([[0, 1, 2]], [2]) := by
  decide

/-- CRLF and BOM do not change the extras topology. -/
example :
    let e := parseObjExtras ([239, 187, 191] ++ kw "v 0 0 0\r\nv 1 0 0\r\np 1\r\n")
    e.points.map Idx.v = [0] := by
  decide

/-- The executable C0 interpreter returns through a constant return. -/
example :
    let s : State := { locals := fun _ => none, mem := fun _ => none }
    let s1 : State := { s with locals := s.locals.upd 0 (.int IntTy.u32 3) }
    runList 3 #[] s [.const 0 (.int IntTy.u32 3), .ret (some 0)] =
      .ok (.ret (some (.int IntTy.u32 3)), s1) := by
  rfl

/-- A true branch becomes an explicit jump outcome. -/
example :
    let s : State := { locals := fun _ => none, mem := fun _ => none }
    let s1 : State := { s with locals := s.locals.upd 0 (.int IntTy.u32 1) }
    runList 3 #[] s [.const 0 (.int IntTy.u32 1), .branch 0 7 8, .ret none] =
      .ok (.jump 7, s1) := by
  rfl

/-- Allocator failure for an insufficient caller output buffer is C OOM. -/
example :
    let a : Allocator := ⟨fun _ => none, fun _ => ()⟩
    (tessPolygonAlloc 4 true [(0, 1, 2), (0, 2, 3)] 0 6 0 12 false a).result.status =
      .oom := by
  decide

/-- Caller-provided output and scratch buffers avoid allocation. -/
example :
    let a : Allocator := ⟨fun _ => none, fun _ => ()⟩
    (tessPolygonAlloc 4 true [(0, 1, 2), (0, 2, 3)] 6 6 12 12 false a) |>.outAlloc =
      false := by
  decide

/-- Call argument registers are read positionally. -/
example :
    readArgs (fun i => if i = 0 then some (.int IntTy.u32 5) else none) #[0] =
      some #[.int IntTy.u32 5] := by
  decide

/-- Call frames bind parameter registers to positional arguments. -/
example :
    frameLocals #[0, 2] #[.int IntTy.u32 5, .int IntTy.u32 7] 2 =
      some (.int IntTy.u32 7) := by
  decide

/-- A tiny FlatC block executes by two `Step`s; no generated AST is unfolded. -/
def testProg : Prog := #[]
def testStart : State :=
  { locals := fun _ => none, mem := fun _ => none, ro := false }
def testInstrs : List Instr :=
  [.const 0 (.int IntTy.u32 7), .ret (some 0)]

theorem testProg_runs :
    Runs testProg testStart testInstrs
      (.ret (some (.int IntTy.u32 7)))
      { testStart with locals := testStart.locals.upd 0 (.int IntTy.u32 7) } := by
  apply Runs.step (Step.const)
  apply Runs.stop
  · apply Step.retSome
    simp [Locals.upd]
  · simp


/-- Typed 64-bit load from a little-endian cell. -/
example :
    let m : Mem := fun b => if b = 0 then some (encodeLE 8 42) else none
    Memory.load m (.int IntTy.u64) (.ptr 0 0) = .ok (.int IntTy.u64 42) := by
  decide

/-- Integer addition at a fixed width. -/
example :
    Memory.evalBin .add (some IntTy.u32) (.int IntTy.u32 7) (.int IntTy.u32 5) =
      .ok (.int IntTy.u32 12) := by
  decide

/-- A typed load step preserves locals and memory. -/
example :
    let m : Mem := fun b => if b = 0 then some (encodeLE 8 9) else none
    let s : State := { locals := fun i => if i = 1 then some (.ptr 0 0) else none, mem := m }
    StepF #[] s (.load 2 (.int IntTy.u64) 1) .normal
      { s with locals := s.locals.upd 2 (.int IntTy.u64 9) } := by
  apply StepF.load (pv := .ptr 0 0) (v := .int IntTy.u64 9)
  · simp
  · decide


/-- Branch/jump block execution: `const 7; if (r0) goto 1 else 2; block1 return r0`. -/
theorem branchProg_runs :
    let fn : Func :=
      { params := #[0], entry := 0,
        blocks := #[ #[.const 0 (.int IntTy.u32 7), .branch 0 1 2],
                     #[.ret (some 0)],
                     #[.ret none] ] }
    let p : Prog := #[fn]
    let s0 : State := { locals := fun _ => none, mem := fun _ => none }
    let s1 : State := { s0 with locals := s0.locals.upd 0 (.int IntTy.u32 7) }
    BlockRuns p s0 fn 0 (.ret (some (.int IntTy.u32 7))) s1 := by
  dsimp only
  let fn : Func :=
    { params := #[0], entry := 0,
      blocks := #[ #[.const 0 (.int IntTy.u32 7), .branch 0 1 2],
                   #[.ret (some 0)],
                   #[.ret none] ] }
  let p : Prog := #[fn]
  let s0 : State := { locals := fun _ => none, mem := fun _ => none }
  let s1 : State := { s0 with locals := s0.locals.upd 0 (.int IntTy.u32 7) }
  have h0 : RunsF p s0 (fn.block 0) (.jump 1) s1 := by
    apply RunsF.step (StepF.const)
    apply RunsF.stop
    · exact StepF.branch (v := .int IntTy.u32 7) (b := true)
        (by simp [Locals.upd])
        (by simp [Memory.truthy])
    · simp
  have h1 : RunsF p s1 (fn.block 1) (.ret (some (.int IntTy.u32 7))) s1 := by
    apply RunsF.stop
    · exact StepF.retSome (by simp [s1, Locals.upd])
    · simp
  exact BlockRuns.jump h0 (BlockRuns.ret h1)

end Obj
