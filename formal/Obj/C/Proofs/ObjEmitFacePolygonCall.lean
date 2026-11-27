import Obj.Core.PolygonCallerFull
import Obj.C.Logic
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `tobj_tess_polygon_f` call site of `emit_face_f`.  The returned status
    is discarded by the statement call; the caller reads it back from the
    result block.  The polygon-body refinement itself is supplied by the
    polygon capstone. -/
theorem emit_face_f_polygon_call_refines
    (s : State) (st : Nat)
    (hpoly : ∃ sp, ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_polygon_f.params [.ptr 1023 0, .ptr 1024 0], s.mem, s.ro⟩
      Gen.tobj_tess_polygon_f.body (.ret (some (.int u32 st))) sp) :
    ∃ sf, ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_polygon_f [.const (.ptr 1023 0), .const (.ptr 1024 0)])
      .normal sf := by
  obtain ⟨sp, hbody⟩ := hpoly
  let sf : State := { s with mem := sp.mem }
  have hcall : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_polygon_f [.const (.ptr 1023 0), .const (.ptr 1024 0)])
      .normal sf := by
    apply ExS.call_ignore (p := Gen.prog) (s := s)
      (args := [.const (.ptr 1023 0), .const (.ptr 1024 0)])
      (vs := [.ptr 1023 0, .ptr 1024 0]) (f := Gen.fid_tobj_tess_polygon_f)
      (fn := Gen.tobj_tess_polygon_f) (v := .int u32 st) (s' := sp)
    · exact EvArgs.cons (EvE.const (.ptr 1023 0))
        (EvArgs.cons (EvE.const (.ptr 1024 0)) EvArgs.nil)
    · rfl
    · rfl
    · simpa [sf]
  exact ⟨sf, hcall⟩

end Obj.C.Proofs
