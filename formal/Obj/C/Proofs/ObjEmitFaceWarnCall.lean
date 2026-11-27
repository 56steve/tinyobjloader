import Obj.C.Proofs.ObjEmitFacePolygonCall
open Obj.C Obj
namespace Obj.C.Proofs

/-! Diagnostic-only warning call (`b_warn_f`) in `emit_face_f`.  The call does
    not affect the triangulation result; its body execution is supplied as a
    hypothesis. -/
theorem emit_face_f_warn_call_refines
    (s : State) (b off : Nat)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hbody : ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.b_warn_f.params [.ptr b 0, .ptr 4096 off], s.mem, s.ro⟩
      Gen.b_warn_f.body .normal sf) :
    ∃ sf, ExS Gen.prog s
      (.call none Gen.fid_b_warn_f [.var 0, .const (.ptr 4096 off)]) .normal sf := by
  obtain ⟨sf0, hb⟩ := hbody
  let sf : State := ⟨s.locals, sf0.mem, s.ro⟩
  have hcall : ExS Gen.prog s
      (.call none Gen.fid_b_warn_f [.var 0, .const (.ptr 4096 off)]) .normal sf := by
    apply ExS.call (p := Gen.prog) (s := s)
      (args := [.var 0, .const (.ptr 4096 off)])
      (vs := [.ptr b 0, .ptr 4096 off]) (f := Gen.fid_b_warn_f)
      (fn := Gen.b_warn_f) (o := .normal) (s' := sf0)
    · exact EvArgs.cons (EvE.var l0)
        (EvArgs.cons (EvE.const (.ptr 4096 off)) EvArgs.nil)
    · rfl
    · simp [Gen.b_warn_f]
    · simpa [sf] using hb
    · exact Or.inl rfl
  exact ⟨sf, hcall⟩

end Obj.C.Proofs
