import Obj.C.Proofs.ObjEmitFaceCapGuard
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Expression-form `b_fail_f` call used by the `emit_face_f` failure branches;
    the function-body execution is supplied by its own refinement. -/
theorem emit_face_f_fail_call_refines
    (s : State) (b e : Nat) (v : Val)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int IntTy.u32 e))
    (hbody : ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.b_fail_f.params [.ptr b 0, .int IntTy.u32 e], s.mem, s.ro⟩
      Gen.b_fail_f.body (.ret (some v)) sf) :
    EvE Gen.prog s (.callW Gen.fid_b_fail_f [.var 0, .var 1]) v := by
  obtain ⟨sf, hsf⟩ := hbody
  exact EvE.callW (p := Gen.prog) (s := s)
    (hargs := EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l1) EvArgs.nil))
    (hf := rfl) (hlen := by simp [Gen.b_fail_f]) (by simpa using hsf)

end Obj.C.Proofs
