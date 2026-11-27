import Obj.C.Proofs.ObjEmitFaceWarnCall
open Obj.C Obj
namespace Obj.C.Proofs

/-! Initializes the fan-fallback loop counter (local 25) to zero. -/
theorem emit_face_f_set25_refines (s : State) :
    ∃ s', ExS Gen.prog s
      (.set 25 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal s' ∧ s'.locals 25 = some (.int ⟨32, false⟩ 0) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals = s.locals.upd 25 (.int ⟨32, false⟩ 0) := by
  have hv : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) := by
    apply EvE.cast (EvE.const (.int ⟨32, true⟩ 0))
    simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32]
  refine ⟨{ s with locals := s.locals.upd 25 (.int ⟨32, false⟩ 0) },
    ExS.set hv, ?_, rfl, rfl, rfl⟩
  simp [Locals.upd]

end Obj.C.Proofs
