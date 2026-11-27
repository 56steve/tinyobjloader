import Obj.C.Proofs.ObjEmitFaceResultLoad
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_result_ntri_set_refines
    (s : State) (blk : Block) (ntri : Nat)
    (hm : s.mem 1024 = some blk) (hlen : 12 ≤ blk.length)
    (hcell : (blk.drop 8).take 4 = encodeLE 4 ntri)
    (hntri : ntri < 4294967296) :
    ∃ s', ExS Gen.prog s
      (.set 13 (.load (Ty.int IntTy.u32) (.field (.const (.ptr 1024 0)) 8)))
      .normal s' ∧ s'.locals 13 = some (.int IntTy.u32 ntri) ∧
      s'.locals = s.locals.upd 13 (.int IntTy.u32 ntri) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hload := emit_face_f_result_ntri_load s blk ntri hm hlen hcell hntri
  refine ⟨{ s with locals := s.locals.upd 13 (.int IntTy.u32 ntri) },
    ExS.set hload, ?_, ?_, rfl, rfl⟩
  · simp [Locals.upd]
  · rfl

end Obj.C.Proofs
