import Obj.C.Proofs.ObjEmitFaceTriGuard
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_set_do_tri_refines
    (s : State) (b arity : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 128 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (harity : 3 < arity) (haritylt : arity < 4294967296) :
    ∃ s', ExS Gen.prog s
      (.set 3 (.cond (.land (.cast (⟨32, true⟩ : IntTy)
          (.load (Ty.int (⟨8, false⟩ : IntTy)) (.field (.var 0) 112)))
        (.bin .gt (some (⟨64, false⟩ : IntTy)) (.var 1)
          (.cast (⟨64, false⟩ : IntTy) (.const (.int (⟨32, false⟩ : IntTy) 3)))))
        (.const (.int (⟨8, false⟩ : IntTy) 1)) (.const (.int (⟨8, false⟩ : IntTy) 0))))
      .normal s' ∧ s'.locals 3 = some (.int (⟨8, false⟩ : IntTy) 1) ∧
      s'.locals = s.locals.upd 3 (.int (⟨8, false⟩ : IntTy) 1) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hguard := emit_face_f_tri_guard s b arity bblk l0 l1 hm hblen htri harity haritylt
  refine ⟨{ s with locals := s.locals.upd 3 (.int (⟨8, false⟩ : IntTy) 1) },
    ExS.set hguard, ?_, ?_, ?_, ?_⟩
  · simp [Locals.upd]
  · rfl
  · rfl
  · rfl

end Obj.C.Proofs
