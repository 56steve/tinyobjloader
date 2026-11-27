import Obj.C.Proofs.ObjEmitFaceSet25
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_final_ret_refines (s : State) :
    ExS Gen.prog s
      (.ret (some (.cond (.const (.int ⟨32, true⟩ 1))
        (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))))
      (.ret (some (.int ⟨8, false⟩ 1))) s := by
  apply ExS.ret
  exact EvE.cond (EvE.const (.int ⟨32, true⟩ 1)) (bc := true) (by simp [truthy])
    (EvE.const (.int ⟨8, false⟩ 1))

end Obj.C.Proofs
