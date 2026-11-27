import Obj.C.Proofs.ObjEmitFaceHasPrims
import Obj.C.Proofs.ObjEmitFaceFinalRet
open Obj.C Obj
namespace Obj.C.Proofs

/-! The common success suffix of `emit_face_f`: record a primitive and
    return true. -/
theorem emit_face_f_success_suffix_refines
    (s : State) (b : Nat) (blk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some blk) (hblen : 496 ≤ blk.length)
    (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s
      (.seq
        (.store (Ty.int ⟨8, false⟩) (.field (.var 0) 488)
          (.cond (.const (.int ⟨32, true⟩ 1))
            (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
        (.ret (some (.cond (.const (.int ⟨32, true⟩ 1))
          (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))))
      (.ret (some (.int ⟨8, false⟩ 1))) sF := by
  obtain ⟨s1, hstore, _⟩ := emit_face_f_cur_has_prims_store s b blk l0 hm hblen hro
  exact ⟨s1, ExS.seq hstore (emit_face_f_final_ret_refines s1)⟩

end Obj.C.Proofs
