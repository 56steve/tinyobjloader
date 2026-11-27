import Obj.C.Proofs.ObjEmitFaceSuffix
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_metadata_suffix_refines
    (s : State) (b : Nat) (blk : Block) (hblen : 496 ≤ blk.length)
    (hloop : ∃ sf, ExS Gen.prog s Gen.emit_face_f_loop3 .normal sf ∧
      sf.locals 0 = some (.ptr b 0) ∧ sf.mem b = some blk ∧ sf.ro = false) :
    ∃ sF, ExS Gen.prog s
      (.seq Gen.emit_face_f_loop3
        (.seq
          (.store (Ty.int ⟨8, false⟩) (.field (.var 0) 488)
            (.cond (.const (.int ⟨32, true⟩ 1))
              (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
          (.ret (some (.cond (.const (.int ⟨32, true⟩ 1))
            (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))))))
      (.ret (some (.int ⟨8, false⟩ 1))) sF := by
  obtain ⟨sf, hl, hl0, hm, hro⟩ := hloop
  obtain ⟨sF, hsuf⟩ := emit_face_f_success_suffix_refines sf b blk hl0 hm hblen hro
  exact ⟨sF, ExS.seq hl hsuf⟩

end Obj.C.Proofs
