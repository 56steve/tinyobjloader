import Obj.C.Proofs.ObjEmitFaceCoreChecked
import Obj.C.Proofs.ObjEmitFaceMetadataSuffix
open Obj.C Obj
namespace Obj.C.Proofs

def emitFaceSuccessSuffix : Stmt :=
  .seq
    (.store (Ty.int ⟨8, false⟩) (.field (.var 0) 488)
      (.cond (.const (.int ⟨32, true⟩ 1))
        (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
    (.ret (some (.cond (.const (.int ⟨32, true⟩ 1))
      (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))))

theorem emit_face_f_core_to_suffix_refines
    (s : State) (b : Nat) (blk : Block) (hblen : 496 ≤ blk.length)
    (coreChecked : Stmt)
    (hcore : ∃ sf, ExS Gen.prog s coreChecked .normal sf ∧
      sf.locals 0 = some (.ptr b 0) ∧ sf.mem b = some blk ∧ sf.ro = false)
    (hmeta : ∀ sf : State, sf.locals 0 = some (.ptr b 0) →
      sf.mem b = some blk → sf.ro = false →
      ∃ sM, ExS Gen.prog sf Gen.emit_face_f_loop3 .normal sM ∧
        sM.locals 0 = some (.ptr b 0) ∧ sM.mem b = some blk ∧ sM.ro = false) :
    ∃ sF, ExS Gen.prog s
      (.seq coreChecked (.seq Gen.emit_face_f_loop3 emitFaceSuccessSuffix))
      (.ret (some (.int ⟨8, false⟩ 1))) sF := by
  obtain ⟨sf, hc, hl0, hm, hro⟩ := hcore
  obtain ⟨sM, hmloop, hl0M, hmM, hroM⟩ := hmeta sf hl0 hm hro
  obtain ⟨sF, hsuf⟩ := emit_face_f_success_suffix_refines sM b blk hl0M hmM hblen hroM
  refine ⟨sF, ?_⟩
  simpa [emitFaceSuccessSuffix] using ExS.seq hc (ExS.seq hmloop hsuf)

end Obj.C.Proofs
