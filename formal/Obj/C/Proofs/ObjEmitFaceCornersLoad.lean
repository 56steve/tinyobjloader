import Obj.C.Proofs.ObjEmitFaceSetDoTri
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_corners_load_refines
    (s : State) (b cb : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some bblk) (hblen : 728 ≤ bblk.length)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (hcb : cb < 4294967295) :
    ∃ s', ExS Gen.prog s
      (.set 2 (.load .ptr (.field (.field (.var 0) 720) 0))) .normal s' ∧
      s'.locals 2 = some (.ptr cb 0) ∧ s'.locals = s.locals.upd 2 (.ptr cb 0) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hf720a : EvE Gen.prog s (.field (.var 0) 720) (.ptr b 720) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 720) (r := .ptr b 720) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hf720 : EvE Gen.prog s (.field (.field (.var 0) 720) 0) (.ptr b 720) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 720) hf720a
    simp [ptrAddN, hm]; omega
  have hload : EvE Gen.prog s (.load .ptr (.field (.field (.var 0) 720) 0)) (.ptr cb 0) := by
    apply EvE.load hf720
    have hc : Obj.Core.Cell bblk 720 8 (ptrPack (.ptr cb 0)) :=
      ⟨by omega, hcorners, by simp [ptrPack]; omega⟩
    simpa [Obj.Core.ptrUnpack_pack cb 0 (by omega)] using
      (Obj.Core.load_ptr_cell s.mem b 720 (.ptr cb 0) bblk hm hc)
  refine ⟨{ s with locals := s.locals.upd 2 (.ptr cb 0) }, ExS.set hload, ?_, ?_, ?_, ?_⟩
  · simp [Locals.upd]
  · rfl
  · rfl
  · rfl

end Obj.C.Proofs
