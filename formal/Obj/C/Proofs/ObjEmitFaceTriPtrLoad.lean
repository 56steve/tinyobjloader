import Obj.C.Proofs.ObjEmitFaceResultLoad
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Loads the triangulated-index scratch pointer (`b->tri`) at builder
    offset 784, used as local 15 by the fan-fallback loop. -/
theorem emit_face_f_tri_ptr_load
    (s : State) (b tri : Nat) (blk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some blk) (hlen : 792 ≤ blk.length)
    (hcell : (blk.drop 784).take 8 = encodeLE 8 (ptrPack (.ptr tri 0)))
    (htri : tri < 4294967295) :
    EvE Gen.prog s (.load .ptr (.field (.field (.var 0) 784) 0)) (.ptr tri 0) := by
  have hf784 : EvE Gen.prog s (.field (.var 0) 784) (.ptr b 784) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 784) (r := .ptr b 784) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hf0 : EvE Gen.prog s (.field (.field (.var 0) 784) 0) (.ptr b 784) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 784) hf784
    simp [ptrAddN, hm]; omega
  apply EvE.load hf0
  have hc : Obj.Core.Cell blk 784 8 (ptrPack (.ptr tri 0)) :=
    ⟨by omega, hcell, by simp [ptrPack]; omega⟩
  simpa [Obj.Core.ptrUnpack_pack tri 0 (by omega)] using
    (Obj.Core.load_ptr_cell s.mem b 784 (.ptr tri 0) blk hm hc)

end Obj.C.Proofs
