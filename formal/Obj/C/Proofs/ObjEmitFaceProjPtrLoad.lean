import Obj.C.Proofs.ObjEmitFaceTriPtrLoad
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Loads the projected-point scratch pointer (`b->proj2d.data`) at builder
    offset 120, used as local 18 by the ring-position fill loop. -/
theorem emit_face_f_proj_ptr_load
    (s : State) (b vsrc : Nat) (blk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some blk) (hlen : 128 ≤ blk.length)
    (hcell : (blk.drop 120).take 8 = encodeLE 8 (ptrPack (.ptr vsrc 0)))
    (hvsrc : vsrc < 4294967295) :
    EvE Gen.prog s (.load .ptr (.field (.field (.var 0) 120) 0)) (.ptr vsrc 0) := by
  have hf120 : EvE Gen.prog s (.field (.var 0) 120) (.ptr b 120) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 120) (r := .ptr b 120) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hf0 : EvE Gen.prog s (.field (.field (.var 0) 120) 0) (.ptr b 120) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 120) hf120
    simp [ptrAddN, hm]; omega
  apply EvE.load hf0
  have hc : Obj.Core.Cell blk 120 8 (ptrPack (.ptr vsrc 0)) :=
    ⟨by omega, hcell, by simp [ptrPack]; omega⟩
  simpa [Obj.Core.ptrUnpack_pack vsrc 0 (by omega)] using
    (Obj.Core.load_ptr_cell s.mem b 120 (.ptr vsrc 0) blk hm hc)

end Obj.C.Proofs
