import Obj.C.Proofs.ObjEmitFaceProjPtrLoad
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Loads the ring-buffer pointer (`b->ring2d.data`) at builder offset 752,
    used as local 17 by the ring-position fill loop. -/
theorem emit_face_f_ring_ptr_load
    (s : State) (b rp : Nat) (blk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some blk) (hlen : 760 ≤ blk.length)
    (hcell : (blk.drop 752).take 8 = encodeLE 8 (ptrPack (.ptr rp 0)))
    (hrp : rp < 4294967295) :
    EvE Gen.prog s (.load .ptr (.field (.field (.var 0) 752) 0)) (.ptr rp 0) := by
  have hf752 : EvE Gen.prog s (.field (.var 0) 752) (.ptr b 752) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 752) (r := .ptr b 752) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hf0 : EvE Gen.prog s (.field (.field (.var 0) 752) 0) (.ptr b 752) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 752) hf752
    simp [ptrAddN, hm]; omega
  apply EvE.load hf0
  have hc : Obj.Core.Cell blk 752 8 (ptrPack (.ptr rp 0)) :=
    ⟨by omega, hcell, by simp [ptrPack]; omega⟩
  simpa [Obj.Core.ptrUnpack_pack rp 0 (by omega)] using
    (Obj.Core.load_ptr_cell s.mem b 752 (.ptr rp 0) blk hm hc)

end Obj.C.Proofs
