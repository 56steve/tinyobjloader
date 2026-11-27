import Obj.C.Proofs.ObjEmitFaceFailCall
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Reads `num_triangles` from the polygon result block 1024 at offset 8,
    immediately after the `tobj_tess_polygon_f` call in `emit_face_f`. -/
theorem emit_face_f_result_ntri_load
    (s : State) (blk : Block) (ntri : Nat)
    (hm : s.mem 1024 = some blk) (hlen : 12 ≤ blk.length)
    (hcell : (blk.drop 8).take 4 = encodeLE 4 ntri)
    (hntri : ntri < 4294967296) :
    EvE Gen.prog s (.load (Ty.int IntTy.u32) (.field (.const (.ptr 1024 0)) 8))
      (.int IntTy.u32 ntri) := by
  have href : EvE Gen.prog s (.field (.const (.ptr 1024 0)) 8) (.ptr 1024 8) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 8) (r := .ptr 1024 8)
      (EvE.const (.ptr 1024 0))
    simp [ptrAddN, hm]; omega
  apply EvE.load href
  have hc : Obj.Core.Cell blk 8 4 ntri := ⟨by omega, hcell, by omega⟩
  simpa using (Obj.Core.load_int_cell s.mem 1024 8 ntri IntTy.u32 blk hm hc)

end Obj.C.Proofs
