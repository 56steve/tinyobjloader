import Obj.C.Proofs.ObjEmitFaceFanLoop
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_meta_scratch_store
    (s : State) (blk1029 : Block)
    (hm1029 : s.mem 1029 = some blk1029) (hl1029 : 4 ≤ blk1029.length)
    (hro : s.ro = false) :
    ExS Gen.prog s
      (.store (Ty.int IntTy.u32) (.const (.ptr 1029 0))
        (.cast IntTy.u32 (.const (.int IntTy.i32 3)))) .normal
      ⟨s.locals, s.mem.upd 1029 (splice blk1029 0 (encodeLE 4 3)), s.ro⟩ := by
    apply ExS.store (EvE.const (.ptr 1029 0))
      (EvE.cast (p := Gen.prog) (s := s) (t := IntTy.u32) (va := Val.int IntTy.i32 3)
        (v := Val.int IntTy.u32 3) (EvE.const (.int IntTy.i32 3))
        (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32,
          Nat.mod_eq_of_lt (by omega : 3 < 4294967296)]))
      hro
    rw [Obj.Core.store_int_cell _ 1029 0 3 IntTy.u32 _ hm1029 (by simpa [IntTy.u32, IntTy.bytes] using hl1029)]
    rfl

end Obj.C.Proofs
