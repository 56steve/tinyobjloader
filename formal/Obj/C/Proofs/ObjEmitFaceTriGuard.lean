import Obj.C.Proofs.ObjSmallHelpers
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_tri_guard
    (s : State) (b arity : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64,false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 128 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (harity : 3 < arity) (haritylt : arity < 4294967296) :
    EvE Gen.prog s
      (.cond (.land (.cast (⟨32,true⟩ : IntTy)
          (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112)))
        (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1)
          (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3)))))
        (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0)))
      (.int (⟨8,false⟩ : IntTy) 1) := by
  have htriE : EvE Gen.prog s (.cast (⟨32,true⟩ : IntTy)
      (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112))) (.int (⟨32,true⟩ : IntTy) 1) := by
    apply EvE.cast
    · apply EvE.load
      · exact EvE.field (p := Gen.prog) (s := s) (off := 112) (r := .ptr b 112) (EvE.var l0) (by simp [ptrAddN, hm]; omega)
      · have hc : Obj.Core.Cell bblk 112 1 1 := ⟨by omega, htri, by simp⟩
        simpa using (Obj.Core.load_int_cell s.mem b 112 1 (⟨8,false⟩ : IntTy) bblk hm hc)
    · simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  have hgt : EvE Gen.prog s (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1)
      (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3)))) (boolVal true) := by
    exact EvE.bin (EvE.var l1)
      (EvE.cast (p := Gen.prog) (s := s) (t := (⟨64,false⟩ : IntTy)) (va := Val.int (⟨32,false⟩ : IntTy) 3)
        (v := Val.int (⟨64,false⟩ : IntTy) 3) (EvE.const (.int (⟨32,false⟩ : IntTy) 3))
        (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, Nat.mod_eq_of_lt (by omega : 3 < 4294967296)]))
      (by simpa [evalBin, u64, IntTy.u64, harity] using (u64_gt_val arity 3))
  have hland : EvE Gen.prog s
      (.land (.cast (⟨32,true⟩ : IntTy) (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112)))
        (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1)
          (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3)))))
      (boolVal true) :=
    EvE.land_true htriE (by simp [truthy, boolVal]) hgt (by simp [truthy, boolVal])
  exact EvE.cond hland (bc := true) (by rfl) (EvE.const (.int (⟨8,false⟩ : IntTy) 1))

end Obj.C.Proofs
