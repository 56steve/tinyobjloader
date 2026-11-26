import Obj.C.Proofs.ObjBnCmp
import Obj.C.Proofs.ObjAccessors
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The vertex-validation loop of `emit_face_f`: invalid first corner. -/
theorem emit_face_f_loop0_invalid_first
    (s : State) (cb arity numv vi : Nat) (cblk : Block)
    (l1 : s.locals 1 = some (.int (⟨64,false⟩ : IntTy) arity))
    (l2 : s.locals 2 = some (.ptr cb 0))
    (l9 : s.locals 9 = some (.int (⟨64,false⟩ : IntTy) numv))
    (l10 : s.locals 10 = some (.int (⟨8,false⟩ : IntTy) 1))
    (l11 : s.locals 11 = some (.int (⟨64,false⟩ : IntTy) 0))
    (hm : s.mem cb = some cblk) (hcb : cblk.length ≥ 12)
    (hcell : (cblk.drop 0).take 4 = encodeLE 4 vi)
    (hvi : vi < 4294967296) (hviPos : vi < 2147483648) (hvi_ge : numv ≤ vi) (hnumv : numv < 4294967296)
    (harity : 0 < arity) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f_loop0 .normal s' ∧
      s'.locals 10 = some (.int (⟨8,false⟩ : IntTy) 0) := by
  let s1 : State := { s with locals := s.locals.upd 12 (.int (⟨32,true⟩ : IntTy) vi) }
  have hk : EvE Gen.prog s (.bin .lt (some (⟨64,false⟩ : IntTy)) (.var 11) (.var 1)) (boolVal true) := by
    exact EvE.bin (EvE.var (p := Gen.prog) (s := s) (i := 11) (v := .int (⟨64,false⟩ : IntTy) 0) l11)
      (EvE.var (p := Gen.prog) (s := s) (i := 1) (v := .int (⟨64,false⟩ : IntTy) arity) l1)
      (by simpa [evalBin, u64, IntTy.u64, harity] using (u64_lt_val 0 arity))
  have hidx : EvE Gen.prog s (.index (.var 2) (.var 11) 12) (.ptr cb 0) := by
    apply EvE.index (EvE.var l2) (EvE.var l11)
    simp [ptrAddN, hm, hcb]
  have hfield : EvE Gen.prog s (.field (.index (.var 2) (.var 11) 12) 0) (.ptr cb 0) :=
    EvE.field hidx (by simp [ptrAddN, hm, hcb])
  have hload : EvE Gen.prog s (.load (Ty.int (⟨32,true⟩ : IntTy)) (.field (.index (.var 2) (.var 11) 12) 0))
      (.int (⟨32,true⟩ : IntTy) vi) := by
    apply EvE.load hfield
    have hc : Obj.Core.Cell cblk 0 4 vi := ⟨by omega, hcell, by omega⟩
    simpa using (Obj.Core.load_int_cell s.mem cb 0 vi (⟨32,true⟩ : IntTy) cblk hm hc)
  have hset12 : ExS Gen.prog s (.set 12 (.load (Ty.int (⟨32,true⟩ : IntTy)) (.field (.index (.var 2) (.var 11) 12) 0))) .normal s1 :=
    ExS.set hload
  have hvar12 : EvE Gen.prog s1 (.var 12) (.int (⟨32,true⟩ : IntTy) vi) := by
    exact EvE.var (by simp [s1, Locals.upd])
  have hcast12 : EvE Gen.prog s1 (.cast (⟨64,false⟩ : IntTy) (.var 12)) (.int (⟨64,false⟩ : IntTy) vi) := by
    apply EvE.cast
    · exact hvar12
    · simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, Nat.mod_eq_of_lt (by omega : vi < 18446744073709551616), show ¬ 2147483648 ≤ vi by omega]
  have hvar9 : EvE Gen.prog s1 (.var 9) (.int (⟨64,false⟩ : IntTy) numv) := by
    exact EvE.var (by simp [s1, l9])
  have hge : EvE Gen.prog s1 (.bin .ge (some (⟨64,false⟩ : IntTy))
      (.cast (⟨64,false⟩ : IntTy) (.var 12)) (.var 9)) (boolVal true) := by
    exact EvE.bin hcast12 hvar9 (by simpa [evalBin, u64, IntTy.u64, hvi_ge] using (u64_ge_val vi numv))
  have hlt : EvE Gen.prog s1 (.bin .lt (some (⟨32,true⟩ : IntTy)) (.var 12) (.const (.int (⟨32,true⟩ : IntTy) 0))) (boolVal false) := by
    exact EvE.bin hvar12 (EvE.const (.int (⟨32,true⟩ : IntTy) 0))
      (by simpa [evalBin, hviPos] using (i32_lt_val vi 0 hviPos (by omega)))
  have hlor : EvE Gen.prog s1
      (.lor (.bin .lt (some (⟨32,true⟩ : IntTy)) (.var 12) (.const (.int (⟨32,true⟩ : IntTy) 0)))
        (.bin .ge (some (⟨64,false⟩ : IntTy)) (.cast (⟨64,false⟩ : IntTy) (.var 12)) (.var 9)))
      (boolVal true) := by
    exact EvE.lor_false hlt (by simp [truthy, boolVal]) hge (by rfl)
  let s2 : State := { s1 with locals := s1.locals.upd 10 (.int (⟨8,false⟩ : IntTy) 0) }
  have hbrk : ExS Gen.prog s1
      (.ite (.lor (.bin .lt (some (⟨32,true⟩ : IntTy)) (.var 12) (.const (.int (⟨32,true⟩ : IntTy) 0)))
        (.bin .ge (some (⟨64,false⟩ : IntTy)) (.cast (⟨64,false⟩ : IntTy) (.var 12)) (.var 9)))
        (.seq (.set 10 (.cond (.const (.int (⟨32,true⟩ : IntTy) 0)) (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0)))) .brk) .skip)
      .brk s2 := by
    apply ExS.ite (vc := boolVal true) (bc := true) hlor (by rfl)
    apply ExS.seq
    · apply ExS.set
      exact EvE.cond (EvE.const (.int (⟨32,true⟩ : IntTy) 0)) (bc := false) (by simp [truthy, boolVal])
        (EvE.const (.int (⟨8,false⟩ : IntTy) 0))
    · exact ExS.brk
  have hbody : ExS Gen.prog s
      (.ite (.bin .lt (some (⟨64,false⟩ : IntTy)) (.var 11) (.var 1))
        (.seq (.set 12 (.load (Ty.int (⟨32,true⟩ : IntTy)) (.field (.index (.var 2) (.var 11) 12) 0)))
          (.ite (.lor (.bin .lt (some (⟨32,true⟩ : IntTy)) (.var 12) (.const (.int (⟨32,true⟩ : IntTy) 0)))
            (.bin .ge (some (⟨64,false⟩ : IntTy)) (.cast (⟨64,false⟩ : IntTy) (.var 12)) (.var 9)))
            (.seq (.set 10 (.cond (.const (.int (⟨32,true⟩ : IntTy) 0)) (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0)))) .brk) .skip))
        .brk) .brk s2 := by
    apply ExS.ite (vc := boolVal true) (bc := true) hk (by rfl)
    exact ExS.seq hset12 hbrk
  refine ⟨s2, ?_, ?_⟩
  · simpa [Gen.emit_face_f_loop0] using (ExS.loop_brk hbody)
  · simp [s2, s1, Locals.upd]

end Obj.C.Proofs
