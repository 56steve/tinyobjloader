import Obj.C.Proofs.ObjTessCoreF5
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def polyAllocFailTail : Stmt :=
  .seq (.store (Ty.int IntTy.u32) (.field (.var 1) 16)
          (.cast IntTy.u32 (.const (.int IntTy.i32 3))))
       (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 3)))))

theorem poly_alloc_fail_tail_refines
    (s : State) (rb : Nat) (rblk : Block)
    (l1 : s.locals 1 = some (.ptr rb 0))
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hro : s.ro = false) :
    ∃ stF s', ExS Gen.prog s polyAllocFailTail (.ret (some (.int IntTy.u32 stF))) s' ∧
      stF = 3 ∧ s'.mem rb = some (splice rblk 16 (encodeLE 4 3)) := by
  have hfield : EvE Gen.prog s (.field (.var 1) 16) (.ptr rb 16) :=
    EvE.field (p := Gen.prog) (s := s) (off := 16) (r := .ptr rb 16)
      (EvE.var l1) (by simp [ptrAddN, hrb]; omega)
  have hcast : EvE Gen.prog s (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.int IntTy.u32 3) :=
    EvE.cast (p := Gen.prog) (s := s) (t := IntTy.u32) (va := Val.int IntTy.i32 3)
      (v := Val.int IntTy.u32 3) (EvE.const (.int IntTy.i32 3))
      (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32,
        Nat.mod_eq_of_lt (by omega : 3 < 4294967296)])
  let s1 : State := ⟨s.locals, s.mem.upd rb (splice rblk 16 (encodeLE 4 3)), s.ro⟩
  have hstore : ExS Gen.prog s
      (.store (Ty.int IntTy.u32) (.field (.var 1) 16)
        (.cast IntTy.u32 (.const (.int IntTy.i32 3)))) .normal s1 := by
    apply ExS.store hfield hcast hro
    rw [Obj.Core.store_int_cell _ rb 16 3 IntTy.u32 _ hrb (by simp [IntTy.u32, IntTy.bytes]; omega)]
    rfl
  have hret : ExS Gen.prog s1
      (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 3)))))
      (.ret (some (.int IntTy.u32 3))) s1 := by
    apply ExS.ret
    exact EvE.cast (p := Gen.prog) (s := s1) (t := IntTy.u32) (va := Val.int IntTy.i32 3)
      (v := Val.int IntTy.u32 3) (EvE.const (.int IntTy.i32 3))
      (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32,
        Nat.mod_eq_of_lt (by omega : 3 < 4294967296)])
  refine ⟨3, s1, ?_, rfl, ?_⟩
  · unfold polyAllocFailTail
    exact ExS.seq hstore hret
  · simp [s1]

end Obj.C.Proofs
