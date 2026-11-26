import Obj.C.Proofs.ObjVec
import Obj.C.Proofs.ObjVecReserve
/-!
# No-grow specialization of `tobj_vec_reserve`

When `want ≤ cap` the allocator path is never reached: the generated body
returns true immediately without changing memory or locals.
-/
namespace Obj.C.Proofs
open Obj.C Obj

theorem tobj_vec_reserve_nogrow (s : State) (vv want a : Nat) (vm : VecModel)
    (tail : Block)
    (h0 : s.locals 0 = some (.ptr vv 0))
    (h1 : s.locals 1 = some (.int IntTy.u64 want))
    (hmv : s.mem vv = some (VecHeader vm tail))
    (hcap : want ≤ vm.cap) (hcaplt : vm.cap < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_vec_reserve.body
      (.ret (some (.int IntTy.u8 1))) s' ∧ s'.mem = s.mem := by
  let l0 : EvE Gen.prog s (.var 0) (.ptr vv 0) := EvE.var h0
  let hfield : EvE Gen.prog s (.field (.var 0) 16) (.ptr vv 16) :=
    EvE.field l0 (by
      simp [ptrAddN, hmv, VecHeader_length]
      omega)
  let hload : EvE Gen.prog s (.load (Ty.int IntTy.u64) (.field (.var 0) 16))
      (.int IntTy.u64 vm.cap) := EvE.load hfield (by
        have hlen : 24 ≤ (VecHeader vm tail).length := by
          simp [VecHeader_length]
          omega
        have hlen' : 24 ≤ 32 + List.length tail := by omega
        simp [load, readBytes, hmv, Ty.size, IntTy.bytes, IntTy.u64,
          VecHeader_cap_cell, VecHeader_length, hlen, hlen', decodeLE_encodeLE,
          Nat.mod_eq_of_lt hcaplt])
  have hcond : EvE Gen.prog s
      (.bin .le (some IntTy.u64) (.var 1) (.load (Ty.int IntTy.u64) (.field (.var 0) 16)))
      (boolVal true) := by
    apply EvE.bin (p := Gen.prog) (s := s) (op := .le) (t := some IntTy.u64)
      (a := .var 1) (b := .load (Ty.int IntTy.u64) (.field (.var 0) 16))
      (va := .int IntTy.u64 want) (vb := .int IntTy.u64 vm.cap) (v := boolVal true)
    · exact EvE.var h1
    · exact hload
    · simp [evalBin, evalBinInt, binInt, isPtr, intOf, hcap, IntTy.u64]
  have hret : ExS Gen.prog s
      (.ret (some (.cond (.const (boolVal true))
        (.const (.int IntTy.u8 1)) (.const (.int IntTy.u8 0)))))
      (.ret (some (.int IntTy.u8 1))) s := by
    apply ExS.ret
    apply EvE.cond (hc := EvE.const (boolVal true)) (bc := true)
    · simp [truthy, boolVal]
    · exact EvE.const (.int IntTy.u8 1)
  refine ⟨s, ?_, rfl⟩
  unfold Gen.tobj_vec_reserve
  dsimp only
  have hite := ExS.ite (p := Gen.prog) (s := s)
      (c := .bin .le (some IntTy.u64) (.var 1) (.load (Ty.int IntTy.u64) (.field (.var 0) 16)))
      (a := .ret (some (.cond (.const (boolVal true))
        (.const (.int IntTy.u8 1)) (.const (.int IntTy.u8 0)))))
      (b := .skip) (vc := boolVal true) (bc := true)
      (r := .ret (some (.int IntTy.u8 1))) (s' := s)
      hcond (by simp [truthy, boolVal]) hret
  exact ExS.seq_ret hite

end Obj.C.Proofs
