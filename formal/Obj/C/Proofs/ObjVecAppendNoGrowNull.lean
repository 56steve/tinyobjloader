import Obj.C.Proofs.ObjVecReserveNoGrow
import Obj.C.Proofs.ObjSmallHelpers
import Obj.Core.Mem
/-!
# No-grow, null-source `tobj_vec_append`

The C helper calls `tobj_size_add` and `tobj_vec_reserve` in statement
position, so their memory writes propagate through `ExS.call_dst`.
-/
namespace Obj.C.Proofs
open Obj.C Obj

theorem tobj_vec_append_nogrow_null
    (s : State) (vv a db doff n : Nat) (vm : VecModel) (tail dblk blk1204 : Block)
    (l0 : s.locals 0 = some (.ptr vv 0))
    (l1 : s.locals 1 = some .null)
    (l2 : s.locals 2 = some (.int IntTy.u64 n))
    (l3 : s.locals 3 = some (.ptr a 0))
    (hmv : s.mem vv = some (VecHeader vm tail))
    (hdata : vm.data = .ptr db doff)
    (hmdb : s.mem db = some dblk)
    (hm1204 : s.mem 1204 = some blk1204) (hl1204 : 8 ≤ blk1204.length)
    (hsum : vm.count + n ≤ SIZE_MAX) (hwant : vm.count + n ≤ vm.cap)
    (hn : n < 4294967296) (hcnt : vm.count < 4294967296)
    (hcap : vm.cap < 4294967296)
    (hvv1204 : vv ≠ 1204) (hro : s.ro = false) :
    let want := vm.count + n
    ∃ s', ExS Gen.prog s Gen.tobj_vec_append.body
      (.ret (some (.int IntTy.u8 1))) s' ∧
      s'.mem vv = some (VecHeader { vm with count := want } tail) := by
  dsimp only
  let want := vm.count + n
  have hcnt64 : vm.count < 18446744073709551616 := by omega
  have hn64 : n < 18446744073709551616 := by omega
  have hwant64 : want < 18446744073709551616 := by omega
  have hlen16pp : 16 ≤ 32 + List.length tail := by omega
  have hlen16 : 16 ≤ (VecHeader vm tail).length := by simp [VecHeader_length]; omega
  have hlen8 : 8 ≤ (VecHeader vm tail).length := by omega
  obtain ⟨sA, hA0, hAmem, _⟩ := tobj_size_add_refines s.mem vm.count n 1204 0
    blk1204 hm1204 hl1204 hcnt64 hn64
  have hA : ExS Gen.prog
      ⟨frameLocals Gen.tobj_size_add.params
        [.int IntTy.u64 vm.count, .int IntTy.u64 n, .ptr 1204 0], s.mem, s.ro⟩
      Gen.tobj_size_add.body (.ret (some (.int IntTy.u8 1))) sA := by
    rw [if_pos hsum] at hA0
    simpa [hro, IntTy.u64, IntTy.u8] using hA0
  have hcallAdd : ExS Gen.prog s
      (.call (some 5) Gen.fid_tobj_size_add
        [.load (Ty.int IntTy.u64) (.field (.var 0) 8), .var 2, .const (.ptr 1204 0)])
      .normal ⟨s.locals.upd 5 (.int IntTy.u8 1), sA.mem, s.ro⟩ := by
    apply ExS.call_dst (p := Gen.prog) (s := s) (f := Gen.fid_tobj_size_add)
      (args := [.load (Ty.int IntTy.u64) (.field (.var 0) 8), .var 2, .const (.ptr 1204 0)])
      (vs := [.int IntTy.u64 vm.count, .int IntTy.u64 n, .ptr 1204 0])
      (fn := Gen.tobj_size_add) (v := .int IntTy.u8 1) (d := 5) (s' := sA)
    · apply EvArgs.cons
        (EvE.load (p := Gen.prog) (s := s) (a := .field (.var 0) 8)
          (v := .int IntTy.u64 vm.count)
          (EvE.field (p := Gen.prog) (s := s) (r := .ptr vv 8) (EvE.var l0)
            (by simp [ptrAddN, hmv, hlen8]))
          (by simp [load, readBytes, hmv, Ty.size, IntTy.bytes, IntTy.u64,
            VecHeader_count_cell, VecHeader_length, hlen16, hlen16pp, decodeLE_encodeLE,
            Nat.mod_eq_of_lt hcnt64]))
      apply EvArgs.cons (EvE.var l2)
      exact EvArgs.cons (EvE.const (.ptr 1204 0)) EvArgs.nil
    · rfl
    · simp [Gen.tobj_size_add]
    · exact hA
  let hs1 : State := ⟨s.locals.upd 5 (.int IntTy.u8 1), sA.mem, s.ro⟩
  have hmemA : sA.mem = s.mem.upd 1204 (splice blk1204 0 (encodeLE 8 want)) := by
    simpa [want] using hAmem hsum
  have hmv1 : hs1.mem vv = some (VecHeader vm tail) := by
    simp [hs1, hmemA, hvv1204, hmv]
  have hloadwant : EvE Gen.prog hs1
      (.load (Ty.int IntTy.u64) (.const (.ptr 1204 0))) (.int IntTy.u64 want) := by
    apply EvE.load (EvE.const (.ptr 1204 0))
    have hsp : 8 ≤ (splice blk1204 0 (encodeLE 8 want)).length := by
      simp [splice, encodeLE_length, hl1204]
    simp [load, readBytes, hs1, hmemA, Ty.size, IntTy.bytes, IntTy.u64, hsp,
      decodeLE_encodeLE, hl1204, splice, encodeLE_length,
      Nat.mod_eq_of_lt hwant64]
  obtain ⟨sR, hR0, hRmem⟩ := tobj_vec_reserve_nogrow
    (s := ⟨frameLocals Gen.tobj_vec_reserve.params [.ptr vv 0, .int IntTy.u64 want, .ptr a 0],
      hs1.mem, s.ro⟩)
    vv want a vm tail (by simp [frameLocals, Gen.tobj_vec_reserve,
      List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [frameLocals, Gen.tobj_vec_reserve,
      List.idxOf?, List.findIdx?, List.findIdx?.go]) hmv1 hwant (by omega) hro
  have hcallRes : ExS Gen.prog hs1
      (.call (some 6) Gen.fid_tobj_vec_reserve
        [.var 0, .load (Ty.int IntTy.u64) (.const (.ptr 1204 0)), .var 3])
      .normal ⟨hs1.locals.upd 6 (.int IntTy.u8 1), sR.mem, s.ro⟩ := by
    apply ExS.call_dst (p := Gen.prog) (s := hs1) (f := Gen.fid_tobj_vec_reserve)
      (args := [.var 0, .load (Ty.int IntTy.u64) (.const (.ptr 1204 0)), .var 3])
      (vs := [.ptr vv 0, .int IntTy.u64 want, .ptr a 0])
      (fn := Gen.tobj_vec_reserve) (v := .int IntTy.u8 1) (d := 6) (s' := sR)
    · apply EvArgs.cons (EvE.var (by simp [hs1, l0]))
      apply EvArgs.cons hloadwant
      exact EvArgs.cons (EvE.var (by simp [hs1, l3])) EvArgs.nil
    · rfl
    · simp [Gen.tobj_vec_reserve]
    · simpa [hs1] using hR0
  let hs2 : State := ⟨hs1.locals.upd 6 (.int IntTy.u8 1), sR.mem, s.ro⟩
  have hmv2 : hs2.mem vv = some (VecHeader vm tail) := by simp [hs2, hRmem, hmv1]
  have hnot5 : EvE Gen.prog hs1 (.un .lnot IntTy.i32 (.var 5)) (boolVal false) := by
    apply EvE.un (EvE.var (p := Gen.prog) (s := hs1) (i := 5) (v := .int IntTy.u8 1) (by simp [hs1, Locals.upd]))
    simp [evalUn, truthy]
  have hnot6 : EvE Gen.prog hs2 (.un .lnot IntTy.i32 (.var 6)) (boolVal false) := by
    apply EvE.un (EvE.var (p := Gen.prog) (s := hs2) (i := 6) (v := .int IntTy.u8 1) (by simp [hs2, Locals.upd]))
    simp [evalUn, truthy]
  have hsrcnull : EvE Gen.prog hs2 (.var 1) .null := EvE.var (by simp [hs2, hs1, l1])
  have hloadcnt2 : EvE Gen.prog hs2
      (.load (Ty.int IntTy.u64) (.field (.var 0) 8)) (.int IntTy.u64 vm.count) := by
    exact EvE.load (p := Gen.prog) (s := hs2) (a := .field (.var 0) 8)
      (v := .int IntTy.u64 vm.count)
      (EvE.field (p := Gen.prog) (s := hs2) (r := .ptr vv 8)
        (EvE.var (p := Gen.prog) (s := hs2) (i := 0) (v := .ptr vv 0) (by simp [hs2, hs1, l0]))
        (by simp [ptrAddN, hmv2, hlen8]))
      (by simp [load, readBytes, hmv2, hs2, hRmem, hmv1, hvv1204, Ty.size,
        IntTy.bytes, IntTy.u64, VecHeader_count_cell, VecHeader_length, hlen16,
        hlen16pp, decodeLE_encodeLE, Nat.mod_eq_of_lt hcnt64])
  have hcastLoad : EvE Gen.prog hs2
      (.cast IntTy.u64 (.load (Ty.int IntTy.u64) (.field (.var 0) 8))) (.int IntTy.u64 vm.count) :=
    EvE.cast hloadcnt2 (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hcnt64])
  have hcastVar : EvE Gen.prog hs2 (.cast IntTy.u64 (.var 2)) (.int IntTy.u64 n) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := hs2) (i := 2) (v := .int IntTy.u64 n)
      (by simp [hs2, hs1, l2]))
      (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hn64])
  have hadd : EvE Gen.prog hs2
      (.bin .add (some IntTy.u64)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u64) (.field (.var 0) 8)))
        (.cast IntTy.u64 (.var 2))) (.int IntTy.u64 want) := by
    exact EvE.bin hcastLoad hcastVar (u64_add_val vm.count n (by omega))
  have hstore : ExS Gen.prog hs2
      (.store (Ty.int IntTy.u64) (.field (.var 0) 8)
        (.cast IntTy.u64
          (.bin .add (some IntTy.u64)
            (.cast IntTy.u64 (.load (Ty.int IntTy.u64) (.field (.var 0) 8)))
            (.cast IntTy.u64 (.var 2))))) .normal
      ⟨hs2.locals, hs2.mem.upd vv (VecHeader { vm with count := want } tail), hs2.ro⟩ := by
    apply ExS.store
      (EvE.field (p := Gen.prog) (s := hs2) (r := .ptr vv 8)
        (EvE.var (p := Gen.prog) (s := hs2) (i := 0) (v := .ptr vv 0) (by simp [hs2, hs1, l0]))
        (by simp [ptrAddN, hmv2, hlen8]))
      (EvE.cast (p := Gen.prog) (s := hs2) (t := IntTy.u64) (v := .int IntTy.u64 want) hadd
        (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hwant64]))
      hro
    rw [Obj.Core.store_int_cell _ vv 8 want IntTy.u64 _ hmv2 hlen16]
    simp [VecHeader_update_count, want, IntTy.u64, IntTy.bytes]
  let hsFinal : State :=
    ⟨hs2.locals, hs2.mem.upd vv (VecHeader { vm with count := want } tail), hs2.ro⟩
  have hret : ExS Gen.prog hsFinal
      (.ret (some (.cond (.const (.int IntTy.i32 1))
        (.const (.int IntTy.u8 1)) (.const (.int IntTy.u8 0)))))
      (.ret (some (.int IntTy.u8 1))) hsFinal := by
    apply ExS.ret
    apply EvE.cond (EvE.const (.int IntTy.i32 1)) (bc := true) (by simp [truthy])
    exact EvE.const (.int IntTy.u8 1)
  refine ⟨hsFinal, ?_, ?_⟩
  · unfold Gen.tobj_vec_append
    dsimp only
    apply ExS.seq hcallAdd
    apply ExS.seq
    · exact ExS.ite (p := Gen.prog) (s := hs1) (bc := false)
        hnot5 (by simp [truthy, boolVal]) ExS.skip
    · apply ExS.seq hcallRes
      apply ExS.seq
      · exact ExS.ite (p := Gen.prog) (s := hs2) (bc := false)
          hnot6 (by simp [truthy, boolVal]) ExS.skip
      · apply ExS.seq
        · exact ExS.ite (p := Gen.prog) (s := hs2) (bc := false)
            hsrcnull (by simp [truthy]) ExS.skip
        · exact ExS.seq hstore hret
  · simp [hsFinal, hs2, hRmem, want]

end Obj.C.Proofs
