import Obj.C.Proofs.ObjVecReserveNoGrow
import Obj.C.Proofs.ObjSmallHelpers
import Obj.Core.Mem
/-!
# No-grow, non-null-source `tobj_vec_append`

The C helper calls `tobj_size_add` and `tobj_vec_reserve` in statement
position, so their memory writes propagate through `ExS.call_dst`.
-/
namespace Obj.C.Proofs
open Obj.C Obj

theorem tobj_vec_append_nogrow_nonnull
    (s : State) (vv a db doff n : Nat) (vm : VecModel) (tail dblk blk1204 : Block)
    (l0 : s.locals 0 = some (.ptr vv 0))
    (l1 : s.locals 1 = some (.ptr sb soff))
    (l2 : s.locals 2 = some (.int IntTy.u64 n))
    (l3 : s.locals 3 = some (.ptr a 0))
    (hmv : s.mem vv = some (VecHeader vm tail))
    (hdata : vm.data = .ptr db doff)
    (hdb : db < 4294967295) (hdoff : doff < 4294967296)
    (hmdb : s.mem db = some dblk)
    (hmsb : s.mem sb = some sblk)
    (hsoff : soff < 4294967296)
    (hm1204 : s.mem 1204 = some blk1204) (hl1204 : 8 ≤ blk1204.length)
    (hsum : vm.count + n ≤ SIZE_MAX) (hwant : vm.count + n ≤ vm.cap)
    (hn : n < 4294967296) (hcnt : vm.count < 4294967296)
    (hcap : vm.cap < 4294967296)
    (hm1207 : s.mem 1207 = some blk1207) (hl1207 : 8 ≤ blk1207.length)
    (hmul : n * vm.elem ≤ SIZE_MAX)
    (helem64 : vm.elem < 18446744073709551616)
    (hdbl : dblk.length < 4294967296)
    (hcaplen : doff + vm.cap * vm.elem ≤ dblk.length)
    (hsrclen : soff + n * vm.elem ≤ sblk.length)
    (hvv1204 : vv ≠ 1204) (hdb1204 : db ≠ 1204) (hvv1207 : vv ≠ 1207) (hdb1207 : db ≠ 1207)
    (hsb1204 : sb ≠ 1204) (hsb1207 : sb ≠ 1207) (hsbdb : sb ≠ db) (hvvdb : vv ≠ db)
    (hro : s.ro = false) :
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
  have hmem2 : hs2.mem = s.mem.upd 1204 (splice blk1204 0 (encodeLE 8 want)) := by
    simp [hs2, hRmem, hs1, hmemA]
  have hm1207' : hs2.mem 1207 = some blk1207 := by
    simp [hmem2, hmdb, hmsb, hm1207]
  have hmdb' : hs2.mem db = some dblk := by simp [hmem2, hdb1204, hmdb]
  have hmsb' : hs2.mem sb = some sblk := by simp [hmem2, hsb1204, hmsb]
  have hmul64 : n * vm.elem < 18446744073709551616 := by
    simpa [SIZE_MAX] using (Nat.lt_succ_of_le hmul)
  have hcntcap : vm.count ≤ vm.cap := by omega
  have hcntmul_le : vm.count * vm.elem ≤ vm.cap * vm.elem :=
    Nat.mul_le_mul_right vm.elem hcntcap
  have hcntmul_lt : vm.count * vm.elem < 18446744073709551616 := by omega
  have hcapmul_le : want * vm.elem ≤ vm.cap * vm.elem :=
    Nat.mul_le_mul_right vm.elem hwant
  have hdstcnt : doff + vm.count * vm.elem ≤ dblk.length := by omega
  have hdstlen : (doff + vm.count * vm.elem) + n * vm.elem ≤ dblk.length := by
    have heq : (doff + vm.count * vm.elem) + n * vm.elem = doff + want * vm.elem := by
      simp [want, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [heq]
    omega
  have hmv2 : hs2.mem vv = some (VecHeader vm tail) := by simp [hs2, hRmem, hmv1]
  have hnot5 : EvE Gen.prog hs1 (.un .lnot IntTy.i32 (.var 5)) (boolVal false) := by
    apply EvE.un (EvE.var (p := Gen.prog) (s := hs1) (i := 5) (v := .int IntTy.u8 1) (by simp [hs1, Locals.upd]))
    simp [evalUn, truthy]
  have hnot6 : EvE Gen.prog hs2 (.un .lnot IntTy.i32 (.var 6)) (boolVal false) := by
    apply EvE.un (EvE.var (p := Gen.prog) (s := hs2) (i := 6) (v := .int IntTy.u8 1) (by simp [hs2, Locals.upd]))
    simp [evalUn, truthy]
  have hsrcptr : EvE Gen.prog hs2 (.var 1) (.ptr sb soff) :=
    EvE.var (by simp [hs2, hs1, l1])
  have hsrcTruthy : truthy (.ptr sb soff) = .ok true := by simp [truthy]
  obtain ⟨sM, hM0, hMmemFn, _⟩ := tobj_size_mul_refines hs2.mem n vm.elem 1207 0
    blk1207 hm1207' hl1207 hn64 helem64
  have hM : ExS Gen.prog
      ⟨frameLocals Gen.tobj_size_mul.params
        [.int IntTy.u64 n, .int IntTy.u64 vm.elem, .ptr 1207 0], hs2.mem, s.ro⟩
      Gen.tobj_size_mul.body (.ret (some (.int IntTy.u8 1))) sM := by
    rw [if_pos hmul] at hM0
    simpa [hs2, hro, IntTy.u64, IntTy.u8] using hM0
  have hcallMul : ExS Gen.prog hs2
      (.call (some 8) Gen.fid_tobj_size_mul
        [.var 2, .load (Ty.int IntTy.u64) (.field (.var 0) 24), .const (.ptr 1207 0)])
      .normal ⟨hs2.locals.upd 8 (.int IntTy.u8 1), sM.mem, s.ro⟩ := by
    apply ExS.call_dst (p := Gen.prog) (s := hs2) (f := Gen.fid_tobj_size_mul)
      (args := [.var 2, .load (Ty.int IntTy.u64) (.field (.var 0) 24), .const (.ptr 1207 0)])
      (vs := [.int IntTy.u64 n, .int IntTy.u64 vm.elem, .ptr 1207 0])
      (fn := Gen.tobj_size_mul) (v := .int IntTy.u8 1) (d := 8) (s' := sM)
    · apply EvArgs.cons (EvE.var (by simp [hs2, hs1, l2]))
      apply EvArgs.cons
        (EvE.load (p := Gen.prog) (s := hs2) (a := .field (.var 0) 24)
          (v := .int IntTy.u64 vm.elem)
          (EvE.field (p := Gen.prog) (s := hs2) (r := .ptr vv 24)
            (EvE.var (p := Gen.prog) (s := hs2) (i := 0) (v := .ptr vv 0) (by simp [hs2, hs1, l0]))
            (by simp [ptrAddN, hmv2, VecHeader_length]; omega))
          (by simp [load, readBytes, hmv2, hs2, hRmem, hmv1, Ty.size, IntTy.bytes,
            IntTy.u64, VecHeader_elem_cell, VecHeader_length, hlen16,
            decodeLE_encodeLE, Nat.mod_eq_of_lt helem64]))
      exact EvArgs.cons (EvE.const (.ptr 1207 0)) EvArgs.nil
    · rfl
    · simp [Gen.tobj_size_mul]
    · exact hM
  have hMmem : sM.mem = hs2.mem.upd 1207 (splice blk1207 0 (encodeLE 8 (n * vm.elem))) := by
    simpa [hs2] using hMmemFn hmul
  let hs3 : State := ⟨hs2.locals.upd 8 (.int IntTy.u8 1), sM.mem, s.ro⟩
  have hmem3 : hs3.mem = (s.mem.upd 1204 (splice blk1204 0 (encodeLE 8 want))).upd 1207
      (splice blk1207 0 (encodeLE 8 (n * vm.elem))) := by
    rw [hMmem, hmem2]
  have hmv3 : hs3.mem vv = some (VecHeader vm tail) := by
    simp [hmem3, hvv1204, hvv1207, hmv]
  have hnot8 : EvE Gen.prog hs3 (.un .lnot IntTy.i32 (.var 8)) (boolVal false) := by
    apply EvE.un (EvE.var (p := Gen.prog) (s := hs3) (i := 8) (v := .int IntTy.u8 1) (by simp [hs3, Locals.upd]))
    simp [evalUn, truthy]
  have hloadbytes : EvE Gen.prog hs3
      (.load (Ty.int IntTy.u64) (.const (.ptr 1207 0))) (.int IntTy.u64 (n * vm.elem)) := by
    apply EvE.load (EvE.const (.ptr 1207 0))
    simp [load, readBytes, hs3, hMmem, Ty.size, IntTy.bytes, IntTy.u64,
      decodeLE_encodeLE, hl1207, splice, Nat.mod_eq_of_lt hmul64]
  have hdbdata : EvE Gen.prog hs3 (.load .ptr (.field (.var 0) 0)) (.ptr db doff) := by
    apply EvE.load (p := Gen.prog) (s := hs3) (a := .field (.var 0) 0) (v := .ptr db doff)
    · exact EvE.field (p := Gen.prog) (s := hs3) (r := .ptr vv 0)
        (EvE.var (p := Gen.prog) (s := hs3) (i := 0) (v := .ptr vv 0) (by simp [hs3, hs2, hs1, l0]))
        (by simp [ptrAddN, hmv3, VecHeader_length])
    · have hpvm : ptrPack vm.data < 18446744073709551616 := by
        rw [hdata]
        simp [ptrPack]
        omega
      have hcell : Obj.Core.Cell (VecHeader vm tail) 0 8 (ptrPack vm.data) :=
        ⟨hlen8, VecHeader_data_cell vm tail, hpvm⟩
      rw [hdata] at hcell
      simpa [ptrUnpack_pack db doff hdoff] using
        (Obj.Core.load_ptr_cell (m := hs3.mem) (b := vv) (o := 0) (pv := .ptr db doff)
          (blk := VecHeader vm tail) hmv3 hcell)
  have hcntmul : EvE Gen.prog hs3
      (.bin .mul (some IntTy.u64)
        (.load (Ty.int IntTy.u64) (.field (.var 0) 8))
        (.load (Ty.int IntTy.u64) (.field (.var 0) 24)))
      (.int IntTy.u64 (vm.count * vm.elem)) := by
    have hc : EvE Gen.prog hs3 (.load (Ty.int IntTy.u64) (.field (.var 0) 8))
        (.int IntTy.u64 vm.count) := by
      exact EvE.load (p := Gen.prog) (s := hs3) (a := .field (.var 0) 8)
        (v := .int IntTy.u64 vm.count)
        (EvE.field (p := Gen.prog) (s := hs3) (r := .ptr vv 8)
          (EvE.var (p := Gen.prog) (s := hs3) (i := 0) (v := .ptr vv 0) (by simp [hs3, hs2, hs1, l0]))
          (by simp [ptrAddN, hmv3, hlen8]))
        (by simp [load, readBytes, hmv3,
          Ty.size, IntTy.bytes, IntTy.u64, VecHeader_count_cell, VecHeader_length,
          hlen16, hlen16pp, decodeLE_encodeLE, Nat.mod_eq_of_lt hcnt64])
    have he : EvE Gen.prog hs3 (.load (Ty.int IntTy.u64) (.field (.var 0) 24))
        (.int IntTy.u64 vm.elem) := by
      exact EvE.load (p := Gen.prog) (s := hs3) (a := .field (.var 0) 24)
        (v := .int IntTy.u64 vm.elem)
        (EvE.field (p := Gen.prog) (s := hs3) (r := .ptr vv 24)
          (EvE.var (p := Gen.prog) (s := hs3) (i := 0) (v := .ptr vv 0) (by simp [hs3, hs2, hs1, l0]))
          (by simp [ptrAddN, hmv3, VecHeader_length]; omega))
        (by simp [load, readBytes, hmv3,
          Ty.size, IntTy.bytes, IntTy.u64, VecHeader_elem_cell, VecHeader_length,
          hlen16, decodeLE_encodeLE, Nat.mod_eq_of_lt helem64])
    exact EvE.bin hc he (u64_mul_val vm.count vm.elem hcntmul_lt)
  have hdest : EvE Gen.prog hs3
      (.index (.load .ptr (.field (.var 0) 0))
        (.bin .mul (some IntTy.u64)
          (.load (Ty.int IntTy.u64) (.field (.var 0) 8))
          (.load (Ty.int IntTy.u64) (.field (.var 0) 24))) 1)
      (.ptr db (doff + vm.count * vm.elem)) := by
    exact EvE.index hdbdata hcntmul (by
      simp [ptrAddN, hmem3, hdb1204, hdb1207, IntTy.u64, hmdb, hdstcnt])
  obtain ⟨sC, hC, hCmem, hCframe⟩ := memcpy_exs hs3.mem db sb dblk sblk
      (doff + vm.count * vm.elem) soff (n * vm.elem) (Ne.symm hsbdb)
      (by simpa [hmem3, hdb1204, hdb1207] using hmdb)
      (by simpa [hmem3, hsb1204, hsb1207] using hmsb)
      hdstlen hsrclen hmul64
  have hC' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_memcpy.params
        [.ptr db (doff + vm.count * vm.elem), .ptr sb soff, .int IntTy.u64 (n * vm.elem)],
        sM.mem, s.ro⟩ Gen.tobj_memcpy.body
      (.ret (some (.ptr db (doff + vm.count * vm.elem)))) sC := by
    simpa [hs3, hro, u64, IntTy.u64] using hC
  have hcopy : ExS Gen.prog hs3
      (.call none 17 [(.index (.load .ptr (.field (.var 0) 0))
          (.bin .mul (some IntTy.u64)
            (.load (Ty.int IntTy.u64) (.field (.var 0) 8))
            (.load (Ty.int IntTy.u64) (.field (.var 0) 24))) 1),
        .var 1, .load (Ty.int IntTy.u64) (.const (.ptr 1207 0))]) .normal
      ⟨hs3.locals, sC.mem, s.ro⟩ := by
    apply ExS_call_discard (p := Gen.prog) (s := hs3) (f := Gen.fid_tobj_memcpy)
      (vs := [.ptr db (doff + vm.count * vm.elem), .ptr sb soff,
        .int IntTy.u64 (n * vm.elem)]) (fn := Gen.tobj_memcpy)
    · apply EvArgs.cons hdest
      apply EvArgs.cons (EvE.var (by simp [hs3, hs2, hs1, l1]))
      exact EvArgs.cons hloadbytes EvArgs.nil
    · rfl
    · simp [Gen.tobj_memcpy]
    · exact hC'
  let hs4 : State := ⟨hs3.locals, sC.mem, s.ro⟩
  have hmv4 : hs4.mem vv = some (VecHeader vm tail) := by
    rw [hCframe vv hvvdb]
    exact hmv3
  have hloadcnt2 : EvE Gen.prog hs4
      (.load (Ty.int IntTy.u64) (.field (.var 0) 8)) (.int IntTy.u64 vm.count) := by
    exact EvE.load (p := Gen.prog) (s := hs4) (a := .field (.var 0) 8)
      (v := .int IntTy.u64 vm.count)
      (EvE.field (p := Gen.prog) (s := hs4) (r := .ptr vv 8)
        (EvE.var (p := Gen.prog) (s := hs4) (i := 0) (v := .ptr vv 0) (by simp [hs4, hs3, hs2, hs1, l0]))
        (by simp [ptrAddN, hmv4, hlen8]))
      (by
        have hc : Obj.Core.Cell (VecHeader vm tail) 8 8 vm.count :=
          ⟨hlen16, VecHeader_count_cell vm tail, by simpa [IntTy.u64, IntTy.bytes] using hcnt64⟩
        simpa [IntTy.u64, IntTy.bytes] using
          (Obj.Core.load_int_cell hs4.mem vv 8 vm.count IntTy.u64 (VecHeader vm tail) hmv4 hc))
  have hcastLoad : EvE Gen.prog hs4
      (.cast IntTy.u64 (.load (Ty.int IntTy.u64) (.field (.var 0) 8))) (.int IntTy.u64 vm.count) :=
    EvE.cast hloadcnt2 (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hcnt64])
  have hcastVar : EvE Gen.prog hs4 (.cast IntTy.u64 (.var 2)) (.int IntTy.u64 n) :=
    EvE.cast (EvE.var (p := Gen.prog) (s := hs4) (i := 2) (v := .int IntTy.u64 n)
      (by simp [hs4, hs3, hs2, hs1, l2]))
      (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hn64])
  have hadd : EvE Gen.prog hs4
      (.bin .add (some IntTy.u64)
        (.cast IntTy.u64 (.load (Ty.int IntTy.u64) (.field (.var 0) 8)))
        (.cast IntTy.u64 (.var 2))) (.int IntTy.u64 want) := by
    exact EvE.bin hcastLoad hcastVar (u64_add_val vm.count n (by omega))
  have hstore : ExS Gen.prog hs4
      (.store (Ty.int IntTy.u64) (.field (.var 0) 8)
        (.cast IntTy.u64
          (.bin .add (some IntTy.u64)
            (.cast IntTy.u64 (.load (Ty.int IntTy.u64) (.field (.var 0) 8)))
            (.cast IntTy.u64 (.var 2))))) .normal
      ⟨hs4.locals, hs4.mem.upd vv (VecHeader { vm with count := want } tail), hs4.ro⟩ := by
    apply ExS.store
      (EvE.field (p := Gen.prog) (s := hs4) (r := .ptr vv 8)
        (EvE.var (p := Gen.prog) (s := hs4) (i := 0) (v := .ptr vv 0) (by simp [hs4, hs3, hs2, hs1, l0]))
        (by simp [ptrAddN, hmv4, hlen8]))
      (EvE.cast (p := Gen.prog) (s := hs4) (t := IntTy.u64) (v := .int IntTy.u64 want) hadd
        (by simp [evalCast, IntTy.u64, IntTy.modulus, Nat.mod_eq_of_lt hwant64]))
      hro
    rw [Obj.Core.store_int_cell _ vv 8 want IntTy.u64 _ hmv4 hlen16]
    simp [VecHeader_update_count, want, IntTy.u64, IntTy.bytes]
  let hsFinal : State :=
    ⟨hs4.locals, hs4.mem.upd vv (VecHeader { vm with count := want } tail), hs4.ro⟩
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
        · exact ExS.ite (p := Gen.prog) (s := hs2) (bc := true)
            hsrcptr hsrcTruthy
            (by
               apply ExS.seq hcallMul
               apply ExS.seq
               · exact ExS.ite (p := Gen.prog) (s := hs3) (bc := false)
                   hnot8 (by simp [truthy, boolVal]) ExS.skip
               · exact hcopy)
        · exact ExS.seq hstore hret
  · simp [hsFinal, hs4, hs3, hMmem, hmv4, hmv2, hRmem, want]

end Obj.C.Proofs
