import Obj.C.Lemmas
import Obj.C.Proofs.ObjAccessors
namespace Obj.C.Proofs
open Obj.C Obj


/-- Pure model of a `tobj_vec` header plus its data block. -/
structure VecModel where
  data : Val
  count : Nat
  cap : Nat
  elem : Nat

/-- Header encoding for a model (count/cap/elem after the data pointer). -/
def VecHeader (vm : VecModel) (tail : Block) : Block :=
  encodeLE 8 (ptrPack vm.data) ++ encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++
    encodeLE 8 vm.elem ++ tail

/-- Bytes of a `tobj_vec` header for `tobj_vec_init`, followed by `tail`. -/
def VecBytes (count cap elem : Nat) (tail : Block) : Block :=
  encodeLE 8 0 ++ encodeLE 8 count ++ encodeLE 8 cap ++ encodeLE 8 elem ++ tail

theorem tobj_vec_init_refines (s : State) (vb : Nat) (blk : Block) (elem : Nat)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (h1loc : s.locals 1 = some (.int ⟨64, false⟩ elem))
    (hm : s.mem vb = some blk) (hlen : 32 ≤ blk.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_vec_init.body .normal s' ∧
      s'.mem vb = some (VecBytes 0 0 elem (blk.drop 32)) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro := by
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr vb 0) :=
    fa_at s (.var 0) vb 0 blk (EvE.var h0) hm (by omega)
  obtain ⟨s1, h1, hm1, hro1, hloc1⟩ :=
    store_ptrv_exs s (.field (.var 0) 0) (.const .null) vb 0 .null blk hp0
      (EvE.const .null) hm (by omega) hro
  have hb1 : s1.mem vb = some (encodeLE 8 0 ++ blk.drop 8) := by
    rw [hm1]; simp [ptrPack]
  have hzAt (t : State) :
      EvE Gen.prog t (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  have hp8 : EvE Gen.prog s1 (.field (.var 0) 8) (.ptr vb 8) := by
    have hloc : s1.locals 0 = some (.ptr vb 0) := by rw [hloc1]; exact h0
    exact fa_at s1 (.var 0) vb 8 (encodeLE 8 0 ++ blk.drop 8) (EvE.var hloc) hb1
      (by simp [encodeLE_length] <;> omega)
  obtain ⟨s2, h2, hm2, hro2, hloc2⟩ :=
    store_intK_exs s1 ⟨64, false⟩ 8 rfl (.field (.var 0) 8)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 8
      (encodeLE 8 0 ++ blk.drop 8) 0 hp8 (hzAt s1) hb1
      (by simp [encodeLE_length] <;> omega) (by rw [hro1]; exact hro)
  have hb2 : s2.mem vb = some (encodeLE 8 0 ++ encodeLE 8 0 ++ blk.drop 16) := by
    rw [hm2]
    simp only [List.take_append, List.drop_append, encodeLE_length, Nat.sub_self,
      List.take_zero, List.nil_append, List.drop_zero]
    rw [List.take_of_length_le (by simp)]
    simp [List.drop_eq_nil_of_le, List.drop_drop, encodeLE_length]
  have hp16 : EvE Gen.prog s2 (.field (.var 0) 16) (.ptr vb 16) := by
    have hloc : s2.locals 0 = some (.ptr vb 0) := by rw [hloc2, hloc1]; exact h0
    exact fa_at s2 (.var 0) vb 16 (encodeLE 8 0 ++ encodeLE 8 0 ++ blk.drop 16)
      (EvE.var hloc) hb2 (by simp [encodeLE_length] <;> omega)
  obtain ⟨s3, h3, hm3, hro3, hloc3⟩ :=
    store_intK_exs s2 ⟨64, false⟩ 8 rfl (.field (.var 0) 16)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 16
      (encodeLE 8 0 ++ encodeLE 8 0 ++ blk.drop 16) 0 hp16 (hzAt s2) hb2
      (by simp [encodeLE_length] <;> omega) (by rw [hro2, hro1]; exact hro)
  have hb3 : s3.mem vb =
      some (encodeLE 8 0 ++ encodeLE 8 0 ++ encodeLE 8 0 ++ blk.drop 24) := by
    rw [hm3]
    simp only [List.take_append, List.drop_append, encodeLE_length, Nat.sub_self,
      List.take_zero, List.nil_append, List.drop_zero]
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
    simp [List.drop_eq_nil_of_le, List.drop_drop, encodeLE_length]
  have hp24 : EvE Gen.prog s3 (.field (.var 0) 24) (.ptr vb 24) := by
    have hloc : s3.locals 0 = some (.ptr vb 0) := by rw [hloc3, hloc2, hloc1]; exact h0
    exact fa_at s3 (.var 0) vb 24
      (encodeLE 8 0 ++ encodeLE 8 0 ++ encodeLE 8 0 ++ blk.drop 24)
      (EvE.var hloc) hb3 (by simp [encodeLE_length] <;> omega)
  have hev : EvE Gen.prog s3 (.var 1) (.int ⟨64, false⟩ elem) :=
    EvE.var (by rw [hloc3, hloc2, hloc1]; exact h1loc)
  obtain ⟨s4, h4, hm4, hro4, hloc4⟩ :=
    store_intK_exs s3 ⟨64, false⟩ 8 rfl (.field (.var 0) 24) (.var 1) vb 24
      (encodeLE 8 0 ++ encodeLE 8 0 ++ encodeLE 8 0 ++ blk.drop 24) elem hp24 hev hb3
      (by simp [encodeLE_length] <;> omega) (by rw [hro3, hro2, hro1]; exact hro)
  refine ⟨s4, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 h4))
  · rw [hm4]
    simp only [List.take_append, List.drop_append, encodeLE_length, Nat.sub_self,
      List.take_zero, List.nil_append, List.drop_zero]
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
      List.take_of_length_le (by simp)]
    simp [VecBytes, List.append_assoc, List.drop_drop, List.drop_eq_nil_of_le, encodeLE_length]
  · rw [hloc4, hloc3, hloc2, hloc1]
  · rw [hro4, hro3, hro2, hro1]


section PushCore

open scoped Classical

/-- **`tobj_vec_push_core` refines the allocation-free push.**  The header block
    is `ptrCell ++ tail`; the data block is `dblk`; the new slot is
    `ptr db (doff + count*elem)` and the header count becomes `count+1`. -/
theorem tobj_vec_push_core_refines (s : State) (vb db doff count cap elem : Nat)
    (tail dblk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (hm : s.mem vb = some (encodeLE 8 (ptrPack (.ptr db doff)) ++ tail))
    (hmdb : s.mem db = some dblk)
    (hdb : db < 4294967295) (hdoff : doff < 4294967296)
    (hcount : tail.take 8 = encodeLE 8 count)
    (hcap : (tail.drop 8).take 8 = encodeLE 8 cap)
    (helem : (tail.drop 16).take 8 = encodeLE 8 elem)
    (hcountlt : count < 18446744073709551616)
    (helemlt : elem < 18446744073709551616)
    (hmul : count * elem < 18446744073709551616)
    (hadd : count + 1 < 18446744073709551616)
    (htail : 24 ≤ tail.length)
    (hbound : doff + count * elem ≤ dblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_vec_push_core.body
        (.ret (some (.ptr db (doff + count * elem)))) s' ∧
      s'.mem vb = some (encodeLE 8 (ptrPack (.ptr db doff)) ++
        encodeLE 8 (count + 1) ++ tail.drop 8) ∧
      s'.ro = s.ro := by
  have hHlen : 32 ≤ (encodeLE 8 (ptrPack (.ptr db doff)) ++ tail).length := by
    simp [encodeLE_length]; omega
  -- field 0 loads the data pointer
  have hp0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr vb 0) :=
    fa_at s (.var 0) vb 0 _ (EvE.var h0) hm (by omega)
  have hdata : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr db doff) :=
    EvE.load hp0 (load_ptr_cell s.mem vb db doff tail hm hdb hdoff)
  -- count and elem cells
  have hcnt : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
      (.int ⟨64, false⟩ count) :=
    EvE.load (fa_at s (.var 0) vb 8 _ (EvE.var h0) hm (by omega))
      (load_u64_at s.mem vb 8 _ count hm (by simp [encodeLE_length]; omega)
        (by simp [List.drop_append, encodeLE_length, hcount]) hcountlt)
  have hel : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 24))
      (.int ⟨64, false⟩ elem) :=
    EvE.load (fa_at s (.var 0) vb 24 _ (EvE.var h0) hm (by omega))
      (load_u64_at s.mem vb 24 _ elem hm (by simp [encodeLE_length]; omega)
        (by simp [List.drop_append, List.drop_eq_nil_of_le, encodeLE_length, helem]) helemlt)
  -- count * elem and the slot pointer
  have hmulv : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 24))) (.int ⟨64, false⟩ (count * elem)) :=
    EvE.bin hcnt hel (u64_mul_val count elem hmul)
  have hidx : EvE Gen.prog s (.index (.load .ptr (.field (.var 0) 0))
      (.bin .mul (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 24))) 1)
      (.ptr db (doff + count * elem)) :=
    EvE.index hdata hmulv (by simp [ptrAddN, hmdb]; omega)
  have hset : ExS Gen.prog s (.set 1 (.index (.load .ptr (.field (.var 0) 0))
      (.bin .mul (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 24))) 1)) .normal
      { s with locals := fun i => if i = 1 then some (.ptr db (doff + count * elem)) else s.locals i } :=
    ExS.set hidx
  -- count + 1 store
  have hval : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) (.int ⟨64, false⟩ (count + 1)) :=
    EvE.bin hcnt (EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega)))
      (u64_add_val count 1 hadd)
  have hs1loc : ({ s with locals := fun i => if i = 1 then some (.ptr db (doff + count * elem)) else s.locals i }).locals 0 = some (.ptr vb 0) := by
    simp [h0]
  have hp8s : EvE Gen.prog { s with locals := fun i => if i = 1 then some (.ptr db (doff + count * elem)) else s.locals i }
      (.field (.var 0) 8) (.ptr vb 8) :=
    fa_at _ (.var 0) vb 8 _ (EvE.var hs1loc) hm (by omega)
  have hvals : EvE Gen.prog { s with locals := fun i => if i = 1 then some (.ptr db (doff + count * elem)) else s.locals i }
      (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) (.int ⟨64, false⟩ (count + 1)) := by
    have hc : EvE Gen.prog { s with locals := fun i => if i = 1 then some (.ptr db (doff + count * elem)) else s.locals i }
        (.load (.int ⟨64, false⟩) (.field (.var 0) 8)) (.int ⟨64, false⟩ count) :=
      EvE.load hp8s (load_u64_at s.mem vb 8 _ count hm (by simp [encodeLE_length]; omega)
        (by simp [List.drop_append, encodeLE_length, hcount]) hcountlt)
    exact EvE.bin hc (EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega)))
      (u64_add_val count 1 hadd)
  obtain ⟨s2, h2, hm2, hro2, hloc2⟩ :=
    store_intK_exs _ ⟨64, false⟩ 8 rfl (.field (.var 0) 8)
      (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
      vb 8 _ (count + 1) hp8s hvals hm (by simp [encodeLE_length]; omega) hro
  -- return the slot
  have hret : EvE Gen.prog s2 (.var 1) (.ptr db (doff + count * elem)) :=
    EvE.var (by rw [hloc2]; simp)
  refine ⟨s2, ?_, ?_, ?_⟩
  · rw [Gen.tobj_vec_push_core]
    exact ExS.seq hset (ExS.seq h2 (ExS.ret hret))
  · rw [hm2]
    simp only [List.take_append, List.drop_append, encodeLE_length]
    rw [List.take_of_length_le (by simp)]
    simp [List.drop_drop]
  · rw [hro2]

end PushCore

theorem VecHeader_length (vm : VecModel) (tail : Block) :
    (VecHeader vm tail).length = 32 + tail.length := by
  simp [VecHeader, encodeLE_length]
  omega

theorem VecHeader_data_cell (vm : VecModel) (tail : Block) :
    (VecHeader vm tail).take 8 = encodeLE 8 (ptrPack vm.data) := by
  simp [VecHeader, List.take_append, encodeLE_length]

theorem VecHeader_count_cell (vm : VecModel) (tail : Block) :
    ((VecHeader vm tail).drop 8).take 8 = encodeLE 8 vm.count := by
  simp [VecHeader, List.drop_append, List.take_append, List.drop_eq_nil_of_le, encodeLE_length]

theorem VecHeader_cap_cell (vm : VecModel) (tail : Block) :
    ((VecHeader vm tail).drop 16).take 8 = encodeLE 8 vm.cap := by
  simp [VecHeader, List.drop_append, List.take_append, List.drop_eq_nil_of_le, encodeLE_length]

theorem VecHeader_elem_cell (vm : VecModel) (tail : Block) :
    ((VecHeader vm tail).drop 24).take 8 = encodeLE 8 vm.elem := by
  simp [VecHeader, List.drop_append, List.take_append, List.drop_eq_nil_of_le, encodeLE_length]

theorem VecHeader_update_count (vm : VecModel) (tail : Block) (c' : Nat) :
    splice (VecHeader vm tail) 8 (encodeLE 8 c') =
      VecHeader { vm with count := c' } tail := by
  simp [VecHeader, splice, List.take_append, List.drop_append, encodeLE_length,
    List.append_assoc]


end Obj.C.Proofs
