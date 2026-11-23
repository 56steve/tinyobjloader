import Obj.C.Proofs.ObjLineIndexPrealloc
import Obj.C.Proofs.ObjMemcpy
namespace Obj.C.Proofs
open Obj.C Obj

/-- Copy step of `tobj_vec_reserve_core`: compute bytes and run the statement
    `memcpy(newdata, data, bytes)`. -/
theorem tobj_vec_reserve_copy_exs (s : State) (vv ndb : Nat) (vm : VecModel)
    (tail ndblk dblk : Block) (db doff ndoff : Nat)
    (h0 : s.locals 0 = some (.ptr vv 0))
    (h1 : s.locals 1 = some (.ptr ndb ndoff))
    (hmv : s.mem vv = some (VecHeader vm tail))
    (hdata : vm.data = .ptr db doff)
    (hmdb : s.mem db = some dblk) (hmnd : s.mem ndb = some ndblk)
    (hdb : db < 4294967295) (hdoff : doff < 4294967296)
    (hne : ndb ≠ db) (hvn : vv ≠ ndb)
    (hmul : vm.count * vm.elem < 18446744073709551616)
    (hcntlt : vm.count < 18446744073709551616)
    (helemlt : vm.elem < 18446744073709551616)
    (hsrc : doff + vm.count * vm.elem ≤ dblk.length)
    (hdst : ndoff + vm.count * vm.elem ≤ ndblk.length)
    (hro : s.ro = false) :
    ∃ s1 s2, ExS Gen.prog s (.set 3 (.bin .mul (some ⟨64, false⟩)
        (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
        (.load (.int ⟨64, false⟩) (.field (.var 0) 24)))) .normal s1 ∧
      ExS Gen.prog s1 (.call none 17 [(.var 1), (.load .ptr (.field (.var 0) 0)), (.var 3)])
        .normal s2 ∧
      s2.mem ndb = some (splice ndblk ndoff ((dblk.drop doff).take (vm.count * vm.elem))) ∧
      s2.mem vv = some (VecHeader vm tail) ∧
      s2.locals 0 = s.locals 0 ∧ s2.locals 1 = s.locals 1 ∧
      s2.locals 2 = s.locals 2 ∧
      s2.locals 3 = some (.int ⟨64, false⟩ (vm.count * vm.elem)) ∧
      s2.ro = s.ro := by
  have hcell : VecHeader vm tail =
      encodeLE 8 (ptrPack vm.data) ++
        (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail) := by
    simp [VecHeader, List.append_assoc]
  have hmv' : s.mem vv = some (encodeLE 8 (ptrPack vm.data) ++
      (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail)) := by
    rw [hmv, hcell]
  have hmv'' : s.mem vv = some (encodeLE 8 (ptrPack (.ptr db doff)) ++
      (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail)) := by
    rw [← hdata]; exact hmv'
  have hf0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr vv 0) :=
    fa_at s (.var 0) vv 0 _ (EvE.var h0) hmv' (by simp [hmv', encodeLE_length])
  have hld : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr db doff) :=
    EvE.load hf0 (load_ptr_cell s.mem vv db doff
      (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail)
      hmv'' hdb hdoff)
  have hcnt : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
      (.int ⟨64, false⟩ vm.count) :=
    EvE.load (fa_at s (.var 0) vv 8 _ (EvE.var h0) hmv' (by simp [encodeLE_length]; try omega))
      (load_u64_at s.mem vv 8 _ vm.count hmv' (by simp [encodeLE_length]; try omega)
        (by simp [VecHeader, List.drop_append, List.take_append, List.drop_eq_nil_of_le,
          encodeLE_length]) hcntlt)
  have hel : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 24))
      (.int ⟨64, false⟩ vm.elem) :=
    EvE.load (fa_at s (.var 0) vv 24 _ (EvE.var h0) hmv' (by simp [encodeLE_length]; try omega))
      (load_u64_at s.mem vv 24 _ vm.elem hmv' (by simp [encodeLE_length]; try omega)
        (by simp [VecHeader, List.drop_append, List.take_append, List.drop_eq_nil_of_le,
          encodeLE_length]) helemlt)
  have hmulv : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 24)))
      (.int ⟨64, false⟩ (vm.count * vm.elem)) :=
    EvE.bin hcnt hel (u64_mul_val vm.count vm.elem hmul)
  let s1 : State := { s with locals := s.locals.upd 3 (.int ⟨64, false⟩ (vm.count * vm.elem)) }
  have hset3 : ExS Gen.prog s (.set 3 (.bin .mul (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 8))
      (.load (.int ⟨64, false⟩) (.field (.var 0) 24)))) .normal s1 :=
    ExS.set hmulv
  have hl0 : s1.locals 0 = some (.ptr vv 0) := by simp [s1, Locals.upd, h0]
  have hl1 : s1.locals 1 = some (.ptr ndb ndoff) := by simp [s1, Locals.upd, h1]
  have hl3 : s1.locals 3 = some (.int ⟨64, false⟩ (vm.count * vm.elem)) := by
    simp [s1, Locals.upd]
  have hld1 : EvE Gen.prog s1 (.load .ptr (.field (.var 0) 0)) (.ptr db doff) := by
    have hf : EvE Gen.prog s1 (.field (.var 0) 0) (.ptr vv 0) :=
      fa_at s1 (.var 0) vv 0 _ (EvE.var hl0) hmv' (by simp [hmv', encodeLE_length])
    exact EvE.load hf (load_ptr_cell s.mem vv db doff
      (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail)
      hmv'' hdb hdoff)
  have hargs : EvArgs Gen.prog s1 [(.var 1), (.load .ptr (.field (.var 0) 0)), (.var 3)]
      [.ptr ndb ndoff, .ptr db doff, .int ⟨64, false⟩ (vm.count * vm.elem)] :=
    EvArgs.cons (EvE.var hl1) (EvArgs.cons hld1 (EvArgs.cons (EvE.var hl3) EvArgs.nil))
  obtain ⟨sc, hsc, hmemDst, hframe⟩ := memcpy_exs s.mem ndb db ndblk dblk ndoff doff
    (vm.count * vm.elem) hne hmnd hmdb hdst hsrc hmul
  have hsc' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_memcpy.params
        [.ptr ndb ndoff, .ptr db doff, .int ⟨64, false⟩ (vm.count * vm.elem)],
        s1.mem, s1.ro⟩ Gen.tobj_memcpy.body (.ret (some (.ptr ndb ndoff))) sc := by
    change ExS Gen.prog
      ⟨frameLocals Gen.tobj_memcpy.params
        [.ptr ndb ndoff, .ptr db doff, .int ⟨64, false⟩ (vm.count * vm.elem)],
        s.mem, s.ro⟩ Gen.tobj_memcpy.body (.ret (some (.ptr ndb ndoff))) sc
    rw [hro]
    exact hsc
  have hcall : ExS Gen.prog s1
      (.call none 17 [(.var 1), (.load .ptr (.field (.var 0) 0)), (.var 3)])
      .normal ({ s1 with mem := sc.mem } : State) :=
    ExS_call_discard (f := 17) (fn := Gen.tobj_memcpy) hargs (by rfl)
      (by simp [Gen.tobj_memcpy]) hsc'
  let s2 : State := { s1 with mem := sc.mem }
  refine ⟨s1, s2, hset3, hcall, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show sc.mem ndb = _
    exact hmemDst
  · show sc.mem vv = some (VecHeader vm tail)
    rw [hframe vv hvn]; exact hmv
  · show s2.locals 0 = s.locals 0; simp [s2, s1, Locals.upd]
  · show s2.locals 1 = s.locals 1; simp [s2, s1, Locals.upd]
  · show s2.locals 2 = s.locals 2; simp [s2, s1, Locals.upd]
  · show s2.locals 3 = _; simp [s2, s1, Locals.upd]
  · show s2.ro = s.ro; simp [s2, s1]


/-- Full `tobj_vec_reserve_core`: copy, then switch `data`/`cap`. -/
theorem tobj_vec_reserve_core_refines (s : State) (vv ndb : Nat) (vm : VecModel)
    (tail ndblk dblk : Block) (db doff ndoff newcap : Nat)
    (h0 : s.locals 0 = some (.ptr vv 0))
    (h1 : s.locals 1 = some (.ptr ndb ndoff))
    (h2 : s.locals 2 = some (.int ⟨64, false⟩ newcap))
    (hmv : s.mem vv = some (VecHeader vm tail))
    (hdata : vm.data = .ptr db doff)
    (hmdb : s.mem db = some dblk) (hmnd : s.mem ndb = some ndblk)
    (hdb : db < 4294967295) (hdoff : doff < 4294967296)
    (hne : ndb ≠ db) (hvn : vv ≠ ndb)
    (hmul : vm.count * vm.elem < 18446744073709551616)
    (hcntlt : vm.count < 18446744073709551616)
    (helemlt : vm.elem < 18446744073709551616)
    (hsrc : doff + vm.count * vm.elem ≤ dblk.length)
    (hdst : ndoff + vm.count * vm.elem ≤ ndblk.length)
    (hcapw : newcap < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_vec_reserve_core.body
        (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem ndb = some (splice ndblk ndoff ((dblk.drop doff).take (vm.count * vm.elem))) ∧
      s'.mem vv = some (VecHeader { vm with data := .ptr ndb ndoff, cap := newcap } tail) := by
  -- run the copy prefix
  obtain ⟨s1, s2, hset3, hcall, hmemDst, hmemV, hs2l0, hs2l1, hs2l2, hs2l3, hro2⟩ :=
    tobj_vec_reserve_copy_exs s vv ndb vm tail ndblk dblk db doff ndoff
      h0 h1 hmv hdata hmdb hmnd hdb hdoff hne hvn hmul hcntlt helemlt hsrc hdst hro
  -- locals after the copy
  have hl0 : s2.locals 0 = some (.ptr vv 0) := by rw [hs2l0]; exact h0
  have hl1 : s2.locals 1 = some (.ptr ndb ndoff) := by rw [hs2l1]; exact h1
  have hl2 : s2.locals 2 = some (.int ⟨64, false⟩ newcap) := by rw [hs2l2]; exact h2
  -- store data pointer at offset 0
  have hf0 : EvE Gen.prog s2 (.field (.var 0) 0) (.ptr vv 0) :=
    fa_at s2 (.var 0) vv 0 _ (EvE.var hl0) hmemV (by simp [VecHeader, encodeLE_length])
  obtain ⟨s3, hstoreD, hmem3, hro3, hl3⟩ :=
    store_ptrv_exs s2 (.field (.var 0) 0) (.var 1) vv 0 (.ptr ndb ndoff)
      (VecHeader vm tail) hf0 (EvE.var hl1) hmemV (by simp [VecHeader, encodeLE_length])
      (by rw [hro2]; exact hro)
  have hmem3V : s3.mem vv = some (encodeLE 8 (ptrPack (.ptr ndb ndoff)) ++
      (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail)) := by
    rw [hmem3]; simp [VecHeader, List.append_assoc]
  -- store cap at offset 16
  have hl3_0 : s3.locals 0 = some (.ptr vv 0) := by rw [hl3]; exact hl0
  have hl3_2 : s3.locals 2 = some (.int ⟨64, false⟩ newcap) := by rw [hl3]; exact hl2
  have hf16 : EvE Gen.prog s3 (.field (.var 0) 16) (.ptr vv 16) :=
    fa_at s3 (.var 0) vv 16 _ (EvE.var hl3_0) hmem3V
      (by simp [encodeLE_length]; omega)
  obtain ⟨s4, hstoreC, hmem4, hro4, hl4⟩ :=
    store_intK_exs s3 ⟨64, false⟩ 8 rfl (.field (.var 0) 16) (.var 2) vv 16
      (encodeLE 8 (ptrPack (.ptr ndb ndoff)) ++
        (encodeLE 8 vm.count ++ encodeLE 8 vm.cap ++ encodeLE 8 vm.elem ++ tail))
      newcap hf16 (EvE.var hl3_2) hmem3V
      (by simp [encodeLE_length]; omega) (by rw [hro3, hro2]; exact hro)
  -- return true
  have htrue : EvE Gen.prog s4
      (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1))
        (.const (.int ⟨8, false⟩ 0))) (.int ⟨8, false⟩ 1) :=
    EvE.cond (EvE.const _) (by rfl) (EvE.const _)
  have hret : ExS Gen.prog s4
      (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1))
        (.const (.int ⟨8, false⟩ 0))))) (.ret (some (.int ⟨8, false⟩ 1))) s4 :=
    ExS.ret htrue
  refine ⟨s4, ?_, ?_, ?_⟩
  · unfold Gen.tobj_vec_reserve_core
    dsimp only
    exact ExS.seq hset3 (ExS.seq hcall (ExS.seq hstoreD (ExS.seq hstoreC hret)))
  · rw [hmem4, hmem3]
    simp [Mem.upd, Ne.symm hvn]
    show s2.mem ndb = _
    exact hmemDst
  · rw [hmem4]
    simp [Mem.upd, VecHeader, List.take_append, List.drop_append, encodeLE_length,
      List.take_of_length_le, List.drop_eq_nil_of_le, List.append_assoc]

end Obj.C.Proofs
