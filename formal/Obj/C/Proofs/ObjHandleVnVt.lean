import Obj.C.Proofs.ObjHandleVTop
namespace Obj.C.Proofs
open Obj.C Obj

/-- Generic `count += k` body used by the `vn`/`vt` topology cores. -/
theorem count_inc_body_exs (s : State) (vb off count k : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (hm : s.mem vb = some blk)
    (hcell : (blk.drop (off + 8)).take 8 = encodeLE 8 count)
    (hlen : off + 8 + 8 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hadd : count + k < 18446744073709551616)
    (hk : k < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.store (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8)
          (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
            (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8)))
            (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))))))
        (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1))
          (.const (.int ⟨8, false⟩ 0))))))
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk (off + 8) (encodeLE 8 (count + k))) ∧
      s'.ro = s.ro := by
  have hp1 : ptrAddN s.mem (.ptr vb 0) off = .ok (.ptr vb off) := by
    simp [ptrAddN, hm]; omega
  have hp2 : ptrAddN s.mem (.ptr vb off) 8 = .ok (.ptr vb (off + 8)) := by
    simp [ptrAddN, hm]; omega
  have hf : EvE Gen.prog s (.field (.field (.var 0) off) 8) (.ptr vb (off + 8)) :=
    EvE.field (EvE.field (EvE.var h0) hp1) hp2
  have hcnt : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8))
      (.int ⟨64, false⟩ count) :=
    EvE.load hf (load_u64_at s.mem vb (off + 8) blk count hm (by omega) hcell hcountlt)
  have hc1 : EvE Gen.prog s (.cast ⟨64, false⟩
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8)))
      (.int ⟨64, false⟩ count) :=
    EvE.cast hcnt (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus, Nat.mod_eq_of_lt hcountlt])
  have hck : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))
      (.int ⟨64, false⟩ k) :=
    EvE.cast (EvE.const _) (cast_u64_u32 k hk)
  have hc2 : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))
      (.int ⟨64, false⟩ k) :=
    EvE.cast hck (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : k < 18446744073709551616)])
  have haddv : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))))
      (.int ⟨64, false⟩ (count + k)) :=
    EvE.bin hc1 hc2 (u64_add_val count k hadd)
  have hval : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))))
      (.int ⟨64, false⟩ (count + k)) :=
    EvE.cast haddv (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus, Nat.mod_eq_of_lt hadd])
  obtain ⟨s2, hstore, hmem2, hro2, -⟩ :=
    store_intK_exs s ⟨64, false⟩ 8 rfl (.field (.field (.var 0) off) 8)
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) off) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))))))
      vb (off + 8) blk (count + k) hf hval hm (by omega) hro
  have hret : ExS Gen.prog s2
      (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1))
        (.const (.int ⟨8, false⟩ 0))))) (.ret (some (.int ⟨8, false⟩ 1))) s2 :=
    ExS.ret (EvE.cond (EvE.const _) (by rfl) (EvE.const _))
  refine ⟨s2, ExS.seq hstore hret, ?_, ?_⟩
  · rw [hmem2]; simp [splice, encodeLE_length]
  · rw [hro2]

theorem tobj_handle_vn_top_f_refines (s : State) (vb count : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0)) (hm : s.mem vb = some blk)
    (hcell : (blk.drop 192).take 8 = encodeLE 8 count)
    (hlen : 200 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hadd : count + 3 < 18446744073709551616) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_handle_vn_top_f.body
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk 192 (encodeLE 8 (count + 3))) ∧ s'.ro = s.ro := by
  unfold Gen.tobj_handle_vn_top_f; dsimp only
  exact count_inc_body_exs s vb 184 count 3 blk h0 hm hcell hlen hcountlt hadd (by omega) hro

theorem tobj_handle_vn_top_d_refines (s : State) (vb count : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0)) (hm : s.mem vb = some blk)
    (hcell : (blk.drop 192).take 8 = encodeLE 8 count)
    (hlen : 200 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hadd : count + 3 < 18446744073709551616) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_handle_vn_top_d.body
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk 192 (encodeLE 8 (count + 3))) ∧ s'.ro = s.ro := by
  unfold Gen.tobj_handle_vn_top_d; dsimp only
  exact count_inc_body_exs s vb 184 count 3 blk h0 hm hcell hlen hcountlt hadd (by omega) hro

theorem tobj_handle_vt_top_f_refines (s : State) (vb count : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0)) (hm : s.mem vb = some blk)
    (hcell : (blk.drop 224).take 8 = encodeLE 8 count)
    (hlen : 232 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hadd : count + 2 < 18446744073709551616) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_handle_vt_top_f.body
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk 224 (encodeLE 8 (count + 2))) ∧ s'.ro = s.ro := by
  unfold Gen.tobj_handle_vt_top_f; dsimp only
  exact count_inc_body_exs s vb 216 count 2 blk h0 hm hcell hlen hcountlt hadd (by omega) hro

theorem tobj_handle_vt_top_d_refines (s : State) (vb count : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0)) (hm : s.mem vb = some blk)
    (hcell : (blk.drop 224).take 8 = encodeLE 8 count)
    (hlen : 232 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hadd : count + 2 < 18446744073709551616) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_handle_vt_top_d.body
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk 224 (encodeLE 8 (count + 2))) ∧ s'.ro = s.ro := by
  unfold Gen.tobj_handle_vt_top_d; dsimp only
  exact count_inc_body_exs s vb 216 count 2 blk h0 hm hcell hlen hcountlt hadd (by omega) hro

end Obj.C.Proofs
