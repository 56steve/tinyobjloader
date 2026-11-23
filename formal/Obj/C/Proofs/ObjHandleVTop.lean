import Obj.C.Proofs.ObjAlloc
import Obj.C.Proofs.ObjEmitFace
namespace Obj.C.Proofs
open Obj.C Obj

/-- **Topology core for `v`**: with room in `av` and under the vertex cap, one
    call increments `av.count` by 3 and returns true. -/
theorem tobj_handle_v_top_f_refines (s : State) (vb count cap : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (hm : s.mem vb = some blk)
    (hcnt : (blk.drop 128).take 8 = encodeLE 8 count)
    (hcap : (blk.drop 32).take 8 = encodeLE 8 cap)
    (hlen : 136 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hcaplt : cap < 18446744073709551616)
    (hadd : count + 3 < 18446744073709551616)
    (hroom : count / 3 < cap)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_handle_v_top_f.body
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk 128 (encodeLE 8 (count + 3))) ∧
      s'.ro = s.ro := by
  -- count and cap loads
  have hp120 : ptrAddN s.mem (.ptr vb 0) 120 = .ok (.ptr vb 120) := by
    simp [ptrAddN, hm]; omega
  have hp128 : ptrAddN s.mem (.ptr vb 120) 8 = .ok (.ptr vb 128) := by
    simp [ptrAddN, hm]; omega
  have hf120 : EvE Gen.prog s (.field (.field (.var 0) 120) 8) (.ptr vb 128) :=
    EvE.field (EvE.field (EvE.var h0) hp120) hp128
  have hcntv : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
      (.int ⟨64, false⟩ count) :=
    EvE.load hf120 (load_u64_at s.mem vb 128 blk count hm (by omega) hcnt hcountlt)
  have hp32a : ptrAddN s.mem (.ptr vb 0) 32 = .ok (.ptr vb 32) := by
    simp [ptrAddN, hm]; omega
  have hp32b : ptrAddN s.mem (.ptr vb 32) 0 = .ok (.ptr vb 32) := by
    simp [ptrAddN, hm]; omega
  have hf32 : EvE Gen.prog s (.field (.field (.var 0) 32) 0) (.ptr vb 32) :=
    EvE.field (EvE.field (EvE.var h0) hp32a) hp32b
  have hcapv : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 0))
      (.int ⟨64, false⟩ cap) :=
    EvE.load hf32 (load_u64_at s.mem vb 32 blk cap hm (by omega) hcap hcaplt)
  have hc3 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨64, false⟩ 3) :=
    EvE.cast (EvE.const _) (cast_u64_u32 3 (by omega))
  have hdiv : EvE Gen.prog s
      (.bin .div (some ⟨64, false⟩)
        (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (count / 3)) :=
    EvE.bin hcntv hc3 (u64_div_val count 3 (by omega) hcountlt (by omega))
  have hge : EvE Gen.prog s
      (.bin .ge (some ⟨64, false⟩)
        (.bin .div (some ⟨64, false⟩)
          (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
        (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 0)))
      (boolVal (decide (count / 3 ≥ cap))) :=
    EvE.bin hdiv hcapv (u64_ge_val (count / 3) cap)
  have hskip : ExS Gen.prog s
      (.ite (.bin .ge (some ⟨64, false⟩)
        (.bin .div (some ⟨64, false⟩)
          (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
        (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 0)))
        (.seq (.call none 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))])
          (.ret (some (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1))
            (.const (.int ⟨8, false⟩ 0))))))
        .skip) .normal s := by
    refine ExS.ite (bc := decide (count / 3 ≥ cap)) hge (by cases decide (count / 3 ≥ cap) <;> rfl) ?_
    rw [if_neg (by simp [hroom])]
    exact ExS.skip
  -- increment and store
  have hcnt2 : EvE Gen.prog s (.cast ⟨64, false⟩
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
      (.int ⟨64, false⟩ count) := by
    exact EvE.cast hcntv (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus, Nat.mod_eq_of_lt hcountlt])
  have hc3' : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ 3) :=
    EvE.cast hc3 (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus,
        Nat.mod_eq_of_lt (show 3 < 18446744073709551616 by omega)])
  have haddv : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      (.int ⟨64, false⟩ (count + 3)) :=
    EvE.bin hcnt2 hc3' (u64_add_val count 3 hadd)
  have hstoreVal : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
      (.int ⟨64, false⟩ (count + 3)) :=
    EvE.cast haddv (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus, Nat.mod_eq_of_lt hadd])
  have hfa : EvE Gen.prog s
      (.field (.field (.var 0) 120) 8) (.ptr vb 128) := hf120
  obtain ⟨s2, hstore, hmem2, hro2, -⟩ :=
    store_intK_exs s ⟨64, false⟩ 8 rfl (.field (.field (.var 0) 120) 8)
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
      vb 128 blk (count + 3) hfa hstoreVal hm (by omega) hro
  have hret : ExS Gen.prog s2
      (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1))
        (.const (.int ⟨8, false⟩ 0))))) (.ret (some (.int ⟨8, false⟩ 1))) s2 :=
    ExS.ret (EvE.cond (EvE.const _) (by rfl) (EvE.const _))
  refine ⟨s2, ?_, ?_, ?_⟩
  · unfold Gen.tobj_handle_v_top_f
    dsimp only
    exact ExS.seq hskip (ExS.seq hstore hret)
  · rw [hmem2]; simp [splice, encodeLE_length]
  · rw [hro2]

/-- **Topology core for `v`**: with room in `av` and under the vertex cap, one
    call increments `av.count` by 3 and returns true. -/
theorem tobj_handle_v_top_d_refines (s : State) (vb count cap : Nat) (blk : Block)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (hm : s.mem vb = some blk)
    (hcnt : (blk.drop 128).take 8 = encodeLE 8 count)
    (hcap : (blk.drop 32).take 8 = encodeLE 8 cap)
    (hlen : 136 ≤ blk.length)
    (hcountlt : count < 18446744073709551616)
    (hcaplt : cap < 18446744073709551616)
    (hadd : count + 3 < 18446744073709551616)
    (hroom : count / 3 < cap)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_handle_v_top_d.body
      (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem vb = some (splice blk 128 (encodeLE 8 (count + 3))) ∧
      s'.ro = s.ro := by
  -- count and cap loads
  have hp120 : ptrAddN s.mem (.ptr vb 0) 120 = .ok (.ptr vb 120) := by
    simp [ptrAddN, hm]; omega
  have hp128 : ptrAddN s.mem (.ptr vb 120) 8 = .ok (.ptr vb 128) := by
    simp [ptrAddN, hm]; omega
  have hf120 : EvE Gen.prog s (.field (.field (.var 0) 120) 8) (.ptr vb 128) :=
    EvE.field (EvE.field (EvE.var h0) hp120) hp128
  have hcntv : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
      (.int ⟨64, false⟩ count) :=
    EvE.load hf120 (load_u64_at s.mem vb 128 blk count hm (by omega) hcnt hcountlt)
  have hp32a : ptrAddN s.mem (.ptr vb 0) 32 = .ok (.ptr vb 32) := by
    simp [ptrAddN, hm]; omega
  have hp32b : ptrAddN s.mem (.ptr vb 32) 0 = .ok (.ptr vb 32) := by
    simp [ptrAddN, hm]; omega
  have hf32 : EvE Gen.prog s (.field (.field (.var 0) 32) 0) (.ptr vb 32) :=
    EvE.field (EvE.field (EvE.var h0) hp32a) hp32b
  have hcapv : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 0))
      (.int ⟨64, false⟩ cap) :=
    EvE.load hf32 (load_u64_at s.mem vb 32 blk cap hm (by omega) hcap hcaplt)
  have hc3 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨64, false⟩ 3) :=
    EvE.cast (EvE.const _) (cast_u64_u32 3 (by omega))
  have hdiv : EvE Gen.prog s
      (.bin .div (some ⟨64, false⟩)
        (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (count / 3)) :=
    EvE.bin hcntv hc3 (u64_div_val count 3 (by omega) hcountlt (by omega))
  have hge : EvE Gen.prog s
      (.bin .ge (some ⟨64, false⟩)
        (.bin .div (some ⟨64, false⟩)
          (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
        (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 0)))
      (boolVal (decide (count / 3 ≥ cap))) :=
    EvE.bin hdiv hcapv (u64_ge_val (count / 3) cap)
  have hskip : ExS Gen.prog s
      (.ite (.bin .ge (some ⟨64, false⟩)
        (.bin .div (some ⟨64, false⟩)
          (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
        (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 0)))
        (.seq (.call none 22 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))])
          (.ret (some (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1))
            (.const (.int ⟨8, false⟩ 0))))))
        .skip) .normal s := by
    refine ExS.ite (bc := decide (count / 3 ≥ cap)) hge (by cases decide (count / 3 ≥ cap) <;> rfl) ?_
    rw [if_neg (by simp [hroom])]
    exact ExS.skip
  -- increment and store
  have hcnt2 : EvE Gen.prog s (.cast ⟨64, false⟩
      (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
      (.int ⟨64, false⟩ count) := by
    exact EvE.cast hcntv (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus, Nat.mod_eq_of_lt hcountlt])
  have hc3' : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ 3) :=
    EvE.cast hc3 (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus,
        Nat.mod_eq_of_lt (show 3 < 18446744073709551616 by omega)])
  have haddv : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      (.int ⟨64, false⟩ (count + 3)) :=
    EvE.bin hcnt2 hc3' (u64_add_val count 3 hadd)
  have hstoreVal : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
      (.int ⟨64, false⟩ (count + 3)) :=
    EvE.cast haddv (by
      simp [evalCast, IntTy.wrap, u64, IntTy.modulus, Nat.mod_eq_of_lt hadd])
  have hfa : EvE Gen.prog s
      (.field (.field (.var 0) 120) 8) (.ptr vb 128) := hf120
  obtain ⟨s2, hstore, hmem2, hro2, -⟩ :=
    store_intK_exs s ⟨64, false⟩ 8 rfl (.field (.field (.var 0) 120) 8)
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 120) 8)))
        (.cast ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))))
      vb 128 blk (count + 3) hfa hstoreVal hm (by omega) hro
  have hret : ExS Gen.prog s2
      (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1))
        (.const (.int ⟨8, false⟩ 0))))) (.ret (some (.int ⟨8, false⟩ 1))) s2 :=
    ExS.ret (EvE.cond (EvE.const _) (by rfl) (EvE.const _))
  refine ⟨s2, ?_, ?_, ?_⟩
  · unfold Gen.tobj_handle_v_top_d
    dsimp only
    exact ExS.seq hskip (ExS.seq hstore hret)
  · rw [hmem2]; simp [splice, encodeLE_length]
  · rw [hro2]

end Obj.C.Proofs
