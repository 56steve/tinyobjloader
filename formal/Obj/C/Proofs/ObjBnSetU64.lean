import Obj.C.Proofs.ObjBnAdd1
import Obj.C.Proofs.ObjTessAlign
import Obj.C.Proofs.ObjTessReflex
import Obj.C.Proofs.ObjMemcpy
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_set_u64` (fid 63)

```
tobj_bn_zero(a);
if (v == 0u) return;
a->d[0] = (uint32_t)(v & 0xFFFFFFFFu);
v >>= 32;
a->n = 1;
if (v != 0u) { a->d[1] = (uint32_t)(v & 0xFFFFFFFFu); a->n = 2; }
```
The result holds `v` as one or two limbs. -/

def bnSetCells (v : Nat) (x : Nat) : Nat :=
  if x = 0 then v % 4294967296 else if x = 1 then v / 4294967296 else 0

def bnSetCount (v : Nat) : Nat := if v / 4294967296 = 0 then 1 else 2

theorem binInt_shr_u64_32 (x : Nat) (hx : x < 18446744073709551616) :
    binInt .shr ⟨64, false⟩ (.int ⟨64, false⟩ x) (.int ⟨32, true⟩ 32)
      = .ok (.int ⟨64, false⟩ (x / 2 ^ 32)) := by
  have hkS : (⟨32, true⟩ : IntTy).toInt 32 = (32 : Int) := by
    simp [IntTy.toInt]
  have hg : ((decide (0 ≤ (32 : Int)) && decide ((32 : Int) < ((64 : Nat) : Int))) = true) := by
    decide
  simp only [binInt, intOf, if_true, hkS, guard, Res.bind_eq, Res.bind_ok, pure, Res.bind]
  rw [if_pos hg, if_neg (by decide : ¬ (BinOp.shr = BinOp.shl))]
  simp only [show ((32 : Int)).toNat = 32 from rfl, IntTy.wrap, IntTy.modulus]
  rfl

theorem evalBin_shr_u64_32 (x : Nat) (hx : x < 18446744073709551616) :
    evalBin .shr (some ⟨64, false⟩) (.int ⟨64, false⟩ x) (.int ⟨32, true⟩ 32)
      = .ok (.int ⟨64, false⟩ (x / 2 ^ 32)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  exact binInt_shr_u64_32 x hx

theorem u64_eq_val (a b : Nat) :
    evalBin .eq (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) =
      .ok (boolVal (decide (a = b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind]

theorem u64_ne_val (a b : Nat) :
    evalBin .ne (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) =
      .ok (boolVal (decide (a ≠ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind]

theorem cast_u64_u32_const (c : Nat) (h : c < 4294967296) :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ c) = .ok (.int ⟨64, false⟩ c) := by
  simp [evalCast, IntTy.modulus]; omega

theorem cast_u32_u64 (x : Nat) :
    evalCast ⟨32, false⟩ (.int ⟨64, false⟩ x) = .ok (.int ⟨32, false⟩ (x % 4294967296)) := by
  simp [evalCast, IntTy.modulus]

theorem band_mask32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := by
  have : (4294967295 : Nat) = 2 ^ 32 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- `(u32)(v & 0xFFFFFFFFu)` for a `u64` local `v`. -/
theorem low32_eval (s : State) (vl x : Nat) (hv : s.locals vl = some (.int ⟨64, false⟩ x)) :
    EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var vl)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295)))))
      (.int ⟨32, false⟩ (x % 4294967296)) := by
  have h1 : EvE Gen.prog s (.bin .band (some ⟨64, false⟩) (.var vl)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295))))
      (.int ⟨64, false⟩ (x % 4294967296)) := by
    have := EvE.bin (p := Gen.prog) (EvE.var hv)
      (EvE.cast (EvE.const _) (cast_u64_u32_const 4294967295 (by decide)))
      (evalBin_band_u64 x 4294967295)
    rwa [band_mask32] at this
  have h2 := EvE.cast h1 (cast_u32_u64 (x % 4294967296))
  simpa [Nat.mod_mod] using h2

/-- A call statement to a function whose body ends normally (no value). -/
theorem bn_call_void {p : Prog} {s : State} {f args vs fn s'}
    (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body .normal s') :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  refine ⟨max K1 K2 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [execStmt, h1 m (by omega), Res.bind_eq, Res.bind_ok,
    hf, hlen, ite_true, h2 m (by omega)]
  rfl

/-- **`tobj_bn_set_u64` stores `v` as one or two limbs.** From any 260-byte
    block, the body (returning early for `v = 0`) leaves limbs `bnSetCells v`
    and count `bnSetCount v`; no other block changes. -/
theorem tobj_bn_set_u64_refines (m : Mem) (ab : Nat) (blk : Block) (v : Nat)
    (hm : m ab = some blk) (hlen : 260 ≤ blk.length) (hv : v < 18446744073709551616) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_set_u64.params [.ptr ab 0, .int ⟨64, false⟩ v], m, false⟩
      Gen.tobj_bn_set_u64.body o s' ∧ (o = .normal ∨ o = .ret none) ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧
        BnCells b' (bnSetCells v) 64 ∧ BnCount b' (bnSetCount v)) ∧
      (∀ x, x ≠ ab → s'.mem x = m x) := by
  let s0 : State :=
    ⟨frameLocals Gen.tobj_bn_set_u64.params [.ptr ab 0, .int ⟨64, false⟩ v], m, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_set_u64, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ v) := by
    simp [s0, frameLocals, Gen.tobj_bn_set_u64, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- 1. tobj_bn_zero(a)
  obtain ⟨sz, hz, ⟨bz, hmz, hbzl, hzc, hzn⟩, hfrz, _⟩ := tobj_bn_zero_refines m ab blk hm hlen
  have hcall : ExS Gen.prog s0 (.call none 60 [(.var 0)]) .normal { s0 with mem := sz.mem } :=
    bn_call_void (EvArgs.cons (EvE.var l0) EvArgs.nil) rfl rfl hz
  let s1 : State := { s0 with mem := sz.mem }
  have hm1 : s1.mem ab = some bz := hmz
  have hbz : 260 ≤ bz.length := by omega
  have hfr1 : ∀ x, x ≠ ab → s1.mem x = m x := hfrz
  have hzero : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨64, false⟩ 0) := EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
  have hbody : Gen.tobj_bn_set_u64.body =
      .seq (.call none 60 [(.var 0)])
        (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
            (.ret none) .skip)
          (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.const (.int ⟨32, true⟩ 0)) 4)
              (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295))))))
            (.seq (.set 1 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 1))
                (.const (.int ⟨32, true⟩ 32)))))
              (.seq (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.const (.int ⟨32, true⟩ 1)))
                (.ite (.bin .ne (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
                  (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.const (.int ⟨32, true⟩ 1)) 4)
                      (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 1)
                        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295))))))
                    (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.const (.int ⟨32, true⟩ 2)))) .skip))))) := rfl
  rw [hbody]
  have l1s1 : s1.locals 1 = some (.int ⟨64, false⟩ v) := l1
  have l0s1 : s1.locals 0 = some (.ptr ab 0) := l0
  have heq := EvE.bin (p := Gen.prog) (EvE.var l1s1) hzero (u64_eq_val v 0)
  by_cases hv0 : v = 0
  · -- early return: the zeroed bignum is `v = 0`
    rw [show decide (v = 0) = true from by simpa using hv0] at heq
    refine ⟨s1, .ret none, ExS.seq hcall (ExS.seq_ret (ExS.ite heq (bc := true)
      (truthy_boolVal true) ExS.ret_none)), Or.inr rfl, ⟨bz, hm1, hbzl, ?_, ?_⟩, hfr1⟩
    · intro x hx; rw [hzc x hx]; subst hv0; simp [bnSetCells]
    · subst hv0; simpa [bnSetCount] using hzn
  · rw [show decide (v = 0) = false from by simpa using hv0] at heq
    have hpre : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨64, false⟩) (.var 1)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) (.ret none) .skip) .normal s1 :=
      ExS.ite heq (bc := false) (truthy_boolVal false) ExS.skip
    -- 3. d[0] = low 32 bits
    have hidx0 := bn_limb_index_e s1 0 ab bz 0 (.const (.int ⟨32, true⟩ 0)) l0s1 hm1 hbz (by omega)
      (EvE.const _)
    have hst0 := store_int s1.mem ab (4 * 0) bz hm1 ⟨32, false⟩ (v % 4294967296)
      (by simp [IntTy.bytes]; omega)
    let b0 := splice bz (4 * 0) (encodeLE 4 (v % 4294967296))
    let s2 : State := { s1 with mem := s1.mem.upd ab b0 }
    have hS0 : ExS Gen.prog s1 (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
        (.const (.int ⟨32, true⟩ 0)) 4) (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 1)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295)))))) .normal s2 :=
      ExS.store hidx0 (low32_eval s1 1 v l1s1) rfl (by simpa [IntTy.bytes] using hst0)
    have hb0l : 260 ≤ b0.length := by
      show 260 ≤ (splice bz (4 * 0) (encodeLE 4 (v % 4294967296))).length
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbz
    -- 4. v >>= 32
    have l1s2 : s2.locals 1 = some (.int ⟨64, false⟩ v) := l1
    have hshr : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 1)) (.const (.int ⟨32, true⟩ 32)))) (.int ⟨64, false⟩ (v / 2 ^ 32)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var l1s2) (cast_u64_u64 v hv)) (EvE.const _)
        (evalBin_shr_u64_32 v hv)) (cast_u64_u64 _ (by omega))
    let s3 : State := { s2 with locals := s2.locals.upd 1 (.int ⟨64, false⟩ (v / 2 ^ 32)) }
    have hS1 : ExS Gen.prog s2 (.set 1 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 1)) (.const (.int ⟨32, true⟩ 32))))) .normal s3 := ExS.set hshr
    have l0s3 : s3.locals 0 = some (.ptr ab 0) := by simpa [s3, s2, s1, Locals.upd] using l0
    have l1s3 : s3.locals 1 = some (.int ⟨64, false⟩ (v / 2 ^ 32)) := by simp [s3, Locals.upd]
    have hm3 : s3.mem ab = some b0 := Mem.upd_same _ _ _
    -- 5. n = 1
    have hst1 := store_int s3.mem ab 256 b0 hm3 ⟨32, true⟩ 1 (by simp [IntTy.bytes]; omega)
    let b1 := splice b0 256 (encodeLE 4 1)
    let s4 : State := { s3 with mem := s3.mem.upd ab b1 }
    have hS2 : ExS Gen.prog s3 (.store (.int ⟨32, true⟩) (.field (.var 0) 256)
        (.const (.int ⟨32, true⟩ 1))) .normal s4 :=
      ExS.store (fa_at s3 (.var 0) ab 256 b0 (EvE.var l0s3) hm3 (by omega)) (EvE.const _) rfl
        (by simpa [IntTy.bytes] using hst1)
    have hb1l : 260 ≤ b1.length := by
      show 260 ≤ (splice b0 256 (encodeLE 4 1)).length
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hb0l
    have hm4 : s4.mem ab = some b1 := Mem.upd_same _ _ _
    have l0s4 : s4.locals 0 = some (.ptr ab 0) := l0s3
    have l1s4 : s4.locals 1 = some (.int ⟨64, false⟩ (v / 2 ^ 32)) := l1s3
    have hcells1 : ∀ x, x < 64 → bnLimbBytes b1 x =
        encodeLE 4 (if x = 0 then v % 4294967296 else 0) := by
      intro x hx
      show bnLimbBytes (splice b0 256 (encodeLE 4 1)) x = _
      rw [bnLimb_write_count b0 x 1 hx hb0l]
      show bnLimbBytes (splice bz (4 * 0) (encodeLE 4 (v % 4294967296))) x = _
      by_cases hx0 : x = 0
      · subst hx0; rw [bnLimb_write_same bz 0 _ (by omega)]; simp
      · rw [bnLimb_write_other bz 0 x _ (by omega) hx0, hzc x hx]; simp [hx0]
    have hfr4 : ∀ x, x ≠ ab → s4.mem x = m x := by
      intro x hx
      show (s3.mem.upd ab b1) x = _
      rw [Mem.upd_ne _ _ hx]
      show (s1.mem.upd ab b0) x = _
      rw [Mem.upd_ne _ _ hx]; exact hfr1 x hx
    have hzero4 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
        (.int ⟨64, false⟩ 0) := EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
    have hne := EvE.bin (p := Gen.prog) (EvE.var l1s4) hzero4 (u64_ne_val (v / 2 ^ 32) 0)
    have hhi : v / 2 ^ 32 = v / 4294967296 := by simp
    by_cases hh : v / 2 ^ 32 = 0
    · rw [show decide (v / 2 ^ 32 ≠ 0) = false from by simpa using hh] at hne
      refine ⟨s4, .normal, ExS.seq hcall (ExS.seq hpre (ExS.seq hS0 (ExS.seq hS1 (ExS.seq hS2
        (ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip))))), Or.inl rfl,
        ⟨b1, hm4, ?_, ?_, ?_⟩, hfr4⟩
      · show (splice b0 256 (encodeLE 4 1)).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice bz (4 * 0) (encodeLE 4 (v % 4294967296))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbzl
      · intro x hx
        rw [hcells1 x hx]
        by_cases hx0 : x = 0
        · simp [bnSetCells, hx0]
        · by_cases hx1 : x = 1
          · have hh' : v / 4294967296 = 0 := by rw [← hhi]; exact hh
            simp [bnSetCells, hx1, hh']
          · simp [bnSetCells, hx0, hx1]
      · have hh' : v / 4294967296 = 0 := by rw [← hhi]; exact hh
        have : bnSetCount v = 1 := by simp [bnSetCount, hh']
        rw [this]; exact bnCount_write_same b0 1 hb0l
    · rw [show decide (v / 2 ^ 32 ≠ 0) = true from by simpa using hh] at hne
      have hhlt : v / 2 ^ 32 < 4294967296 := by omega
      have hidx1 := bn_limb_index_e s4 0 ab b1 1 (.const (.int ⟨32, true⟩ 1)) l0s4 hm4 hb1l
        (by omega) (EvE.const _)
      have hlow := low32_eval s4 1 (v / 2 ^ 32) l1s4
      rw [Nat.mod_eq_of_lt hhlt] at hlow
      have hst2 := store_int s4.mem ab (4 * 1) b1 hm4 ⟨32, false⟩ (v / 2 ^ 32)
        (by simp [IntTy.bytes]; omega)
      let b2 := splice b1 (4 * 1) (encodeLE 4 (v / 2 ^ 32))
      let s5 : State := { s4 with mem := s4.mem.upd ab b2 }
      have hS3 : ExS Gen.prog s4 (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
          (.const (.int ⟨32, true⟩ 1)) 4) (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 1)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295)))))) .normal s5 :=
        ExS.store hidx1 hlow rfl (by simpa [IntTy.bytes] using hst2)
      have hb2l : 260 ≤ b2.length := by
        show 260 ≤ (splice b1 (4 * 1) (encodeLE 4 (v / 2 ^ 32))).length
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hb1l
      have hm5 : s5.mem ab = some b2 := Mem.upd_same _ _ _
      have l0s5 : s5.locals 0 = some (.ptr ab 0) := l0s4
      have hst3 := store_int s5.mem ab 256 b2 hm5 ⟨32, true⟩ 2 (by simp [IntTy.bytes]; omega)
      let b3 := splice b2 256 (encodeLE 4 2)
      have hS4 : ExS Gen.prog s5 (.store (.int ⟨32, true⟩) (.field (.var 0) 256)
          (.const (.int ⟨32, true⟩ 2))) .normal { s5 with mem := s5.mem.upd ab b3 } :=
        ExS.store (fa_at s5 (.var 0) ab 256 b2 (EvE.var l0s5) hm5 (by omega)) (EvE.const _) rfl
          (by simpa [IntTy.bytes] using hst3)
      refine ⟨{ s5 with mem := s5.mem.upd ab b3 }, .normal,
        ExS.seq hcall (ExS.seq hpre (ExS.seq hS0 (ExS.seq hS1 (ExS.seq hS2
          (ExS.ite hne (bc := true) (truthy_boolVal true) (ExS.seq hS3 hS4)))))), Or.inl rfl,
        ⟨b3, Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
      · show (splice b2 256 (encodeLE 4 2)).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice b1 (4 * 1) (encodeLE 4 (v / 2 ^ 32))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice b0 256 (encodeLE 4 1)).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice bz (4 * 0) (encodeLE 4 (v % 4294967296))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbzl
      · intro x hx
        show bnLimbBytes (splice b2 256 (encodeLE 4 2)) x = _
        rw [bnLimb_write_count b2 x 2 hx hb2l]
        show bnLimbBytes (splice b1 (4 * 1) (encodeLE 4 (v / 2 ^ 32))) x = _
        by_cases hx1 : x = 1
        · subst hx1; rw [bnLimb_write_same b1 1 _ (by omega)]; simp [bnSetCells, hhi]
        · rw [bnLimb_write_other b1 1 x _ (by omega) hx1, hcells1 x hx]
          by_cases hx0 : x = 0
          · simp [bnSetCells, hx0]
          · simp [bnSetCells, hx0, hx1]
      · have hh' : v / 4294967296 ≠ 0 := by rw [← hhi]; exact hh
        have : bnSetCount v = 2 := by simp [bnSetCount, hh']
        rw [this]; exact bnCount_write_same b2 2 hb2l
      · intro x hx
        show (s5.mem.upd ab b3) x = _
        rw [Mem.upd_ne _ _ hx]
        show (s4.mem.upd ab b2) x = _
        rw [Mem.upd_ne _ _ hx]; exact hfr4 x hx

end Obj.C.Proofs
