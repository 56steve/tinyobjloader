import Mathlib.Tactic
import Obj.C.Proofs.ObjBnDparts
import Obj.C.Proofs.ObjMemcpy
import Obj.C.Proofs.ObjTessCoreScratchCap
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_value_frac` (fid 73)

```
tobj_bn_set_u64(N, p->m);
tobj_bn_set_u64(D, 1u);
if (p->e > 0) tobj_bn_shl(N, p->e); else if (p->e < 0) tobj_bn_shl(D, -p->e);
```
For a finite nonzero decomposition, `N / D = m · 2^e` exactly. -/

/-- A call statement whose callee returns without a value (`.normal` or `.ret none`). -/
theorem bn_call_void_ret {p : Prog} {s : State} {f args vs fn s'}
    (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body (.ret none) s') :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  refine ⟨max K1 K2 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [execStmt, h1 m (by omega), Res.bind_eq, Res.bind_ok,
    hf, hlen, ite_true, h2 m (by omega)]
  rfl

theorem bn_call_void_or {p : Prog} {s : State} {f args vs fn s' o}
    (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o s')
    (ho : o = .normal ∨ o = .ret none) :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  rcases ho with rfl | rfl
  · exact bn_call_void hargs hf hlen hbody
  · exact bn_call_void_ret hargs hf hlen hbody

/-- `set_u64` leaves a representation of `v`. -/
theorem bnRep_of_set (b : Block) (v : Nat) (hv : v < 18446744073709551616) (hl : 260 ≤ b.length)
    (hc : BnCells b (bnSetCells v) 64) (hn : BnCount b (bnSetCount v)) : BnRep b v := by
  refine ⟨hl, bnSetCells v, bnSetCount v, hc, ?_, hn, bnSet_norm v, ?_, bnSet_value v hv⟩
  · intro i _
    unfold bnSetCells bnB
    split
    · exact Nat.mod_lt _ (by decide)
    · split
      · omega
      · decide
  · unfold bnSetCount; split <;> omega

theorem i32_cmp0_int (e : Int) (he : -2147483648 ≤ e ∧ e ≤ 2147483647) :
    evalBin .gt (some ⟨32, true⟩) (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e)) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (e > 0))) ∧
    evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e)) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (e < 0))) := by
  have ht : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e) = e := toInt_i32_wrap e he
  constructor <;>
  · unfold evalBin
    rw [if_neg (by simp [isPtr])]
    unfold evalBinInt
    simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
      show (⟨32, true⟩ : IntTy).signed = true from rfl, ht]
    simp [IntTy.toInt]

theorem wrap_pos (e : Int) (h0 : 0 < e) (h1 : e ≤ 2147483647) :
    IntTy.wrap ⟨32, true⟩ e = e.toNat := by
  simp [IntTy.wrap, IntTy.modulus]; omega

theorem i32_neg_wrap (e : Int) (h0 : e < 0) (h1 : -2147483647 ≤ e) :
    evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e)) =
      .ok (.int ⟨32, true⟩ (-e).toNat) := by
  have ht : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e) = e := toInt_i32_wrap e ⟨by omega, by omega⟩
  simp only [evalUn, intOf, Res.bind_eq, ite_true, Res.bind_ok]
  rw [ht]
  have hr : arith ⟨32, true⟩ (-e) = .ok (.int ⟨32, true⟩ (-e).toNat) := by
    simp only [arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal, ite_true,
      show (⟨32, true⟩ : IntTy).signed = true from rfl]
    rw [if_pos (by simp; omega)]
    simp [IntTy.wrap, IntTy.modulus]; omega
  exact hr

theorem pow2_fit (a b : Nat) (ha : a < 2 ^ 53) (hb : b ≤ 1074) : a * 2 ^ b < bnB ^ 63 := by
  have h1 : a * 2 ^ b < 2 ^ 53 * 2 ^ b := Nat.mul_lt_mul_of_pos_right ha (by positivity)
  have h2 : 2 ^ 53 * 2 ^ b ≤ 2 ^ 2016 := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (2 : Nat) ^ 2016 = bnB ^ 63 := by
    rw [show bnB = 2 ^ 32 from rfl, ← pow_mul]
  omega

/-- **`tobj_value_frac` builds `N / D = m · 2^e`.** For a decomposition with
    `1 ≤ m < 2^53` and `-1074 ≤ e ≤ 971` in a struct block `pd`, and two
    distinct bignum blocks `nb`, `db`, the body leaves `N = m · 2^max(e,0)` and
    `D = 2^max(-e,0)` (as normalized representations), touching only `nb`, `db`. -/
theorem tobj_value_frac_rep (mm : Mem) (pd nb db : Nat) (pblk nblk dblk : Block) (d : DP)
    (hmp : mm pd = some pblk) (hmn : mm nb = some nblk) (hmd : mm db = some dblk)
    (hpl : 32 ≤ pblk.length) (hnl : 260 ≤ nblk.length) (hdl : 260 ≤ dblk.length)
    (hcells : DpCells pblk d) (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53)
    (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hpn : pd ≠ nb) (hpd : pd ≠ db) (hnd : nb ≠ db) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_value_frac.params [.ptr pd 0, .ptr nb 0, .ptr db 0], mm, false⟩
      Gen.tobj_value_frac.body .normal s' ∧
      (∃ b', s'.mem nb = some b' ∧ BnRep b' (d.m * 2 ^ d.e.toNat)) ∧
      (∃ b', s'.mem db = some b' ∧ BnRep b' (2 ^ (-d.e).toNat)) ∧
      (∀ x, x ≠ nb → x ≠ db → s'.mem x = mm x) := by
  obtain ⟨_, hfm, hfe, _, _, _⟩ := hcells
  let s0 : State :=
    ⟨frameLocals Gen.tobj_value_frac.params [.ptr pd 0, .ptr nb 0, .ptr db 0], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr pd 0) := by
    simp [s0, frameLocals, Gen.tobj_value_frac, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr nb 0) := by
    simp [s0, frameLocals, Gen.tobj_value_frac, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr db 0) := by
    simp [s0, frameLocals, Gen.tobj_value_frac, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hmlt : d.m < 18446744073709551616 := by omega
  -- set_u64(N, m)
  have hmE : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 8)) (.int ⟨64, false⟩ d.m) :=
    EvE.load (fa_at s0 (.var 0) pd 8 pblk (EvE.var l0) hmp (by omega))
      (load_u64_at_cdx mm pd 8 pblk d.m hmp (by omega) hfm hmlt)
  obtain ⟨sN, oN, hrN, hoN, ⟨bN, hmbN, hlbN, hcN, hnN⟩, hfrN⟩ :=
    tobj_bn_set_u64_refines mm nb nblk d.m hmn hnl hmlt
  have hc1 : ExS Gen.prog s0 (.call none 63 [(.var 1), (.load (.int ⟨64, false⟩) (.field (.var 0) 8))])
      .normal { s0 with mem := sN.mem } :=
    bn_call_void_or (EvArgs.cons (EvE.var l1) (EvArgs.cons hmE EvArgs.nil)) rfl rfl hrN hoN
  let s1 : State := { s0 with mem := sN.mem }
  have hrepN : BnRep bN d.m := bnRep_of_set bN d.m hmlt (by omega) hcN hnN
  -- set_u64(D, 1)
  have hmd1 : s1.mem db = some dblk := by show sN.mem db = _; rw [hfrN db (Ne.symm hnd)]; exact hmd
  obtain ⟨sD, oD, hrD, hoD, ⟨bD, hmbD, hlbD, hcD, hnD⟩, hfrD⟩ :=
    tobj_bn_set_u64_refines s1.mem db dblk 1 hmd1 hdl (by decide)
  have l2s1 : s1.locals 2 = some (.ptr db 0) := l2
  have hc2 : ExS Gen.prog s1 (.call none 63 [(.var 2), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))])
      .normal { s1 with mem := sD.mem } :=
    bn_call_void_or (EvArgs.cons (EvE.var l2s1) (EvArgs.cons
      (EvE.cast (EvE.const _) (cast_u64_u32_const 1 (by decide))) EvArgs.nil)) rfl rfl hrD hoD
  let s2 : State := { s1 with mem := sD.mem }
  have hrepD : BnRep bD 1 := bnRep_of_set bD 1 (by decide) (by omega) hcD hnD
  have hmN2 : s2.mem nb = some bN := by show sD.mem nb = _; rw [hfrD nb hnd]; exact hmbN
  have hmP2 : s2.mem pd = some pblk := by
    show sD.mem pd = _; rw [hfrD pd hpd]; show sN.mem pd = _; rw [hfrN pd hpn]; exact hmp
  have l0s2 : s2.locals 0 = some (.ptr pd 0) := l0
  have l1s2 : s2.locals 1 = some (.ptr nb 0) := l1
  have l2s2 : s2.locals 2 = some (.ptr db 0) := l2
  have hfr2 : ∀ x, x ≠ nb → x ≠ db → s2.mem x = mm x := by
    intro x h1 h2; show sD.mem x = _; rw [hfrD x h2]; show sN.mem x = _; rw [hfrN x h1]
  have heE : EvE Gen.prog s2 (.load (.int ⟨32, true⟩) (.field (.var 0) 16))
      (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ d.e)) :=
    EvE.load (fa_at s2 (.var 0) pd 16 pblk (EvE.var l0s2) hmP2 (by omega))
      (load_i32_at s2.mem pd 16 pblk _ hmP2 (by omega) hfe
        (by simp [IntTy.wrap, IntTy.modulus]; omega))
  obtain ⟨hgt, hlt⟩ := i32_cmp0_int d.e ⟨by omega, by omega⟩
  have hG := EvE.bin (p := Gen.prog) heE (EvE.const (.int ⟨32, true⟩ 0)) hgt
  have hbody : Gen.tobj_value_frac.body =
      .seq (.call none 63 [(.var 1), (.load (.int ⟨64, false⟩) (.field (.var 0) 8))])
        (.seq (.call none 63 [(.var 2), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))])
          (.ite (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 16))
              (.const (.int ⟨32, true⟩ 0)))
            (.call none 67 [(.var 1), (.load (.int ⟨32, true⟩) (.field (.var 0) 16))])
            (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 16))
                (.const (.int ⟨32, true⟩ 0)))
              (.call none 67 [(.var 2), (.un .neg ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 16)))])
              .skip))) := rfl
  rw [hbody]
  by_cases hpos : d.e > 0
  · rw [show decide (d.e > 0) = true from by simpa using hpos] at hG
    have hk : d.e.toNat < 1984 := by omega
    obtain ⟨sS, hrS, ⟨bS, hmS, _, hrepS⟩, hfrS⟩ :=
      tobj_bn_shl_rep s2.mem nb bN d.m d.e.toNat hmN2 hrepN hk
        (pow2_fit d.m d.e.toNat hm53 (by omega))
    have heE' : EvE Gen.prog s2 (.load (.int ⟨32, true⟩) (.field (.var 0) 16)) (.int ⟨32, true⟩ d.e.toNat) := by
      rw [← wrap_pos d.e hpos (by omega)]; exact heE
    have hc3 := ExS_call_discard (f := 67) (EvArgs.cons (EvE.var l1s2) (EvArgs.cons heE' EvArgs.nil)) rfl rfl hrS
    refine ⟨_, ExS.seq hc1 (ExS.seq hc2 (ExS.ite hG (bc := true) (truthy_boolVal true) hc3)),
      ⟨bS, hmS, hrepS⟩, ⟨bD, ?_, by simpa [show (-d.e).toNat = 0 from by omega] using hrepD⟩, ?_⟩
    · show sS.mem db = _; rw [hfrS db (Ne.symm hnd)]; show sD.mem db = _; exact hmbD
    · intro x h1 h2; show sS.mem x = _; rw [hfrS x h1]; exact hfr2 x h1 h2
  · rw [show decide (d.e > 0) = false from by simpa using hpos] at hG
    have hL := EvE.bin (p := Gen.prog) heE (EvE.const (.int ⟨32, true⟩ 0)) hlt
    by_cases hneg : d.e < 0
    · rw [show decide (d.e < 0) = true from by simpa using hneg] at hL
      have hk : (-d.e).toNat < 1984 := by omega
      have hmD2 : s2.mem db = some bD := hmbD
      obtain ⟨sS, hrS, ⟨bS, hmS, _, hrepS⟩, hfrS⟩ :=
        tobj_bn_shl_rep s2.mem db bD 1 (-d.e).toNat hmD2 hrepD hk
          (pow2_fit 1 (-d.e).toNat (by norm_num) (by omega))
      have hnegE : EvE Gen.prog s2 (.un .neg ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 16)))
          (.int ⟨32, true⟩ (-d.e).toNat) := EvE.un heE (i32_neg_wrap d.e hneg (by omega))
      have hc3 := ExS_call_discard (f := 67) (EvArgs.cons (EvE.var l2s2) (EvArgs.cons hnegE EvArgs.nil)) rfl rfl hrS
      refine ⟨_, ExS.seq hc1 (ExS.seq hc2 (ExS.ite hG (bc := false) (truthy_boolVal false)
        (ExS.ite hL (bc := true) (truthy_boolVal true) hc3))),
        ⟨bN, ?_, by simpa [show d.e.toNat = 0 from by omega] using hrepN⟩,
        ⟨bS, hmS, by simpa using hrepS⟩, ?_⟩
      · show sS.mem nb = _; rw [hfrS nb hnd]; exact hmN2
      · intro x h1 h2; show sS.mem x = _; rw [hfrS x h2]; exact hfr2 x h1 h2
    · rw [show decide (d.e < 0) = false from by simpa using hneg] at hL
      have he0 : d.e = 0 := by omega
      refine ⟨s2, ExS.seq hc1 (ExS.seq hc2 (ExS.ite hG (bc := false) (truthy_boolVal false)
        (ExS.ite hL (bc := false) (truthy_boolVal false) ExS.skip))),
        ⟨bN, hmN2, by simpa [he0] using hrepN⟩, ⟨bD, hmbD, by simpa [he0] using hrepD⟩, hfr2⟩

end Obj.C.Proofs
