import Mathlib.Tactic
import Obj.C.Proofs.ObjBnValueFrac
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_cmp_pow10` (fid 74): compare `m · 2^e` with `10^k`

The four local bignums are the static blocks `N = 1002`, `D = 1003`, `L = 1004`,
`R = 1005`. With `N/D` the exact value, `k ≥ 0` compares `N` with `D · 10^k`
and `k < 0` compares `N · 10^-k` with `D`. -/

/-- `tobj_bn_copy` at the representation level. -/
theorem tobj_bn_copy_rep (mm : Mem) (db sb : Nat) (dblk sblk : Block) (V : Nat)
    (hne : db ≠ sb) (hd : mm db = some dblk) (hs : mm sb = some sblk)
    (hdlen : 260 ≤ dblk.length) (hrep : BnRep sblk V) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_bn_copy.params [.ptr db 0, .ptr sb 0], mm, false⟩
      Gen.tobj_bn_copy.body .normal s' ∧
      (∃ b', s'.mem db = some b' ∧ BnRep b' V) ∧ (∀ x, x ≠ db → s'.mem x = mm x) := by
  obtain ⟨hsl, L, n, hL, hLb, hn, hN, hn64, hv⟩ := hrep
  obtain ⟨s', hrun, ⟨b', hm', hl', hc', hn'⟩, hfr⟩ :=
    tobj_bn_copy_refines mm db sb dblk sblk L n hne hd hs hdlen hsl hL hLb hn (by omega)
  exact ⟨s', hrun, ⟨b', hm', by omega, L, n, hc', hLb, hn', hN, hn64, hv⟩, hfr⟩

/-- `tobj_bn_cmp` at the representation level. -/
theorem tobj_bn_cmp_rep (mm : Mem) (ro : Bool) (ab bb : Nat) (blkA blkB : Block) (VA VB : Nat)
    (hma : mm ab = some blkA) (hmb : mm bb = some blkB)
    (hA : BnRep blkA VA) (hB : BnRep blkB VB) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_bn_cmp.params [.ptr ab 0, .ptr bb 0], mm, ro⟩
      Gen.tobj_bn_cmp.body (.ret (some (bnSignVal (bnSign VA VB)))) s' := by
  obtain ⟨hla, LA, na, hLA, hLAb, hnA, hNA, hna, hvA⟩ := hA
  obtain ⟨hlb, LB, nb, hLB, hLBb, hnB, hNB, hnb, hvB⟩ := hB
  obtain ⟨s', hrun, _⟩ := tobj_bn_cmp_refines mm ro ab bb blkA blkB LA LB na nb hma hmb hla hlb
    hLA hLB hLAb hLBb hnA hnB hna hnb
  rw [bnCmp_value LA LB na nb hLAb hLBb hNA hNB hna hnb, hvA, hvB] at hrun
  exact ⟨s', hrun⟩

theorem i32_ge0_int (e : Int) (he : -2147483648 ≤ e ∧ e ≤ 2147483647) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e)) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (e ≥ 0))) := by
  have ht : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ e) = e := toInt_i32_wrap e he
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
    show (⟨32, true⟩ : IntTy).signed = true from rfl, ht]
  simp [IntTy.toInt]

theorem wrap_nonneg (e : Int) (h0 : 0 ≤ e) (h1 : e ≤ 2147483647) :
    IntTy.wrap ⟨32, true⟩ e = e.toNat := by
  simp [IntTy.wrap, IntTy.modulus]; omega

/-- The value compared by `tobj_cmp_pow10`. -/
def cmpPow10Spec (m : Nat) (e k : Int) : Int :=
  if 0 ≤ k then bnSign (m * 2 ^ e.toNat) (2 ^ (-e).toNat * 10 ^ k.toNat)
  else bnSign (m * 2 ^ e.toNat * 10 ^ (-k).toNat) (2 ^ (-e).toNat)

/-- **`tobj_cmp_pow10` returns `bnSign` of the exact comparison** for every
    `k`: when a scaled operand overflows 64 limbs the early return already has
    the right sign, because `N < 2^1024` and `D ≤ 2^1074` are both below `B^64`. -/
theorem tobj_cmp_pow10_rep (mm : Mem) (pd : Nat) (pblk : Block) (d : DP) (k : Int)
    (hmp : mm pd = some pblk) (hpl : 32 ≤ pblk.length) (hcells : DpCells pblk d)
    (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53) (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hk : -2147483646 ≤ k ∧ k ≤ 2147483646)
    (hpd : pd ≠ 1002 ∧ pd ≠ 1003 ∧ pd ≠ 1004 ∧ pd ≠ 1005)
    (bN bD bL bR : Block) (h2 : mm 1002 = some bN) (h3 : mm 1003 = some bD)
    (h4 : mm 1004 = some bL) (h5 : mm 1005 = some bR)
    (hl2 : 260 ≤ bN.length) (hl3 : 260 ≤ bD.length) (hl4 : 260 ≤ bL.length) (hl5 : 260 ≤ bR.length) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_cmp_pow10.params [.ptr pd 0, .int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ k)],
        mm, false⟩
      Gen.tobj_cmp_pow10.body (.ret (some (bnSignVal (cmpPow10Spec d.m d.e k)))) s' ∧
      (∀ x, x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → s'.mem x = mm x) := by
  obtain ⟨hp2, hp3, hp4, hp5⟩ := hpd
  have hk1 := hk.1
  have hk2 := hk.2
  let s0 : State := ⟨frameLocals Gen.tobj_cmp_pow10.params
    [.ptr pd 0, .int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ k)], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr pd 0) := by
    simp [s0, frameLocals, Gen.tobj_cmp_pow10, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ k)) := by
    simp [s0, frameLocals, Gen.tobj_cmp_pow10, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- value_frac(p, N, D)
  obtain ⟨sV, hrV, ⟨bN', hmN', hrN⟩, ⟨bD', hmD', hrD⟩, hfrV⟩ :=
    tobj_value_frac_rep mm pd 1002 1003 pblk bN bD d hmp h2 h3 hpl hl2 hl3 hcells hm1 hm53 he
      hp2 hp3 (by decide)
  have hc0 : ExS Gen.prog s0 (.call none 73 [(.var 0), (.const (.ptr 1002 0)), (.const (.ptr 1003 0))])
      .normal { s0 with mem := sV.mem } :=
    bn_call_void (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _)
      EvArgs.nil))) rfl rfl hrV
  let s1 : State := { s0 with mem := sV.mem }
  have hm14 : s1.mem 1004 = some bL := by show sV.mem 1004 = _; rw [hfrV 1004 (by decide) (by decide)]; exact h4
  have hm15 : s1.mem 1005 = some bR := by show sV.mem 1005 = _; rw [hfrV 1005 (by decide) (by decide)]; exact h5
  have hm12 : s1.mem 1002 = some bN' := hmN'
  have hm13 : s1.mem 1003 = some bD' := hmD'
  have l1s1 : s1.locals 1 = some (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ k)) := l1
  have hge := EvE.bin (p := Gen.prog) (EvE.var l1s1) (EvE.const (.int ⟨32, true⟩ 0))
    (i32_ge0_int k ⟨by omega, by omega⟩)
  have hbody : Gen.tobj_cmp_pow10.body =
      .seq (.call none 73 [(.var 0), (.const (.ptr 1002 0)), (.const (.ptr 1003 0))])
        (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 0)))
            (.seq (.call none 62 [(.const (.ptr 1005 0)), (.const (.ptr 1003 0))])
              (.seq (.call (some 6) 66 [(.const (.ptr 1005 0)), (.var 1)])
                (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6))
                    (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))) .skip)
                  (.call none 62 [(.const (.ptr 1004 0)), (.const (.ptr 1002 0))]))))
            (.seq (.call none 62 [(.const (.ptr 1004 0)), (.const (.ptr 1002 0))])
              (.seq (.call (some 6) 66 [(.const (.ptr 1004 0)), (.un .neg ⟨32, true⟩ (.var 1))])
                (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
                  (.call none 62 [(.const (.ptr 1005 0)), (.const (.ptr 1003 0))])))))
          (.ret (some (.call 68 [(.const (.ptr 1004 0)), (.const (.ptr 1005 0))])))) := rfl
  rw [hbody]
  have hframe : ∀ (t : State), (∀ x, x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → t.mem x = s1.mem x) →
      ∀ x, x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → t.mem x = mm x := by
    intro t ht x a b c e
    rw [ht x a b c e]; show sV.mem x = _; exact hfrV x a b
  have hnot : ∀ (t : State), t.locals 6 = some (.int ⟨32, true⟩ 1) →
      EvE Gen.prog t (.un .lnot ⟨32, true⟩ (.var 6)) (boolVal false) := fun t h =>
    EvE.un (v := boolVal false) (EvE.var h) (by simp [evalUn, truthy, boolVal])
  by_cases hk0 : 0 ≤ k
  · rw [show decide (k ≥ 0) = true from by simpa using hk0] at hge
    -- R = copy(D); R *= 10^k; L = copy(N)
    obtain ⟨sR, hrR, ⟨bR1, hmR1, hrR1⟩, hfrR⟩ :=
      tobj_bn_copy_rep s1.mem 1005 1003 bR bD' _ (by decide) hm15 hm13 hl5 hrD
    have hcR : ExS Gen.prog s1 (.call none 62 [(.const (.ptr 1005 0)), (.const (.ptr 1003 0))]) .normal
        { s1 with mem := sR.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrR
    let s2 : State := { s1 with mem := sR.mem }
    obtain ⟨sP, r, hrP, hres, hfrP⟩ :=
      tobj_bn_mul_pow10_any s2.mem 1005 bR1 (2 ^ (-d.e).toNat) k.toNat hmR1 hrR1
        (show k.toNat < 2147483647 by omega)
    have l1s2 : s2.locals 1 = some (.int ⟨32, true⟩ k.toNat) := by
      rw [show s2.locals 1 = s1.locals 1 from rfl, l1s1, wrap_nonneg k hk0 (by omega)]
    have hcP : ExS Gen.prog s2 (.call (some 6) 66 [(.const (.ptr 1005 0)), (.var 1)]) .normal
        { s2 with mem := sP.mem, locals := s2.locals.upd 6 (.int ⟨32, true⟩ r) } :=
      ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l1s2) EvArgs.nil)) rfl rfl hrP
    let s3 : State := { s2 with mem := sP.mem, locals := s2.locals.upd 6 (.int ⟨32, true⟩ r) }
    have hfr3 : ∀ x, x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → s3.mem x = s1.mem x := by
      intro x a b c e
      show sP.mem x = _; rw [hfrP x e]; show sR.mem x = _; rw [hfrR x e]
    rcases hres with ⟨rfl, bR2, hmR2, hrR2⟩ | ⟨rfl, hover⟩
    swap
    · -- overflow: the value is below 10^k
      have hnot : EvE Gen.prog s3 (.un .lnot ⟨32, true⟩ (.var 6)) (boolVal true) :=
        EvE.un (v := boolVal true) (EvE.var (v := .int ⟨32, true⟩ 0) (by simp [s3, Locals.upd]))
          (by simp [evalUn, truthy, boolVal])
      have hspec : cmpPow10Spec d.m d.e k = -1 := by
        have hN : d.m * 2 ^ d.e.toNat < bnB ^ 64 := by
          have := pow2_fit d.m d.e.toNat hm53 (by omega)
          have : bnB ^ 63 ≤ bnB ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp [cmpPow10Spec, hk0, bnSign]; omega
      have hret : ExS Gen.prog s3 (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))))
          (.ret (some (bnSignVal (cmpPow10Spec d.m d.e k)))) s3 := by
        rw [hspec]; simpa [bnSignVal] using ExS.ret (EvE.un (EvE.const (p := Gen.prog) (s := s3) _) i32_neg1_val)
      refine ⟨s3, ExS.seq hc0 (ExS.seq_ret (ExS.ite hge (bc := true) (truthy_boolVal true)
        (ExS.seq hcR (ExS.seq hcP (ExS.seq_ret (ExS.ite hnot (bc := true) (truthy_boolVal true) hret)))))), ?_⟩
      exact hframe s3 hfr3
    have hm3N : s3.mem 1002 = some bN' := by
      show sP.mem 1002 = _; rw [hfrP 1002 (by decide)]; show sR.mem 1002 = _
      rw [hfrR 1002 (by decide)]; exact hm12
    have hm3L : s3.mem 1004 = some bL := by
      show sP.mem 1004 = _; rw [hfrP 1004 (by decide)]; show sR.mem 1004 = _
      rw [hfrR 1004 (by decide)]; exact hm14
    obtain ⟨sL, hrL, ⟨bL1, hmL1, hrL1⟩, hfrL⟩ :=
      tobj_bn_copy_rep s3.mem 1004 1002 bL bN' _ (by decide) hm3L hm3N hl4 hrN
    have hcL : ExS Gen.prog s3 (.call none 62 [(.const (.ptr 1004 0)), (.const (.ptr 1002 0))]) .normal
        { s3 with mem := sL.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrL
    let s4 : State := { s3 with mem := sL.mem }
    have hm4R : s4.mem 1005 = some bR2 := by show sL.mem 1005 = _; rw [hfrL 1005 (by decide)]; exact hmR2
    obtain ⟨sC, hrC⟩ := tobj_bn_cmp_rep s4.mem true 1004 1005 bL1 bR2 _ _ hmL1 hm4R hrL1 hrR2
    have hret : ExS Gen.prog s4 (.ret (some (.call 68 [(.const (.ptr 1004 0)), (.const (.ptr 1005 0))])))
        (.ret (some (bnSignVal (cmpPow10Spec d.m d.e k)))) s4 := by
      have := ExS.ret (EvE.call (p := Gen.prog) (s := s4) (f := 68)
        (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrC)
      simpa [cmpPow10Spec, hk0, Nat.mul_comm] using this
    refine ⟨s4, ExS.seq hc0 (ExS.seq (ExS.ite hge (bc := true) (truthy_boolVal true)
      (ExS.seq hcR (ExS.seq hcP (ExS.seq (ExS.ite (hnot s3 (by simp [s3, Locals.upd]))
        (bc := false) (truthy_boolVal false) ExS.skip) hcL)))) hret), ?_⟩
    refine hframe s4 ?_
    intro x a b c e
    show sL.mem x = _; rw [hfrL x c]; exact hfr3 x a b c e
  · rw [show decide (k ≥ 0) = false from by simpa using hk0] at hge
    obtain ⟨sL, hrL, ⟨bL1, hmL1, hrL1⟩, hfrL⟩ :=
      tobj_bn_copy_rep s1.mem 1004 1002 bL bN' _ (by decide) hm14 hm12 hl4 hrN
    have hcL : ExS Gen.prog s1 (.call none 62 [(.const (.ptr 1004 0)), (.const (.ptr 1002 0))]) .normal
        { s1 with mem := sL.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrL
    let s2 : State := { s1 with mem := sL.mem }
    obtain ⟨sP, r, hrP, hres, hfrP⟩ :=
      tobj_bn_mul_pow10_any s2.mem 1004 bL1 (d.m * 2 ^ d.e.toNat) (-k).toNat hmL1 hrL1
        (show (-k).toNat < 2147483647 by omega)
    have hneg : EvE Gen.prog s2 (.un .neg ⟨32, true⟩ (.var 1)) (.int ⟨32, true⟩ (-k).toNat) :=
      EvE.un (EvE.var l1s1) (i32_neg_wrap k (by omega) (by omega))
    have hcP : ExS Gen.prog s2 (.call (some 6) 66 [(.const (.ptr 1004 0)), (.un .neg ⟨32, true⟩ (.var 1))])
        .normal { s2 with mem := sP.mem, locals := s2.locals.upd 6 (.int ⟨32, true⟩ r) } :=
      ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons hneg EvArgs.nil)) rfl rfl hrP
    let s3 : State := { s2 with mem := sP.mem, locals := s2.locals.upd 6 (.int ⟨32, true⟩ r) }
    have hfr3 : ∀ x, x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → s3.mem x = s1.mem x := by
      intro x a b c e
      show sP.mem x = _; rw [hfrP x c]; show sL.mem x = _; rw [hfrL x c]
    rcases hres with ⟨rfl, bL2, hmL2, hrL2⟩ | ⟨rfl, hover⟩
    swap
    · -- overflow: the value is above 10^k
      have hnot : EvE Gen.prog s3 (.un .lnot ⟨32, true⟩ (.var 6)) (boolVal true) :=
        EvE.un (v := boolVal true) (EvE.var (v := .int ⟨32, true⟩ 0) (by simp [s3, Locals.upd]))
          (by simp [evalUn, truthy, boolVal])
      have hspec : cmpPow10Spec d.m d.e k = 1 := by
        have hD : 2 ^ (-d.e).toNat < bnB ^ 64 := by
          have := pow2_fit 1 (-d.e).toNat (by norm_num) (by omega)
          have : bnB ^ 63 ≤ bnB ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp [cmpPow10Spec, hk0, bnSign]; omega
      have hret : ExS Gen.prog s3 (.ret (some (.const (.int ⟨32, true⟩ 1))))
          (.ret (some (bnSignVal (cmpPow10Spec d.m d.e k)))) s3 := by
        rw [hspec]; simpa [bnSignVal] using ExS.ret (EvE.const (p := Gen.prog) (s := s3) (.int ⟨32, true⟩ 1))
      refine ⟨s3, ExS.seq hc0 (ExS.seq_ret (ExS.ite hge (bc := false) (truthy_boolVal false)
        (ExS.seq hcL (ExS.seq hcP (ExS.seq_ret (ExS.ite hnot (bc := true) (truthy_boolVal true) hret)))))), ?_⟩
      exact hframe s3 hfr3
    have hm3D : s3.mem 1003 = some bD' := by
      show sP.mem 1003 = _; rw [hfrP 1003 (by decide)]; show sL.mem 1003 = _
      rw [hfrL 1003 (by decide)]; exact hm13
    have hm3R : s3.mem 1005 = some bR := by
      show sP.mem 1005 = _; rw [hfrP 1005 (by decide)]; show sL.mem 1005 = _
      rw [hfrL 1005 (by decide)]; exact hm15
    obtain ⟨sR, hrR, ⟨bR1, hmR1, hrR1⟩, hfrR⟩ :=
      tobj_bn_copy_rep s3.mem 1005 1003 bR bD' _ (by decide) hm3R hm3D hl5 hrD
    have hcR : ExS Gen.prog s3 (.call none 62 [(.const (.ptr 1005 0)), (.const (.ptr 1003 0))]) .normal
        { s3 with mem := sR.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrR
    let s4 : State := { s3 with mem := sR.mem }
    have hm4L : s4.mem 1004 = some bL2 := by show sR.mem 1004 = _; rw [hfrR 1004 (by decide)]; exact hmL2
    obtain ⟨sC, hrC⟩ := tobj_bn_cmp_rep s4.mem true 1004 1005 bL2 bR1 _ _ hm4L hmR1 hrL2 hrR1
    have hret : ExS Gen.prog s4 (.ret (some (.call 68 [(.const (.ptr 1004 0)), (.const (.ptr 1005 0))])))
        (.ret (some (bnSignVal (cmpPow10Spec d.m d.e k)))) s4 := by
      have := ExS.ret (EvE.call (p := Gen.prog) (s := s4) (f := 68)
        (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrC)
      simpa [cmpPow10Spec, hk0] using this
    refine ⟨s4, ExS.seq hc0 (ExS.seq (ExS.ite hge (bc := false) (truthy_boolVal false)
      (ExS.seq hcL (ExS.seq hcP (ExS.seq (ExS.ite (hnot s3 (by simp [s3, Locals.upd]))
        (bc := false) (truthy_boolVal false) ExS.skip) hcR)))) hret), ?_⟩
    refine hframe s4 ?_
    intro x a b c e
    show sR.mem x = _; rw [hfrR x e]; exact hfr3 x a b c e

end Obj.C.Proofs
