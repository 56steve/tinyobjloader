import Obj.C.Proofs.ObjBnSub
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Value representation and `tobj_bn_mul_pow10` (fid 66)

`BnRep blk V`: the 260-byte block holds a normalized bignum denoting `V`.
`tobj_bn_mul_small` multiplies the represented value (for `m ≥ 1` and a product
below `B^64`), and `tobj_bn_mul_pow10` multiplies by `10^k`. -/

def BnRep (blk : Block) (V : Nat) : Prop :=
  260 ≤ blk.length ∧ ∃ L n, BnCells blk L 64 ∧ (∀ i, i < 64 → L i < bnB) ∧ BnCount blk n ∧
    BnNorm L n ∧ n ≤ 64 ∧ bnValF L n = V

theorem bnRep_lt (blk : Block) (V : Nat) (h : BnRep blk V) : V < bnB ^ 64 := by
  obtain ⟨_, L, n, _, hLb, _, hN, hn, hv⟩ := h
  rw [← hv]
  calc bnValF L n < bnB ^ n := bnValF_lt L n (fun i hi => hLb i (by omega))
    _ ≤ bnB ^ 64 := Nat.pow_le_pow_right (by decide) hn

theorem bmFinal_bound (L : Nat → Nat) (m n : Nat) (hm : m < bnB)
    (hL : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64) :
    ∀ x, x < 64 → bmFinalCells L m n x < bnB := by
  intro x hx
  have hc := bmCarry_lt L m hm hL n hn
  unfold bmFinalCells bmCellsAt
  split
  · exact hc
  · split
    · exact Nat.mod_lt _ (by decide)
    · exact hL x hx

theorem bmFinal_norm (L : Nat → Nat) (m n : Nat) (hm1 : 1 ≤ m) (hN : BnNorm L n)
    (hret : bmRet L m n = 1) : BnNorm (bmFinalCells L m n) (bmFinalCount L m n) := by
  obtain ⟨hn1, htop⟩ := hN
  unfold bmFinalCount
  split
  · rename_i h
    refine ⟨by omega, Or.inr ?_⟩
    simp only [Nat.add_sub_cancel]
    simp [bmFinalCells, h.1, h.2]
  · rename_i h
    refine ⟨hn1, ?_⟩
    rcases htop with h1 | h1
    · exact Or.inl h1
    · right
      have hc0 : bmCarry L m n = 0 := by
        by_contra hne
        have : 64 ≤ n := by by_contra h2; exact h ⟨hne, by omega⟩
        simp [bmRet, hne, this] at hret
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 ⊢
      have hcell : bmFinalCells L m (k + 1) k = (L k * m + bmCarry L m k) % 4294967296 := by
        simp [bmFinalCells, bmCellsAt]
      rw [hcell]
      have hdiv : (L k * m + bmCarry L m k) / 4294967296 = 0 := by
        simpa [bmCarry] using hc0
      have hlt : L k * m + bmCarry L m k < 4294967296 := by
        by_contra hge
        have : 1 ≤ (L k * m + bmCarry L m k) / 4294967296 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt]
      have : 1 ≤ L k * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h1 (by omega))
      omega

/-- `mul_small` returns 1 when the product fits in 64 limbs. -/
theorem bmRet_of_fit (L : Nat → Nat) (m n : Nat) (hm : m < bnB)
    (hL : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64)
    (hfit : bnValF L n * m < bnB ^ 64) : bmRet L m n = 1 := by
  unfold bmRet
  split
  · rename_i h
    exfalso
    have hn64 : n = 64 := by omega
    have hv := bmCarry_value L m n
    rw [hn64] at hv hfit
    have : bnB ^ 64 ≤ bmCarry L m 64 * bnB ^ 64 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rw [← hn64]; exact h.1))
    omega
  · rfl

/-- **`tobj_bn_mul_small` multiplies the represented value.** -/
theorem tobj_bn_mul_small_rep (mm : Mem) (ab : Nat) (blk : Block) (V m : Nat)
    (hmb : mm ab = some blk) (hrep : BnRep blk V) (hm1 : 1 ≤ m) (hm : m < 4294967296)
    (hfit : V * m < bnB ^ 64) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_mul_small.params [.ptr ab 0, .int ⟨32, false⟩ m], mm, false⟩
      Gen.tobj_bn_mul_small.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧ BnRep b' (V * m)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := hrep
  have hret : bmRet L m n = 1 := bmRet_of_fit L m n hm hLb hn (by rw [hv]; exact hfit)
  obtain ⟨s', hrun, ⟨b', hm', hl', hc', hn'⟩, hfr⟩ :=
    tobj_bn_mul_small_refines mm ab blk L m n hmb hlen hL hLb hcnt hn hm
  rw [hret] at hrun
  refine ⟨s', hrun, ⟨b', hm', hl', by omega, bmFinalCells L m n, bmFinalCount L m n, hc',
    bmFinal_bound L m n hm hLb hn, hn', bmFinal_norm L m n hm1 hN hret, ?_, ?_⟩, hfr⟩
  · unfold bmFinalCount; split <;> omega
  · rw [bmFinal_value L m n hret, hv]

/-! #### `tobj_bn_mul_pow10` -/

def bpBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.var 1))
    (.seq (.call (some 2) 65 [(.var 0), (.const (.int ⟨32, false⟩ 10))])
      (.ite (.un .lnot ⟨32, true⟩ (.var 2)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)) .brk

def bpStep : Stmt :=
  .set 3 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
    (.const (.int ⟨32, true⟩ 1))))

theorem bp_loop_ast : Gen.tobj_bn_mul_pow10_loop0 = .loop bpBody bpStep := rfl

def BpInv (mm : Mem) (ab : Nat) (blk : Block) (V k : Nat) (j : Nat) (s : State) : Prop :=
  j ≤ k ∧ s.locals 0 = some (.ptr ab 0) ∧ s.locals 1 = some (.int ⟨32, true⟩ k) ∧
  s.locals 3 = some (.int ⟨32, true⟩ (k - j)) ∧ s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧ BnRep b' (V * 10 ^ (k - j))) ∧
  ∀ x, x ≠ ab → s.mem x = mm x

/-- **`tobj_bn_mul_pow10` multiplies by `10^k`** when the result fits. -/
theorem tobj_bn_mul_pow10_rep (mm : Mem) (ab : Nat) (blk : Block) (V k : Nat)
    (hmb : mm ab = some blk) (hrep : BnRep blk V) (hk : k < 2147483647)
    (hfit : V * 10 ^ k < bnB ^ 64) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_mul_pow10.params [.ptr ab 0, .int ⟨32, true⟩ k], mm, false⟩
      Gen.tobj_bn_mul_pow10.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧ BnRep b' (V * 10 ^ k)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  let s0 : State :=
    ⟨frameLocals Gen.tobj_bn_mul_pow10.params [.ptr ab 0, .int ⟨32, true⟩ k], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_mul_pow10, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ k) := by
    simp [s0, frameLocals, Gen.tobj_bn_mul_pow10, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hS : ExS Gen.prog s0 (.set 3 (.const (.int ⟨32, true⟩ 0))) .normal
      { s0 with locals := s0.locals.upd 3 (.int ⟨32, true⟩ 0) } := ExS.set (EvE.const _)
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have hinv : BpInv mm ab blk V k k s1 := by
    refine ⟨Nat.le_refl _, ?_, ?_, ?_, rfl, ⟨blk, hmb, rfl, by simpa using hrep⟩, fun _ _ => rfl⟩
    · simpa [s1, Locals.upd] using l0
    · simpa [s1, Locals.upd] using l1
    · simp [s1, Locals.upd]
  have hstep : ∀ j s, BpInv mm ab blk V k (j + 1) s → ∃ s1 s2,
      ExS Gen.prog s bpBody .normal s1 ∧ ExS Gen.prog s1 bpStep .normal s2 ∧
      BpInv mm ab blk V k j s2 := by
    intro j s hs
    obtain ⟨hj, l0, l1, l3, hro, ⟨b', hm', hl', hr'⟩, hrest⟩ := hs
    generalize hid : k - (j + 1) = i at l3 hr'
    have hi : i < k := by omega
    have hg := EvE.bin (p := Gen.prog) (EvE.var l3) (EvE.var l1) (i32_lt_val i k (by omega) (by omega))
    rw [show decide (i < k) = true from by simpa using hi] at hg
    have hfit' : V * 10 ^ i * 10 < bnB ^ 64 := by
      have : V * 10 ^ i * 10 ≤ V * 10 ^ k := by
        rw [mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)
      omega
    obtain ⟨sc, hrun, ⟨bc, hmc, hlc, hrc⟩, hfrc⟩ :=
      tobj_bn_mul_small_rep s.mem ab b' (V * 10 ^ i) 10 hm' hr' (by decide) (by decide) hfit'
    have hcall : ExS Gen.prog s (.call (some 2) 65 [(.var 0), (.const (.int ⟨32, false⟩ 10))]) .normal
        { s with mem := sc.mem, locals := s.locals.upd 2 (.int ⟨32, true⟩ 1) } :=
      ExS.call_dst (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl
        (by simpa [hro] using hrun)
    let s2 : State := { s with mem := sc.mem, locals := s.locals.upd 2 (.int ⟨32, true⟩ 1) }
    have hnot : EvE Gen.prog s2 (.un .lnot ⟨32, true⟩ (.var 2)) (boolVal false) :=
      EvE.un (v := boolVal false) (EvE.var (v := .int ⟨32, true⟩ 1) (by simp [s2, Locals.upd]))
        (by simp [evalUn, truthy, boolVal])
    have hbody : ExS Gen.prog s bpBody .normal s2 := by
      unfold bpBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true)
        (ExS.seq hcall (ExS.ite hnot (bc := false) (truthy_boolVal false) ExS.skip))
    have l3s2 : s2.locals 3 = some (.int ⟨32, true⟩ i) := by simpa [s2, Locals.upd] using l3
    have hadd : EvE Gen.prog s2 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l3s2) (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    have hst : ExS Gen.prog s2 bpStep .normal
        { s2 with locals := s2.locals.upd 3 (.int ⟨32, true⟩ (i + 1)) } := by
      unfold bpStep; exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    refine ⟨s2, _, hbody, hst, ?_⟩
    have e : k - j = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, hro, ⟨bc, hmc, by rw [hlc, hl'], ?_⟩, ?_⟩
    · simpa [s2, Locals.upd] using l0
    · simpa [s2, Locals.upd] using l1
    · simp [Locals.upd, e]
    · rw [e, pow_succ, ← mul_assoc]; exact hrc
    · intro x hx
      show sc.mem x = _
      rw [hfrc x hx]; exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BpInv mm ab blk V k) (Q := BpInv mm ab blk V k 0) (n := k) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hj, l0, l1, l3, hro, hb, hrest⟩ := hs
      have hg := EvE.bin (p := Gen.prog) (EvE.var l3) (EvE.var l1)
        (i32_lt_val (k - 0) k (by omega) (by omega))
      rw [show decide (k - 0 < k) = false from by simp] at hg
      refine ⟨s, ?_, ⟨hj, l0, l1, l3, hro, hb, hrest⟩⟩
      unfold bpBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk)
  obtain ⟨_, _, _, _, _, ⟨bf, hmf, hlf, hrf⟩, hfrf⟩ := hq
  refine ⟨sf, ?_, ⟨bf, hmf, hlf, by simpa using hrf⟩, hfrf⟩
  have hbody : Gen.tobj_bn_mul_pow10.body =
      .seq (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) (.loop bpBody bpStep))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) := rfl
  rw [hbody]
  exact ExS.seq (ExS.seq hS hl) (ExS.ret (EvE.const _))

/-- `tobj_bn_mul_small` in general: it returns 1 with the product, or 0 only when
    the product does not fit in 64 limbs. -/
theorem tobj_bn_mul_small_any (mm : Mem) (ab : Nat) (blk : Block) (V m : Nat)
    (hmb : mm ab = some blk) (hrep : BnRep blk V) (hm1 : 1 ≤ m) (hm : m < 4294967296) :
    ∃ s' r, ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_mul_small.params [.ptr ab 0, .int ⟨32, false⟩ m], mm, false⟩
      Gen.tobj_bn_mul_small.body (.ret (some (.int ⟨32, true⟩ r))) s' ∧
      ((r = 1 ∧ ∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧ BnRep b' (V * m)) ∨
        (r = 0 ∧ bnB ^ 64 ≤ V * m)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  by_cases hfit : V * m < bnB ^ 64
  · obtain ⟨s', h1, h2, h3⟩ := tobj_bn_mul_small_rep mm ab blk V m hmb hrep hm1 hm hfit
    exact ⟨s', 1, h1, Or.inl ⟨rfl, h2⟩, h3⟩
  · obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := hrep
    obtain ⟨s', hrun, _, hfr⟩ :=
      tobj_bn_mul_small_refines mm ab blk L m n hmb hlen hL hLb hcnt hn hm
    refine ⟨s', bmRet L m n, hrun, ?_, hfr⟩
    by_cases hr : bmRet L m n = 1
    · exfalso
      have := bmFinal_value L m n hr
      have hb : bnValF (bmFinalCells L m n) (bmFinalCount L m n) < bnB ^ 64 := by
        calc _ < bnB ^ (bmFinalCount L m n) :=
              bnValF_lt _ _ (fun i hi => bmFinal_bound L m n hm hLb hn i (by
                unfold bmFinalCount at hi; split at hi <;> omega))
          _ ≤ bnB ^ 64 := Nat.pow_le_pow_right (by decide) (by unfold bmFinalCount; split <;> omega)
      rw [this, hv] at hb
      exact hfit hb
    · right
      refine ⟨by unfold bmRet at hr ⊢; split <;> simp_all, by omega⟩

theorem bp_loop_any (ab : Nat) (V k : Nat) (hk : k < 2147483647) :
    ∀ j s b', j ≤ k → s.locals 0 = some (.ptr ab 0) → s.locals 1 = some (.int ⟨32, true⟩ k) →
      s.locals 3 = some (.int ⟨32, true⟩ (k - j)) → s.ro = false →
      s.mem ab = some b' → BnRep b' (V * 10 ^ (k - j)) →
      ∃ s' o, ExS Gen.prog s (.loop bpBody bpStep) o s' ∧
        ((o = .normal ∧ ∃ b'', s'.mem ab = some b'' ∧ BnRep b'' (V * 10 ^ k)) ∨
          (o = .ret (some (.int ⟨32, true⟩ 0)) ∧ bnB ^ 64 ≤ V * 10 ^ k)) ∧
        (∀ x, x ≠ ab → s'.mem x = s.mem x) := by
  intro j
  induction j with
  | zero =>
    intro s b' _ l0 l1 l3 hro hm hr
    have hg := EvE.bin (p := Gen.prog) (EvE.var l3) (EvE.var l1) (i32_lt_val (k - 0) k (by omega) (by omega))
    rw [show decide (k - 0 < k) = false from by simp] at hg
    have hb : ExS Gen.prog s bpBody .brk s := by
      unfold bpBody; exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, .normal, ExS.loop_brk hb, Or.inl ⟨rfl, b', hm, by simpa using hr⟩, fun _ _ => rfl⟩
  | succ j ih =>
    intro s b' hj l0 l1 l3 hro hm hr
    generalize hid : k - (j + 1) = i at l3 hr
    have hi : i < k := by omega
    have hg := EvE.bin (p := Gen.prog) (EvE.var l3) (EvE.var l1) (i32_lt_val i k (by omega) (by omega))
    rw [show decide (i < k) = true from by simpa using hi] at hg
    obtain ⟨sc, r, hrun, hres, hfrc⟩ :=
      tobj_bn_mul_small_any s.mem ab b' (V * 10 ^ i) 10 hm hr (by decide) (by decide)
    have hcall : ExS Gen.prog s (.call (some 2) 65 [(.var 0), (.const (.int ⟨32, false⟩ 10))]) .normal
        { s with mem := sc.mem, locals := s.locals.upd 2 (.int ⟨32, true⟩ r) } :=
      ExS.call_dst (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl
        (by simpa [hro] using hrun)
    let s2 : State := { s with mem := sc.mem, locals := s.locals.upd 2 (.int ⟨32, true⟩ r) }
    have hfr2 : ∀ x, x ≠ ab → s2.mem x = s.mem x := hfrc
    rcases hres with ⟨rfl, bc, hmc, _, hrc⟩ | ⟨rfl, hover⟩
    · have hnot : EvE Gen.prog s2 (.un .lnot ⟨32, true⟩ (.var 2)) (boolVal false) :=
        EvE.un (v := boolVal false) (EvE.var (v := .int ⟨32, true⟩ 1) (by simp [s2, Locals.upd]))
          (by simp [evalUn, truthy, boolVal])
      have hbody : ExS Gen.prog s bpBody .normal s2 := by
        unfold bpBody
        exact ExS.ite hg (bc := true) (truthy_boolVal true)
          (ExS.seq hcall (ExS.ite hnot (bc := false) (truthy_boolVal false) ExS.skip))
      have l3s2 : s2.locals 3 = some (.int ⟨32, true⟩ i) := by simpa [s2, Locals.upd] using l3
      have hadd : EvE Gen.prog s2 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
          (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
        EvE.bin (EvE.cast (EvE.var l3s2) (bnCast_i32_i32 i (by omega))) (EvE.const _)
          (i32_add1_val i (by omega))
      let s3 : State := { s2 with locals := s2.locals.upd 3 (.int ⟨32, true⟩ (i + 1)) }
      have hst : ExS Gen.prog s2 bpStep .normal s3 := by
        unfold bpStep; exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
      obtain ⟨s', o, hl, hres', hfr'⟩ := ih s3 bc (by omega) (by simpa [s3, s2, Locals.upd] using l0)
        (by simpa [s3, s2, Locals.upd] using l1) (by simp [s3, Locals.upd]; omega) hro hmc
        (by rw [show k - j = i + 1 from by omega, pow_succ, ← mul_assoc]; exact hrc)
      refine ⟨s', o, ExS.loop_next hbody (Or.inl rfl) hst hl, hres', ?_⟩
      intro x hx; rw [hfr' x hx]; exact hfr2 x hx
    · have hnot : EvE Gen.prog s2 (.un .lnot ⟨32, true⟩ (.var 2)) (boolVal true) :=
        EvE.un (v := boolVal true) (EvE.var (v := .int ⟨32, true⟩ 0) (by simp [s2, Locals.upd]))
          (by simp [evalUn, truthy, boolVal])
      have hbody : ExS Gen.prog s bpBody (.ret (some (.int ⟨32, true⟩ 0))) s2 := by
        unfold bpBody
        exact ExS.ite hg (bc := true) (truthy_boolVal true)
          (ExS.seq hcall (ExS.ite hnot (bc := true) (truthy_boolVal true) (ExS.ret (EvE.const _))))
      refine ⟨s2, _, ExS.loop_ret hbody, Or.inr ⟨rfl, ?_⟩, hfr2⟩
      have : V * 10 ^ i * 10 ≤ V * 10 ^ k := by
        rw [mul_assoc, ← pow_succ]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)
      omega

/-- `tobj_bn_mul_pow10` in general: returns 1 with `V · 10^k`, or 0 only when
    that product does not fit in 64 limbs. -/
theorem tobj_bn_mul_pow10_any (mm : Mem) (ab : Nat) (blk : Block) (V k : Nat)
    (hmb : mm ab = some blk) (hrep : BnRep blk V) (hk : k < 2147483647) :
    ∃ s' r, ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_mul_pow10.params [.ptr ab 0, .int ⟨32, true⟩ k], mm, false⟩
      Gen.tobj_bn_mul_pow10.body (.ret (some (.int ⟨32, true⟩ r))) s' ∧
      ((r = 1 ∧ ∃ b', s'.mem ab = some b' ∧ BnRep b' (V * 10 ^ k)) ∨
        (r = 0 ∧ bnB ^ 64 ≤ V * 10 ^ k)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  let s0 : State :=
    ⟨frameLocals Gen.tobj_bn_mul_pow10.params [.ptr ab 0, .int ⟨32, true⟩ k], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_mul_pow10, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ k) := by
    simp [s0, frameLocals, Gen.tobj_bn_mul_pow10, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have hS : ExS Gen.prog s0 (.set 3 (.const (.int ⟨32, true⟩ 0))) .normal s1 := ExS.set (EvE.const _)
  obtain ⟨s', o, hl, hres, hfr⟩ := bp_loop_any ab V k hk k s1 blk (le_refl _)
    (by simpa [s1, Locals.upd] using l0) (by simpa [s1, Locals.upd] using l1)
    (by simp [s1, Locals.upd]) rfl hmb (by simpa using hrep)
  have hbody : Gen.tobj_bn_mul_pow10.body =
      .seq (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) (.loop bpBody bpStep))
        (.ret (some (.const (.int ⟨32, true⟩ 1)))) := rfl
  rw [hbody]
  rcases hres with ⟨rfl, hb⟩ | ⟨rfl, hover⟩
  · exact ⟨s', 1, ExS.seq (ExS.seq hS hl) (ExS.ret (EvE.const _)), Or.inl ⟨rfl, hb⟩, hfr⟩
  · exact ⟨s', 0, ExS.seq_ret (ExS.seq hS hl), Or.inr ⟨rfl, hover⟩, hfr⟩

end Obj.C.Proofs
