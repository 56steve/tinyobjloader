import Obj.Core.CrRun
/-!
# M2b: MiniC refinement of `tobj_cr_pack`, `tobj_cr_digit`, `tobj_cr_convert`
and `tobj_parse_real_bits`
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-- The two's-complement `int32` representation of `s`. -/
def i32r (s : Int) : Nat := if 0 ≤ s then s.toNat else 4294967296 - (-s).toNat

/-! ## `tobj_cr_pack` -/

theorem i32r_toInt (a : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) :
    IntTy.toInt ⟨32, true⟩ (i32r a) = a := by
  unfold i32r IntTy.toInt IntTy.modulus
  by_cases h : 0 ≤ a
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

theorem i32r_lt (a : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) : i32r a < 4294967296 := by
  unfold i32r; split <;> omega

theorem wrap_i32r (a : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) :
    IntTy.wrap ⟨32, true⟩ a = i32r a := by
  unfold IntTy.wrap i32r IntTy.modulus
  by_cases h : 0 ≤ a
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

theorem arith_i32r (a : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) :
    arith ⟨32, true⟩ a = .ok (.int ⟨32, true⟩ (i32r a)) := by
  unfold arith
  simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, wrap_i32r a h1 h2]
  omega

theorem binInt_sub_i32r (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648)
    (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648) (h1 : -2147483648 ≤ a - b) (h2 : a - b < 2147483648) :
    binInt .sub ⟨32, true⟩ (.int ⟨32, true⟩ (i32r a)) (.int ⟨32, true⟩ (i32r b)) =
      .ok (.int ⟨32, true⟩ (i32r (a - b))) := by
  simp only [binInt, intOf, if_true, bind, Res.bind_ok, ite_true]
  have e : (⟨32, true⟩ : IntTy).signed = true := rfl
  simp only [e, ite_true, i32r_toInt a ha1 ha2, i32r_toInt b hb1 hb2]
  exact arith_i32r _ h1 h2

theorem binInt_add_i32r (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648)
    (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648) (h1 : -2147483648 ≤ a + b) (h2 : a + b < 2147483648) :
    binInt .add ⟨32, true⟩ (.int ⟨32, true⟩ (i32r a)) (.int ⟨32, true⟩ (i32r b)) =
      .ok (.int ⟨32, true⟩ (i32r (a + b))) := by
  simp only [binInt, intOf, if_true, bind, Res.bind_ok, ite_true]
  have e : (⟨32, true⟩ : IntTy).signed = true := rfl
  simp only [e, ite_true, i32r_toInt a ha1 ha2, i32r_toInt b hb1 hb2]
  exact arith_i32r _ h1 h2

theorem evalBin_i32 (op : BinOp) (a b : Nat) :
    evalBin op (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      binInt op ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) := by
  unfold evalBin evalBinInt; simp [isPtr]

theorem pack_ef_eval (s : Int) (hs1 : -1000 < s) (hs2 : s ≤ 1075) :
    ((((binInt .sub ⟨32, true⟩ (.int ⟨32, true⟩ 53) (.int ⟨32, true⟩ (i32r s))).bind
        fun va => evalBin .add (some ⟨32, true⟩) va (.int ⟨32, true⟩ 1022)).bind
        fun va => evalCast ⟨64, false⟩ va).bind
        fun va => evalBin .shl (some ⟨64, false⟩) va (.int ⟨32, true⟩ 52)) =
      .ok (.int ⟨64, false⟩ ((1075 - s).toNat * 2 ^ 52)) := by
  have e53 : (53 : Nat) = i32r 53 := by decide
  have e1022 : (1022 : Nat) = i32r 1022 := by decide
  rw [e53, binInt_sub_i32r 53 s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), Res.bind_ok,
    e1022, evalBin_i32, binInt_add_i32r (53 - s) 1022 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), Res.bind_ok, show (53 - s + 1022 : Int) = 1075 - s by ring]
  have hc : evalCast ⟨64, false⟩ (.int ⟨32, true⟩ (i32r (1075 - s))) = .ok (.int ⟨64, false⟩ (1075 - s).toNat) := by
    simp only [evalCast, if_true]
    rw [i32r_toInt _ (by omega) (by omega)]
    simp [IntTy.wrap, IntTy.modulus]; omega
  rw [hc, Res.bind_ok]
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind, C.guard]
  omega

set_option maxHeartbeats 8000000 in
theorem tobj_cr_pack_run (mm : Mem) (r : Bool) (s : Int) (qv st : Nat) (hs1 : -1000 < s) (hs2 : s ≤ 1075)
    (hq : qv < 2 ^ 54) (hst : st = 0 ∨ st = 1) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0, 1, 2] [.int ⟨32, true⟩ (i32r s), .int ⟨64, false⟩ qv, .int ⟨32, true⟩ st],
      mm, r⟩ Gen.tobj_cr_pack.body (.ret (some (.int ⟨64, false⟩ (crBits false (crRound qv (decide (st ≠ 0))) s)))) s' := by
  have hef := pack_ef_eval s hs1 hs2
  have hE : (53 - s + 1022).toNat = (1075 - s).toNat := by congr 1; ring
  have hcl : (2047 * 2 ^ 52 : Nat) = 9218868437227405312 := by norm_num
  by_cases c4 : 9218868437227405312 ≤ (1075 - s).toNat * 4503599627370496 + crRound qv (decide (st ≠ 0))
  all_goals
    rcases Nat.mod_two_eq_zero_or_one qv with c1 | c1 <;> rcases hst with rfl | rfl <;>
      rcases Nat.mod_two_eq_zero_or_one (qv / 2) with c3 | c3
  all_goals
    simp only [crRound, c1, c3, decide_true, decide_false, show (1 : Nat) ≠ 0 from by decide, ne_eq,
      not_true_eq_false, not_false_eq_true, true_or, or_true, or_false, and_true, and_false,
      show ¬ ((0 : Nat) = 1) from by decide, ite_true, ite_false, false_and, true_and, Bool.false_eq_true,
      false_or, or_self, ↓reduceIte] at c4 ⊢
    refine ⟨?_, 40, fun j hj => ?_⟩
    swap
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 40 := ⟨j - 40, by omega⟩
    mc_simp [Gen.tobj_cr_pack, hef, c1, c3, c4, crBits, hE, hcl]
    all_goals rfl

/-! ## `tobj_cr_digit` -/

theorem i32_gt0_val (n : Nat) (hn : n < 2147483648) :
    evalBin .gt (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ 0) = .ok (boolVal (decide (0 < n))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ n from by omega]

theorem i32_ge200_val (n : Nat) (hn : n < 2147483648) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ 200) = .ok (boolVal (decide (200 ≤ n))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ n from by omega]

theorem u32_ne0_val (n : Nat) (hn : n < 4294967296) :
    evalBin .ne (some ⟨32, false⟩) (.int ⟨32, false⟩ n) (.int ⟨32, false⟩ 0) = .ok (boolVal (decide (n ≠ 0))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind]

theorem i32_inc_val (n : Nat) (hn : n < 2147483647) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ 1) = .ok (.int ⟨32, true⟩ (n + 1)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
    IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind,
    show ¬ 2147483648 ≤ n from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2; omega

theorem i32_neg1_val : evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ 1) = .ok (.int ⟨32, true⟩ 4294967295) := by
  simp [evalUn, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, Res.bind]

theorem lnot_i32_one : evalUn .lnot ⟨32, true⟩ (.int ⟨32, true⟩ 1) = .ok (boolVal false) := by
  simp [evalUn, truthy, Res.bind, boolVal]

theorem cast_u32_zero : evalCast ⟨32, false⟩ (.int ⟨32, true⟩ 0) = .ok (.int ⟨32, false⟩ 0) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]

theorem bnB64_big : (10 : Nat) ^ 200 < bnB ^ 64 := by unfold bnB; decide +kernel

/-- The digit-addition loop `for (t = …; t < dgt; t = t + 1) tobj_bn_add1(M)`. -/
theorem digit_loop0 (mb dgt : Nat) (hd : dgt < 10) :
    ∀ c t (s : State) (blk : Block) (V : Nat), t + c = dgt → s.locals 0 = some (.ptr mb 0) →
      s.locals 2 = some (.int ⟨32, false⟩ dgt) → s.locals 4 = some (.int ⟨32, false⟩ t) → s.ro = false →
      s.mem mb = some blk → BnRep blk V → V + c < bnB ^ 64 →
      ∃ s', ExS Gen.prog s Gen.tobj_cr_digit_loop0 .normal s' ∧
        (∃ b', s'.mem mb = some b' ∧ BnRep b' (V + c)) ∧ (∀ x, x ≠ mb → s'.mem x = s.mem x) ∧
        s'.locals 1 = s.locals 1
  | 0, t, s, blk, V, ht, l0, l2, l4, hro, hm, hr, _ => by
      have hc : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 4) (.var 2)) (boolVal false) := by
        have := EvE.bin (p := Gen.prog) (EvE.var l4) (EvE.var l2) (lt_u32 t dgt)
        rwa [show decide (t < dgt) = false from by simp; omega] at this
      refine ⟨s, ?_, ⟨blk, hm, by simpa using hr⟩, fun _ _ => rfl, rfl⟩
      unfold Gen.tobj_cr_digit_loop0
      exact ExS.loop_brk (ExS.ite hc (truthy_boolVal false) ExS.brk)
  | c + 1, t, s, blk, V, ht, l0, l2, l4, hro, hm, hr, hfit => by
      have hc : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 4) (.var 2)) (boolVal true) := by
        have := EvE.bin (p := Gen.prog) (EvE.var l4) (EvE.var l2) (lt_u32 t dgt)
        rwa [show decide (t < dgt) = true from by simp; omega] at this
      obtain ⟨s1, o, hrun, ho, ⟨b1, hb1, hr1⟩, hf1⟩ := tobj_bn_add1_rep s.mem mb blk V hm hr (by omega)
      have hcall : ExS Gen.prog s (.call none 70 [(.var 0)]) .normal { s with mem := s1.mem } :=
        ExS.call (EvArgs.cons (EvE.var l0) EvArgs.nil) prog_tobj_bn_add1 rfl (by rw [hro]; exact hrun) ho
      have hstep : ExS Gen.prog { s with mem := s1.mem }
          (.set 4 (.bin .add (some ⟨32, false⟩) (.var 4) (.const (.int ⟨32, false⟩ 1)))) .normal
          { s with mem := s1.mem, locals := s.locals.upd 4 (.int ⟨32, false⟩ (t + 1)) } :=
        ExS.set (EvE.bin (EvE.var l4) (EvE.const _) (add_u32 t 1 (by omega)))
      obtain ⟨s', hl, ⟨b', hb', hr'⟩, hf', hl1'⟩ := digit_loop0 mb dgt hd c (t + 1)
        { s with mem := s1.mem, locals := s.locals.upd 4 (.int ⟨32, false⟩ (t + 1)) } b1 (V + 1) (by omega)
        (by simpa [Locals.upd] using l0) (by simpa [Locals.upd] using l2) (by simp [Locals.upd]) hro hb1 hr1
        (by omega)
      refine ⟨s', ?_, ⟨b', hb', by rwa [show V + (c + 1) = V + 1 + c by omega]⟩, ?_, ?_⟩
      · unfold Gen.tobj_cr_digit_loop0
        exact ExS.loop_next (ExS.ite hc (truthy_boolVal true) hcall) (Or.inl rfl) hstep
          (by unfold Gen.tobj_cr_digit_loop0 at hl; exact hl)
      · intro x hx; rw [hf' x hx]; exact hf1 x hx
      · rw [hl1']; simp [Locals.upd]

/-- **`tobj_cr_digit` refines `digStep`** (the parts it owns: `M` and `nd`). -/
theorem tobj_cr_digit_run (mm : Mem) (mb : Nat) (blk : Block) (V nd dgt nm : Nat) (e : Int) (frac : Bool)
    (hm : mm mb = some blk) (hr : BnRep blk V) (hnd : nd ≤ 200) (hd : dgt < 10) (hV : V < 10 ^ nd) :
    ∃ s' res, ExS Gen.prog ⟨frameLocals [0, 1, 2] [.ptr mb 0, .int ⟨32, true⟩ nd, .int ⟨32, false⟩ dgt], mm, false⟩
      Gen.tobj_cr_digit.body (.ret (some (.int ⟨32, true⟩ res))) s' ∧ (∀ x, x ≠ mb → s'.mem x = mm x) ∧
      match digStep ⟨V, nd, nm, e⟩ dgt frac with
      | none => res = 4294967295
      | some a' => res = a'.nd ∧ ∃ b', s'.mem mb = some b' ∧ BnRep b' a'.M := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr mb 0, .int ⟨32, true⟩ nd, .int ⟨32, false⟩ dgt], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr mb 0) := by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ nd) := by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int ⟨32, false⟩ dgt) := by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hc1 : EvE Gen.prog s0 (.bin .gt (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (decide (0 < nd))) := EvE.bin (EvE.var l1) (EvE.const _) (i32_gt0_val nd (by omega))
  have hc2 : EvE Gen.prog s0 (.bin .ne (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 0)))
      (boolVal (decide (dgt ≠ 0))) := EvE.bin (EvE.var l2) (EvE.const _) (u32_ne0_val dgt (by omega))
  have hneg : EvE Gen.prog s0 (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ 4294967295) :=
    EvE.un (EvE.const _) i32_neg1_val
  by_cases hsig : 0 < nd ∨ dgt ≠ 0
  · have hC : EvE Gen.prog s0 (.lor (.bin .gt (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 0)))) (boolVal true) := by
      by_cases h0 : 0 < nd
      · have := EvE.lor_true (b := (.bin .ne (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 0)))) hc1
          (by rw [decide_eq_true h0]; exact truthy_boolVal true)
        exact this
      · have hd0 : dgt ≠ 0 := by omega
        have := EvE.lor_false hc1 (by rw [decide_eq_false h0]; exact truthy_boolVal false) hc2
          (by rw [decide_eq_true hd0]; exact truthy_boolVal true)
        exact this
    have hc200 : EvE Gen.prog s0 (.bin .ge (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 200)))
        (boolVal (decide (200 ≤ nd))) := EvE.bin (EvE.var l1) (EvE.const _) (i32_ge200_val nd (by omega))
    by_cases h200 : 200 ≤ nd
    · refine ⟨s0, 4294967295, ?_, fun _ _ => rfl, ?_⟩
      · show ExS Gen.prog s0 Gen.tobj_cr_digit.body _ s0
        simp only [Gen.tobj_cr_digit]
        refine ExS.seq_ret (ExS.ite hC (truthy_boolVal true) ?_)
        exact ExS.seq_ret (ExS.ite (bc := true) hc200 (by rw [decide_eq_true h200]; exact truthy_boolVal true) (ExS.ret hneg))
      · simp [digStep, hsig, h200]
    · have hfitm : V * 10 < bnB ^ 64 := by
        have : V * 10 < 10 ^ 200 := by
          calc V * 10 < 10 ^ nd * 10 := by omega
            _ = 10 ^ (nd + 1) := (Nat.pow_succ 10 nd).symm
            _ ≤ 10 ^ 200 := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_trans this bnB64_big
      obtain ⟨s1, hms, ⟨b1, hb1, -, hr1⟩, hf1⟩ := tobj_bn_mul_small_rep mm mb blk V 10 hm hr (by norm_num)
        (by norm_num) hfitm
      let s2 : State := { s0 with mem := s1.mem, locals := s0.locals.upd 3 (.int ⟨32, true⟩ 1) }
      have hcall : ExS Gen.prog s0 (.call (some 3) 65 [(.var 0), (.const (.int ⟨32, false⟩ 10))]) .normal s2 :=
        ExS.call_dst (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.const _) EvArgs.nil)) prog_tobj_bn_mul_small rfl
          (by simpa [params_tobj_bn_mul_small] using hms)
      have l3 : s2.locals 3 = some (.int ⟨32, true⟩ 1) := by simp [s2, Locals.upd]
      have hok : EvE Gen.prog s2 (.un .lnot ⟨32, true⟩ (.var 3)) (boolVal false) := EvE.un (EvE.var l3) lnot_i32_one
      let s3 : State := { s2 with locals := s2.locals.upd 4 (.int ⟨32, false⟩ 0) }
      have hset : ExS Gen.prog s2 (.set 4 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s3 :=
        ExS.set (EvE.cast (EvE.const _) cast_u32_zero)
      have hfit2 : V * 10 + dgt < bnB ^ 64 := by
        have : V * 10 + dgt < 10 ^ 200 := by
          calc V * 10 + dgt < 10 ^ nd * 10 := by omega
            _ = 10 ^ (nd + 1) := (Nat.pow_succ 10 nd).symm
            _ ≤ 10 ^ 200 := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_trans this bnB64_big
      obtain ⟨s4, hl, ⟨b4, hb4, hr4⟩, hf4, hl14⟩ := digit_loop0 mb dgt hd dgt 0 s3 b1 (V * 10) (by omega)
        (by simpa [s3, s2, Locals.upd] using l0) (by simpa [s3, s2, Locals.upd] using l2)
        (by simp [s3, Locals.upd]) rfl (by simpa [s3, s2] using hb1) hr1 (by omega)
      have l14 : s4.locals 1 = some (.int ⟨32, true⟩ nd) := by rw [hl14]; simpa [s3, s2, Locals.upd] using l1
      have hret : EvE Gen.prog s4 (.bin .add (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 1)))
          (.int ⟨32, true⟩ (nd + 1)) := EvE.bin (EvE.var l14) (EvE.const _) (i32_inc_val nd (by omega))
      refine ⟨s4, nd + 1, ?_, ?_, ?_⟩
      · show ExS Gen.prog s0 Gen.tobj_cr_digit.body _ s4
        simp only [Gen.tobj_cr_digit]
        refine ExS.seq_ret (ExS.ite hC (truthy_boolVal true) ?_)
        refine ExS.seq (ExS.ite (bc := false) hc200 (by rw [decide_eq_false h200]; exact truthy_boolVal false) ExS.skip) ?_
        refine ExS.seq hcall (ExS.seq (ExS.ite hok (truthy_boolVal false) ExS.skip) ?_)
        exact ExS.seq (ExS.seq hset hl) (ExS.ret hret)
      · intro x hx; rw [hf4 x hx]; exact hf1 x hx
      · simp only [digStep, if_pos hsig, if_neg h200]
        exact ⟨trivial, b4, hb4, hr4⟩
  · have hC : EvE Gen.prog s0 (.lor (.bin .gt (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 0)))
        (.bin .ne (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
      have h0 : ¬ 0 < nd := by omega
      have hd0 : ¬ dgt ≠ 0 := by omega
      exact EvE.lor_false hc1 (by rw [decide_eq_false h0]; exact truthy_boolVal false) hc2
        (by rw [decide_eq_false hd0]; exact truthy_boolVal false)
    refine ⟨s0, nd, ?_, fun _ _ => rfl, ?_⟩
    · show ExS Gen.prog s0 Gen.tobj_cr_digit.body _ s0
      simp only [Gen.tobj_cr_digit]
      exact ExS.seq (ExS.ite hC (truthy_boolVal false) ExS.skip) (ExS.ret (EvE.var l1))
    · simp only [digStep, if_neg hsig]
      exact ⟨trivial, blk, hm, hr⟩

/-! ## `tobj_cr_quot` for a signed scale -/

/-- **`tobj_cr_quot` (any scale `S`)**: `*q = ⌊crA N S / crB D S⌋ mod 2^64`, the sticky bit,
returns 1; block lengths are preserved. -/
theorem tobj_cr_quot_run (mm : Mem) (nb dbk qb sb : Nat) (NB DB B5 B6 B7 B8 B4 QB SB : Block) (VN VD : Nat)
    (S : Int) (hNB : mm nb = some NB) (hDB : mm dbk = some DB) (h5 : mm 1005 = some B5) (h6 : mm 1006 = some B6)
    (h7 : mm 1007 = some B7) (h8 : mm 1008 = some B8) (h4 : mm 1004 = some B4)
    (hl5 : 260 ≤ B5.length) (hl6 : 260 ≤ B6.length) (hl7 : 260 ≤ B7.length) (hl8 : 260 ≤ B8.length)
    (hl4 : 260 ≤ B4.length) (hQ : mm qb = some QB) (hQl : 8 ≤ QB.length) (hS : mm sb = some SB)
    (hSl : 4 ≤ SB.length)
    (hrN : BnRep NB VN) (hrD : BnRep DB VD) (hD1 : 1 ≤ VD) (hS1 : -1984 < S) (hS2 : S < 1984)
    (hfA : crA VN S < bnB ^ 63) (hfB : crB VD S < bnB ^ 63)
    (hdn : nb ≠ 1005 ∧ nb ≠ 1006 ∧ nb ≠ 1007 ∧ nb ≠ 1008 ∧ nb ≠ 1004)
    (hdd : dbk ≠ 1005 ∧ dbk ≠ 1006 ∧ dbk ≠ 1007 ∧ dbk ≠ 1008 ∧ dbk ≠ 1004)
    (hdq : qb ≠ 1005 ∧ qb ≠ 1006 ∧ qb ≠ 1007 ∧ qb ≠ 1008 ∧ qb ≠ 1004)
    (hds : sb ≠ 1005 ∧ sb ≠ 1006 ∧ sb ≠ 1007 ∧ sb ≠ 1008 ∧ sb ≠ 1004) (hqs : qb ≠ sb) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr nb 0, .ptr dbk 0, .int ⟨32, true⟩ (i32r S), .ptr qb 0, .ptr sb 0], mm, false⟩
      Gen.tobj_cr_quot.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      s'.mem qb = some (splice QB 0 (encodeLE 8 ((crA VN S / crB VD S) % 2 ^ 64))) ∧
      s'.mem sb = some (splice SB 0 (encodeLE 4 (if crA VN S % crB VD S = 0 then 0 else 1))) ∧
      (∀ x, x ≠ qb → x ≠ sb → x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → s'.mem x = mm x) ∧
      Obj.C.Shape mm s'.mem := by
  by_cases h0 : 0 ≤ S
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, S = k := ⟨S.toNat, by omega⟩
    have hA : crA VN k = VN * 2 ^ k := by simp [crA]
    have hB : crB VD k = VD := by simp [crB]
    rw [hA] at hfA ⊢; rw [hB] at hfB ⊢
    have hi : i32r k = k := by simp [i32r]
    rw [hi]
    obtain ⟨K, s', hrun, hq, hs, hfr⟩ := tobj_cr_quot_pos mm nb dbk qb 0 sb 0 NB DB B5 B6 B7 B8 B4 QB SB VN VD k
      hNB hDB h5 h6 h7 h8 h4 hl5 hl6 hl7 hl8 hl4 hQ (by omega) hS (by omega) hrN hrD hD1 (by omega) hfA hfB
      hdn hdd hdq hds hqs
    exact ⟨s', ⟨K, hrun⟩, hq, hs, hfr, exec_shape _ _ _ _ _ _ (hrun K (le_refl _))⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, S = -k := ⟨(-S).toNat, by omega⟩
    have hk1 : 1 ≤ k := by omega
    have hA : crA VN (-k) = VN := by simp [crA]; try omega
    have hB : crB VD (-k) = VD * 2 ^ k := by simp [crB]; try omega
    rw [hA] at hfA ⊢; rw [hB] at hfB ⊢
    have hi : i32r (-k) = 4294967296 - k := by simp [i32r]; try omega
    rw [hi]
    obtain ⟨K, s', hrun, hq, hs, hfr⟩ := tobj_cr_quot_neg mm nb dbk qb 0 sb 0 NB DB B5 B6 B7 B8 B4 QB SB VN VD k
      hNB hDB h5 h6 h7 h8 h4 hl5 hl6 hl7 hl8 hl4 hQ (by omega) hS (by omega) hrN hrD hD1 hk1 (by omega) hfB
      hdn hdd hdq hds hqs
    exact ⟨s', ⟨K, hrun⟩, hq, hs, hfr, exec_shape _ _ _ _ _ _ (hrun K (le_refl _))⟩

/-! ## Bounds for `tobj_cr_convert` -/

theorem bitlen_spec (x : Nat) (hx : 0 < x) : 2 ^ (bitlen x - 1) ≤ x ∧ x < 2 ^ bitlen x ∧ 1 ≤ bitlen x := by
  unfold bitlen; rw [if_neg (by omega)]
  refine ⟨by simpa using Nat.log2_self_le (by omega : x ≠ 0), Nat.lt_log2_self, by omega⟩

theorem bitlen_le (x b : Nat) (hx : x < 2 ^ b) : bitlen x ≤ b := by
  unfold bitlen
  split
  · omega
  · rename_i h; have := (Nat.log2_lt h).2 hx; omega

theorem bnB63_eq : bnB ^ 63 = 2 ^ 2016 := by unfold bnB; decide +kernel

/-- The first quotient (before the ±1 adjustment) is below `2^55`. -/
theorem cr_q_lt55 (N D : Nat) (hN : 0 < N) (hD : 0 < D) (s : Int) (hs : s ≤ crS0 N D) :
    crA N s / crB D s < 2 ^ 55 := by
  obtain ⟨_, hN2, _⟩ := bitlen_spec N hN
  obtain ⟨hD1, _, hbD⟩ := bitlen_spec D hD
  unfold crS0 at hs
  rw [Nat.div_lt_iff_lt_mul (crB_pos D s hD)]
  unfold crA crB
  by_cases h0 : 0 ≤ s
  · rw [if_pos h0, if_pos h0]
    obtain ⟨k, rfl⟩ : ∃ k : Nat, s = k := ⟨s.toNat, by omega⟩
    simp only [Int.toNat_natCast]
    calc N * 2 ^ k < 2 ^ bitlen N * 2 ^ k := Nat.mul_lt_mul_of_pos_right hN2 (Nat.pow_pos (by norm_num))
      _ = 2 ^ (bitlen N + k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (55 + (bitlen D - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ 55 * 2 ^ (bitlen D - 1) := pow_add _ _ _
      _ ≤ 2 ^ 55 * D := Nat.mul_le_mul_left _ hD1
  · rw [if_neg h0, if_neg h0]
    obtain ⟨t, ht⟩ : ∃ t : Nat, -s = t := ⟨(-s).toNat, by omega⟩
    rw [ht]; simp only [Int.toNat_natCast]
    calc N < 2 ^ bitlen N := hN2
      _ ≤ 2 ^ (55 + (bitlen D - 1) + t) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ 55 * (2 ^ (bitlen D - 1) * 2 ^ t) := by rw [pow_add, pow_add, mul_assoc]
      _ ≤ 2 ^ 55 * (D * 2 ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD1)

theorem cr_fitA (N D : Nat) (hN : 0 < N) (hD : 0 < D) (hbN : N < 2 ^ 1027) (hbD : D < 2 ^ 1739) (s : Int)
    (hs : s ≤ crS0 N D + 1) : crA N s < bnB ^ 63 := by
  rw [bnB63_eq]
  obtain ⟨_, hN2, _⟩ := bitlen_spec N hN
  have hb1 := bitlen_le N 1027 hbN
  have hb2 := bitlen_le D 1739 hbD
  unfold crS0 at hs
  unfold crA
  by_cases h0 : 0 ≤ s
  · rw [if_pos h0]
    obtain ⟨k, rfl⟩ : ∃ k : Nat, s = k := ⟨s.toNat, by omega⟩
    simp only [Int.toNat_natCast]
    calc N * 2 ^ k < 2 ^ bitlen N * 2 ^ k := Nat.mul_lt_mul_of_pos_right hN2 (Nat.pow_pos (by norm_num))
      _ = 2 ^ (bitlen N + k) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 2016 := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [if_neg h0]
    exact lt_of_lt_of_le hbN (Nat.pow_le_pow_right (by norm_num) (by norm_num))

theorem cr_fitB (N D : Nat) (hN : 0 < N) (hD : 0 < D) (hbN : N < 2 ^ 1027) (hbD : D < 2 ^ 1739) (s : Int)
    (hs : crS1 N D - 1 ≤ s) : crB D s < bnB ^ 63 := by
  rw [bnB63_eq]
  obtain ⟨_, hD2, hbD1⟩ := bitlen_spec D hD
  have hb1 := bitlen_le N 1027 hbN
  unfold crS1 crS0 at hs
  unfold crB
  by_cases h0 : 0 ≤ s
  · rw [if_pos h0]
    exact lt_of_lt_of_le hbD (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  · rw [if_neg h0]
    obtain ⟨t, ht⟩ : ∃ t : Nat, -s = t := ⟨(-s).toNat, by omega⟩
    rw [ht]; simp only [Int.toNat_natCast]
    have hmin : min (54 - ((bitlen N : Int) - bitlen D)) 1075 = 54 - ((bitlen N : Int) - bitlen D) := by
      apply min_eq_left; omega
    rw [hmin] at hs
    calc D * 2 ^ t < 2 ^ bitlen D * 2 ^ t := Nat.mul_lt_mul_of_pos_right hD2 (Nat.pow_pos (by norm_num))
      _ = 2 ^ (bitlen D + t) := (pow_add _ _ _).symm
      _ ≤ 2 ^ 2016 := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem cr_s_range (N D : Nat) (hD : 0 < D) (hbN : N < 2 ^ 1027) (s : Int) (hs1 : crS1 N D - 1 ≤ s)
    (hs2 : s ≤ 1076) : -1984 < s ∧ s < 1984 := by
  obtain ⟨_, _, hbD1⟩ := bitlen_spec D hD
  have hb1 := bitlen_le N 1027 hbN
  unfold crS1 crS0 at hs1
  constructor
  · rcases min_choice (54 - ((bitlen N : Int) - bitlen D)) 1075 with h | h <;> rw [h] at hs1 <;> omega
  · omega

theorem decN_pos (V : Nat) (e : Int) (hV : 0 < V) : 0 < decN V e := by unfold decN; positivity
theorem decD_pos (e : Int) : 0 < decD e := by unfold decD; positivity

theorem decN_lt (V nd : Nat) (e : Int) (hV : V < 10 ^ nd) (hnd : nd ≤ 200) (h2 : e + nd - 1 < 309) :
    decN V e < 2 ^ 1027 := by
  unfold decN
  have h309 : (10 : Nat) ^ 309 < 2 ^ 1027 := by decide +kernel
  by_cases h0 : 0 ≤ e
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
    rw [max_eq_left (by omega)]; simp only [Int.toNat_natCast]
    calc V * 10 ^ k < 10 ^ nd * 10 ^ k := Nat.mul_lt_mul_of_pos_right hV (Nat.pow_pos (by norm_num))
      _ = 10 ^ (nd + k) := (pow_add _ _ _).symm
      _ ≤ 10 ^ 309 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 2 ^ 1027 := h309
  · rw [max_eq_right (by omega)]; simp only [Int.toNat_zero, pow_zero, mul_one]
    calc V < 10 ^ nd := hV
      _ ≤ 10 ^ 309 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ < 2 ^ 1027 := h309

theorem decD_lt (nd : Nat) (e : Int) (hnd : nd ≤ 200) (h1 : -324 < e + nd) : decD e < 2 ^ 1739 := by
  unfold decD
  have h523 : (10 : Nat) ^ 523 < 2 ^ 1739 := by decide +kernel
  calc 10 ^ (max (-e) 0).toNat ≤ 10 ^ 523 := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ < 2 ^ 1739 := h523

/-! ## `tobj_cr_convert` -/

theorem prog_cr_pack : Gen.prog 172 = some Gen.tobj_cr_pack := rfl
theorem prog_cr_digit : Gen.prog 171 = some Gen.tobj_cr_digit := rfl
theorem prog_cr_convert : Gen.prog 173 = some Gen.tobj_cr_convert := rfl

/-- The blocks `tobj_cr_convert` works on: `M` (at `mb`) holds `N`, its `D` (1102) holds `D`, the
`qv`/`st` cells (1103/1104) and `tobj_cr_quot`'s scratch (1004–1008) are allocated. -/
def CvtMem (m : Mem) (mb N D : Nat) : Prop :=
  (∃ b, m mb = some b ∧ BnRep b N) ∧ (∃ b, m 1102 = some b ∧ BnRep b D) ∧
  (∃ b, m 1103 = some b ∧ 8 ≤ b.length) ∧ (∃ b, m 1104 = some b ∧ 4 ≤ b.length) ∧
  (∃ b, m 1004 = some b ∧ 260 ≤ b.length) ∧ (∃ b, m 1005 = some b ∧ 260 ≤ b.length) ∧
  (∃ b, m 1006 = some b ∧ 260 ≤ b.length) ∧ (∃ b, m 1007 = some b ∧ 260 ≤ b.length) ∧
  (∃ b, m 1008 = some b ∧ 260 ≤ b.length)

/-- `mb` is none of the static blocks `tobj_cr_convert` and `tobj_cr_quot` use. -/
def CvtFresh (mb : Nat) : Prop :=
  mb ≠ 1102 ∧ mb ≠ 1103 ∧ mb ≠ 1104 ∧ mb ≠ 1004 ∧ mb ≠ 1005 ∧ mb ≠ 1006 ∧ mb ≠ 1007 ∧ mb ≠ 1008

theorem shape_keep {m m' : Mem} (h : Obj.C.Shape m m') (x : Nat) (k : Nat) (hx : ∃ b, m x = some b ∧ k ≤ b.length) :
    ∃ b, m' x = some b ∧ k ≤ b.length := by
  obtain ⟨b, hb, hl⟩ := hx
  have := h x
  rw [hb] at this
  cases hm' : m' x with
  | none => rw [hm'] at this; simp at this
  | some b' => rw [hm'] at this; simp at this; exact ⟨b', rfl, by omega⟩

/-- One `ok = tobj_cr_quot(M, &D, s, &qv, &st)` call inside `tobj_cr_convert`. -/
theorem cvt_quot_call (s : State) (mb N D : Nat) (S : Int) (hro : s.ro = false)
    (l0 : s.locals 0 = some (.ptr mb 0)) (l6 : s.locals 6 = some (.int ⟨32, true⟩ (i32r S)))
    (hmem : CvtMem s.mem mb N D) (hf : CvtFresh mb) (hD1 : 1 ≤ D) (hS1 : -1984 < S) (hS2 : S < 1984)
    (hfA : crA N S < bnB ^ 63) (hfB : crB D S < bnB ^ 63) :
    ∃ m', ExS Gen.prog s (.call (some 5) 169 [(.var 0), (.const (.ptr 1102 0)), (.var 6), (.const (.ptr 1103 0)),
        (.const (.ptr 1104 0))]) .normal { s with mem := m', locals := s.locals.upd 5 (.int ⟨32, true⟩ 1) } ∧
      CvtMem m' mb N D ∧ (∃ b, m' 1103 = some b ∧ Cell b 0 8 ((crA N S / crB D S) % 2 ^ 64)) ∧
      (∃ b, m' 1104 = some b ∧ Cell b 0 4 (if crA N S % crB D S = 0 then 0 else 1)) ∧
      (∀ x, x ≠ 1103 → x ≠ 1104 → x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → m' x = s.mem x) := by
  obtain ⟨⟨NB, hNB, hrN⟩, ⟨DB, hDB, hrD⟩, ⟨QB, hQ, hQl⟩, ⟨SB, hS, hSl⟩, ⟨B4, h4, hl4⟩, ⟨B5, h5, hl5⟩,
    ⟨B6, h6, hl6⟩, ⟨B7, h7, hl7⟩, ⟨B8, h8, hl8⟩⟩ := hmem
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
  obtain ⟨s', hrun, hq, hst, hfr, hsh⟩ := tobj_cr_quot_run s.mem mb 1102 1103 1104 NB DB B5 B6 B7 B8 B4 QB SB N D S
    hNB hDB h5 h6 h7 h8 h4 hl5 hl6 hl7 hl8 hl4 hQ hQl hS hSl hrN hrD hD1 hS1 hS2 hfA hfB
    ⟨f5, f6, f7, f8, f4⟩ (by decide) (by decide) (by decide) (by decide)
  have hcall := ExS.call_dst (d := 5) (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l6)
    (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil))))) prog_tobj_cr_quot rfl
    (by rw [hro]; exact hrun)
  have hqv : (crA N S / crB D S) % 2 ^ 64 < 256 ^ 8 := by have := Nat.mod_lt (crA N S / crB D S) (show 0 < 2 ^ 64 by positivity); simpa using this
  refine ⟨s'.mem, hcall, ⟨⟨NB, by rw [hfr mb f2 f3 f5 f6 f7 f8 f4]; exact hNB, hrN⟩,
    ⟨DB, by rw [hfr 1102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hDB, hrD⟩,
    ⟨_, hq, by rw [splice_length' _ _ _ _ (by omega)]; exact hQl⟩, ⟨_, hst, by rw [splice_length' _ _ _ _ (by omega)]; exact hSl⟩,
    shape_keep hsh 1004 260 ⟨B4, h4, hl4⟩, shape_keep hsh 1005 260 ⟨B5, h5, hl5⟩, shape_keep hsh 1006 260 ⟨B6, h6, hl6⟩,
    shape_keep hsh 1007 260 ⟨B7, h7, hl7⟩, shape_keep hsh 1008 260 ⟨B8, h8, hl8⟩⟩,
    ⟨_, hq, cell_splice_same _ _ _ _ (by omega) hqv⟩,
    ⟨_, hst, cell_splice_same _ _ _ _ (by omega) (by split <;> norm_num)⟩, hfr⟩

/-- Statements of `tobj_cr_convert` (generated from `Gen.lean`). -/
def cv0 : Stmt := (.store (.int ⟨64, false⟩) (.const (.ptr 1103 0)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
def cv1 : Stmt := (.store (.int ⟨32, true⟩) (.const (.ptr 1104 0)) (.const (.int ⟨32, true⟩ 0)))
def cv2 : Stmt := (.call none 63 [(.const (.ptr 1102 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))])
def cv3 : Stmt := (.ite (.bin .ge (some ⟨64, true⟩) (.var 1) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.call (some 5) 66 [(.var 0), (.cast ⟨32, true⟩ (.var 1))]) (.call (some 5) 66 [(.const (.ptr 1102 0)), (.cast ⟨32, true⟩ (.un .neg ⟨64, true⟩ (.var 1)))]))
def cv4 : Stmt := (.ite (.un .lnot ⟨32, true⟩ (.var 5)) (.ret (some (.const (.int ⟨64, false⟩ 18446744073709551615)))) .skip)
def cv5 : Stmt := (.set 6 (.bin .sub (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 54)) (.bin .sub (some ⟨32, true⟩) (.call 166 [(.var 0)]) (.call 166 [(.const (.ptr 1102 0))]))))
def cv6 : Stmt := (.ite (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1075))) (.set 6 (.const (.int ⟨32, true⟩ 1075))) .skip)
def cv7 : Stmt := (.call (some 5) 169 [(.var 0), (.const (.ptr 1102 0)), (.var 6), (.const (.ptr 1103 0)), (.const (.ptr 1104 0))])
def cv8 : Stmt := (.ite (.un .lnot ⟨32, true⟩ (.var 5)) (.ret (some (.const (.int ⟨64, false⟩ 18446744073709551615)))) .skip)
def cv9 : Stmt := (.ite (.bin .ge (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.const (.ptr 1103 0))) (.const (.int ⟨64, false⟩ 18014398509481984))) (.seq (.set 6 (.bin .sub (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))) (.seq (.call (some 5) 169 [(.var 0), (.const (.ptr 1102 0)), (.var 6), (.const (.ptr 1103 0)), (.const (.ptr 1104 0))]) (.ite (.un .lnot ⟨32, true⟩ (.var 5)) (.ret (some (.const (.int ⟨64, false⟩ 18446744073709551615)))) .skip))) (.ite (.land (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.const (.ptr 1103 0))) (.const (.int ⟨64, false⟩ 9007199254740992))) (.bin .lt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1075)))) (.seq (.set 6 (.bin .add (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))) (.seq (.call (some 5) 169 [(.var 0), (.const (.ptr 1102 0)), (.var 6), (.const (.ptr 1103 0)), (.const (.ptr 1104 0))]) (.ite (.un .lnot ⟨32, true⟩ (.var 5)) (.ret (some (.const (.int ⟨64, false⟩ 18446744073709551615)))) .skip))) .skip))
def cv10 : Stmt := (.ret (some (.call 172 [(.var 6), (.load (.int ⟨64, false⟩) (.const (.ptr 1103 0))), (.load (.int ⟨32, true⟩) (.const (.ptr 1104 0)))])))

theorem cvt_body : Gen.tobj_cr_convert.body = (.seq cv0 (.seq cv1 (.seq cv2 (.seq cv3 (.seq cv4 (.seq cv5 (.seq cv6 (.seq cv7 (.seq cv8 (.seq cv9 cv10)))))))))) := rfl

theorem load_u64_cell (m : Mem) (b : Nat) (blk : Block) (v : Nat) (hm : m b = some blk) (hc : Cell blk 0 8 v) :
    load m (.int ⟨64, false⟩) (.ptr b 0) = .ok (.int ⟨64, false⟩ v) :=
  load_int_cell m b 0 v ⟨64, false⟩ blk hm (by simpa [IntTy.bytes] using hc)

theorem load_i32_cell (m : Mem) (b : Nat) (blk : Block) (v : Nat) (hm : m b = some blk) (hc : Cell blk 0 4 v) :
    load m (.int ⟨32, true⟩) (.ptr b 0) = .ok (.int ⟨32, true⟩ v) :=
  load_int_cell m b 0 v ⟨32, true⟩ blk hm (by simpa [IntTy.bytes] using hc)

/-- `return tobj_cr_pack(s, qv, st);` -/
theorem cvt_ret (s : State) (S : Int) (q st : Nat) (l6 : s.locals 6 = some (.int ⟨32, true⟩ (i32r S)))
    (hq : ∃ b, s.mem 1103 = some b ∧ Cell b 0 8 q) (hs : ∃ b, s.mem 1104 = some b ∧ Cell b 0 4 st)
    (hS1 : -1000 < S) (hS2 : S ≤ 1075) (hq54 : q < 2 ^ 54) (hst : st = 0 ∨ st = 1) :
    ExS Gen.prog s cv10 (.ret (some (.int ⟨64, false⟩ (crBits false (crRound q (decide (st ≠ 0))) S)))) s := by
  obtain ⟨bq, hbq, hcq⟩ := hq
  obtain ⟨bs, hbs, hcs⟩ := hs
  obtain ⟨s', hp⟩ := tobj_cr_pack_run s.mem true S q st hS1 hS2 hq54 hst
  unfold cv10
  exact ExS.ret (EvE.call (EvArgs.cons (EvE.var l6) (EvArgs.cons (EvE.load (EvE.const _) (load_u64_cell _ _ _ _ hbq hcq))
    (EvArgs.cons (EvE.load (EvE.const _) (load_i32_cell _ _ _ _ hbs hcs)) EvArgs.nil))) prog_cr_pack rfl hp)

theorem u64_ge_val (a b : Nat) :
    evalBin .ge (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) = .ok (boolVal (decide (b ≤ a))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

theorem u64_lt_val (a b : Nat) :
    evalBin .lt (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) = .ok (boolVal (decide (a < b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

theorem i32r_lt_val (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648)
    (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648) :
    evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ (i32r a)) (.int ⟨32, true⟩ (i32r b)) =
      .ok (boolVal (decide (a < b))) := by
  rw [evalBin_i32]
  simp only [binInt, intOf, if_true, bind, Res.bind_ok, ite_true]
  have e : (⟨32, true⟩ : IntTy).signed = true := rfl
  simp only [e, ite_true, i32r_toInt a ha1 ha2, i32r_toInt b hb1 hb2]
  rfl

theorem i32r_gt_val (a b : Int) (ha1 : -2147483648 ≤ a) (ha2 : a < 2147483648)
    (hb1 : -2147483648 ≤ b) (hb2 : b < 2147483648) :
    evalBin .gt (some ⟨32, true⟩) (.int ⟨32, true⟩ (i32r a)) (.int ⟨32, true⟩ (i32r b)) =
      .ok (boolVal (decide (a > b))) := by
  rw [evalBin_i32]
  simp only [binInt, intOf, if_true, bind, Res.bind_ok, ite_true]
  have e : (⟨32, true⟩ : IntTy).signed = true := rfl
  simp only [e, ite_true, i32r_toInt a ha1 ha2, i32r_toInt b hb1 hb2]
  rfl

theorem i32r_nat (n : Nat) : i32r n = n := by simp [i32r]

theorem lnot_one_false (s : State) (l5 : s.locals 5 = some (.int ⟨32, true⟩ 1)) :
    ExS Gen.prog s (.ite (.un .lnot ⟨32, true⟩ (.var 5)) (.ret (some (.const (.int ⟨64, false⟩ 18446744073709551615))))
      .skip) .normal s :=
  ExS.ite (bc := false) (EvE.un (EvE.var l5) lnot_i32_one) (truthy_boolVal false) ExS.skip

theorem crS1_le (N D : Nat) : crS1 N D ≤ crS0 N D ∧ crS1 N D ≤ 1075 := by
  unfold crS1; exact ⟨min_le_left _ _, min_le_right _ _⟩

/-- The `±1` scale adjustment refines `crSel`. -/
theorem cvt_adjust (s : State) (mb N D : Nat) (hro : s.ro = false) (l0 : s.locals 0 = some (.ptr mb 0))
    (l6 : s.locals 6 = some (.int ⟨32, true⟩ (i32r (crS1 N D)))) (hmem : CvtMem s.mem mb N D) (hf : CvtFresh mb)
    (hN : 0 < N) (hD : 0 < D) (hNlt : N < 2 ^ 1027) (hDlt : D < 2 ^ 1739)
    (hq1 : ∃ b, s.mem 1103 = some b ∧ Cell b 0 8 ((crA N (crS1 N D) / crB D (crS1 N D)) % 2 ^ 64))
    (hs1 : ∃ b, s.mem 1104 = some b ∧ Cell b 0 4 (if crA N (crS1 N D) % crB D (crS1 N D) = 0 then 0 else 1)) :
    ∃ s', ExS Gen.prog s cv9 .normal s' ∧ s'.locals 6 = some (.int ⟨32, true⟩ (i32r (crSel N D))) ∧
      (∃ b, s'.mem 1103 = some b ∧ Cell b 0 8 ((crA N (crSel N D) / crB D (crSel N D)) % 2 ^ 64)) ∧
      (∃ b, s'.mem 1104 = some b ∧ Cell b 0 4 (if crA N (crSel N D) % crB D (crSel N D) = 0 then 0 else 1)) ∧
      (∀ x, x ≠ 1103 → x ≠ 1104 → x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → s'.mem x = s.mem x) := by
  obtain ⟨hS0, hS75⟩ := crS1_le N D
  have hrg := cr_s_range N D hD hNlt (crS1 N D) (by omega) (by omega)
  have hq55 := cr_q_lt55 N D hN hD (crS1 N D) hS0
  set S1 := crS1 N D with hS1def
  set q1 := crA N S1 / crB D S1 with hq1def
  have hmod : q1 % 2 ^ 64 = q1 := Nat.mod_eq_of_lt (lt_trans hq55 (by norm_num))
  rw [hmod] at hq1
  obtain ⟨bq, hbq, hcq⟩ := hq1
  have hld : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.const (.ptr 1103 0))) (.int ⟨64, false⟩ q1) :=
    EvE.load (EvE.const _) (load_u64_cell _ _ _ _ hbq hcq)
  have hsel : crSel N D = if 2 ^ 54 ≤ q1 then S1 - 1 else if q1 < 2 ^ 53 ∧ S1 < 1075 then S1 + 1 else S1 := rfl
  have hge := EvE.bin (p := Gen.prog) hld (EvE.const (.int ⟨64, false⟩ 18014398509481984)) (u64_ge_val q1 _)
  by_cases hA : 2 ^ 54 ≤ q1
  · -- one bit too many: s - 1
    rw [hsel, if_pos hA]
    let sA : State := { s with locals := s.locals.upd 6 (.int ⟨32, true⟩ (i32r (S1 - 1))) }
    have hset : ExS Gen.prog s (.set 6 (.bin .sub (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))) .normal sA :=
      ExS.set (EvE.bin (EvE.var l6) (EvE.const _) (by
        rw [show (1 : Nat) = i32r 1 from rfl, evalBin_i32]
        exact binInt_sub_i32r _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
    have hrg' := cr_s_range N D hD hNlt (S1 - 1) (by omega) (by omega)
    obtain ⟨m', hc, -, hcq', hcs', hfr⟩ := cvt_quot_call sA mb N D (S1 - 1) hro (by simpa [sA, Locals.upd] using l0)
      (by simp [sA, Locals.upd]) hmem hf (by omega) hrg'.1 hrg'.2
      (cr_fitA N D hN hD hNlt hDlt _ (by omega)) (cr_fitB N D hN hD hNlt hDlt _ (by omega))
    refine ⟨{ sA with mem := m', locals := sA.locals.upd 5 (.int ⟨32, true⟩ 1) }, ?_,
      by simp [sA, Locals.upd], hcq', hcs', fun x a b c d e f g => hfr x a b c d e f g⟩
    unfold cv9
    refine ExS.ite (bc := true) hge (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true) ?_
    exact ExS.seq hset (ExS.seq hc (lnot_one_false _ (by simp [Locals.upd])))
  · rw [hsel, if_neg hA]
    have hlt := EvE.bin (p := Gen.prog) hld (EvE.const (.int ⟨64, false⟩ 9007199254740992)) (u64_lt_val q1 _)
    have hlt2 := EvE.bin (p := Gen.prog) (EvE.var l6) (EvE.const (.int ⟨32, true⟩ 1075))
      (by rw [show (1075 : Nat) = i32r 1075 from rfl]; exact i32r_lt_val S1 1075 (by omega) (by omega) (by omega) (by omega))
    have hge' : truthy (boolVal (decide (18014398509481984 ≤ q1))) = .ok false := by
      rw [decide_eq_false (by omega)]; exact truthy_boolVal false
    by_cases hB : q1 < 2 ^ 53 ∧ S1 < 1075
    · rw [if_pos hB]
      have hland := EvE.land_true (p := Gen.prog) hlt (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true) hlt2
        (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true)
      let sB : State := { s with locals := s.locals.upd 6 (.int ⟨32, true⟩ (i32r (S1 + 1))) }
      have hset : ExS Gen.prog s (.set 6 (.bin .add (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))) .normal sB :=
        ExS.set (EvE.bin (EvE.var l6) (EvE.const _) (by
          rw [show (1 : Nat) = i32r 1 from rfl, evalBin_i32]
          exact binInt_add_i32r _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
      have hrg' := cr_s_range N D hD hNlt (S1 + 1) (by omega) (by omega)
      obtain ⟨m', hc, -, hcq', hcs', hfr⟩ := cvt_quot_call sB mb N D (S1 + 1) hro (by simpa [sB, Locals.upd] using l0)
        (by simp [sB, Locals.upd]) hmem hf (by omega) hrg'.1 hrg'.2
        (cr_fitA N D hN hD hNlt hDlt _ (by omega)) (cr_fitB N D hN hD hNlt hDlt _ (by omega))
      refine ⟨{ sB with mem := m', locals := sB.locals.upd 5 (.int ⟨32, true⟩ 1) }, ?_,
        by simp [sB, Locals.upd], hcq', hcs', fun x a b c d e f g => hfr x a b c d e f g⟩
      unfold cv9
      refine ExS.ite (bc := false) hge hge' ?_
      refine ExS.ite (bc := true) hland (truthy_boolVal true) ?_
      exact ExS.seq hset (ExS.seq hc (lnot_one_false _ (by simp [Locals.upd])))
    · rw [if_neg hB]
      have hland : EvE Gen.prog s (.land (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.const (.ptr 1103 0)))
          (.const (.int ⟨64, false⟩ 9007199254740992))) (.bin .lt (some ⟨32, true⟩) (.var 6)
          (.const (.int ⟨32, true⟩ 1075)))) (boolVal false) := by
        by_cases hq53 : q1 < 2 ^ 53
        · exact EvE.land_true hlt (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true) hlt2
            (by rw [decide_eq_false (by omega)]; exact truthy_boolVal false)
        · exact EvE.land_false hlt (by rw [decide_eq_false (by omega)]; exact truthy_boolVal false)
      refine ⟨s, ?_, l6, ⟨bq, hbq, by rw [hmod]; exact hcq⟩, hs1, fun _ _ _ _ _ _ _ _ => rfl⟩
      unfold cv9
      exact ExS.ite (bc := false) hge hge' (ExS.ite (bc := false) hland (truthy_boolVal false) ExS.skip)

/-- `s = 54 - (bitlen(M) - bitlen(&D)); if (s > 1075) s = 1075;` -/
theorem cvt_scale (s : State) (mb N D : Nat) (l0 : s.locals 0 = some (.ptr mb 0)) (hmem : CvtMem s.mem mb N D)
    (hN : 0 < N) (hD : 0 < D) (hNlt : N < 2 ^ 1027) (hDlt : D < 2 ^ 1739) :
    ∃ s1 s', ExS Gen.prog s cv5 .normal s1 ∧ ExS Gen.prog s1 cv6 .normal s' ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 6 = some (.int ⟨32, true⟩ (i32r (crS1 N D))) ∧ (∀ i, i ≠ 6 → s'.locals i = s.locals i) := by
  obtain ⟨⟨NB, hNB, hrN⟩, ⟨DB, hDB, hrD⟩, -⟩ := hmem
  have hb1 := bitlen_le N 1027 hNlt
  have hb2 := bitlen_le D 1739 hDlt
  obtain ⟨-, -, hbD1⟩ := bitlen_spec D hD
  obtain ⟨sb1, hr1⟩ := tobj_bn_bitlen_rep s.mem mb NB N true hNB hrN
  obtain ⟨sb2, hr2⟩ := tobj_bn_bitlen_rep s.mem 1102 DB D true hDB hrD
  have hcN : EvE Gen.prog s (.call 166 [(.var 0)]) (.int ⟨32, true⟩ (i32r (bitlen N : Int))) := by
    rw [i32r_nat]; exact EvE.call (EvArgs.cons (EvE.var l0) EvArgs.nil) prog_tobj_bn_bitlen rfl hr1
  have hcD : EvE Gen.prog s (.call 166 [(.const (.ptr 1102 0))]) (.int ⟨32, true⟩ (i32r (bitlen D : Int))) := by
    rw [i32r_nat]; exact EvE.call (EvArgs.cons (EvE.const _) EvArgs.nil) prog_tobj_bn_bitlen rfl hr2
  have hin := EvE.bin (p := Gen.prog) (op := .sub) (t := some ⟨32, true⟩) hcN hcD (by
    rw [evalBin_i32]; exact binInt_sub_i32r _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hout := EvE.bin (p := Gen.prog) (op := .sub) (t := some ⟨32, true⟩) (EvE.const (.int ⟨32, true⟩ 54)) hin (by
    rw [show (54 : Nat) = i32r 54 from rfl, evalBin_i32]
    exact binInt_sub_i32r _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hS0 : (54 : Int) - ((bitlen N : Int) - (bitlen D : Int)) = crS0 N D := rfl
  rw [hS0] at hout
  let s1 : State := { s with locals := s.locals.upd 6 (.int ⟨32, true⟩ (i32r (crS0 N D))) }
  have hset : ExS Gen.prog s cv5 .normal s1 := by unfold cv5; exact ExS.set hout
  have l6 : s1.locals 6 = some (.int ⟨32, true⟩ (i32r (crS0 N D))) := by simp [s1, Locals.upd]
  have hgt := EvE.bin (p := Gen.prog) (EvE.var l6) (EvE.const (.int ⟨32, true⟩ 1075))
    (by rw [show (1075 : Nat) = i32r 1075 from rfl]
        exact i32r_gt_val (crS0 N D) 1075 (by unfold crS0; omega) (by unfold crS0; omega) (by omega) (by omega))
  by_cases hc : crS0 N D > 1075
  · have h1 : crS1 N D = 1075 := by unfold crS1; exact min_eq_right (by omega)
    refine ⟨s1, { s1 with locals := s1.locals.upd 6 (.int ⟨32, true⟩ 1075) }, hset, ?_, rfl, rfl, ?_, ?_⟩
    · unfold cv6
      exact ExS.ite (bc := true) hgt (by rw [decide_eq_true hc]; exact truthy_boolVal true) (ExS.set (EvE.const _))
    · rw [h1]; simp [Locals.upd]; rfl
    · intro i hi; simp [s1, Locals.upd, hi]
  · have h1 : crS1 N D = crS0 N D := by unfold crS1; exact min_eq_left (by omega)
    refine ⟨s1, s1, hset, ?_, rfl, rfl, by rw [h1]; exact l6, ?_⟩
    · unfold cv6
      exact ExS.ite (bc := false) hgt (by rw [decide_eq_false hc]; exact truthy_boolVal false) ExS.skip
    · intro i hi; simp [s1, Locals.upd, hi]

/-- The two's-complement `int64` representation of `e`. -/
def i64r (e : Int) : Nat := if 0 ≤ e then e.toNat else 18446744073709551616 - (-e).toNat

theorem i64_ge0_val (e : Int) (h1 : -1000000 < e) (h2 : e < 1000000) :
    evalBin .ge (some ⟨64, true⟩) (.int ⟨64, true⟩ (i64r e)) (.int ⟨64, true⟩ 0) = .ok (boolVal (decide (0 ≤ e))) := by
  unfold i64r
  by_cases h : 0 ≤ e
  · rw [if_pos h]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]
    apply congrArg; apply decide_eq_decide.mpr; split_ifs <;> omega
  · rw [if_neg h]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]
    apply congrArg; apply decide_eq_decide.mpr; split_ifs <;> omega

theorem cast_i64_zero : evalCast ⟨64, true⟩ (.int ⟨32, true⟩ 0) = .ok (.int ⟨64, true⟩ 0) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt]

theorem cast_i32_of_i64 (n : Nat) (h : n < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨64, true⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  split_ifs <;> first | omega | (simp; omega) | (congr 2; omega) | (simp_all; omega) | simp_all

theorem neg_i64r (e : Int) (h1 : -1000000 < e) (h2 : e < 0) :
    evalUn .neg ⟨64, true⟩ (.int ⟨64, true⟩ (i64r e)) = .ok (.int ⟨64, true⟩ (-e).toNat) := by
  unfold i64r; rw [if_neg (by omega)]
  simp [evalUn, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, Res.bind]
  split_ifs <;> first | omega | (simp; omega) | (congr 2; omega) | (simp_all; omega) | simp_all

theorem cast_u64_u32 (v : Nat) (hv : v < 4294967296) :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ v) = .ok (.int ⟨64, false⟩ v) := by
  simp [evalCast, IntTy.modulus]; omega

theorem set_u64_one_rep (b : Block) (hl : 260 ≤ b.length) (hc : BnCells b (bnSetCells 1) 64)
    (hn : BnCount b (bnSetCount 1)) : BnRep b 1 := by
  refine ⟨hl, bnSetCells 1, 1, hc, ?_, by simpa [bnSetCount] using hn, ⟨le_refl _, Or.inl rfl⟩, by omega, ?_⟩
  · intro i _; unfold bnSetCells bnB; split_ifs <;> norm_num
  · simp [bnValF, bnSetCells]

theorem bnB64_eq : bnB ^ 64 = 2 ^ 2048 := by unfold bnB; decide +kernel

set_option maxHeartbeats 8000000 in
/-- **`tobj_cr_convert` refines the correctly rounded model**: for the in-range decimal
`V·10^e` (`V` of `nd` digits) it returns `crBits false … (crSel N D)` (= `F64.ofRat` by
`cr_decimal_correct`). -/
theorem tobj_cr_convert_run (mm : Mem) (mb : Nat) (MB DB QB SB B4 B5 B6 B7 B8 : Block) (V nd : Nat) (e : Int)
    (hM : mm mb = some MB) (hrM : BnRep MB V) (hnd : 1 ≤ nd) (hnd2 : nd ≤ 200) (hV1 : 10 ^ (nd - 1) ≤ V)
    (hV2 : V < 10 ^ nd) (h1 : -324 < e + nd) (h2 : e + nd - 1 < 309)
    (hD : mm 1102 = some DB) (hDl : 260 ≤ DB.length) (hQ : mm 1103 = some QB) (hQl : 8 ≤ QB.length)
    (hS : mm 1104 = some SB) (hSl : 4 ≤ SB.length)
    (h4 : mm 1004 = some B4) (h5 : mm 1005 = some B5) (h6 : mm 1006 = some B6) (h7 : mm 1007 = some B7)
    (h8 : mm 1008 = some B8) (hl4 : 260 ≤ B4.length) (hl5 : 260 ≤ B5.length) (hl6 : 260 ≤ B6.length)
    (hl7 : 260 ≤ B7.length) (hl8 : 260 ≤ B8.length) (hf : CvtFresh mb) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0, 1] [.ptr mb 0, .int ⟨64, true⟩ (i64r e)], mm, false⟩ Gen.tobj_cr_convert.body
      (.ret (some (.int ⟨64, false⟩ (crBits false
        (crRound (crA (decN V e) (crSel (decN V e) (decD e)) / crB (decD e) (crSel (decN V e) (decD e)))
          (decide (crA (decN V e) (crSel (decN V e) (decD e)) % crB (decD e) (crSel (decN V e) (decD e)) ≠ 0)))
        (crSel (decN V e) (decD e)))))) s' ∧
      (∀ x, x ≠ mb → x ≠ 1102 → x ≠ 1103 → x ≠ 1104 → x ≠ 1004 → x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 →
        s'.mem x = mm x) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
  have hVpos : 0 < V := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hV1
  have hNpos := decN_pos V e hVpos
  have hDpos := decD_pos e
  have hNlt := decN_lt V nd e hV2 hnd2 h2
  have hDlt := decD_lt nd e hnd2 h1
  have hbig : (2 : Nat) ^ 1027 < bnB ^ 64 := by rw [bnB64_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)
  let s0 : State := ⟨frameLocals [0, 1] [.ptr mb 0, .int ⟨64, true⟩ (i64r e)], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr mb 0) := by simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, true⟩ (i64r e)) := by
    simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- cv0, cv1: qv = 0, st = 0
  have hst0 := store_int_cell mm 1103 0 0 ⟨64, false⟩ QB hQ (by simp [IntTy.bytes]; omega)
  let m1 := mm.upd 1103 (splice QB 0 (encodeLE (IntTy.bytes ⟨64, false⟩) 0))
  have hc0 : ExS Gen.prog s0 cv0 .normal { s0 with mem := m1 } := by
    unfold cv0; exact ExS.store (EvE.const _) (EvE.cast (EvE.const _) (cast_u64_u32 0 (by norm_num))) rfl hst0
  have hS1 : m1 1104 = some SB := by show (mm.upd 1103 _) 1104 = _; rw [Mem.upd_ne _ _ (by decide)]; exact hS
  have hst1 := store_int_cell m1 1104 0 0 ⟨32, true⟩ SB hS1 (by simp [IntTy.bytes]; omega)
  let m2 := m1.upd 1104 (splice SB 0 (encodeLE (IntTy.bytes ⟨32, true⟩) 0))
  have hc1 : ExS Gen.prog { s0 with mem := m1 } cv1 .normal { s0 with mem := m2 } := by
    unfold cv1; exact ExS.store (EvE.const _) (EvE.const _) rfl hst1
  have fr2 : ∀ x, x ≠ 1103 → x ≠ 1104 → m2 x = mm x := by
    intro x a b; show ((mm.upd 1103 _).upd 1104 _) x = _; rw [Mem.upd_ne _ _ b, Mem.upd_ne _ _ a]
  have hQ2 : ∃ b, m2 1103 = some b ∧ 8 ≤ b.length :=
    ⟨_, by show (m1.upd 1104 _) 1103 = _; rw [Mem.upd_ne _ _ (by decide)]; exact Mem.upd_same _ _ _,
      by rw [splice_length' _ _ _ _ (by simp [IntTy.bytes]; omega)]; exact hQl⟩
  have hS2 : ∃ b, m2 1104 = some b ∧ 4 ≤ b.length :=
    ⟨_, Mem.upd_same _ _ _, by rw [splice_length' _ _ _ _ (by simp [IntTy.bytes]; omega)]; exact hSl⟩
  -- cv2: D = 1
  have hD2 : m2 1102 = some DB := by rw [fr2 _ (by decide) (by decide)]; exact hD
  obtain ⟨s3', o3, hrun3, ho3, ⟨bD1, hbD1, hlD1, hcD1, hnD1⟩, hfr3⟩ :=
    tobj_bn_set_u64_refines m2 1102 DB 1 hD2 hDl (by norm_num)
  have hrD1 : BnRep bD1 1 := set_u64_one_rep bD1 (by omega) hcD1 hnD1
  let s3 : State := { s0 with mem := s3'.mem }
  have hc2 : ExS Gen.prog { s0 with mem := m2 } cv2 .normal s3 := by
    unfold cv2
    exact ExS.call (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (EvE.const _) (cast_u64_u32 1 (by norm_num)))
      EvArgs.nil)) prog_tobj_bn_set_u64 rfl hrun3 ho3
  have fr3 : ∀ x, x ≠ 1102 → x ≠ 1103 → x ≠ 1104 → s3.mem x = mm x := by
    intro x a b c; show s3'.mem x = _; rw [hfr3 x a, fr2 x b c]
  have hM3 : s3.mem mb = some MB := by rw [fr3 mb f1 f2 f3]; exact hM
  have hD3 : s3.mem 1102 = some bD1 := hbD1
  have hQ3 : ∃ b, s3.mem 1103 = some b ∧ 8 ≤ b.length := by
    obtain ⟨b, hb, hl⟩ := hQ2; exact ⟨b, by show s3'.mem 1103 = _; rw [hfr3 _ (by decide)]; exact hb, hl⟩
  have hS3 : ∃ b, s3.mem 1104 = some b ∧ 4 ≤ b.length := by
    obtain ⟨b, hb, hl⟩ := hS2; exact ⟨b, by show s3'.mem 1104 = _; rw [hfr3 _ (by decide)]; exact hb, hl⟩
  -- cv3: multiply by 10^|e|
  have l1' : s3.locals 1 = some (.int ⟨64, true⟩ (i64r e)) := l1
  have l0' : s3.locals 0 = some (.ptr mb 0) := l0
  have hcond := EvE.bin (p := Gen.prog) (EvE.var l1') (EvE.cast (EvE.const _) cast_i64_zero)
    (i64_ge0_val e (by omega) (by omega))
  obtain ⟨s4, hc3, hro4, l04, l54, ⟨bN, hbN, hrN⟩, ⟨bD, hbD, hrD⟩, fr4⟩ : ∃ s4, ExS Gen.prog s3 cv3 .normal s4 ∧
      s4.ro = false ∧ s4.locals 0 = some (.ptr mb 0) ∧ s4.locals 5 = some (.int ⟨32, true⟩ 1) ∧
      (∃ b, s4.mem mb = some b ∧ BnRep b (decN V e)) ∧ (∃ b, s4.mem 1102 = some b ∧ BnRep b (decD e)) ∧
      (∀ x, x ≠ mb → x ≠ 1102 → s4.mem x = s3.mem x) := by
    by_cases he : 0 ≤ e
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = k := ⟨e.toNat, by omega⟩
      have hk : i64r k = k := by simp [i64r]
      have hfit : V * 10 ^ k < bnB ^ 64 := by
        have : decN V k = V * 10 ^ k := by simp [decN]
        rw [← this]; exact lt_trans hNlt hbig
      obtain ⟨s4', hrun4, ⟨bM, hbM, -, hrM4⟩, hfr4⟩ := tobj_bn_mul_pow10_rep s3.mem mb MB V k hM3 hrM (by omega) hfit
      refine ⟨{ s3 with mem := s4'.mem, locals := s3.locals.upd 5 (.int ⟨32, true⟩ 1) }, ?_, rfl,
        by simpa [Locals.upd] using l0', by simp [Locals.upd],
        ⟨bM, hbM, by simpa [decN] using hrM4⟩, ⟨bD1, by rw [hfr4 1102 (Ne.symm f1)]; exact hD3, by simpa [decD] using hrD1⟩,
        fun x a _ => hfr4 x a⟩
      unfold cv3
      refine ExS.ite (bc := true) hcond (by rw [decide_eq_true he]; exact truthy_boolVal true) ?_
      exact ExS.call_dst (EvArgs.cons (EvE.var l0') (EvArgs.cons (EvE.cast (EvE.var l1')
        (by rw [hk]; exact cast_i32_of_i64 k (by omega))) EvArgs.nil)) prog_tobj_bn_mul_pow10 rfl hrun4
    · obtain ⟨t, ht⟩ : ∃ t : Nat, -e = t := ⟨(-e).toNat, by omega⟩
      have hfit : 1 * 10 ^ t < bnB ^ 64 := by
        have : decD e = 10 ^ t := by simp [decD]; rw [max_eq_left (by omega), ht]; simp
        rw [one_mul, ← this]; exact lt_trans hDlt (by rw [bnB64_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num))
      obtain ⟨s4', hrun4, ⟨bD', hbD', -, hrD4⟩, hfr4⟩ := tobj_bn_mul_pow10_rep s3.mem 1102 bD1 1 t hD3 hrD1 (by omega) hfit
      refine ⟨{ s3 with mem := s4'.mem, locals := s3.locals.upd 5 (.int ⟨32, true⟩ 1) }, ?_, rfl,
        by simpa [Locals.upd] using l0', by simp [Locals.upd],
        ⟨MB, by rw [hfr4 mb f1]; exact hM3, by simpa [decN, show max e 0 = 0 from max_eq_right (by omega)] using hrM⟩,
        ⟨bD', hbD', by simpa [decD, show max (-e) 0 = -e from max_eq_left (by omega), ht] using hrD4⟩,
        fun x _ b => hfr4 x b⟩
      unfold cv3
      refine ExS.ite (bc := false) hcond (by rw [decide_eq_false he]; exact truthy_boolVal false) ?_
      have hneg := neg_i64r e (by omega) (by omega)
      rw [show (-e).toNat = t by omega] at hneg
      exact ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.cast (EvE.un (EvE.var l1') hneg)
        (cast_i32_of_i64 t (by omega))) EvArgs.nil)) prog_tobj_bn_mul_pow10 rfl hrun4
  set N := decN V e with hNdef
  set D := decD e with hDdef
  have hmem4 : CvtMem s4.mem mb N D := by
    refine ⟨⟨bN, hbN, hrN⟩, ⟨bD, hbD, hrD⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨b, hb, hl⟩ := hQ3; exact ⟨b, by rw [fr4 _ (Ne.symm f2) (by decide)]; exact hb, hl⟩
    · obtain ⟨b, hb, hl⟩ := hS3; exact ⟨b, by rw [fr4 _ (Ne.symm f3) (by decide)]; exact hb, hl⟩
    · exact ⟨B4, by rw [fr4 _ (Ne.symm f4) (by decide), fr3 _ (by decide) (by decide) (by decide)]; exact h4, hl4⟩
    · exact ⟨B5, by rw [fr4 _ (Ne.symm f5) (by decide), fr3 _ (by decide) (by decide) (by decide)]; exact h5, hl5⟩
    · exact ⟨B6, by rw [fr4 _ (Ne.symm f6) (by decide), fr3 _ (by decide) (by decide) (by decide)]; exact h6, hl6⟩
    · exact ⟨B7, by rw [fr4 _ (Ne.symm f7) (by decide), fr3 _ (by decide) (by decide) (by decide)]; exact h7, hl7⟩
    · exact ⟨B8, by rw [fr4 _ (Ne.symm f8) (by decide), fr3 _ (by decide) (by decide) (by decide)]; exact h8, hl8⟩
  have hf' : CvtFresh mb := ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩
  -- cv4
  have hc4 := lnot_one_false s4 l54
  -- cv5, cv6
  obtain ⟨s5a, s5, hc5, hc6, hm5, hro5, l65, hl5'⟩ := cvt_scale s4 mb N D l04 hmem4 hNpos hDpos hNlt hDlt
  have l05 : s5.locals 0 = some (.ptr mb 0) := by rw [hl5' 0 (by decide)]; exact l04
  -- cv7
  obtain ⟨hS0, hS75⟩ := crS1_le N D
  have hrg := cr_s_range N D hDpos hNlt (crS1 N D) (by omega) (by omega)
  obtain ⟨m6, hc7, hmem6, hq6, hs6, hfr6⟩ := cvt_quot_call s5 mb N D (crS1 N D) (by rw [hro5]; exact hro4) l05 l65
    (by rw [hm5]; exact hmem4) hf' (by omega) hrg.1 hrg.2 (cr_fitA N D hNpos hDpos hNlt hDlt _ (by omega))
    (cr_fitB N D hNpos hDpos hNlt hDlt _ (by omega))
  let s6 : State := { s5 with mem := m6, locals := s5.locals.upd 5 (.int ⟨32, true⟩ 1) }
  -- cv8
  have hc8 := lnot_one_false s6 (by simp [s6, Locals.upd])
  -- cv9
  obtain ⟨s7, hc9, l67, hq7, hs7, hfr7⟩ := cvt_adjust s6 mb N D (by show s5.ro = false; rw [hro5]; exact hro4)
    (by simpa [s6, Locals.upd] using l05) (by simpa [s6, Locals.upd] using l65) hmem6 hf' hNpos hDpos hNlt hDlt hq6 hs6
  -- cv10
  have hbN1 := bitlen_le N 1027 hNlt
  obtain ⟨-, -, hbD1'⟩ := bitlen_spec D hDpos
  have hcase := crSel_case N D hNpos hDpos (by omega)
  have hq54 : crA N (crSel N D) / crB D (crSel N D) < 2 ^ 54 := by rcases hcase with h | h <;> omega
  have hSr : -1000 < crSel N D ∧ crSel N D ≤ 1075 := by rcases hcase with h | h <;> omega
  rw [Nat.mod_eq_of_lt (lt_trans hq54 (by norm_num))] at hq7
  have hc10 := cvt_ret s7 (crSel N D) _ _ l67 hq7 hs7 hSr.1 hSr.2 hq54 (by split <;> simp)
  have hdec : decide ((if crA N (crSel N D) % crB D (crSel N D) = 0 then 0 else 1) ≠ 0) =
      decide (crA N (crSel N D) % crB D (crSel N D) ≠ 0) := by split <;> simp_all
  rw [hdec] at hc10
  refine ⟨s7, ?_, ?_⟩
  · show ExS Gen.prog s0 _ _ _
    rw [cvt_body]
    exact ExS.seq hc0 (ExS.seq hc1 (ExS.seq hc2 (ExS.seq hc3 (ExS.seq hc4 (ExS.seq hc5 (ExS.seq hc6
      (ExS.seq (by unfold cv7; exact hc7) (ExS.seq (by unfold cv8; exact hc8) (ExS.seq hc9 hc10)))))))))
  · intro x a b c d g h i j k
    rw [hfr7 x c d h i j k g, show s6.mem x = m6 x from rfl, hfr6 x c d h i j k g, hm5, fr4 x a b, fr3 x b c d]

end Obj.Core
