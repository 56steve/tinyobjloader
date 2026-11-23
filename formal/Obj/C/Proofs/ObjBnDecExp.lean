import Mathlib.Tactic
import Obj.C.Proofs.ObjBnCmpPow10
import Obj.C.Proofs.ObjMemShape
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_dec_exp` (fid 75): the decimal exponent

The estimate `k = floor(e2 · 30103 / 100000)` only seeds two correction loops
(`while (cmp(k) < 0) k--; while (cmp(k+1) >= 0) k++;`), so the result is the
unique `k` with `10^k ≤ v < 10^(k+1)` whatever the seed: termination needs only
`2^-1074 > 10^-324` and `2^1024 < 10^309`. -/

theorem bnSign_cases (a b : Nat) : bnSign a b = -1 ∨ bnSign a b = 0 ∨ bnSign a b = 1 := by
  unfold bnSign; split
  · left; rfl
  · split
    · right; left; rfl
    · right; right; rfl

theorem cmpPow10Spec_cases (m : Nat) (e k : Int) :
    cmpPow10Spec m e k = -1 ∨ cmpPow10Spec m e k = 0 ∨ cmpPow10Spec m e k = 1 := by
  unfold cmpPow10Spec; split <;> exact bnSign_cases _ _

theorem bnSignVal_lt0 (r : Int) (h : r = -1 ∨ r = 0 ∨ r = 1) :
    evalBin .lt (some ⟨32, true⟩) (bnSignVal r) (.int ⟨32, true⟩ 0) = .ok (boolVal (decide (r < 0))) := by
  rcases h with rfl | rfl | rfl <;>
    simp [bnSignVal, evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]

theorem bnSignVal_ge0 (r : Int) (h : r = -1 ∨ r = 0 ∨ r = 1) :
    evalBin .ge (some ⟨32, true⟩) (bnSignVal r) (.int ⟨32, true⟩ 0) = .ok (boolVal (decide (r ≥ 0))) := by
  rcases h with rfl | rfl | rfl <;>
    simp [bnSignVal, evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]

/-- Below `10^-324` every finite positive double is at least `10^k`. -/
theorem cmpPow10_low (m : Nat) (e k : Int) (hm1 : 1 ≤ m) (he : -1074 ≤ e) (hk : k ≤ -324) :
    0 ≤ cmpPow10Spec m e k := by
  have hk0 : ¬ 0 ≤ k := by omega
  simp only [cmpPow10Spec, hk0, if_false, bnSign]
  have h1 : 2 ^ (-e).toNat ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (2 : Nat) ^ 1074 < 10 ^ 324 := by decide +kernel
  have h3 : 10 ^ 324 ≤ 10 ^ (-k).toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 10 ^ (-k).toNat ≤ m * 2 ^ e.toNat * 10 ^ (-k).toNat :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by positivity))
  have : ¬ m * 2 ^ e.toNat * 10 ^ (-k).toNat < 2 ^ (-e).toNat := by omega
  simp only [this, if_false]; split <;> decide

/-- Above `10^308` every finite double is below `10^k`. -/
theorem cmpPow10_high (m : Nat) (e k : Int) (hm : m < 2 ^ 53) (he : e ≤ 971) (hk : 309 ≤ k) :
    cmpPow10Spec m e k < 0 := by
  have hk0 : 0 ≤ k := by omega
  simp only [cmpPow10Spec, hk0, if_true, bnSign]
  have h1 : m * 2 ^ e.toNat < 2 ^ 1024 := by
    have : m * 2 ^ e.toNat < 2 ^ 53 * 2 ^ e.toNat := Nat.mul_lt_mul_of_pos_right hm (by positivity)
    have : 2 ^ 53 * 2 ^ e.toNat ≤ 2 ^ 1024 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : (2 : Nat) ^ 1024 < 10 ^ 309 := by decide +kernel
  have h3 : 10 ^ 309 ≤ 10 ^ k.toNat := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 10 ^ k.toNat ≤ 2 ^ (-e).toNat * 10 ^ k.toNat := Nat.le_mul_of_pos_left _ (by positivity)
  have : m * 2 ^ e.toNat < 2 ^ (-e).toNat * 10 ^ k.toNat := by omega
  simp [this]

/-- Number of significant bits. -/
def bitLen (n : Nat) : Nat := if n = 0 then 0 else bitLen (n / 2) + 1
decreasing_by omega

theorem bitLen_zero : bitLen 0 = 0 := by rw [bitLen]; simp

theorem bitLen_pos (n : Nat) (h : n ≠ 0) : bitLen n = bitLen (n / 2) + 1 := by
  rw [bitLen]; simp [h]

theorem bitLen_le : ∀ n, n < 2 ^ 53 → bitLen n ≤ 53 := by
  have key : ∀ k n, n < 2 ^ k → bitLen n ≤ k := by
    intro k
    induction k with
    | zero => intro n h; have : n = 0 := by omega
              subst this; rw [bitLen_zero]
    | succ k ih =>
      intro n h
      by_cases hn : n = 0
      · subst hn; rw [bitLen_zero]; omega
      · rw [bitLen_pos n hn]
        have := ih (n / 2) (by rw [pow_succ] at h; omega)
        omega
  exact key 53

theorem bitLen_ge1 (n : Nat) (h : n ≠ 0) : 1 ≤ bitLen n := by rw [bitLen_pos n h]; omega

/-! #### Signed evaluation on wrapped values -/

abbrev w32 (z : Int) : Nat := IntTy.wrap ⟨32, true⟩ z

theorem i32_rng (z : Int) (h : -2147483648 ≤ z ∧ z ≤ 2147483647) :
    IntTy.toInt ⟨32, true⟩ (w32 z) = z := toInt_i32_wrap z h

theorem i32_binop_w (op : BinOp) (a b r : Int)
    (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb : -2147483648 ≤ b ∧ b ≤ 2147483647)
    (hr : -2147483648 ≤ r ∧ r ≤ 2147483647)
    (hop : op = .add ∧ r = a + b ∨ op = .sub ∧ r = a - b) :
    evalBin op (some ⟨32, true⟩) (.int ⟨32, true⟩ (w32 a)) (.int ⟨32, true⟩ (w32 b)) =
      .ok (.int ⟨32, true⟩ (w32 r)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
      show (⟨32, true⟩ : IntTy).signed = true from rfl, i32_rng a ha, i32_rng b hb]
    simp only [arith, ite_true, show (⟨32, true⟩ : IntTy).signed = true from rfl]
    rw [if_pos (by simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega)]

theorem cast_i32_w (a : Int) (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ (w32 a)) = .ok (.int ⟨32, true⟩ (w32 a)) := by
  simp only [evalCast, show (⟨32, true⟩ : IntTy).signed = true from rfl, ite_true, i32_rng a ha]

theorem cast_i64_w32 (a : Int) (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) :
    evalCast ⟨64, true⟩ (.int ⟨32, true⟩ (w32 a)) = .ok (i64v a) := by
  simp only [evalCast, show (⟨32, true⟩ : IntTy).signed = true from rfl, ite_true, i32_rng a ha]
  rfl

theorem cast_i32_i64v (z : Int) (hz : -2147483648 ≤ z ∧ z ≤ 2147483647) :
    evalCast ⟨32, true⟩ (i64v z) = .ok (.int ⟨32, true⟩ (w32 z)) := by
  unfold i64v
  simp only [evalCast, show (⟨64, true⟩ : IntTy).signed = true from rfl, ite_true,
    i64_rng_toInt z (by omega)]

theorem i64v_nat (n : Nat) (h : n < 9223372036854775808) : (Val.int ⟨64, true⟩ n) = i64v n := by
  simp [i64v, IntTy.wrap, IntTy.modulus]; omega

theorem i64_binop (op : BinOp) (a b r : Int)
    (ha : -2^62 ≤ a ∧ a ≤ 2^62) (hb : -2^62 ≤ b ∧ b ≤ 2^62) (hr : -2^62 ≤ r ∧ r ≤ 2^62)
    (hop : (op = .mul ∧ r = a * b) ∨ (op = .div ∧ b ≠ 0 ∧ r = a.tdiv b)) :
    evalBin op (some ⟨64, true⟩) (i64v a) (i64v b) = .ok (i64v r) := by
  unfold i64v evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, hb0, rfl⟩
  · simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
      show (⟨64, true⟩ : IntTy).signed = true from rfl, i64_rng_toInt a (by omega),
      i64_rng_toInt b (by omega)]
    simp only [arith, ite_true, show (⟨64, true⟩ : IntTy).signed = true from rfl]
    rw [if_pos (by simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega)]
  · simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
      show (⟨64, true⟩ : IntTy).signed = true from rfl, i64_rng_toInt a (by omega),
      i64_rng_toInt b (by omega), hb0, if_false]
    simp only [arith, ite_true, show (⟨64, true⟩ : IntTy).signed = true from rfl]
    rw [if_pos (by simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega)]

theorem i64_mod_val (a b : Int) (ha : -2^62 ≤ a ∧ a ≤ 2^62) (hb : 0 < b ∧ b ≤ 2^62) :
    evalBin .mod (some ⟨64, true⟩) (i64v a) (i64v b) = .ok (i64v (a.tmod b)) := by
  unfold i64v evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
    show (⟨64, true⟩ : IntTy).signed = true from rfl, i64_rng_toInt a (by omega),
    i64_rng_toInt b (by omega), show b ≠ 0 from by omega, if_false]
  have hq : -2^62 ≤ a.tdiv b ∧ a.tdiv b ≤ 2^62 := by
    by_cases hx : 0 ≤ a
    · rw [Int.tdiv_eq_ediv_of_nonneg hx]
      constructor
      · exact le_trans (by norm_num) (Int.ediv_nonneg hx (by omega))
      · exact le_trans (Int.ediv_le_self _ hx) ha.2
    · have e : a.tdiv b = -((-a).tdiv b) := by rw [Int.neg_tdiv, neg_neg]
      rw [e, Int.tdiv_eq_ediv_of_nonneg (by omega)]
      have h1 : 0 ≤ (-a) / b := Int.ediv_nonneg (by omega) (by omega)
      have h2 : (-a) / b ≤ -a := Int.ediv_le_self _ (by omega)
      constructor <;> omega
  rw [if_pos (by simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega)]
  rfl

theorem i64_cmp (a b : Int) (ha : -2^62 ≤ a ∧ a ≤ 2^62) (hb : -2^62 ≤ b ∧ b ≤ 2^62) :
    evalBin .lt (some ⟨64, true⟩) (i64v a) (i64v b) = .ok (boolVal (decide (a < b))) ∧
    evalBin .ne (some ⟨64, true⟩) (i64v a) (i64v b) = .ok (boolVal (decide (a ≠ b))) := by
  unfold i64v evalBin
  rw [if_neg (by simp [isPtr]), if_neg (by simp [isPtr])]
  unfold evalBinInt
  constructor <;>
  · simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
      show (⟨64, true⟩ : IntTy).signed = true from rfl, i64_rng_toInt a (by omega),
      i64_rng_toInt b (by omega)]
    rfl

/-! #### The `cmp_pow10` call inside `dec_exp` -/

/-- Environment carried through `dec_exp`'s loops. -/
def DE (mm : Mem) (pd ok : Nat) (pblk : Block) (s : State) : Prop :=
  s.locals 0 = some (.ptr pd 0) ∧ s.locals 1 = some (.ptr ok 0) ∧ s.ro = false ∧
  s.mem pd = some pblk ∧
  (∀ b, b = 1002 ∨ b = 1003 ∨ b = 1004 ∨ b = 1005 → ∃ blk, s.mem b = some blk ∧ 260 ≤ blk.length) ∧
  (∀ x, x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → s.mem x = mm x)

theorem dec_cmp_call (mm : Mem) (pd ok : Nat) (pblk : Block) (d : DP) (s : State) (arg : Expr) (K : Int)
    (hde : DE mm pd ok pblk s) (hpl : 32 ≤ pblk.length) (hcells : DpCells pblk d)
    (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53) (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hK : -2147483646 ≤ K ∧ K ≤ 2147483646)
    (hpd : pd ≠ 1002 ∧ pd ≠ 1003 ∧ pd ≠ 1004 ∧ pd ≠ 1005)
    (harg : EvE Gen.prog s arg (.int ⟨32, true⟩ (w32 K))) :
    ∃ s', ExS Gen.prog s (.call (some 4) 74 [(.var 0), arg]) .normal s' ∧
      s'.locals = s.locals.upd 4 (bnSignVal (cmpPow10Spec d.m d.e K)) ∧ DE mm pd ok pblk s' := by
  obtain ⟨l0, l1, hro, hmp, hblk, hfr⟩ := hde
  obtain ⟨bN, h2, hl2⟩ := hblk 1002 (by omega)
  obtain ⟨bD, h3, hl3⟩ := hblk 1003 (by omega)
  obtain ⟨bL, h4, hl4⟩ := hblk 1004 (by omega)
  obtain ⟨bR, h5, hl5⟩ := hblk 1005 (by omega)
  obtain ⟨sC, hrC, hfrC⟩ := tobj_cmp_pow10_rep s.mem pd pblk d K hmp hpl hcells hm1 hm53 he hK hpd
    bN bD bL bR h2 h3 h4 h5 hl2 hl3 hl4 hl5
  refine ⟨_, ExS.call_dst (EvArgs.cons (EvE.var l0) (EvArgs.cons harg EvArgs.nil)) rfl rfl
    (by simpa [hro] using hrC), rfl, ?_⟩
  refine ⟨by simpa [Locals.upd] using l0, by simpa [Locals.upd] using l1, hro, ?_, ?_, ?_⟩
  · show sC.mem pd = _; rw [hfrC pd hpd.1 hpd.2.1 hpd.2.2.1 hpd.2.2.2]; exact hmp
  · intro b hb
    obtain ⟨blk, hb1, hb2⟩ := hblk b hb
    obtain ⟨blk', hb3, hb4⟩ := ExS.block_len hrC b blk hb1
    exact ⟨blk', hb3, by omega⟩
  · intro x a b c e; show sC.mem x = _; rw [hfrC x a b c e]; exact hfr x a b c e

def deL1 : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 3 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
        (.const (.int ⟨32, true⟩ 1)))))
      (.call (some 4) 74 [(.var 0), (.var 3)])) .brk

def deL2 : Stmt :=
  .ite (.bin .ge (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 3 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
        (.const (.int ⟨32, true⟩ 1)))))
      (.call (some 4) 74 [(.var 0), (.bin .add (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 1)))]))
    .brk

theorem de_loop1_ast : Gen.tobj_dec_exp_loop1 = .loop deL1 .skip := rfl
theorem de_loop2_ast : Gen.tobj_dec_exp_loop2 = .loop deL2 .skip := rfl

theorem w32_one : (Val.int ⟨32, true⟩ 1) = .int ⟨32, true⟩ (w32 1) := by
  simp [w32, IntTy.wrap, IntTy.modulus]

/-- `while (c < 0) { k--; c = cmp(k); }` -/
theorem de_loop1 (mm : Mem) (pd ok : Nat) (pblk : Block) (d : DP)
    (hpl : 32 ≤ pblk.length) (hcells : DpCells pblk d)
    (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53) (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hpd : pd ≠ 1002 ∧ pd ≠ 1003 ∧ pd ≠ 1004 ∧ pd ≠ 1005) :
    ∀ n (K : Int) s, (K + 325).toNat ≤ n → -324 ≤ K → K ≤ 2000 → DE mm pd ok pblk s →
      s.locals 3 = some (.int ⟨32, true⟩ (w32 K)) →
      s.locals 4 = some (bnSignVal (cmpPow10Spec d.m d.e K)) →
      ∃ s' K', ExS Gen.prog s (.loop deL1 .skip) .normal s' ∧ DE mm pd ok pblk s' ∧
        s'.locals 3 = some (.int ⟨32, true⟩ (w32 K')) ∧
        s'.locals 4 = some (bnSignVal (cmpPow10Spec d.m d.e K')) ∧
        0 ≤ cmpPow10Spec d.m d.e K' ∧ -324 ≤ K' ∧ K' ≤ K := by
  intro n
  induction n with
  | zero => intro K s hn; omega
  | succ n ih =>
    intro K s hn hK1 hK2 hde l3 l4
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l4) (EvE.const (.int ⟨32, true⟩ 0))
      (bnSignVal_lt0 _ (cmpPow10Spec_cases d.m d.e K))
    by_cases hc : cmpPow10Spec d.m d.e K < 0
    · rw [show decide (cmpPow10Spec d.m d.e K < 0) = true from by simpa using hc] at hlt
      have hK3 : -323 ≤ K := by
        by_contra h
        have := cmpPow10_low d.m d.e K hm1 he.1 (by omega)
        omega
      have hsub : EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
          (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (w32 (K - 1))) := by
        rw [w32_one]
        exact EvE.cast (EvE.bin (EvE.cast (EvE.var l3) (cast_i32_w K (by omega))) (EvE.const _)
          (i32_binop_w .sub K 1 (K - 1) (by omega) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)))
          (cast_i32_w (K - 1) (by omega))
      let s1 : State := { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ (w32 (K - 1))) }
      have hde1 : DE mm pd ok pblk s1 := by
        obtain ⟨a, b, c, e, f, g⟩ := hde
        exact ⟨by simpa [s1, Locals.upd] using a, by simpa [s1, Locals.upd] using b, c, e, f, g⟩
      have l3s1 : s1.locals 3 = some (.int ⟨32, true⟩ (w32 (K - 1))) := by simp [s1, Locals.upd]
      obtain ⟨s2, hcall, hl2, hde2⟩ := dec_cmp_call mm pd ok pblk d s1 (.var 3) (K - 1) hde1 hpl hcells
        hm1 hm53 he (by omega) hpd (EvE.var l3s1)
      have hb : ExS Gen.prog s deL1 .normal s2 := by
        unfold deL1
        exact ExS.ite hlt (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hsub) hcall)
      obtain ⟨s', K', hl, hde', l3', l4', hc', hK', hKK⟩ := ih (K - 1) s2 (by omega) (by omega) (by omega)
        hde2 (by rw [hl2]; simpa [Locals.upd] using l3s1) (by rw [hl2]; simp [Locals.upd])
      exact ⟨s', K', ExS.loop_next hb (Or.inl rfl) ExS.skip hl, hde', l3', l4', hc', hK', by omega⟩
    · rw [show decide (cmpPow10Spec d.m d.e K < 0) = false from by simpa using hc] at hlt
      have hb : ExS Gen.prog s deL1 .brk s := by
        unfold deL1; exact ExS.ite hlt (bc := false) (truthy_boolVal false) ExS.brk
      exact ⟨s, K, ExS.loop_brk hb, hde, l3, l4, by omega, hK1, le_refl _⟩

/-- `while (c >= 0) { k++; c = cmp(k + 1); }` -/
theorem de_loop2 (mm : Mem) (pd ok : Nat) (pblk : Block) (d : DP)
    (hpl : 32 ≤ pblk.length) (hcells : DpCells pblk d)
    (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53) (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hpd : pd ≠ 1002 ∧ pd ≠ 1003 ∧ pd ≠ 1004 ∧ pd ≠ 1005) :
    ∀ n (K : Int) s, (309 - K).toNat ≤ n → -324 ≤ K → K ≤ 308 → DE mm pd ok pblk s →
      0 ≤ cmpPow10Spec d.m d.e K →
      s.locals 3 = some (.int ⟨32, true⟩ (w32 K)) →
      s.locals 4 = some (bnSignVal (cmpPow10Spec d.m d.e (K + 1))) →
      ∃ s' K', ExS Gen.prog s (.loop deL2 .skip) .normal s' ∧ DE mm pd ok pblk s' ∧
        s'.locals 3 = some (.int ⟨32, true⟩ (w32 K')) ∧
        0 ≤ cmpPow10Spec d.m d.e K' ∧ cmpPow10Spec d.m d.e (K' + 1) < 0 ∧
        -324 ≤ K' ∧ K' ≤ 308 := by
  intro n
  induction n with
  | zero => intro K s hn; omega
  | succ n ih =>
    intro K s hn hK1 hK2 hde hc0 l3 l4
    have hge := EvE.bin (p := Gen.prog) (EvE.var l4) (EvE.const (.int ⟨32, true⟩ 0))
      (bnSignVal_ge0 _ (cmpPow10Spec_cases d.m d.e (K + 1)))
    by_cases hc : cmpPow10Spec d.m d.e (K + 1) ≥ 0
    · rw [show decide (cmpPow10Spec d.m d.e (K + 1) ≥ 0) = true from by simpa using hc] at hge
      have hK3 : K + 1 ≤ 308 := by
        by_contra h
        have := cmpPow10_high d.m d.e (K + 1) hm53 he.2 (by omega)
        omega
      have hadd : EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
          (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (w32 (K + 1))) := by
        rw [w32_one]
        exact EvE.cast (EvE.bin (EvE.cast (EvE.var l3) (cast_i32_w K (by omega))) (EvE.const _)
          (i32_binop_w .add K 1 (K + 1) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)))
          (cast_i32_w (K + 1) (by omega))
      let s1 : State := { s with locals := s.locals.upd 3 (.int ⟨32, true⟩ (w32 (K + 1))) }
      have hde1 : DE mm pd ok pblk s1 := by
        obtain ⟨a, b, c, e, f, g⟩ := hde
        exact ⟨by simpa [s1, Locals.upd] using a, by simpa [s1, Locals.upd] using b, c, e, f, g⟩
      have l3s1 : s1.locals 3 = some (.int ⟨32, true⟩ (w32 (K + 1))) := by simp [s1, Locals.upd]
      have harg : EvE Gen.prog s1 (.bin .add (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 1)))
          (.int ⟨32, true⟩ (w32 (K + 1 + 1))) := by
        rw [w32_one]
        exact EvE.bin (EvE.var l3s1) (EvE.const _)
          (i32_binop_w .add (K + 1) 1 (K + 1 + 1) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨s2, hcall, hl2, hde2⟩ := dec_cmp_call mm pd ok pblk d s1 _ (K + 1 + 1) hde1 hpl hcells
        hm1 hm53 he (by omega) hpd harg
      have hb : ExS Gen.prog s deL2 .normal s2 := by
        unfold deL2
        exact ExS.ite hge (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hadd) hcall)
      obtain ⟨s', K', hl, hde', l3', hc1, hc2, hK', hK''⟩ := ih (K + 1) s2 (by omega) (by omega) hK3
        hde2 hc (by rw [hl2]; simpa [Locals.upd] using l3s1) (by rw [hl2]; simp [Locals.upd])
      exact ⟨s', K', ExS.loop_next hb (Or.inl rfl) ExS.skip hl, hde', l3', hc1, hc2, hK', hK''⟩
    · rw [show decide (cmpPow10Spec d.m d.e (K + 1) ≥ 0) = false from by simpa using hc] at hge
      have hb : ExS Gen.prog s deL2 .brk s := by
        unfold deL2; exact ExS.ite hge (bc := false) (truthy_boolVal false) ExS.brk
      exact ⟨s, K, ExS.loop_brk hb, hde, l3, hc0, by omega, hK1, hK2⟩

/-! #### Bit length loop -/

def deL0 : Stmt :=
  .ite (.bin .ne (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
    (.seq (.set 5 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5))
        (.const (.int ⟨32, true⟩ 1)))))
      (.set 2 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
        (.const (.int ⟨32, true⟩ 1)))))) .brk

theorem de_loop0_ast : Gen.tobj_dec_exp_loop0 = .loop deL0 .skip := rfl

def BlInv (m0 : Nat) (s0 : State) (j : Nat) (s : State) : Prop :=
  ∃ x, x ≤ m0 ∧ bitLen x = j ∧ s.locals 5 = some (.int ⟨64, false⟩ x) ∧
    s.locals 2 = some (.int ⟨32, true⟩ (bitLen m0 - j)) ∧ j ≤ bitLen m0 ∧
    (∀ i, i ≠ 2 → i ≠ 5 → s.locals i = s0.locals i) ∧ s.mem = s0.mem ∧ s.ro = s0.ro

theorem de_loop0 (m0 : Nat) (hm : m0 < 2 ^ 53) (s0 s1 : State) (hinv : BlInv m0 s0 (bitLen m0) s1) :
    ∃ sf, ExS Gen.prog s1 (.loop deL0 .skip) .normal sf ∧ BlInv m0 s0 0 sf := by
  have hbl := bitLen_le m0 hm
  have hstep : ∀ j s, BlInv m0 s0 (j + 1) s → ∃ t1 t2,
      ExS Gen.prog s deL0 .normal t1 ∧ ExS Gen.prog t1 .skip .normal t2 ∧ BlInv m0 s0 j t2 := by
    intro j s hs
    obtain ⟨x, hx, hbx, l5, l2, hj, hfr, hm', hro⟩ := hs
    have hx0 : x ≠ 0 := by intro h; subst h; rw [bitLen_zero] at hbx; omega
    have hz : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨64, false⟩ 0) :=
      EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
    have hne := EvE.bin (p := Gen.prog) (EvE.var l5) hz (u64_ne_val x 0)
    rw [show decide (x ≠ 0) = true from by simpa using hx0] at hne
    have hxlt : x < 18446744073709551616 := by omega
    have hshr : EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5))
        (.const (.int ⟨32, true⟩ 1)))) (.int ⟨64, false⟩ (x / 2)) := by
      have := EvE.cast (EvE.bin (p := Gen.prog) (EvE.cast (EvE.var l5) (cast_u64_u64 x hxlt))
        (EvE.const _) (u64_shr_val x 1 (by omega))) (cast_u64_u64 _ (by omega))
      rw [show x / 2 ^ 1 = x / 2 from by norm_num] at this
      exact this
    let t0 : State := { s with locals := s.locals.upd 5 (.int ⟨64, false⟩ (x / 2)) }
    have l2t : t0.locals 2 = some (.int ⟨32, true⟩ (bitLen m0 - (j + 1))) := by
      simpa [t0, Locals.upd] using l2
    have hadd : EvE Gen.prog t0 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
        (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (bitLen m0 - (j + 1) + 1)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var l2t) (bnCast_i32_i32 _ (by omega))) (EvE.const _)
        (i32_add1_val _ (by omega))) (bnCast_i32_i32 _ (by omega))
    let t1 : State := { t0 with locals := t0.locals.upd 2 (.int ⟨32, true⟩ (bitLen m0 - (j + 1) + 1)) }
    have hb : ExS Gen.prog s deL0 .normal t1 := by
      unfold deL0
      exact ExS.ite hne (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hshr) (ExS.set hadd))
    refine ⟨t1, t1, hb, ExS.skip, x / 2, by omega, ?_, ?_, ?_, by omega, ?_, hm', hro⟩
    · rw [bitLen_pos x hx0] at hbx; omega
    · simp [t1, t0, Locals.upd]
    · simp [t1, Locals.upd]; omega
    · intro i h2 h5; simp [t1, t0, Locals.upd, h2, h5]; exact hfr i h2 h5
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BlInv m0 s0) (Q := BlInv m0 s0 0) (n := bitLen m0) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨x, hx, hbx, l5, l2, hj, hfr, hm', hro⟩ := hs
      have hx0 : x = 0 := by
        by_contra h; have := bitLen_ge1 x h; omega
      subst hx0
      have hz : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨64, false⟩ 0) :=
        EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
      have hne := EvE.bin (p := Gen.prog) (EvE.var l5) hz (u64_ne_val 0 0)
      rw [show decide ((0 : Nat) ≠ 0) = false from by decide] at hne
      refine ⟨s, ?_, ⟨0, hx, hbx, l5, l2, hj, hfr, hm', hro⟩⟩
      unfold deL0; exact ExS.ite hne (bc := false) (truthy_boolVal false) ExS.brk)
  exact ⟨sf, hl, hq⟩

/-! #### The estimate -/

def kEst (e2 : Int) : Int :=
  if e2 < 0 ∧ (e2 * 30103).tmod 100000 ≠ 0 then (e2 * 30103 - 99999).tdiv 100000
  else (e2 * 30103).tdiv 100000

theorem tdiv_bounds (x : Int) : (0 ≤ x → x.tdiv 100000 = x / 100000) ∧
    (x < 0 → x.tdiv 100000 = -((-x) / 100000)) := by
  constructor
  · intro hx; exact Int.tdiv_eq_ediv_of_nonneg hx
  · intro hx
    have : x.tdiv 100000 = -((-x).tdiv 100000) := by rw [Int.neg_tdiv, neg_neg]
    rw [this, Int.tdiv_eq_ediv_of_nonneg (by omega)]

theorem kEst_bounds (e2 : Int) (h : -1074 ≤ e2 ∧ e2 ≤ 1023) : -324 ≤ kEst e2 ∧ kEst e2 ≤ 308 := by
  unfold kEst
  split
  · have hx : e2 * 30103 - 99999 < 0 := by omega
    rw [(tdiv_bounds _).2 hx]; omega
  · by_cases hx : 0 ≤ e2 * 30103
    · rw [(tdiv_bounds _).1 hx]; omega
    · rw [(tdiv_bounds _).2 (by omega)]; omega

theorem w32_nat (n : Nat) (h : n < 2147483648) : (Val.int ⟨32, true⟩ n) = .int ⟨32, true⟩ (w32 n) := by
  simp [w32, IntTy.wrap, IntTy.modulus]; omega

/-- **`tobj_dec_exp` computes the decimal exponent.** For a finite positive
    decomposition, it returns 1 and stores the unique `K` with
    `10^K ≤ m·2^e < 10^(K+1)` (both comparisons as `cmpPow10Spec`) into `*out_k`;
    only `out_k` and the `cmp_pow10` scratch blocks 1002–1005 change. -/
theorem tobj_dec_exp_rep (mm : Mem) (pd ok : Nat) (pblk okblk : Block) (d : DP)
    (hmp : mm pd = some pblk) (hpl : 32 ≤ pblk.length) (hcells : DpCells pblk d)
    (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53) (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hmo : mm ok = some okblk) (hol : 4 ≤ okblk.length) (hpo : pd ≠ ok)
    (hpd : pd ≠ 1002 ∧ pd ≠ 1003 ∧ pd ≠ 1004 ∧ pd ≠ 1005)
    (hok : ok ≠ 1002 ∧ ok ≠ 1003 ∧ ok ≠ 1004 ∧ ok ≠ 1005)
    (hblk : ∀ b, b = 1002 ∨ b = 1003 ∨ b = 1004 ∨ b = 1005 → ∃ blk, mm b = some blk ∧ 260 ≤ blk.length) :
    ∃ s' K, ExS Gen.prog
      ⟨frameLocals Gen.tobj_dec_exp.params [.ptr pd 0, .ptr ok 0], mm, false⟩
      Gen.tobj_dec_exp.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      0 ≤ cmpPow10Spec d.m d.e K ∧ cmpPow10Spec d.m d.e (K + 1) < 0 ∧ -324 ≤ K ∧ K ≤ 308 ∧
      s'.mem ok = some (splice okblk 0 (encodeLE 4 (w32 K))) ∧
      (∀ x, x ≠ ok → x ≠ 1002 → x ≠ 1003 → x ≠ 1004 → x ≠ 1005 → s'.mem x = mm x) ∧
      (∀ b, b = 1002 ∨ b = 1003 ∨ b = 1004 ∨ b = 1005 → ∃ blk, s'.mem b = some blk ∧ 260 ≤ blk.length) := by
  obtain ⟨_, hfm, hfe, _, _, _⟩ := hcells
  have hcells' : DpCells pblk d := ⟨‹_›, hfm, hfe, ‹_›, ‹_›, ‹_›⟩
  let s0 : State := ⟨frameLocals Gen.tobj_dec_exp.params [.ptr pd 0, .ptr ok 0], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr pd 0) := by
    simp [s0, frameLocals, Gen.tobj_dec_exp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr ok 0) := by
    simp [s0, frameLocals, Gen.tobj_dec_exp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- bl = 0; m = p->m
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) }
  have hS1 : ExS Gen.prog s0 (.set 2 (.const (.int ⟨32, true⟩ 0))) .normal s1 := ExS.set (EvE.const _)
  have l0s1 : s1.locals 0 = some (.ptr pd 0) := by simpa [s1, Locals.upd] using l0
  have hmE : EvE Gen.prog s1 (.load (.int ⟨64, false⟩) (.field (.var 0) 8)) (.int ⟨64, false⟩ d.m) :=
    EvE.load (fa_at s1 (.var 0) pd 8 pblk (EvE.var l0s1) hmp (by omega))
      (load_u64_at_cdx mm pd 8 pblk d.m hmp (by omega) hfm (by omega))
  let s2 : State := { s1 with locals := s1.locals.upd 5 (.int ⟨64, false⟩ d.m) }
  have hS2 : ExS Gen.prog s1 (.set 5 (.load (.int ⟨64, false⟩) (.field (.var 0) 8))) .normal s2 :=
    ExS.set hmE
  -- bit length
  obtain ⟨sl0, hL0, hq0⟩ := de_loop0 d.m hm53 s2 s2
    ⟨d.m, le_refl _, rfl, by simp [s2, Locals.upd], by simp [s2, s1, Locals.upd],
      le_refl _, fun _ _ _ => rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, l2b, _, hfr0, hmem0, hro0⟩ := hq0
  set bl := bitLen d.m with hbl
  have hbl1 : 1 ≤ bl := bitLen_ge1 d.m (by omega)
  have hbl53 : bl ≤ 53 := bitLen_le d.m hm53
  have l0b : sl0.locals 0 = some (.ptr pd 0) := by
    rw [hfr0 0 (by decide) (by decide)]; simpa [s2, Locals.upd] using l0s1
  have l1b : sl0.locals 1 = some (.ptr ok 0) := by
    rw [hfr0 1 (by decide) (by decide)]; simpa [s2, s1, Locals.upd] using l1
  have hmb : sl0.mem = mm := hmem0
  have hrob : sl0.ro = false := hro0
  simp only [Nat.sub_zero] at l2b
  -- e2 = p->e + bl - 1
  set e2 : Int := d.e + bl - 1 with he2
  have he2r : -1074 ≤ e2 ∧ e2 ≤ 1023 := by omega
  have heE : EvE Gen.prog sl0 (.load (.int ⟨32, true⟩) (.field (.var 0) 16)) (.int ⟨32, true⟩ (w32 d.e)) :=
    EvE.load (fa_at sl0 (.var 0) pd 16 pblk (EvE.var l0b) (by rw [hmb]; exact hmp) (by omega))
      (load_i32_at sl0.mem pd 16 pblk _ (by rw [hmb]; exact hmp) (by omega) hfe
        (by simp [w32, IntTy.wrap, IntTy.modulus]; omega))
  have hblE : EvE Gen.prog sl0 (.var 2) (.int ⟨32, true⟩ (w32 bl)) := by
    rw [← w32_nat bl (by omega)]; exact EvE.var l2b
  have he2E : EvE Gen.prog sl0 (.cast ⟨64, true⟩ (.bin .sub (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩)
      (.load (.int ⟨32, true⟩) (.field (.var 0) 16)) (.var 2)) (.const (.int ⟨32, true⟩ 1)))) (i64v e2) := by
    rw [w32_one]
    exact EvE.cast (EvE.bin (EvE.bin heE hblE
        (i32_binop_w .add d.e bl (d.e + bl) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩)))
      (EvE.const _) (i32_binop_w .sub (d.e + bl) 1 e2 (by omega) (by omega) (by omega) (Or.inr ⟨rfl, rfl⟩)))
      (cast_i64_w32 e2 (by omega))
  let s3 : State := { sl0 with locals := sl0.locals.upd 6 (i64v e2) }
  have hS3 : ExS Gen.prog sl0 (.set 6 (.cast ⟨64, true⟩ (.bin .sub (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩)
      (.load (.int ⟨32, true⟩) (.field (.var 0) 16)) (.var 2)) (.const (.int ⟨32, true⟩ 1))))) .normal s3 :=
    ExS.set he2E
  have l6 : s3.locals 6 = some (i64v e2) := by simp [s3, Locals.upd]
  have hc30103 : (Val.int ⟨64, true⟩ 30103) = i64v 30103 := i64v_nat 30103 (by decide)
  have hc100000 : (Val.int ⟨64, true⟩ 100000) = i64v 100000 := i64v_nat 100000 (by decide)
  have hc99999 : (Val.int ⟨64, true⟩ 99999) = i64v 99999 := i64v_nat 99999 (by decide)
  have hmul : EvE Gen.prog s3 (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103)))
      (i64v (e2 * 30103)) := by
    rw [hc30103]
    exact EvE.bin (EvE.var l6) (EvE.const _)
      (i64_binop .mul e2 30103 _ (by omega) (by norm_num) (by omega) (Or.inl ⟨rfl, rfl⟩))
  have hq1 := (tdiv_bounds (e2 * 30103))
  have hkq : -2147483648 ≤ (e2 * 30103).tdiv 100000 ∧ (e2 * 30103).tdiv 100000 ≤ 2147483647 := by
    by_cases hx : 0 ≤ e2 * 30103
    · rw [hq1.1 hx]; omega
    · rw [hq1.2 (by omega)]; omega
  have hdivE : EvE Gen.prog s3 (.cast ⟨32, true⟩ (.bin .div (some ⟨64, true⟩)
      (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103))) (.const (.int ⟨64, true⟩ 100000))))
      (.int ⟨32, true⟩ (w32 ((e2 * 30103).tdiv 100000))) := by
    rw [hc100000]
    exact EvE.cast (EvE.bin hmul (EvE.const _)
      (i64_binop .div _ 100000 _ (by omega) (by norm_num) (by omega) (Or.inr ⟨rfl, by norm_num, rfl⟩)))
      (cast_i32_i64v _ hkq)
  let s4 : State := { s3 with locals := s3.locals.upd 3 (.int ⟨32, true⟩ (w32 ((e2 * 30103).tdiv 100000))) }
  have hS4 : ExS Gen.prog s3 (.set 3 (.cast ⟨32, true⟩ (.bin .div (some ⟨64, true⟩)
      (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103))) (.const (.int ⟨64, true⟩ 100000)))))
      .normal s4 := ExS.set hdivE
  have l6s4 : s4.locals 6 = some (i64v e2) := by simpa [s4, Locals.upd] using l6
  have hz64 : EvE Gen.prog s4 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))) (i64v 0) :=
    EvE.cast (EvE.const _) (bs_cast_i64_i32 0 (by decide))
  have hmul4 : EvE Gen.prog s4 (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103)))
      (i64v (e2 * 30103)) := by
    rw [hc30103]
    exact EvE.bin (EvE.var l6s4) (EvE.const _)
      (i64_binop .mul e2 30103 _ (by omega) (by norm_num) (by omega) (Or.inl ⟨rfl, rfl⟩))
  -- the floor adjustment
  have hadj : ∃ s5, ExS Gen.prog s4 (.ite (.land (.bin .lt (some ⟨64, true⟩) (.var 6)
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
        (.bin .ne (some ⟨64, true⟩) (.bin .mod (some ⟨64, true⟩)
          (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103))) (.const (.int ⟨64, true⟩ 100000)))
          (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))))
        (.set 3 (.cast ⟨32, true⟩ (.bin .div (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩)
          (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103))) (.const (.int ⟨64, true⟩ 99999)))
          (.const (.int ⟨64, true⟩ 100000))))) .skip) .normal s5 ∧
      s5.locals 3 = some (.int ⟨32, true⟩ (w32 (kEst e2))) ∧ s5.mem = s4.mem ∧ s5.ro = s4.ro ∧
      s5.locals 0 = s4.locals 0 ∧ s5.locals 1 = s4.locals 1 := by
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l6s4) hz64 (i64_cmp e2 0 (by omega) (by norm_num)).1
    by_cases hneg : e2 < 0
    · rw [show decide (e2 < 0) = true from by simpa using hneg] at hlt
      have hmod : EvE Gen.prog s4 (.bin .mod (some ⟨64, true⟩)
          (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103))) (.const (.int ⟨64, true⟩ 100000)))
          (i64v ((e2 * 30103).tmod 100000)) := by
        rw [hc100000]; exact EvE.bin hmul4 (EvE.const _) (i64_mod_val _ _ (by omega) (by norm_num))
      have htm : -2^62 ≤ (e2 * 30103).tmod 100000 ∧ (e2 * 30103).tmod 100000 ≤ 2^62 := by
        have h1 := Int.tmod_lt_of_pos (e2 * 30103) (show (0 : Int) < 100000 by norm_num)
        have h2 : -100000 < (e2 * 30103).tmod 100000 := by
          have := Int.lt_tmod_of_pos (e2 * 30103) (show (0 : Int) < 100000 by norm_num)
          omega
        constructor <;> omega
      have hne := EvE.bin (p := Gen.prog) hmod hz64 (i64_cmp _ 0 htm (by norm_num)).2
      have hland := EvE.land_true hlt (truthy_boolVal true) hne (truthy_boolVal _)
      by_cases hm0 : (e2 * 30103).tmod 100000 ≠ 0
      · rw [show decide ((e2 * 30103).tmod 100000 ≠ 0) = true from by simpa using hm0] at hland
        have hk2 : -2147483648 ≤ (e2 * 30103 - 99999).tdiv 100000 ∧
            (e2 * 30103 - 99999).tdiv 100000 ≤ 2147483647 := by
          rw [(tdiv_bounds _).2 (by omega)]; omega
        have hsubE : EvE Gen.prog s4 (.cast ⟨32, true⟩ (.bin .div (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩)
            (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103))) (.const (.int ⟨64, true⟩ 99999)))
            (.const (.int ⟨64, true⟩ 100000)))) (.int ⟨32, true⟩ (w32 ((e2 * 30103 - 99999).tdiv 100000))) := by
          rw [hc99999, hc100000]
          exact EvE.cast (EvE.bin (EvE.bin hmul4 (EvE.const _) (i64_sub_val _ _ (by omega) (by norm_num)))
            (EvE.const _) (i64_binop .div _ 100000 _ (by omega) (by norm_num) (by omega)
              (Or.inr ⟨rfl, by norm_num, rfl⟩))) (cast_i32_i64v _ hk2)
        refine ⟨_, ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.set hsubE), ?_, rfl, rfl, ?_, ?_⟩
        · simp [Locals.upd, kEst, hneg, hm0]
        · simp [Locals.upd]
        · simp [Locals.upd]
      · rw [show decide ((e2 * 30103).tmod 100000 ≠ 0) = false from by simpa using hm0] at hland
        refine ⟨s4, ExS.ite hland (bc := false) (truthy_boolVal false) ExS.skip, ?_, rfl, rfl, rfl, rfl⟩
        simp [s4, Locals.upd, kEst, hm0]
    · rw [show decide (e2 < 0) = false from by simpa using hneg] at hlt
      refine ⟨s4, ExS.ite (EvE.land_false hlt (truthy_boolVal false)) (bc := false) (truthy_boolVal false)
        ExS.skip, ?_, rfl, rfl, rfl, rfl⟩
      simp [s4, Locals.upd, kEst, hneg]
  obtain ⟨s5, hS5, l3s5, hm5, hro5, h05, h15⟩ := hadj
  have hK0 := kEst_bounds e2 he2r
  have hde5 : DE mm pd ok pblk s5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h05]; simpa [s4, s3, Locals.upd] using l0b
    · rw [h15]; simpa [s4, s3, Locals.upd] using l1b
    · rw [hro5]; exact hrob
    · rw [hm5]; show sl0.mem pd = _; rw [hmb]; exact hmp
    · intro b hb; rw [hm5]; show ∃ blk, sl0.mem b = some blk ∧ _; rw [hmb]; exact hblk b hb
    · intro x _ _ _ _; rw [hm5]; show sl0.mem x = _; rw [hmb]
  -- c = cmp(k); loop1
  obtain ⟨s6, hS6, hl6, hde6⟩ := dec_cmp_call mm pd ok pblk d s5 (.var 3) (kEst e2) hde5 hpl hcells'
    hm1 hm53 he (by omega) hpd (EvE.var l3s5)
  obtain ⟨s7, K1, hL1, hde7, l37, l47, hc71, hK71, hK72⟩ :=
    de_loop1 mm pd ok pblk d hpl hcells' hm1 hm53 he hpd ((kEst e2) + 325).toNat (kEst e2) s6
      (le_refl _) (by omega) (by omega) hde6 (by rw [hl6]; simpa [Locals.upd] using l3s5)
      (by rw [hl6]; simp [Locals.upd])
  -- c = cmp(k + 1); loop2
  have harg : EvE Gen.prog s7 (.bin .add (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨32, true⟩ (w32 (K1 + 1))) := by
    rw [w32_one]
    exact EvE.bin (EvE.var l37) (EvE.const _)
      (i32_binop_w .add K1 1 (K1 + 1) (by omega) (by omega) (by omega) (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨s8, hS8, hl8, hde8⟩ := dec_cmp_call mm pd ok pblk d s7 _ (K1 + 1) hde7 hpl hcells'
    hm1 hm53 he (by omega) hpd harg
  obtain ⟨s9, K, hL2, hde9, l39, hc91, hc92, hK91, hK92⟩ :=
    de_loop2 mm pd ok pblk d hpl hcells' hm1 hm53 he hpd (309 - K1).toNat K1 s8 (le_refl _) hK71
      (by omega) hde8 hc71 (by rw [hl8]; simpa [Locals.upd] using l37) (by rw [hl8]; simp [Locals.upd])
  -- *out_k = k; return 1
  obtain ⟨l09, l19, hro9, hmp9, hblk9, hfr9⟩ := hde9
  have hmo9 : s9.mem ok = some okblk := by
    rw [hfr9 ok hok.1 hok.2.1 hok.2.2.1 hok.2.2.2]; exact hmo
  have hst := store_int s9.mem ok 0 okblk hmo9 ⟨32, true⟩ (w32 K) (by simp [IntTy.bytes]; omega)
  have hS10 : ExS Gen.prog s9 (.store (.int ⟨32, true⟩) (.var 1) (.var 3)) .normal
      { s9 with mem := s9.mem.upd ok (splice okblk 0 (encodeLE 4 (w32 K))) } :=
    ExS.store (EvE.var l19) (EvE.var l39) hro9 (by simpa [IntTy.bytes] using hst)
  have hbody : Gen.tobj_dec_exp.body =
      .seq (.set 2 (.const (.int ⟨32, true⟩ 0)))
        (.seq (.set 5 (.load (.int ⟨64, false⟩) (.field (.var 0) 8)))
          (.seq (.loop deL0 .skip)
            (.seq (.set 6 (.cast ⟨64, true⟩ (.bin .sub (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩)
                (.load (.int ⟨32, true⟩) (.field (.var 0) 16)) (.var 2)) (.const (.int ⟨32, true⟩ 1)))))
              (.seq (.set 3 (.cast ⟨32, true⟩ (.bin .div (some ⟨64, true⟩)
                  (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103)))
                  (.const (.int ⟨64, true⟩ 100000)))))
                (.seq (.ite (.land (.bin .lt (some ⟨64, true⟩) (.var 6)
                      (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
                      (.bin .ne (some ⟨64, true⟩) (.bin .mod (some ⟨64, true⟩)
                        (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103)))
                        (.const (.int ⟨64, true⟩ 100000)))
                        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))))
                    (.set 3 (.cast ⟨32, true⟩ (.bin .div (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩)
                      (.bin .mul (some ⟨64, true⟩) (.var 6) (.const (.int ⟨64, true⟩ 30103)))
                      (.const (.int ⟨64, true⟩ 99999))) (.const (.int ⟨64, true⟩ 100000))))) .skip)
                  (.seq (.call (some 4) 74 [(.var 0), (.var 3)])
                    (.seq (.loop deL1 .skip)
                      (.seq (.call (some 4) 74 [(.var 0), (.bin .add (some ⟨32, true⟩) (.var 3)
                          (.const (.int ⟨32, true⟩ 1)))])
                        (.seq (.loop deL2 .skip)
                          (.seq (.store (.int ⟨32, true⟩) (.var 1) (.var 3))
                            (.ret (some (.const (.int ⟨32, true⟩ 1)))))))))))))) := rfl
  refine ⟨{ s9 with mem := s9.mem.upd ok (splice okblk 0 (encodeLE 4 (w32 K))) }, K, ?_, hc91, hc92,
    hK91, hK92, Mem.upd_same _ _ _, ?_, ?_⟩
  · rw [hbody]
    exact ExS.seq hS1 (ExS.seq hS2 (ExS.seq hL0 (ExS.seq hS3 (ExS.seq hS4 (ExS.seq hS5
      (ExS.seq hS6 (ExS.seq hL1 (ExS.seq hS8 (ExS.seq hL2 (ExS.seq hS10 (ExS.ret (EvE.const _))))))))))))
  · intro x hx a b c e
    show (s9.mem.upd ok _) x = _
    rw [Mem.upd_ne _ _ hx]; exact hfr9 x a b c e
  · intro b hb
    obtain ⟨blk, h1, h2⟩ := hblk9 b hb
    refine ⟨blk, ?_, h2⟩
    show (s9.mem.upd ok _) b = _
    have : b ≠ ok := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    rw [Mem.upd_ne _ _ this]; exact h1

end Obj.C.Proofs
