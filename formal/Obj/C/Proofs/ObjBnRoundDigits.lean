import Mathlib.Tactic
import Obj.C.Proofs.ObjBnDivmod
import Obj.C.Proofs.ObjBnFormat
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_round_digits` (fid 76)

With `v = N0 / D0` (`N0 = m·2^e⁺`, `D0 = 2^e⁻`) and `10^K ≤ v < 10^(K+1)`, the
function scales to `NS / DS = v · 10^(16−K)` and rounds half up. The quotient
`Q1` lies in `[10^16, 10^17]`. When it reaches `10^17` the function divides by
ten and bumps the exponent. -/

/-- Scaled numerator. -/
def rdNS (m : Nat) (e K : Int) : Nat :=
  if K ≤ 16 then m * 2 ^ e.toNat * 10 ^ (16 - K).toNat else m * 2 ^ e.toNat

/-- Scaled denominator. -/
def rdDS (e K : Int) : Nat :=
  if K ≤ 16 then 2 ^ (-e).toNat else 2 ^ (-e).toNat * 10 ^ (K - 16).toNat

/-- The final digit integer. -/
def rdQ (q1 : Nat) : Nat := if q1 < 10 ^ 17 then q1 else q1 / 10

/-- The final decimal exponent. -/
def rdE (K : Int) (q1 : Nat) : Int := if q1 < 10 ^ 17 then K - 16 else K - 15

theorem bnSign_lt0_iff (a b : Nat) : bnSign a b < 0 ↔ a < b := by
  unfold bnSign; split
  · simp_all
  · split <;> simp_all

theorem pow10_split (a b : Nat) : (10 : Nat) ^ (a + b) = 10 ^ a * 10 ^ b := pow_add _ _ _

/-- The scaled fraction lies in `[10^16, 10^17)`. -/
theorem rd_window (m : Nat) (e K : Int) (hlo : 0 ≤ cmpPow10Spec m e K)
    (hhi : cmpPow10Spec m e (K + 1) < 0) :
    10 ^ 16 * rdDS e K ≤ rdNS m e K ∧ rdNS m e K < 10 ^ 17 * rdDS e K := by
  unfold cmpPow10Spec at hlo hhi
  unfold rdNS rdDS
  by_cases hK : K ≤ 16
  · simp only [hK, if_true]
    by_cases hK0 : 0 ≤ K
    · rw [if_pos hK0] at hlo
      rw [if_pos (by omega)] at hhi
      have hlo' : (2 ^ (-e).toNat) * 10 ^ K.toNat ≤ (m * 2 ^ e.toNat) := by
        exact Nat.le_of_not_lt ((bnSign_ge0_iff _ _).mp hlo)
      have hhi' : (m * 2 ^ e.toNat) < (2 ^ (-e).toNat) * 10 ^ (K + 1).toNat := (bnSign_lt0_iff _ _).mp hhi
      have e1 : (10 : Nat) ^ 16 = 10 ^ K.toNat * 10 ^ (16 - K).toNat := by
        rw [← pow_add]; congr 1; omega
      have e2 : (10 : Nat) ^ 17 = 10 ^ (K + 1).toNat * 10 ^ (16 - K).toNat := by
        rw [← pow_add]; congr 1; omega
      constructor
      · rw [e1]
        calc 10 ^ K.toNat * 10 ^ (16 - K).toNat * (2 ^ (-e).toNat) = (2 ^ (-e).toNat) * 10 ^ K.toNat * 10 ^ (16 - K).toNat := by ring
          _ ≤ (m * 2 ^ e.toNat) * 10 ^ (16 - K).toNat := Nat.mul_le_mul_right _ hlo'
      · rw [e2]
        calc (m * 2 ^ e.toNat) * 10 ^ (16 - K).toNat < (2 ^ (-e).toNat) * 10 ^ (K + 1).toNat * 10 ^ (16 - K).toNat :=
              Nat.mul_lt_mul_of_pos_right hhi' (by positivity)
          _ = 10 ^ (K + 1).toNat * 10 ^ (16 - K).toNat * (2 ^ (-e).toNat) := by ring
    · rw [if_neg hK0] at hlo
      have hlo' : (2 ^ (-e).toNat) ≤ (m * 2 ^ e.toNat) * 10 ^ (-K).toNat := by
        exact Nat.le_of_not_lt ((bnSign_ge0_iff _ _).mp hlo)
      have e1 : (10 : Nat) ^ (16 - K).toNat = 10 ^ 16 * 10 ^ (-K).toNat := by
        rw [← pow_add]; congr 1; omega
      constructor
      · rw [e1]
        calc 10 ^ 16 * (2 ^ (-e).toNat) ≤ 10 ^ 16 * ((m * 2 ^ e.toNat) * 10 ^ (-K).toNat) := Nat.mul_le_mul_left _ hlo'
          _ = (m * 2 ^ e.toNat) * (10 ^ 16 * 10 ^ (-K).toNat) := by ring
      · by_cases hK1 : 0 ≤ K + 1
        · rw [if_pos hK1] at hhi
          have hhi' : (m * 2 ^ e.toNat) < (2 ^ (-e).toNat) * 10 ^ (K + 1).toNat := (bnSign_lt0_iff _ _).mp hhi
          have hK1' : (K + 1).toNat = 0 := by omega
          rw [hK1', pow_zero, mul_one] at hhi'
          have e2 : (16 - K).toNat = 17 := by omega
          rw [e2]
          calc (m * 2 ^ e.toNat) * 10 ^ 17 < (2 ^ (-e).toNat) * 10 ^ 17 := Nat.mul_lt_mul_of_pos_right hhi' (by positivity)
            _ = 10 ^ 17 * (2 ^ (-e).toNat) := by ring
        · rw [if_neg hK1] at hhi
          have hhi' : (m * 2 ^ e.toNat) * 10 ^ (-(K + 1)).toNat < (2 ^ (-e).toNat) := (bnSign_lt0_iff _ _).mp hhi
          have e2 : (10 : Nat) ^ (16 - K).toNat = 10 ^ (-(K + 1)).toNat * 10 ^ 17 := by
            rw [← pow_add]; congr 1; omega
          rw [e2]
          calc (m * 2 ^ e.toNat) * (10 ^ (-(K + 1)).toNat * 10 ^ 17) = (m * 2 ^ e.toNat) * 10 ^ (-(K + 1)).toNat * 10 ^ 17 := by ring
            _ < (2 ^ (-e).toNat) * 10 ^ 17 := Nat.mul_lt_mul_of_pos_right hhi' (by positivity)
            _ = 10 ^ 17 * (2 ^ (-e).toNat) := by ring
  · simp only [hK, if_false]
    rw [if_pos (by omega)] at hlo
    rw [if_pos (by omega)] at hhi
    have hlo' : (2 ^ (-e).toNat) * 10 ^ K.toNat ≤ (m * 2 ^ e.toNat) := by
      have := (bnSign_ge0_iff _ _).mp hlo; omega
    have hhi' : (m * 2 ^ e.toNat) < (2 ^ (-e).toNat) * 10 ^ (K + 1).toNat := (bnSign_lt0_iff _ _).mp hhi
    have e1 : (10 : Nat) ^ K.toNat = 10 ^ 16 * 10 ^ (K - 16).toNat := by
      rw [← pow_add]; congr 1; omega
    have e2 : (10 : Nat) ^ (K + 1).toNat = 10 ^ 17 * 10 ^ (K - 16).toNat := by
      rw [← pow_add]; congr 1; omega
    constructor
    · rw [e1] at hlo'; calc 10 ^ 16 * ((2 ^ (-e).toNat) * 10 ^ (K - 16).toNat) = (2 ^ (-e).toNat) * (10 ^ 16 * 10 ^ (K - 16).toNat) := by ring
        _ ≤ (m * 2 ^ e.toNat) := hlo'
    · rw [e2] at hhi'; calc (m * 2 ^ e.toNat) < (2 ^ (-e).toNat) * (10 ^ 17 * 10 ^ (K - 16).toNat) := hhi'
        _ = 10 ^ 17 * ((2 ^ (-e).toNat) * 10 ^ (K - 16).toNat) := by ring

theorem rdDS_pos (e K : Int) : 1 ≤ rdDS e K := by
  unfold rdDS; split
  · exact Nat.one_le_two_pow
  · exact Nat.mul_pos (by positivity) (by positivity)

/-- Size bounds that make every bignum step fit. -/
theorem rd_sizes (m : Nat) (e K : Int) (hm53 : m < 2 ^ 53) (he : -1074 ≤ e ∧ e ≤ 971)
    (hlo : 0 ≤ cmpPow10Spec m e K) (hhi : cmpPow10Spec m e (K + 1) < 0) :
    rdDS e K ≤ 2 ^ 1074 ∧ rdNS m e K < 10 ^ 17 * 2 ^ 1074 := by
  obtain ⟨hw1, hw2⟩ := rd_window m e K hlo hhi
  have hN0 : m * 2 ^ e.toNat < 2 ^ 1024 := by
    calc m * 2 ^ e.toNat < 2 ^ 53 * 2 ^ e.toNat := Nat.mul_lt_mul_of_pos_right hm53 (by positivity)
      _ = 2 ^ (53 + e.toNat) := by rw [pow_add]
      _ ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD : rdDS e K ≤ 2 ^ 1074 := by
    unfold rdDS
    by_cases hK : K ≤ 16
    · rw [if_pos hK]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · have : rdNS m e K = m * 2 ^ e.toNat := by simp [rdNS, hK]
      have h2 := hw1
      unfold rdDS at h2; rw [if_neg hK, this] at h2
      rw [if_neg hK]
      have : 2 ^ (-e).toNat * 10 ^ (K - 16).toNat < 2 ^ 1024 := by
        have h3 : 2 ^ (-e).toNat * 10 ^ (K - 16).toNat ≤ 10 ^ 16 * (2 ^ (-e).toNat * 10 ^ (K - 16).toNat) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have : (2 : Nat) ^ 1024 ≤ 2 ^ 1074 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      omega
  refine ⟨hD, ?_⟩
  calc rdNS m e K < 10 ^ 17 * rdDS e K := hw2
    _ ≤ 10 ^ 17 * 2 ^ 1074 := Nat.mul_le_mul_left _ hD

/-- Rounding through the remainder test is `roundHalfUp`. -/
theorem roundHalfUp_eq_rem (num den : Nat) (hd : 0 < den) :
    num / den + (if den ≤ 2 * (num % den) then 1 else 0) = roundHalfUp num den := by
  unfold roundHalfUp
  have hdm : num / den * den + num % den = num := by
    have := Nat.div_add_mod num den; rw [Nat.mul_comm] at this; exact this
  have hr := Nat.mod_lt num hd
  have hdm2 := Nat.div_add_mod den 2
  have hr2 := Nat.mod_lt den (show 0 < 2 by norm_num)
  symm
  split
  · rename_i h
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_mul, one_mul]
      generalize num / den * den = P at *
      omega
    · rw [Nat.add_mul, Nat.add_mul, one_mul]
      generalize num / den * den = P at *
      omega
  · rename_i h
    apply Nat.div_eq_of_lt_le
    · rw [Nat.add_zero]
      generalize num / den * den = P at *
      omega
    · rw [Nat.add_zero, Nat.add_mul, one_mul]
      generalize num / den * den = P at *
      omega

/-! #### C side -/

theorem evE_const_w32 (s : State) (c : Nat) (hc : c < 2147483648) :
    EvE Gen.prog s (.const (.int ⟨32, true⟩ c)) (.int ⟨32, true⟩ (w32 (c : Int))) := by
  rw [← w32_nat c hc]; exact EvE.const _

theorem w32_binc_eval {s : State} {e : Expr} {a : Int} (op : BinOp) (c : Nat) (r : Int)
    (he : EvE Gen.prog s e (.int ⟨32, true⟩ (w32 a))) (hc : c < 2147483648)
    (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) (hr : -2147483648 ≤ r ∧ r ≤ 2147483647)
    (hop : op = .add ∧ r = a + c ∨ op = .sub ∧ r = a - c) :
    EvE Gen.prog s (.bin op (some ⟨32, true⟩) e (.const (.int ⟨32, true⟩ c))) (.int ⟨32, true⟩ (w32 r)) :=
  EvE.bin he (evE_const_w32 s c hc) (i32_binop_w op a c r ha ⟨by omega, by omega⟩ hr hop)

theorem lnot_one_eval (s : State) (h : s.locals 9 = some (.int ⟨32, true⟩ 1)) :
    EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.var 9)) (boolVal false) :=
  EvE.un (v := boolVal false) (EvE.var h) (by simp [evalUn, truthy, boolVal])

def rdChk : Stmt := .ite (.un .lnot ⟨32, true⟩ (.var 9)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip

theorem rdChk_exs (s : State) (h : s.locals 9 = some (.int ⟨32, true⟩ 1)) :
    ExS Gen.prog s rdChk .normal s := by
  unfold rdChk; exact ExS.ite (lnot_one_eval s h) (bc := false) (truthy_boolVal false) ExS.skip

def rdStore (n : Nat) : Stmt :=
  .store (.int ⟨32, true⟩) (.var 3)
    (if n = 1 then .bin .add (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩)
      (.bin .sub (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 17))) (.const (.int ⟨32, true⟩ 1)))
      (.const (.int ⟨32, true⟩ 1))
    else .bin .add (some ⟨32, true⟩) (.bin .sub (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 17)))
      (.const (.int ⟨32, true⟩ 1)))

theorem rdStore_exs (s : State) (n : Nat) (K : Int) (hK : -324 ≤ K ∧ K ≤ 308) (xb : Nat) (xblk : Block)
    (l1 : s.locals 1 = some (.int ⟨32, true⟩ (w32 K))) (l3 : s.locals 3 = some (.ptr xb 0))
    (hm : s.mem xb = some xblk) (hl : 4 ≤ xblk.length) (hro : s.ro = false) :
    ExS Gen.prog s (rdStore n) .normal
      { s with mem := s.mem.upd xb (splice xblk 0 (encodeLE 4 (w32 (if n = 1 then K - 15 else K - 16)))) } := by
  have h1 := w32_binc_eval .sub 17 (K - 17) (EvE.var (p := Gen.prog) l1) (by norm_num)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (Or.inr ⟨rfl, by push_cast; ring⟩)
  have h2 := w32_binc_eval .add 1 (K - 16) h1 (by norm_num) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (Or.inl ⟨rfl, by push_cast; ring⟩)
  have hst := store_int s.mem xb 0 xblk hm ⟨32, true⟩ (w32 (if n = 1 then K - 15 else K - 16))
    (by simp [IntTy.bytes]; omega)
  unfold rdStore
  by_cases hn : n = 1
  · simp only [hn, if_true] at hst ⊢
    have h3 := w32_binc_eval .add 1 (K - 15) h2 (by norm_num) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (Or.inl ⟨rfl, by push_cast; ring⟩)
    exact ExS.store (EvE.var l3) h3 hro (by simpa [IntTy.bytes] using hst)
  · simp only [hn, if_false] at hst ⊢
    exact ExS.store (EvE.var l3) h2 hro (by simpa [IntTy.bytes] using hst)

theorem bnSign_ge0_dec (a b : Nat) : decide (bnSign a b ≥ 0) = decide (¬ a < b) := by
  by_cases h : a < b
  · simp [h, (bnSign_ge0_iff a b)]
  · simp [h, (bnSign_ge0_iff a b)]

def rdCarry : Stmt :=
  .seq (.call none 63 [(.const (.ptr 1012 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10)))])
    (.seq (.call none 62 [(.const (.ptr 1013 0)), (.const (.ptr 1007 0))])
      (.seq (.call none 71 [(.const (.ptr 1013 0)), (.const (.ptr 1014 0)), (.const (.ptr 1007 0)), (.const (.ptr 1012 0))])
        (.seq (.call none 62 [(.const (.ptr 1007 0)), (.const (.ptr 1013 0))])
          (.seq (.call none 62 [(.var 2), (.const (.ptr 1007 0))])
            (.seq (rdStore 1) (.ret (some (.const (.int ⟨32, true⟩ 1)))))))))

def rdTail : Stmt :=
  .seq (.seq (.call none 63 [(.const (.ptr 1011 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))])
      (.seq (.call (some 9) 66 [(.const (.ptr 1011 0)), (.const (.int ⟨32, true⟩ 17))])
        (.seq rdChk (.ite (.bin .ge (some ⟨32, true⟩) (.call 68 [(.const (.ptr 1007 0)), (.const (.ptr 1011 0))])
          (.const (.int ⟨32, true⟩ 0))) rdCarry .skip))))
    (.seq (.call none 62 [(.var 2), (.const (.ptr 1007 0))])
      (.seq (rdStore 0) (.ret (some (.const (.int ⟨32, true⟩ 1))))))

/-- Statics touched by the tail, plus the two outputs. -/
def RdTailFr (gb xb : Nat) (m m' : Mem) : Prop :=
  ∀ x, x ≠ gb → x ≠ xb → x ≠ 1004 → x ≠ 1007 → x ≠ 1011 → x ≠ 1012 → x ≠ 1013 → x ≠ 1014 → m' x = m x

theorem rd_tail (tl : Locals) (tm : Mem) (K : Int) (hK : -324 ≤ K ∧ K ≤ 308) (gb xb : Nat)
    (gblk xblk bq b4 b11 b12 b13 b14 : Block) (Q1 : Nat) (hQ1 : 10 ^ 16 ≤ Q1) (hQ2 : Q1 ≤ 10 ^ 17)
    (l1 : tl 1 = some (.int ⟨32, true⟩ (w32 K))) (l2 : tl 2 = some (.ptr gb 0))
    (l3 : tl 3 = some (.ptr xb 0))
    (hmq : tm 1007 = some bq) (hrq : BnRep bq Q1)
    (hmg : tm gb = some gblk) (hlg : 260 ≤ gblk.length) (hmx : tm xb = some xblk) (hlx : 4 ≤ xblk.length)
    (h4 : tm 1004 = some b4) (h11 : tm 1011 = some b11) (h12 : tm 1012 = some b12)
    (h13 : tm 1013 = some b13) (h14 : tm 1014 = some b14)
    (hl4 : 260 ≤ b4.length) (hl11 : 260 ≤ b11.length) (hl12 : 260 ≤ b12.length)
    (hl13 : 260 ≤ b13.length) (hl14 : 260 ≤ b14.length)
    (hg : gb ≠ xb ∧ gb ≠ 1004 ∧ gb ≠ 1007 ∧ gb ≠ 1011 ∧ gb ≠ 1012 ∧ gb ≠ 1013 ∧ gb ≠ 1014)
    (hx : xb ≠ 1004 ∧ xb ≠ 1007 ∧ xb ≠ 1011 ∧ xb ≠ 1012 ∧ xb ≠ 1013 ∧ xb ≠ 1014) :
    ∃ t', ExS Gen.prog ⟨tl, tm, false⟩ rdTail (.ret (some (.int ⟨32, true⟩ 1))) t' ∧
      (∃ b, t'.mem gb = some b ∧ BnRep b (rdQ Q1)) ∧
      t'.mem xb = some (splice xblk 0 (encodeLE 4 (w32 (rdE K Q1)))) ∧ RdTailFr gb xb tm t'.mem := by
  obtain ⟨hgx, hg4, hg7, hg11, hg12, hg13, hg14⟩ := hg
  obtain ⟨hx4, hx7, hx11, hx12, hx13, hx14⟩ := hx
  let t0 : State := ⟨tl, tm, false⟩
  -- lim = 1; lim *= 10^17
  obtain ⟨sA, oA, hrA, hoA, ⟨bA, hmA, _, hcA, hnA⟩, hfrA⟩ :=
    tobj_bn_set_u64_refines tm 1011 b11 1 h11 hl11 (by decide)
  have hcA' : ExS Gen.prog t0 (.call none 63 [(.const (.ptr 1011 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 1)))])
      .normal { t0 with mem := sA.mem } :=
    bn_call_void_or (EvArgs.cons (EvE.const _) (EvArgs.cons
      (EvE.cast (EvE.const _) (cast_u64_u32_const 1 (by decide))) EvArgs.nil)) rfl rfl hrA hoA
  have hrepA : BnRep bA 1 := bnRep_of_set bA 1 (by decide) (by omega) hcA hnA
  let t1 : State := { t0 with mem := sA.mem }
  obtain ⟨sP, hrP, ⟨bP, hmP, _, hrepP⟩, hfrP⟩ :=
    tobj_bn_mul_pow10_rep t1.mem 1011 bA 1 17 hmA hrepA (by norm_num) (by unfold bnB; norm_num)
  have hcP : ExS Gen.prog t1 (.call (some 9) 66 [(.const (.ptr 1011 0)), (.const (.int ⟨32, true⟩ 17))])
      .normal { t1 with mem := sP.mem, locals := t1.locals.upd 9 (.int ⟨32, true⟩ 1) } :=
    ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrP
  let t2 : State := { t1 with mem := sP.mem, locals := t1.locals.upd 9 (.int ⟨32, true⟩ 1) }
  have hfr2 : ∀ x, x ≠ 1011 → t2.mem x = tm x := by
    intro x h; show sP.mem x = _; rw [hfrP x h]; show sA.mem x = _; exact hfrA x h
  have hchk := rdChk_exs t2 (by simp [t2, Locals.upd])
  have hmq2 : t2.mem 1007 = some bq := by rw [hfr2 1007 (by decide)]; exact hmq
  obtain ⟨sc, hrc⟩ := tobj_bn_cmp_rep t2.mem true 1007 1011 bq bP Q1 (1 * 10 ^ 17) hmq2 hmP hrq hrepP
  have hge := EvE.bin (p := Gen.prog) (EvE.call (f := 68) (s := t2)
    (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrc)
    (EvE.const (.int ⟨32, true⟩ 0)) (bnSignVal_ge0 _ (bnSign_cases _ _))
  rw [bnSign_ge0_dec, one_mul] at hge
  have l1t2 : t2.locals 1 = some (.int ⟨32, true⟩ (w32 K)) := by simpa [t2, t0, Locals.upd] using l1
  have l2t2 : t2.locals 2 = some (.ptr gb 0) := by simpa [t2, t0, Locals.upd] using l2
  have l3t2 : t2.locals 3 = some (.ptr xb 0) := by simpa [t2, t0, Locals.upd] using l3
  have hmg2 : t2.mem gb = some gblk := by rw [hfr2 gb hg11]; exact hmg
  unfold rdTail
  by_cases hlt : Q1 < 10 ^ 17
  · rw [show decide (¬ Q1 < 10 ^ 17) = false from by simpa using hlt] at hge
    have hB2 : ExS Gen.prog t0 _ .normal t2 := ExS.seq hcA' (ExS.seq hcP (ExS.seq hchk
      (ExS.ite hge (bc := false) (truthy_boolVal false) (a := rdCarry) ExS.skip)))
    obtain ⟨sC, hrC, ⟨bG, hmG, hrG⟩, hfrC⟩ :=
      tobj_bn_copy_rep t2.mem gb 1007 gblk bq Q1 hg7 hmg2 hmq2 hlg hrq
    have hcC : ExS Gen.prog t2 (.call none 62 [(.var 2), (.const (.ptr 1007 0))]) .normal
        { t2 with mem := sC.mem } :=
      bn_call_void (EvArgs.cons (EvE.var l2t2) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrC
    let t3 : State := { t2 with mem := sC.mem }
    have hmx3 : t3.mem xb = some xblk := by
      show sC.mem xb = _; rw [hfrC xb (Ne.symm hgx), hfr2 xb hx11]; exact hmx
    have hS := rdStore_exs t3 0 K hK xb xblk l1t2 l3t2 hmx3 hlx rfl
    refine ⟨_, ExS.seq hB2 (ExS.seq hcC (ExS.seq hS (ExS.ret (EvE.const _)))), ⟨bG, ?_, ?_⟩, ?_, ?_⟩
    · show (t3.mem.upd xb _) gb = _; rw [Mem.upd_ne _ _ hgx]; exact hmG
    · rw [rdQ, if_pos hlt]; exact hrG
    · show (t3.mem.upd xb _) xb = _; rw [Mem.upd_same, rdE, if_pos hlt]; simp
    · intro x a b c d e f g h
      show (t3.mem.upd xb _) x = _; rw [Mem.upd_ne _ _ b]
      show sC.mem x = _; rw [hfrC x a]; exact hfr2 x e
  · rw [show decide (¬ Q1 < 10 ^ 17) = true from by simpa using hlt] at hge
    have hQe : Q1 = 10 ^ 17 := by omega
    -- ten = 10
    have hm12 : t2.mem 1012 = some b12 := by rw [hfr2 1012 (by decide)]; exact h12
    obtain ⟨sT, oT, hrT, hoT, ⟨bT, hmT, _, hcT, hnT⟩, hfrT⟩ :=
      tobj_bn_set_u64_refines t2.mem 1012 b12 10 hm12 hl12 (by decide)
    have hcT' : ExS Gen.prog t2 (.call none 63 [(.const (.ptr 1012 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10)))])
        .normal { t2 with mem := sT.mem } :=
      bn_call_void_or (EvArgs.cons (EvE.const _) (EvArgs.cons
        (EvE.cast (EvE.const _) (cast_u64_u32_const 10 (by decide))) EvArgs.nil)) rfl rfl hrT hoT
    have hrepT : BnRep bT 10 := bnRep_of_set bT 10 (by decide) (by omega) hcT hnT
    let t5 : State := { t2 with mem := sT.mem }
    -- Q2 = copy(Q)
    have hm13 : t5.mem 1013 = some b13 := by
      show sT.mem 1013 = _; rw [hfrT 1013 (by decide), hfr2 1013 (by decide)]; exact h13
    have hmq5 : t5.mem 1007 = some bq := by show sT.mem 1007 = _; rw [hfrT 1007 (by decide)]; exact hmq2
    obtain ⟨sC1, hrC1, ⟨bC1, hmC1, hrC1'⟩, hfrC1⟩ :=
      tobj_bn_copy_rep t5.mem 1013 1007 b13 bq Q1 (by decide) hm13 hmq5 hl13 hrq
    have hcC1 : ExS Gen.prog t5 (.call none 62 [(.const (.ptr 1013 0)), (.const (.ptr 1007 0))]) .normal
        { t5 with mem := sC1.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrC1
    let t6 : State := { t5 with mem := sC1.mem }
    -- divmod(Q2, R2, Q, ten)
    have hfr6 : ∀ x, x ≠ 1012 → x ≠ 1013 → x ≠ 1011 → t6.mem x = tm x := by
      intro x a b c; show sC1.mem x = _; rw [hfrC1 x b]; show sT.mem x = _; rw [hfrT x a]; exact hfr2 x c
    have hm14 : t6.mem 1014 = some b14 := by rw [hfr6 1014 (by decide) (by decide) (by decide)]; exact h14
    have hm46 : t6.mem 1004 = some b4 := by rw [hfr6 1004 (by decide) (by decide) (by decide)]; exact h4
    have hmq6 : t6.mem 1007 = some bq := by show sC1.mem 1007 = _; rw [hfrC1 1007 (by decide)]; exact hmq5
    have hmT6 : t6.mem 1012 = some bT := by show sC1.mem 1012 = _; rw [hfrC1 1012 (by decide)]; exact hmT
    obtain ⟨sD, oD, hrD, hoD, ⟨bD, hmD, hrD'⟩, _, hfrD⟩ :=
      tobj_bn_divmod_rep t6.mem 1013 1014 1007 1012 bC1 b14 bq bT b4 Q1 10
        (by decide) hmC1 hm14 hmq6 hmT6 hm46 hrC1'.1 hl14 hl4 hrq hrepT (by norm_num)
        (by unfold bnB; norm_num)
    have hcD : ExS Gen.prog t6 (.call none 71 [(.const (.ptr 1013 0)), (.const (.ptr 1014 0)),
        (.const (.ptr 1007 0)), (.const (.ptr 1012 0))]) .normal { t6 with mem := sD.mem } :=
      bn_call_void_or (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _)
        (EvArgs.cons (EvE.const _) EvArgs.nil)))) rfl rfl hrD hoD
    let t7 : State := { t6 with mem := sD.mem }
    -- Q = copy(Q2)
    have hmq7 : t7.mem 1007 = some bq := by
      show sD.mem 1007 = _; rw [hfrD 1007 (by decide) (by decide) (by decide)]; exact hmq6
    obtain ⟨sC2, hrC2, ⟨bC2, hmC2, hrC2'⟩, hfrC2⟩ :=
      tobj_bn_copy_rep t7.mem 1007 1013 bq bD (Q1 / 10) (by decide) hmq7 hmD hrq.1 hrD'
    have hcC2 : ExS Gen.prog t7 (.call none 62 [(.const (.ptr 1007 0)), (.const (.ptr 1013 0))]) .normal
        { t7 with mem := sC2.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrC2
    let t8 : State := { t7 with mem := sC2.mem }
    -- digits = copy(Q)
    have hfr8 : ∀ x, x ≠ 1007 → x ≠ 1011 → x ≠ 1012 → x ≠ 1013 → x ≠ 1014 → x ≠ 1004 → t8.mem x = tm x := by
      intro x a b c d e f
      show sC2.mem x = _; rw [hfrC2 x a]; show sD.mem x = _; rw [hfrD x d e f]; exact hfr6 x c d b
    have hmg8 : t8.mem gb = some gblk := by rw [hfr8 gb hg7 hg11 hg12 hg13 hg14 hg4]; exact hmg
    obtain ⟨sC3, hrC3, ⟨bG, hmG, hrG⟩, hfrC3⟩ :=
      tobj_bn_copy_rep t8.mem gb 1007 gblk bC2 (Q1 / 10) hg7 hmg8 hmC2 hlg hrC2'
    have l2t8 : t8.locals 2 = some (.ptr gb 0) := l2t2
    have hcC3 : ExS Gen.prog t8 (.call none 62 [(.var 2), (.const (.ptr 1007 0))]) .normal
        { t8 with mem := sC3.mem } :=
      bn_call_void (EvArgs.cons (EvE.var l2t8) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrC3
    let t9 : State := { t8 with mem := sC3.mem }
    have hmx9 : t9.mem xb = some xblk := by
      show sC3.mem xb = _; rw [hfrC3 xb (Ne.symm hgx), hfr8 xb hx7 hx11 hx12 hx13 hx14 hx4]; exact hmx
    have hS := rdStore_exs t9 1 K hK xb xblk l1t2 l3t2 hmx9 hlx rfl
    have hCarry : ExS Gen.prog t2 rdCarry (.ret (some (.int ⟨32, true⟩ 1)))
        { t9 with mem := t9.mem.upd xb (splice xblk 0 (encodeLE 4 (w32 (if 1 = 1 then K - 15 else K - 16)))) } := by
      unfold rdCarry
      exact ExS.seq hcT' (ExS.seq hcC1 (ExS.seq hcD (ExS.seq hcC2 (ExS.seq hcC3
        (ExS.seq hS (ExS.ret (EvE.const _)))))))
    refine ⟨_, ExS.seq_ret (ExS.seq hcA' (ExS.seq hcP (ExS.seq hchk
      (ExS.ite hge (bc := true) (truthy_boolVal true) hCarry)))), ⟨bG, ?_, ?_⟩, ?_, ?_⟩
    · show (t9.mem.upd xb _) gb = _; rw [Mem.upd_ne _ _ hgx]; exact hmG
    · rw [rdQ, if_neg hlt]; exact hrG
    · show (t9.mem.upd xb _) xb = _; rw [Mem.upd_same, rdE, if_neg hlt]; simp
    · intro x a b c d e f g h
      show (t9.mem.upd xb _) x = _; rw [Mem.upd_ne _ _ b]
      show sC3.mem x = _; rw [hfrC3 x a]; exact hfr8 x d e f g h c

def RdStatic (b : Nat) : Prop := b = 1004 ∨ (1005 ≤ b ∧ b ≤ 1014)

theorem rd_q1_window (NS DS : Nat) (hD : 1 ≤ DS) (h1 : 10 ^ 16 * DS ≤ NS) (h2 : NS < 10 ^ 17 * DS) :
    10 ^ 16 ≤ roundHalfUp NS DS ∧ roundHalfUp NS DS ≤ 10 ^ 17 := by
  have a := roundHalfUp_le NS DS (by omega)
  have b := roundHalfUp_lt NS DS (by omega)
  have c : 10 ^ 16 ≤ NS / DS := (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have d : NS / DS < 10 ^ 17 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
  omega

/-- **`tobj_round_digits` refines `roundHalfUp` with carry normalisation.**
    Given the decimal exponent `K` of `m·2^e` (as `tobj_dec_exp` returns it),
    it returns 1, writes `rdQ Q1` to `*digits` and `rdE K Q1` to `*dexp`, where
    `Q1 = roundHalfUp (v·10^(16−K))` as an exact integer fraction. -/
theorem tobj_round_digits_rep (mm : Mem) (pd gb xb : Nat) (pblk gblk xblk : Block) (d : DP) (K : Int)
    (hmp : mm pd = some pblk) (hpl : 32 ≤ pblk.length) (hcells : DpCells pblk d)
    (hm1 : 1 ≤ d.m) (hm53 : d.m < 2 ^ 53) (he : -1074 ≤ d.e ∧ d.e ≤ 971)
    (hlo : 0 ≤ cmpPow10Spec d.m d.e K) (hhi : cmpPow10Spec d.m d.e (K + 1) < 0)
    (hK : -324 ≤ K ∧ K ≤ 308)
    (hmg : mm gb = some gblk) (hlg : 260 ≤ gblk.length) (hmx : mm xb = some xblk) (hlx : 4 ≤ xblk.length)
    (hst : ∀ b, RdStatic b → ∃ blk, mm b = some blk ∧ 260 ≤ blk.length)
    (hdist : ∀ b, RdStatic b → pd ≠ b ∧ gb ≠ b ∧ xb ≠ b) (hgx : gb ≠ xb) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_round_digits.params
        [.ptr pd 0, .int ⟨32, true⟩ (w32 K), .ptr gb 0, .ptr xb 0], mm, false⟩
      Gen.tobj_round_digits.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      (∃ b, s'.mem gb = some b ∧ BnRep b (rdQ (roundHalfUp (rdNS d.m d.e K) (rdDS d.e K)))) ∧
      s'.mem xb = some (splice xblk 0 (encodeLE 4 (w32 (rdE K (roundHalfUp (rdNS d.m d.e K) (rdDS d.e K)))))) ∧
      (∀ x, x ≠ gb → x ≠ xb → ¬ RdStatic x → s'.mem x = mm x) := by
  have hK1 := hK.1
  have hK2 := hK.2
  obtain ⟨b4, h4, hl4⟩ := hst 1004 (Or.inl rfl)
  obtain ⟨b5, h5, hl5⟩ := hst 1005 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b6, h6, hl6⟩ := hst 1006 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b7, h7, hl7⟩ := hst 1007 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b8, h8, hl8⟩ := hst 1008 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b10, h10, hl10⟩ := hst 1010 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b11, h11, hl11⟩ := hst 1011 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b12, h12, hl12⟩ := hst 1012 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b13, h13, hl13⟩ := hst 1013 (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨b14, h14, hl14⟩ := hst 1014 (Or.inr ⟨by norm_num, by norm_num⟩)
  have hpS : ∀ c, RdStatic c → pd ≠ c := fun c hc => (hdist c hc).1
  have hgS : ∀ c, RdStatic c → gb ≠ c := fun c hc => (hdist c hc).2.1
  have hxS : ∀ c, RdStatic c → xb ≠ c := fun c hc => (hdist c hc).2.2
  have rs : ∀ c, (c = 1004 ∨ (1005 ≤ c ∧ c ≤ 1014)) → RdStatic c := fun c h => h
  set NS := rdNS d.m d.e K with hNS
  set DS := rdDS d.e K with hDS
  obtain ⟨hw1, hw2⟩ := rd_window d.m d.e K hlo hhi
  obtain ⟨hsD, hsN⟩ := rd_sizes d.m d.e K hm53 he hlo hhi
  have hD1 : 1 ≤ DS := rdDS_pos d.e K
  have hB63 : (2 : Nat) ^ 1075 < bnB ^ 63 := by unfold bnB; decide +kernel
  have hB64 : (10 : Nat) ^ 17 * 2 ^ 1074 + 1 < bnB ^ 63 := by unfold bnB; decide +kernel
  have hB6364 : bnB ^ 63 ≤ bnB ^ 64 := Nat.pow_le_pow_right (by decide) (by norm_num)
  let s0 : State := ⟨frameLocals Gen.tobj_round_digits.params
    [.ptr pd 0, .int ⟨32, true⟩ (w32 K), .ptr gb 0, .ptr xb 0], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr pd 0) := by
    simp [s0, frameLocals, Gen.tobj_round_digits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ (w32 K)) := by
    simp [s0, frameLocals, Gen.tobj_round_digits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr gb 0) := by
    simp [s0, frameLocals, Gen.tobj_round_digits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3 : s0.locals 3 = some (.ptr xb 0) := by
    simp [s0, frameLocals, Gen.tobj_round_digits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- s = 17 - 1 - k10
  have h16 := EvE.bin (p := Gen.prog) (evE_const_w32 s0 17 (by norm_num)) (evE_const_w32 s0 1 (by norm_num))
    (i32_binop_w .sub ((17 : Nat) : Int) ((1 : Nat) : Int) 16 ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (Or.inr ⟨rfl, by norm_num⟩))
  have hsE := EvE.bin (p := Gen.prog) h16 (EvE.var l1)
    (i32_binop_w .sub 16 K (16 - K) ⟨by norm_num, by norm_num⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (Or.inr ⟨rfl, rfl⟩))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨32, true⟩ (w32 (16 - K))) }
  have hS1 : ExS Gen.prog s0 (.set 4 (.bin .sub (some ⟨32, true⟩) (.bin .sub (some ⟨32, true⟩)
      (.const (.int ⟨32, true⟩ 17)) (.const (.int ⟨32, true⟩ 1))) (.var 1))) .normal s1 := ExS.set hsE
  have l0s1 : s1.locals 0 = some (.ptr pd 0) := by simpa [s1, Locals.upd] using l0
  have l4s1 : s1.locals 4 = some (.int ⟨32, true⟩ (w32 (16 - K))) := by simp [s1, Locals.upd]
  -- value_frac(p, N, D)
  obtain ⟨sV, hrV, ⟨bN, hmN, hrN⟩, ⟨bD, hmD, hrD⟩, hfrV⟩ :=
    tobj_value_frac_rep mm pd 1005 1006 pblk b5 b6 d hmp h5 h6 hpl hl5 hl6 hcells hm1 hm53 he
      (hpS _ (rs _ (by norm_num))) (hpS _ (rs _ (by norm_num))) (by decide)
  have hcV : ExS Gen.prog s1 (.call none 73 [(.var 0), (.const (.ptr 1005 0)), (.const (.ptr 1006 0))])
      .normal { s1 with mem := sV.mem } :=
    bn_call_void (EvArgs.cons (EvE.var l0s1) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _)
      EvArgs.nil))) rfl rfl hrV
  let s2 : State := { s1 with mem := sV.mem }
  have l4s2 : s2.locals 4 = some (.int ⟨32, true⟩ (w32 (16 - K))) := l4s1
  -- scale N or D
  have hge := EvE.bin (p := Gen.prog) (EvE.var l4s2) (EvE.const (.int ⟨32, true⟩ 0))
    (i32_ge0_int (16 - K) ⟨by omega, by omega⟩)
  have hmul : ∃ s3, ExS Gen.prog s2 (.ite (.bin .ge (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
        (.call (some 9) 66 [(.const (.ptr 1005 0)), (.var 4)])
        (.call (some 9) 66 [(.const (.ptr 1006 0)), (.un .neg ⟨32, true⟩ (.var 4))])) .normal s3 ∧
      s3.locals = s2.locals.upd 9 (.int ⟨32, true⟩ 1) ∧ s3.ro = false ∧
      (∃ b, s3.mem 1005 = some b ∧ BnRep b NS) ∧ (∃ b, s3.mem 1006 = some b ∧ BnRep b DS) ∧
      (∀ x, x ≠ 1005 → x ≠ 1006 → s3.mem x = s2.mem x) := by
    by_cases hK16 : K ≤ 16
    · rw [show decide (16 - K ≥ 0) = true from by simp; omega] at hge
      have hfit : d.m * 2 ^ d.e.toNat * 10 ^ (16 - K).toNat < bnB ^ 64 := by
        have : NS = d.m * 2 ^ d.e.toNat * 10 ^ (16 - K).toNat := by simp [hNS, rdNS, hK16]
        rw [← this]
        have : 10 ^ 17 * 2 ^ 1074 < bnB ^ 64 := by omega
        omega
      obtain ⟨sP, hrP, ⟨bP, hmP, _, hrepP⟩, hfrP⟩ :=
        tobj_bn_mul_pow10_rep s2.mem 1005 bN _ (16 - K).toNat hmN hrN (by omega) hfit
      have l4 : s2.locals 4 = some (.int ⟨32, true⟩ (16 - K).toNat) := by
        rw [l4s2, show w32 (16 - K) = (16 - K).toNat from wrap_nonneg (16 - K) (by omega) (by omega)]
      refine ⟨_, ExS.ite hge (bc := true) (truthy_boolVal true)
        (ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l4) EvArgs.nil)) rfl rfl hrP),
        rfl, rfl, ⟨bP, hmP, ?_⟩, ⟨bD, ?_, ?_⟩, fun x a _ => hfrP x a⟩
      · have : NS = d.m * 2 ^ d.e.toNat * 10 ^ (16 - K).toNat := by simp [hNS, rdNS, hK16]
        rw [this]; exact hrepP
      · show sP.mem 1006 = _; rw [hfrP 1006 (by decide)]; exact hmD
      · have : DS = 2 ^ (-d.e).toNat := by simp [hDS, rdDS, hK16]
        rw [this]; exact hrD
    · rw [show decide (16 - K ≥ 0) = false from by simp; omega] at hge
      have hfit : 2 ^ (-d.e).toNat * 10 ^ (K - 16).toNat < bnB ^ 64 := by
        have : DS = 2 ^ (-d.e).toNat * 10 ^ (K - 16).toNat := by simp [hDS, rdDS, hK16]
        rw [← this]
        have : (2 : Nat) ^ 1074 < 2 ^ 1075 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
        omega
      obtain ⟨sP, hrP, ⟨bP, hmP, _, hrepP⟩, hfrP⟩ :=
        tobj_bn_mul_pow10_rep s2.mem 1006 bD _ (K - 16).toNat hmD hrD (by omega) hfit
      have hneg : EvE Gen.prog s2 (.un .neg ⟨32, true⟩ (.var 4)) (.int ⟨32, true⟩ (K - 16).toNat) := by
        have := EvE.un (p := Gen.prog) (EvE.var l4s2) (i32_neg_wrap (16 - K) (by omega) (by omega))
        rwa [show (-(16 - K)) = K - 16 from by ring] at this
      refine ⟨_, ExS.ite hge (bc := false) (truthy_boolVal false)
        (ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons hneg EvArgs.nil)) rfl rfl hrP),
        rfl, rfl, ⟨bN, ?_, ?_⟩, ⟨bP, hmP, ?_⟩, fun x _ b => hfrP x b⟩
      · show sP.mem 1005 = _; rw [hfrP 1005 (by decide)]; exact hmN
      · have : NS = d.m * 2 ^ d.e.toNat := by simp [hNS, rdNS, hK16]
        rw [this]; exact hrN
      · have : DS = 2 ^ (-d.e).toNat * 10 ^ (K - 16).toNat := by simp [hDS, rdDS, hK16]
        rw [this]; exact hrepP
  obtain ⟨s3, hM, hl3, hro3, ⟨bN3, hmN3, hrN3⟩, ⟨bD3, hmD3, hrD3⟩, hfr3⟩ := hmul
  have hfr3' : ∀ x, x ≠ 1005 → x ≠ 1006 → s3.mem x = mm x := by
    intro x a b; rw [hfr3 x a b]; show sV.mem x = _; exact hfrV x a b
  have hchk1 := rdChk_exs s3 (by rw [hl3]; simp [Locals.upd])
  -- divmod(Q, R, N, D)
  obtain ⟨sD, oD, hrDm, hoD, ⟨bQ, hmQ, hrQ⟩, ⟨bR, hmR, hrR⟩, hfrD⟩ :=
    tobj_bn_divmod_rep s3.mem 1007 1008 1005 1006 b7 b8 bN3 bD3 b4 NS DS (by decide)
      (by rw [hfr3' 1007 (by decide) (by decide)]; exact h7)
      (by rw [hfr3' 1008 (by decide) (by decide)]; exact h8) hmN3 hmD3
      (by rw [hfr3' 1004 (by decide) (by decide)]; exact h4) hl7 hl8 hl4 hrN3 hrD3 hD1 (by omega)
  have hcD : ExS Gen.prog s3 (.call none 71 [(.const (.ptr 1007 0)), (.const (.ptr 1008 0)),
      (.const (.ptr 1005 0)), (.const (.ptr 1006 0))]) .normal { s3 with mem := sD.mem } :=
    bn_call_void_or (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.const _) EvArgs.nil)))) rfl rfl (by rw [hro3]; exact hrDm) hoD
  let s4 : State := { s3 with mem := sD.mem }
  have hfr4 : ∀ x, x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → s4.mem x = s3.mem x := hfrD
  -- R2 = copy(R); R2 <<= 1
  obtain ⟨sC, hrC, ⟨bR2, hmR2, hrR2⟩, hfrC⟩ :=
    tobj_bn_copy_rep s4.mem 1010 1008 b10 bR (NS % DS) (by decide)
      (by rw [hfr4 1010 (by decide) (by decide) (by decide), hfr3' 1010 (by decide) (by decide)]; exact h10)
      hmR hl10 hrR
  have hcC : ExS Gen.prog s4 (.call none 62 [(.const (.ptr 1010 0)), (.const (.ptr 1008 0))]) .normal
      { s4 with mem := sC.mem } :=
    bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl
      (by rw [hro3]; exact hrC)
  let s5 : State := { s4 with mem := sC.mem }
  have hRlt : NS % DS < DS := Nat.mod_lt _ (by omega)
  obtain ⟨sS, hrS, ⟨bS, hmS, _, hrS'⟩, hfrS⟩ :=
    tobj_bn_shl_rep s5.mem 1010 bR2 (NS % DS) 1 hmR2 hrR2 (by norm_num) (by rw [pow_one]; omega)
  have hcS : ExS Gen.prog s5 (.call (some 9) 67 [(.const (.ptr 1010 0)), (.const (.int ⟨32, true⟩ 1))])
      .normal { s5 with mem := sS.mem, locals := s5.locals.upd 9 (.int ⟨32, true⟩ 1) } :=
    ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl
      (by rw [hro3]; exact hrS)
  let s6 : State := { s5 with mem := sS.mem, locals := s5.locals.upd 9 (.int ⟨32, true⟩ 1) }
  have hchk2 := rdChk_exs s6 (by simp [s6, Locals.upd])
  have hfr6 : ∀ x, x ≠ 1010 → s6.mem x = s4.mem x := by
    intro x h; show sS.mem x = _; rw [hfrS x h]; exact hfrC x h
  have hmD6 : s6.mem 1006 = some bD3 := by
    rw [hfr6 1006 (by decide), hfr4 1006 (by decide) (by decide) (by decide)]; exact hmD3
  obtain ⟨sc, hrc⟩ := tobj_bn_cmp_rep s6.mem true 1010 1006 bS bD3 _ DS hmS hmD6 hrS' hrD3
  have hge2 := EvE.bin (p := Gen.prog) (EvE.call (f := 68) (s := s6)
    (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrc)
    (EvE.const (.int ⟨32, true⟩ 0)) (bnSignVal_ge0 _ (bnSign_cases _ _))
  rw [bnSign_ge0_dec, pow_one] at hge2
  have hmQ6 : s6.mem 1007 = some bQ := by rw [hfr6 1007 (by decide)]; exact hmQ
  have hround := roundHalfUp_eq_rem NS DS (by omega)
  obtain ⟨hq1, hq2⟩ := rd_q1_window NS DS hD1 hw1 hw2
  -- round half up: if (cmp(R2, D) >= 0) add1(Q)
  have hadd : ∃ s7, ExS Gen.prog s6 (.ite (.bin .ge (some ⟨32, true⟩)
        (.call 68 [(.const (.ptr 1010 0)), (.const (.ptr 1006 0))]) (.const (.int ⟨32, true⟩ 0)))
        (.call none 70 [(.const (.ptr 1007 0))]) .skip) .normal s7 ∧
      s7.locals = s6.locals ∧ s7.ro = false ∧
      (∃ b, s7.mem 1007 = some b ∧ BnRep b (roundHalfUp NS DS)) ∧
      (∀ x, x ≠ 1007 → s7.mem x = s6.mem x) := by
    by_cases hr2 : NS % DS * 2 < DS
    · rw [show decide (¬ NS % DS * 2 < DS) = false from by simpa using hr2] at hge2
      refine ⟨s6, ExS.ite hge2 (bc := false) (truthy_boolVal false) ExS.skip, rfl, hro3, ⟨bQ, hmQ6, ?_⟩,
        fun _ _ => rfl⟩
      rw [← hround, if_neg (by omega), Nat.add_zero]; exact hrQ
    · rw [show decide (¬ NS % DS * 2 < DS) = true from by simpa using hr2] at hge2
      have hfitA : NS / DS + 1 < bnB ^ 64 := by
        have : NS / DS ≤ NS := Nat.div_le_self _ _
        omega
      obtain ⟨sA, oA, hrA, hoA, ⟨bA, hmA, hrA'⟩, hfrA⟩ :=
        tobj_bn_add1_rep s6.mem 1007 bQ (NS / DS) hmQ6 hrQ hfitA
      refine ⟨{ s6 with mem := sA.mem }, ExS.ite hge2 (bc := true) (truthy_boolVal true)
        (bn_call_void_or (EvArgs.cons (EvE.const _) EvArgs.nil) rfl rfl (by rw [hro3]; exact hrA) hoA),
        rfl, hro3, ⟨bA, hmA, ?_⟩, hfrA⟩
      rw [← hround, if_pos (by omega)]; exact hrA'
  obtain ⟨s7, hA, hl7', hro7, ⟨bQ1, hmQ1, hrQ1⟩, hfr7⟩ := hadd
  -- tail
  have hfr7' : ∀ x, ¬ RdStatic x → s7.mem x = mm x := by
    intro x hx
    rw [hfr7 x (by unfold RdStatic at hx; omega), hfr6 x (by unfold RdStatic at hx; omega),
      hfr4 x (by unfold RdStatic at hx; omega) (by unfold RdStatic at hx; omega)
        (by unfold RdStatic at hx; omega),
      hfr3' x (by unfold RdStatic at hx; omega) (by unfold RdStatic at hx; omega)]
  have hsc : ∀ c, c ≠ 1004 → c ≠ 1005 → c ≠ 1006 → c ≠ 1007 → c ≠ 1008 → c ≠ 1010 → s7.mem c = mm c := by
    intro c a b e f g h
    rw [hfr7 c f, hfr6 c h, hfr4 c f g a, hfr3' c b e]
  obtain ⟨b4', hm4', hl4'⟩ := ExS.block_len hcD 1004 b4 (by rw [hfr3' 1004 (by decide) (by decide)]; exact h4)
  have hm47 : s7.mem 1004 = some b4' := by
    rw [hfr7 1004 (by decide), hfr6 1004 (by decide)]; exact hm4'
  have hgs : ¬ RdStatic gb := fun h => hgS gb h rfl
  have hxs : ¬ RdStatic xb := fun h => hxS xb h rfl
  have hl7 : ∀ i, i ≠ 4 → i ≠ 9 → s7.locals i = s0.locals i := by
    intro i a b; rw [hl7']; simp [s6, s5, s4, hl3, s2, s1, Locals.upd, a, b]
  obtain ⟨t', ht, hG, hX, hfrT⟩ :=
    rd_tail s7.locals s7.mem K hK gb xb gblk xblk bQ1 b4' b11 b12 b13 b14 (roundHalfUp NS DS) hq1 hq2
      (by rw [hl7 1 (by decide) (by decide)]; exact l1) (by rw [hl7 2 (by decide) (by decide)]; exact l2)
      (by rw [hl7 3 (by decide) (by decide)]; exact l3) hmQ1 hrQ1
      (by rw [hfr7' gb hgs]; exact hmg) hlg (by rw [hfr7' xb hxs]; exact hmx) hlx hm47
      (by rw [hsc 1011 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h11)
      (by rw [hsc 1012 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12)
      (by rw [hsc 1013 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h13)
      (by rw [hsc 1014 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14)
      (by omega) hl11 hl12 hl13 hl14
      ⟨hgx, hgS _ (rs _ (by norm_num)), hgS _ (rs _ (by norm_num)), hgS _ (rs _ (by norm_num)),
        hgS _ (rs _ (by norm_num)), hgS _ (rs _ (by norm_num)), hgS _ (rs _ (by norm_num))⟩
      ⟨hxS _ (rs _ (by norm_num)), hxS _ (rs _ (by norm_num)), hxS _ (rs _ (by norm_num)),
        hxS _ (rs _ (by norm_num)), hxS _ (rs _ (by norm_num)), hxS _ (rs _ (by norm_num))⟩
  have he7 : (⟨s7.locals, s7.mem, false⟩ : State) = s7 := by rw [← hro7]
  rw [he7] at ht
  have hbody : Gen.tobj_round_digits.body =
      .seq (.set 4 (.bin .sub (some ⟨32, true⟩) (.bin .sub (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 17)) (.const (.int ⟨32, true⟩ 1))) (.var 1)))
        (.seq (.call none 73 [(.var 0), (.const (.ptr 1005 0)), (.const (.ptr 1006 0))])
          (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.var 4) (.const (.int ⟨32, true⟩ 0)))
              (.call (some 9) 66 [(.const (.ptr 1005 0)), (.var 4)])
              (.call (some 9) 66 [(.const (.ptr 1006 0)), (.un .neg ⟨32, true⟩ (.var 4))]))
            (.seq rdChk
              (.seq (.call none 71 [(.const (.ptr 1007 0)), (.const (.ptr 1008 0)),
                  (.const (.ptr 1005 0)), (.const (.ptr 1006 0))])
                (.seq (.seq (.call none 62 [(.const (.ptr 1010 0)), (.const (.ptr 1008 0))])
                    (.seq (.call (some 9) 67 [(.const (.ptr 1010 0)), (.const (.int ⟨32, true⟩ 1))])
                      (.seq rdChk (.ite (.bin .ge (some ⟨32, true⟩)
                          (.call 68 [(.const (.ptr 1010 0)), (.const (.ptr 1006 0))]) (.const (.int ⟨32, true⟩ 0)))
                        (.call none 70 [(.const (.ptr 1007 0))]) .skip))))
                  rdTail))))) := rfl
  rw [hbody]
  refine ⟨t', ExS.seq hS1 (ExS.seq hcV (ExS.seq hM (ExS.seq hchk1 (ExS.seq hcD
    (ExS.seq (ExS.seq hcC (ExS.seq hcS (ExS.seq hchk2 hA))) ht))))), hG, hX, ?_⟩
  intro x a b c
  unfold RdStatic at c
  rw [hfrT x a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact hfr7' x c

end Obj.C.Proofs
