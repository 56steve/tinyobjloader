import Mathlib.Tactic
import Obj.C.Proofs.ObjBnRepOps
import Obj.C.Proofs.ObjTessProject
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_divmod` (fid 71): restoring division

With `P T = a / 2^T`, the main loop keeps `rem = P T mod b` and `q = P T / b`
while `T` falls to zero. The scan for the top set bit only has to establish
`a / 2^T = 0` at its exit. -/

/-- Bit `i` of the represented value is bit `i % 32` of limb `i / 32`. -/
theorem bnBit (L : Nat → Nat) (n i : Nat) (hL : ∀ x, x < n → L x < bnB) (hi : i < 32 * n) :
    (L (i / 32) / 2 ^ (i % 32)) % 2 = (bnValF L n / 2 ^ i) % 2 := by
  have hr32 : i % 32 < 32 := Nat.mod_lt _ (by norm_num)
  have hqn : i / 32 < n := by omega
  obtain ⟨t, ht⟩ : ∃ t, n = i / 32 + (1 + t) := ⟨n - i / 32 - 1, by omega⟩
  have hsplit := bnValF_split L (i / 32) (1 + t)
  rw [← ht] at hsplit
  have hsplit2 := bnValF_split (fun j => L (i / 32 + j)) 1 t
  have hX : bnValF (fun j => L (i / 32 + j)) (1 + t) =
      L (i / 32) + bnB * bnValF (fun k => (fun j => L (i / 32 + j)) (1 + k)) t := by
    rw [hsplit2]; simp [bnValF]
  set T' := bnValF (fun k => (fun j => L (i / 32 + j)) (1 + k)) t
  have hA : bnValF L (i / 32) < bnB ^ (i / 32) :=
    bnValF_lt L (i / 32) (fun x hx => hL x (by omega))
  have hpos : 0 < bnB ^ (i / 32) := pow_pos (by decide) _
  have hpow : 2 ^ i = bnB ^ (i / 32) * 2 ^ (i % 32) := by
    rw [show bnB = 2 ^ 32 from rfl, ← pow_mul, ← pow_add]; congr 1; omega
  have hB : bnB = 2 ^ (i % 32) * (2 * 2 ^ (31 - i % 32)) := by
    rw [show bnB = 2 ^ 32 from rfl, ← pow_succ', ← pow_add]; congr 1; omega
  rw [hsplit, hX, hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos,
    Nat.div_eq_of_lt hA, Nat.zero_add, hB, mul_assoc, Nat.add_mul_div_left _ _ (by positivity),
    mul_assoc, Nat.add_mul_mod_self_left]

/-- `(a->d[i/32] >> (i%32)) & 1` for local `v` holding `i`. -/
theorem bit_eval (s : State) (ab : Nat) (blk : Block) (L : Nat → Nat) (n i : Nat) (v : Nat)
    (h2 : s.locals 2 = some (.ptr ab 0)) (hm : s.mem ab = some blk) (hlen : 260 ≤ blk.length)
    (hL : BnCells blk L 64) (hLb : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64) (hi : i < 32 * n)
    (hv : s.locals v = some (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.bin .band (some ⟨32, false⟩) (.bin .shr (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field (.var 2) 0)
          (.bin .div (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32))) 4))
        (.bin .mod (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32)))) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ ((bnValF L n / 2 ^ i) % 2)) := by
  have hq : i / 32 < 64 := by omega
  have hdiv := EvE.bin (p := Gen.prog) (EvE.var hv) (EvE.const (.int ⟨32, true⟩ 32)) (i32_div32_val i (by omega))
  have hmod := EvE.bin (p := Gen.prog) (EvE.var hv) (EvE.const (.int ⟨32, true⟩ 32)) (i32_mod32_val i (by omega))
  have hidx := bn_limb_index_e s 2 ab blk (i / 32) _ h2 hm hlen hq hdiv
  have hld := EvE.load hidx (load_u32_at s.mem ab (4 * (i / 32)) blk (L (i / 32)) hm (by omega)
    (hL _ hq) (hLb _ hq))
  have hsh := EvE.bin hld hmod (evalBin_shr_u32 (L (i / 32)) (i % 32) (Nat.mod_lt _ (by norm_num)) (hLb _ hq))
  have hb := EvE.bin hsh (EvE.const (.int ⟨32, false⟩ 1)) (evalBin_band_u32 _ 1)
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, and_mask, pow_one,
    bnBit L n i (fun x hx => hLb x (by omega)) hi] at hb
  exact hb

def dmBit (v : Nat) : Expr :=
  .bin .band (some ⟨32, false⟩) (.bin .shr (some ⟨32, false⟩)
    (.load (.int ⟨32, false⟩) (.index (.field (.var 2) 0)
      (.bin .div (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32))) 4))
    (.bin .mod (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32)))) (.const (.int ⟨32, false⟩ 1))

def dmL0 : Stmt :=
  .ite (.land (.bin .ge (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
      (.bin .eq (some ⟨32, false⟩) (dmBit 5) (.const (.int ⟨32, false⟩ 0))))
    (.set 5 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5))
      (.const (.int ⟨32, true⟩ 1))))) .brk

theorem dm_loop0_ast : Gen.tobj_bn_divmod_loop0 = .loop dmL0 .skip := rfl

theorem i32_dec_idx_gen (k : Nat) (hk : k < 2147483647) (hk0 : k ≠ 0) :
    evalBin .sub (some ⟨32, true⟩) (.int ⟨32, true⟩ (k - 1)) (.int ⟨32, true⟩ 1) =
      .ok (.int ⟨32, true⟩ (bcIdx (k - 1))) := by
  unfold bcIdx
  by_cases h : k - 1 = 0
  · rw [if_pos h, h]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
      IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind]
  · rw [if_neg h]
    exact i32_sub_val (k - 1) 1 (by omega) (by omega) (by omega)

/-- Decrementing the `bcIdx` index. -/
theorem bcIdx_dec_eval (s : State) (v k : Nat) (hk : k < 2147483646)
    (hv : s.locals v = some (.int ⟨32, true⟩ (bcIdx (k + 1)))) :
    EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var v))
      (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (bcIdx k)) := by
  have hv' : s.locals v = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using hv
  have h1 := EvE.bin (p := Gen.prog) (EvE.cast (EvE.var hv') (bnCast_i32_i32 k (by omega)))
    (EvE.const (.int ⟨32, true⟩ 1)) (i32_dec_idx_gen (k + 1) (by omega) (by omega))
  simp only [Nat.add_sub_cancel] at h1
  refine EvE.cast h1 ?_
  unfold bcIdx; split
  · simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  · exact bnCast_i32_i32 (k - 1) (by omega)

theorem bcIdx_ge0 (k : Nat) (hk : k < 2147483647) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ (bcIdx k)) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (k ≠ 0))) := by
  unfold bcIdx
  by_cases h : k = 0
  · subst h
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]
  · simp only [h, ite_false]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
      show ¬ 2147483648 ≤ k - 1 from by omega, h]

/-- The top-bit scan ends at some `T'` with `a / 2^T' = 0`. -/
theorem dm_loop0 (ab : Nat) (blk : Block) (L : Nat → Nat) (n : Nat)
    (hL : BnCells blk L 64) (hLb : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64) (hlen : 260 ≤ blk.length) :
    ∀ T s, T ≤ 32 * n → bnValF L n / 2 ^ T = 0 → s.locals 2 = some (.ptr ab 0) →
      s.mem ab = some blk → s.locals 5 = some (.int ⟨32, true⟩ (bcIdx T)) →
      ∃ s' T', ExS Gen.prog s (.loop dmL0 .skip) .normal s' ∧ T' ≤ T ∧ bnValF L n / 2 ^ T' = 0 ∧
        s'.locals 5 = some (.int ⟨32, true⟩ (bcIdx T')) ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
        (∀ i, i ≠ 5 → s'.locals i = s.locals i) := by
  intro T
  induction T with
  | zero =>
    intro s _ h0 l2 hm l5
    have hge := EvE.bin (p := Gen.prog) (EvE.var l5) (EvE.const (.int ⟨32, true⟩ 0)) (bcIdx_ge0 0 (by omega))
    simp only [ne_eq, not_true_eq_false, decide_false] at hge
    have hb : ExS Gen.prog s dmL0 .brk s := by
      unfold dmL0
      exact ExS.ite (EvE.land_false hge (truthy_boolVal false)) (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, 0, ExS.loop_brk hb, le_refl _, h0, l5, rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro s hk h0 l2 hm l5
    have hge := EvE.bin (p := Gen.prog) (EvE.var l5) (EvE.const (.int ⟨32, true⟩ 0)) (bcIdx_ge0 (k + 1) (by omega))
    rw [show decide (k + 1 ≠ 0) = true from by simp] at hge
    have l5' : s.locals 5 = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using l5
    have hbit := bit_eval s ab blk L n k 5 l2 hm hlen hL hLb hn (by omega) l5'
    have heq := EvE.bin (p := Gen.prog) hbit (EvE.const (.int ⟨32, false⟩ 0))
      (eq_u32 ((bnValF L n / 2 ^ k) % 2) 0)
    have hsplit : bnValF L n / 2 ^ k = 2 * (bnValF L n / 2 ^ (k + 1)) + (bnValF L n / 2 ^ k) % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    by_cases hb0 : (bnValF L n / 2 ^ k) % 2 = 0
    · rw [show decide ((bnValF L n / 2 ^ k) % 2 = 0) = true from by simpa using hb0] at heq
      have hland := EvE.land_true hge (truthy_boolVal true) heq (truthy_boolVal true)
      let s1 : State := { s with locals := s.locals.upd 5 (.int ⟨32, true⟩ (bcIdx k)) }
      have hb : ExS Gen.prog s dmL0 .normal s1 := by
        unfold dmL0
        exact ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.set (bcIdx_dec_eval s 5 k (by omega) l5))
      obtain ⟨s', T', hl, hT', h0', l5'', hm', hro', hlo'⟩ := ih s1 (by omega) (by omega)
        (by simpa [s1, Locals.upd] using l2) hm (by simp [s1, Locals.upd])
      refine ⟨s', T', ExS.loop_next hb (Or.inl rfl) ExS.skip hl, by omega, h0', l5'', hm', hro', ?_⟩
      intro i hi; rw [hlo' i hi]; simp [s1, Locals.upd, hi]
    · rw [show decide ((bnValF L n / 2 ^ k) % 2 = 0) = false from by simpa using hb0] at heq
      have hland := EvE.land_true hge (truthy_boolVal true) heq (truthy_boolVal false)
      have hb : ExS Gen.prog s dmL0 .brk s := by
        unfold dmL0; exact ExS.ite hland (bc := false) (truthy_boolVal false) ExS.brk
      exact ⟨s, k + 1, ExS.loop_brk hb, le_refl _, h0, l5, rfl, rfl, fun _ _ => rfl⟩

/-! #### One step of the restoring division -/

theorem dm_step (P1 bit VB : Nat) (hb : bit ≤ 1) (hVB : 1 ≤ VB) :
    let R2 := 2 * (P1 % VB) + bit
    (VB ≤ R2 → (2 * P1 + bit) % VB = R2 - VB ∧ (2 * P1 + bit) / VB = 2 * (P1 / VB) + 1) ∧
    (R2 < VB → (2 * P1 + bit) % VB = R2 ∧ (2 * P1 + bit) / VB = 2 * (P1 / VB)) := by
  intro R2
  have hdm := Nat.div_add_mod P1 VB
  have hlt := Nat.mod_lt P1 (show 0 < VB by omega)
  constructor
  · intro h
    have := (Nat.div_mod_unique (show 0 < VB by omega)).mpr
      (show R2 - VB + VB * (2 * (P1 / VB) + 1) = 2 * P1 + bit ∧ R2 - VB < VB from
        ⟨by have e := Nat.sub_add_cancel h; simp only [R2] at e ⊢; nlinarith [e, hdm],
          by simp only [R2]; omega⟩)
    exact ⟨this.2, this.1⟩
  · intro h
    have := (Nat.div_mod_unique (show 0 < VB by omega)).mpr
      (show R2 + VB * (2 * (P1 / VB)) = 2 * P1 + bit ∧ R2 < VB from
        ⟨by simp only [R2]; nlinarith, h⟩)
    exact ⟨this.2, this.1⟩

theorem dm_seq_inv {s s2 : State} {a b : Stmt}
    (h : ExS Gen.prog s (.seq a b) .normal s2) :
    ∃ s1, ExS Gen.prog s a .normal s1 ∧ ExS Gen.prog s1 b .normal s2 := by
  rcases ExS.seq_inv h with h1 | ⟨_, _, _, hne, hr, _⟩
  · exact h1
  · exact absurd hr.symm hne

def dmBody : Stmt :=
  .seq (.set 7 (.cast ⟨32, true⟩ (dmBit 6)))
    (.seq (.set 8 (.cast ⟨32, false⟩ (.var 7)))
      (.seq (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) (.loop (dbBody (.const (.ptr 1004 0)) 9 10 8) (dbStep 9)))
        (.seq (dbAppend (.const (.ptr 1004 0)) 8)
          (.seq (.call none 61 [(.const (.ptr 1004 0))])
            (.seq (.seq (.set 11 (.const (.int ⟨32, false⟩ 0)))
                (.seq (.seq (.set 12 (.const (.int ⟨32, true⟩ 0))) (.loop (dbBody (.var 0) 12 13 11) (dbStep 12)))
                  (dbAppend (.var 0) 11)))
              (.ite (.bin .ge (some ⟨32, true⟩) (.call 68 [(.const (.ptr 1004 0)), (.var 3)])
                  (.const (.int ⟨32, true⟩ 0)))
                (.seq (.call none 69 [(.const (.ptr 1004 0)), (.var 3)]) (.call none 70 [(.var 0)])) .skip))))))

def dmStep6 : Stmt :=
  .set 6 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 6))
    (.const (.int ⟨32, true⟩ 1))))

theorem dm_loop3_ast : Gen.tobj_bn_divmod_loop3 =
    .loop (.ite (.bin .ge (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 0))) dmBody .brk) dmStep6 := rfl

/-- Loop invariant of the division with `T` bits left. -/
def DmInv (mm : Mem) (qb rb ab bb : Nat) (blkA blkB : Block) (VA VB : Nat) (T : Nat) (s : State) : Prop :=
  s.locals 0 = some (.ptr qb 0) ∧ s.locals 1 = some (.ptr rb 0) ∧ s.locals 2 = some (.ptr ab 0) ∧
  s.locals 3 = some (.ptr bb 0) ∧ s.locals 6 = some (.int ⟨32, true⟩ (bcIdx T)) ∧ s.ro = false ∧
  s.mem ab = some blkA ∧ s.mem bb = some blkB ∧
  (∃ b, s.mem qb = some b ∧ BnRep b (VA / 2 ^ T / VB)) ∧
  (∃ b, s.mem 1004 = some b ∧ BnRep b (VA / 2 ^ T % VB)) ∧
  ∀ x, x ≠ qb → x ≠ 1004 → s.mem x = mm x

theorem bnSign_ge0_iff (a b : Nat) : (bnSign a b ≥ 0) ↔ ¬ a < b := by
  unfold bnSign; split
  · simp_all
  · split <;> simp_all

/-- One iteration of the division loop body. -/
theorem dm_iter (mm : Mem) (qb rb ab bb : Nat) (blkA blkB : Block) (LA : Nat → Nat) (na VB : Nat)
    (hlA : 260 ≤ blkA.length) (hLA : BnCells blkA LA 64) (hLAb : ∀ x, x < 64 → LA x < bnB)
    (hna : na ≤ 64) (hB : BnRep blkB VB) (hVB1 : 1 ≤ VB) (hVB : VB < bnB ^ 63)
    (hVA : bnValF LA na < bnB ^ 64)
    (hqr : qb ≠ rb) (hqa : qb ≠ ab) (hqb : qb ≠ bb) (hq4 : qb ≠ 1004) (ha4 : ab ≠ 1004)
    (hb4 : bb ≠ 1004) (hab : ab ≠ bb)
    (k : Nat) (hk : k + 1 ≤ 32 * na) (s : State)
    (hinv : DmInv mm qb rb ab bb blkA blkB (bnValF LA na) VB (k + 1) s) :
    ∃ s', ExS Gen.prog s dmBody .normal s' ∧
      (DmInv mm qb rb ab bb blkA blkB (bnValF LA na) VB k
        { s' with locals := s'.locals.upd 6 (.int ⟨32, true⟩ (bcIdx k)) }) ∧
      s'.locals 6 = s.locals 6 := by
  obtain ⟨l0, l1, l2, l3, l6, hro, hmA, hmB, ⟨bq, hmq, hrq⟩, ⟨br, hmr, hrr⟩, hfr⟩ := hinv
  set VA := bnValF LA na with hVAdef
  set P1 := VA / 2 ^ (k + 1) with hP1
  set bit := (VA / 2 ^ k) % 2 with hbit
  have hbit1 : bit ≤ 1 := by omega
  have hPk : VA / 2 ^ k = 2 * P1 + bit := by
    rw [hP1, pow_succ, ← Nat.div_div_eq_div_mul]; omega
  have hP1le : P1 ≤ VA := Nat.div_le_self _ _
  have hPkle : VA / 2 ^ k ≤ VA := Nat.div_le_self _ _
  have hB64 : bnB ^ 63 * 2 ≤ bnB ^ 64 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by decide)
  -- 1-2. the bit
  have l6' : s.locals 6 = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using l6
  have hbitE := bit_eval s ab blkA LA na k 6 l2 hmA hlA hLA hLAb hna (by omega) l6'
  let s1 : State := { s with locals := s.locals.upd 7 (.int ⟨32, true⟩ bit) }
  have hS1 : ExS Gen.prog s (.set 7 (.cast ⟨32, true⟩ (dmBit 6))) .normal s1 :=
    ExS.set (EvE.cast hbitE (cast_i32_u32_small bit (by omega)))
  have l7 : s1.locals 7 = some (.int ⟨32, true⟩ bit) := by simp [s1, Locals.upd]
  let s2 : State := { s1 with locals := s1.locals.upd 8 (.int ⟨32, false⟩ bit) }
  have hS2 : ExS Gen.prog s1 (.set 8 (.cast ⟨32, false⟩ (.var 7))) .normal s2 :=
    ExS.set (EvE.cast (EvE.var l7) (cast_u32_i32_const bit (by omega)))
  have hloc2 : ∀ i, i ≠ 7 → i ≠ 8 → s2.locals i = s.locals i := by
    intro i h7 h8; simp [s2, s1, Locals.upd, h7, h8]
  -- 3. rem = 2 rem + bit
  have hfitR : 2 * (P1 % VB) + bit < bnB ^ 64 := by
    have := Nat.mod_lt P1 (show 0 < VB by omega); omega
  obtain ⟨t3, hR, ⟨br3, hmr3, hrr3⟩, hloc3, hro3, _, hfr3⟩ :=
    db_full (.const (.ptr 1004 0)) 9 10 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s2 1004 br (P1 % VB) bit (Or.inl rfl) (EvE.const _) hro (by simpa [s2, s1] using hmr) hrr hbit1
      (by simp [s2, Locals.upd]) hfitR
  obtain ⟨t2a, hR1, hR2⟩ := dm_seq_inv hR
  -- 4. trim(rem)
  obtain ⟨st, htr, ⟨br4, hmr4, hrr4⟩, hfrt⟩ := tobj_bn_trim_rep t3.mem 1004 br3 _ hmr3 hrr3
  have hC4 : ExS Gen.prog t3 (.call none 61 [(.const (.ptr 1004 0))]) .normal { t3 with mem := st.mem } :=
    bn_call_void (EvArgs.cons (EvE.const _) EvArgs.nil) rfl rfl (by simpa [hro3] using htr)
  let t4 : State := { t3 with mem := st.mem }
  have hfr4 : ∀ x, x ≠ 1004 → t4.mem x = s.mem x := by
    intro x hx; show st.mem x = _; rw [hfrt x hx, hfr3 x hx]
  -- 5. q = 2 q
  let t5 : State := { t4 with locals := t4.locals.upd 11 (.int ⟨32, false⟩ 0) }
  have hS5 : ExS Gen.prog t4 (.set 11 (.const (.int ⟨32, false⟩ 0))) .normal t5 := ExS.set (EvE.const _)
  have hloc5 : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → t5.locals i = s.locals i := by
    intro i h7 h8 h9 h10 h11
    simp only [t5, t4, Locals.upd, h11, if_false]
    rw [hloc3 i h9 h10 h8, hloc2 i h7 h8]
  have l0t5 : t5.locals 0 = some (.ptr qb 0) := by rw [hloc5 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l0
  have hmq5 : t5.mem qb = some bq := by show t4.mem qb = _; rw [hfr4 qb hq4]; exact hmq
  have hfitQ : 2 * (P1 / VB) + 0 < bnB ^ 64 := by
    have : 2 * (P1 / VB) ≤ 2 * P1 := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    omega
  obtain ⟨t6, hQ, ⟨bq6, hmq6, hrq6⟩, hloc6, hro6, _, hfr6⟩ :=
    db_full (.var 0) 12 13 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      t5 qb bq (P1 / VB) 0 (Or.inr ⟨0, rfl, by decide, by decide, by decide⟩) (EvE.var l0t5) hro3
      hmq5 hrq (by decide) (by simp [t5, Locals.upd]) hfitQ
  have hloc6' : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 13 →
      t6.locals i = s.locals i := by
    intro i h7 h8 h9 h10 h11 h12 h13; rw [hloc6 i h12 h13 h11, hloc5 i h7 h8 h9 h10 h11]
  have hfr6' : ∀ x, x ≠ qb → x ≠ 1004 → t6.mem x = s.mem x := by
    intro x h1 h2; rw [hfr6 x h1]; exact hfr4 x h2
  have hmr6 : t6.mem 1004 = some br4 := by
    rw [hfr6 1004 (Ne.symm hq4)]; show st.mem 1004 = _; exact hmr4
  have hmB6 : t6.mem bb = some blkB := by rw [hfr6' bb (Ne.symm hqb) hb4, hmB]
  have l3t6 : t6.locals 3 = some (.ptr bb 0) := by
    rw [hloc6' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l3
  have l0t6 : t6.locals 0 = some (.ptr qb 0) := by
    rw [hloc6' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l0
  -- 6. if (cmp(rem, b) >= 0) { sub(rem, b); add1(q); }
  set R2 := 2 * (P1 % VB) + bit with hR2def
  obtain ⟨sc, hrc⟩ := tobj_bn_cmp_rep t6.mem true 1004 bb br4 blkB R2 VB hmr6 hmB6 hrr4 hB
  have hcmpE : EvE Gen.prog t6 (.call 68 [(.const (.ptr 1004 0)), (.var 3)]) (bnSignVal (bnSign R2 VB)) :=
    EvE.call (f := 68) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l3t6) EvArgs.nil)) rfl rfl hrc
  have hge := EvE.bin (p := Gen.prog) hcmpE (EvE.const (.int ⟨32, true⟩ 0))
    (bnSignVal_ge0 _ (bnSign_cases R2 VB))
  have hstep := dm_step P1 bit VB hbit1 hVB1
  have hdef : ∀ t : State, t.locals 6 = s.locals 6 → t.locals 0 = s.locals 0 → t.locals 1 = s.locals 1 →
      t.locals 2 = s.locals 2 → t.locals 3 = s.locals 3 → t.ro = false →
      (∀ x, x ≠ qb → x ≠ 1004 → t.mem x = s.mem x) →
      (∃ b, t.mem qb = some b ∧ BnRep b (VA / 2 ^ k / VB)) →
      (∃ b, t.mem 1004 = some b ∧ BnRep b (VA / 2 ^ k % VB)) →
      DmInv mm qb rb ab bb blkA blkB VA VB k { t with locals := t.locals.upd 6 (.int ⟨32, true⟩ (bcIdx k)) } := by
    intro t h6 h0 h1 h2 h3 hrot hft hq hr
    refine ⟨?_, ?_, ?_, ?_, by simp [Locals.upd], hrot, ?_, ?_, hq, hr, ?_⟩
    · simp [Locals.upd]; rw [h0]; exact l0
    · simp [Locals.upd]; rw [h1]; exact l1
    · simp [Locals.upd]; rw [h2]; exact l2
    · simp [Locals.upd]; rw [h3]; exact l3
    · show t.mem ab = _; rw [hft ab (Ne.symm hqa) ha4]; exact hmA
    · show t.mem bb = _; rw [hft bb (Ne.symm hqb) hb4]; exact hmB
    · intro x h1' h2'; show t.mem x = _; rw [hft x h1' h2']; exact hfr x h1' h2'
  have hprefix : ∀ T o t', ExS Gen.prog t6 T o t' →
      ExS Gen.prog s (.seq (.set 7 (.cast ⟨32, true⟩ (dmBit 6)))
        (.seq (.set 8 (.cast ⟨32, false⟩ (.var 7)))
          (.seq (.seq (.set 9 (.const (.int ⟨32, true⟩ 0))) (.loop (dbBody (.const (.ptr 1004 0)) 9 10 8) (dbStep 9)))
            (.seq (dbAppend (.const (.ptr 1004 0)) 8)
              (.seq (.call none 61 [(.const (.ptr 1004 0))])
                (.seq (.seq (.set 11 (.const (.int ⟨32, false⟩ 0)))
                    (.seq (.seq (.set 12 (.const (.int ⟨32, true⟩ 0))) (.loop (dbBody (.var 0) 12 13 11) (dbStep 12)))
                      (dbAppend (.var 0) 11))) T)))))) o t' := by
    intro T o t' hT
    exact ExS.seq hS1 (ExS.seq hS2 (ExS.seq hR1 (ExS.seq hR2 (ExS.seq hC4
      (ExS.seq (ExS.seq hS5 hQ) hT)))))
  have hl6eq : ∀ t : State, t.locals = t6.locals → t.locals 6 = s.locals 6 := by
    intro t h; rw [h]
    exact hloc6' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlx : ∀ i, i ≤ 3 → t6.locals i = s.locals i := by
    intro i hi
    exact hloc6' i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases hlt : R2 < VB
  · -- no subtraction
    rw [show decide (bnSign R2 VB ≥ 0) = false from by
      simp [(bnSign_ge0_iff R2 VB)]; exact hlt] at hge
    obtain ⟨hmod, hdiv⟩ := hstep.2 hlt
    refine ⟨t6, hprefix _ _ _ (ExS.ite hge (bc := false) (truthy_boolVal false) ExS.skip), ?_, hl6eq t6 rfl⟩
    refine hdef t6 (hl6eq t6 rfl) (hlx 0 (by omega)) (hlx 1 (by omega)) (hlx 2 (by omega))
      (hlx 3 (by omega)) hro6 hfr6' ⟨bq6, hmq6, ?_⟩ ⟨br4, hmr6, ?_⟩
    · rw [hPk, hdiv]; simpa using hrq6
    · rw [hPk, hmod]; exact hrr4
  · rw [show decide (bnSign R2 VB ≥ 0) = true from by
      simp [(bnSign_ge0_iff R2 VB)]; omega] at hge
    obtain ⟨hmod, hdiv⟩ := hstep.1 (by omega)
    obtain ⟨tS, hrS, ⟨brS, hmrS, hrrS⟩, hfrS⟩ :=
      tobj_bn_sub_rep t6.mem 1004 bb br4 blkB R2 VB (Ne.symm hb4) hmr6 hmB6 hrr4 hB (by omega)
    have hCS : ExS Gen.prog t6 (.call none 69 [(.const (.ptr 1004 0)), (.var 3)]) .normal
        { t6 with mem := tS.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l3t6) EvArgs.nil)) rfl rfl
        (by simpa [hro6] using hrS)
    let t7 : State := { t6 with mem := tS.mem }
    have hmq7 : t7.mem qb = some bq6 := by show tS.mem qb = _; rw [hfrS qb hq4]; exact hmq6
    have hfitA : 2 * (P1 / VB) + 1 < bnB ^ 64 := by
      have : 2 * (P1 / VB) + 1 ≤ VA / 2 ^ k := by
        rw [hPk, ← hdiv]; exact Nat.div_le_self _ _
      omega
    obtain ⟨tA, oA, hrA, hoA, ⟨bqA, hmqA, hrqA⟩, hfrA⟩ :=
      tobj_bn_add1_rep t7.mem qb bq6 _ hmq7 (by simpa using hrq6) (by simpa using hfitA)
    have l0t7 : t7.locals 0 = some (.ptr qb 0) := l0t6
    have hro7 : t7.ro = false := hro6
    have hCA : ExS Gen.prog t7 (.call none 70 [(.var 0)]) .normal { t7 with mem := tA.mem } :=
      bn_call_void_or (EvArgs.cons (EvE.var l0t7) EvArgs.nil) rfl rfl (by rw [hro7]; exact hrA) hoA
    let t8 : State := { t7 with mem := tA.mem }
    refine ⟨t8, hprefix _ _ _ (ExS.ite hge (bc := true) (truthy_boolVal true) (ExS.seq hCS hCA)), ?_,
      hl6eq t8 rfl⟩
    refine hdef t8 (hl6eq t8 rfl) (hlx 0 (by omega)) (hlx 1 (by omega)) (hlx 2 (by omega))
      (hlx 3 (by omega)) hro6 ?_ ⟨bqA, hmqA, ?_⟩ ⟨brS, ?_, ?_⟩
    · intro x h1 h2
      show tA.mem x = _; rw [hfrA x h1]; show tS.mem x = _; rw [hfrS x h2]; exact hfr6' x h1 h2
    · rw [hPk, hdiv]; simpa using hrqA
    · show tA.mem 1004 = _; rw [hfrA 1004 (Ne.symm hq4)]; exact hmrS
    · rw [hPk, hmod]; exact hrrS

theorem i32_mul32_val (n : Nat) (hn : n ≤ 64) :
    evalBin .mul (some ⟨32, true⟩) (.int ⟨32, true⟩ n) (.int ⟨32, true⟩ 32) =
      .ok (.int ⟨32, true⟩ (32 * n)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
    IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind,
    show ¬ 2147483648 ≤ n from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2
  omega

/-- **`tobj_bn_divmod` refines restoring division**: `q = a / b`, `r = a % b`. -/
theorem tobj_bn_divmod_rep (mm : Mem) (qb rb ab bb : Nat) (blkQ blkR blkA blkB blk4 : Block)
    (VA VB : Nat)
    (hd : qb ≠ rb ∧ qb ≠ ab ∧ qb ≠ bb ∧ qb ≠ 1004 ∧ rb ≠ ab ∧ rb ≠ bb ∧ rb ≠ 1004 ∧
      ab ≠ bb ∧ ab ≠ 1004 ∧ bb ≠ 1004)
    (hmQ : mm qb = some blkQ) (hmR : mm rb = some blkR) (hmA : mm ab = some blkA)
    (hmB : mm bb = some blkB) (hm4 : mm 1004 = some blk4)
    (hlQ : 260 ≤ blkQ.length) (hlR : 260 ≤ blkR.length) (hl4 : 260 ≤ blk4.length)
    (hA : BnRep blkA VA) (hB : BnRep blkB VB) (hVB1 : 1 ≤ VB) (hVB : VB < bnB ^ 63) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_divmod.params [.ptr qb 0, .ptr rb 0, .ptr ab 0, .ptr bb 0], mm, false⟩
      Gen.tobj_bn_divmod.body o s' ∧ (o = .normal ∨ o = .ret none) ∧
      (∃ b, s'.mem qb = some b ∧ BnRep b (VA / VB)) ∧
      (∃ b, s'.mem rb = some b ∧ BnRep b (VA % VB)) ∧
      (∀ x, x ≠ qb → x ≠ rb → x ≠ 1004 → s'.mem x = mm x) := by
  obtain ⟨hqr, hqa, hqb, hq4, hra, hrb, hr4, hab, ha4, hb4⟩ := hd
  have hA' := hA
  obtain ⟨hlA, LA, na, hLA, hLAb, hnA, hNA, hna, hvA⟩ := hA'
  let s0 : State := ⟨frameLocals Gen.tobj_bn_divmod.params [.ptr qb 0, .ptr rb 0, .ptr ab 0, .ptr bb 0], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr qb 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_divmod, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr rb 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_divmod, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_divmod, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3 : s0.locals 3 = some (.ptr bb 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_divmod, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- zero(rem), zero(q)
  obtain ⟨z1, hz1, ⟨b41, hm41, hr41⟩, hfz1⟩ := tobj_bn_zero_rep mm 1004 blk4 hm4 hl4
  have hZ1 : ExS Gen.prog s0 (.call none 60 [(.const (.ptr 1004 0))]) .normal { s0 with mem := z1.mem } :=
    bn_call_void (EvArgs.cons (EvE.const _) EvArgs.nil) rfl rfl hz1
  let s1 : State := { s0 with mem := z1.mem }
  have hmQ1 : s1.mem qb = some blkQ := by show z1.mem qb = _; rw [hfz1 qb hq4]; exact hmQ
  obtain ⟨z2, hz2, ⟨bq2, hmq2, hrq2⟩, hfz2⟩ := tobj_bn_zero_rep s1.mem qb blkQ hmQ1 hlQ
  have hZ2 : ExS Gen.prog s1 (.call none 60 [(.var 0)]) .normal { s1 with mem := z2.mem } :=
    bn_call_void (EvArgs.cons (EvE.var l0) EvArgs.nil) rfl rfl hz2
  let s2 : State := { s1 with mem := z2.mem }
  have hfr2 : ∀ x, x ≠ qb → x ≠ 1004 → s2.mem x = mm x := by
    intro x h1 h2; show z2.mem x = _; rw [hfz2 x h1]; show z1.mem x = _; exact hfz1 x h2
  have hmA2 : s2.mem ab = some blkA := by rw [hfr2 ab (Ne.symm hqa) ha4]; exact hmA
  have hmB2 : s2.mem bb = some blkB := by rw [hfr2 bb (Ne.symm hqb) hb4]; exact hmB
  have hmR2 : s2.mem rb = some blkR := by rw [hfr2 rb (Ne.symm hqr) hr4]; exact hmR
  have hm42 : s2.mem 1004 = some b41 := by show z2.mem 1004 = _; rw [hfz2 1004 (Ne.symm hq4)]; exact hm41
  -- cmp(a, b) < 0
  obtain ⟨sc, hrc⟩ := tobj_bn_cmp_rep s2.mem true ab bb blkA blkB VA VB hmA2 hmB2 hA hB
  have hcmpE : EvE Gen.prog s2 (.call 68 [(.var 2), (.var 3)]) (bnSignVal (bnSign VA VB)) :=
    EvE.call (f := 68) (EvArgs.cons (EvE.var l2) (EvArgs.cons (EvE.var l3) EvArgs.nil)) rfl rfl hrc
  have hlt := EvE.bin (p := Gen.prog) hcmpE (EvE.const (.int ⟨32, true⟩ 0))
    (bnSignVal_lt0 _ (bnSign_cases VA VB))
  have hbody : Gen.tobj_bn_divmod.body =
      .seq (.call none 60 [(.const (.ptr 1004 0))]) (.seq (.call none 60 [(.var 0)])
        (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.call 68 [(.var 2), (.var 3)]) (.const (.int ⟨32, true⟩ 0)))
            (.seq (.call none 62 [(.var 1), (.var 2)]) (.ret none)) .skip)
          (.seq (.set 5 (.bin .sub (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩)
              (.load (.int ⟨32, true⟩) (.field (.var 2) 256)) (.const (.int ⟨32, true⟩ 32)))
              (.const (.int ⟨32, true⟩ 1))))
            (.seq (.loop dmL0 .skip)
              (.seq (.seq (.set 6 (.var 5))
                  (.loop (.ite (.bin .ge (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 0))) dmBody .brk)
                    dmStep6))
                (.seq (.call none 61 [(.var 0)]) (.call none 62 [(.var 1), (.const (.ptr 1004 0))]))))))) := rfl
  rw [hbody]
  by_cases hlt0 : VA < VB
  · rw [show decide (bnSign VA VB < 0) = true from by
      simp [bnSign, hlt0]] at hlt
    obtain ⟨sC, hrC, ⟨bR', hmR', hrR'⟩, hfrC⟩ := tobj_bn_copy_rep s2.mem rb ab blkR blkA VA hra hmR2 hmA2 hlR hA
    have hC : ExS Gen.prog s2 (.call none 62 [(.var 1), (.var 2)]) .normal { s2 with mem := sC.mem } :=
      bn_call_void (EvArgs.cons (EvE.var l1) (EvArgs.cons (EvE.var l2) EvArgs.nil)) rfl rfl hrC
    refine ⟨{ s2 with mem := sC.mem }, .ret none, ExS.seq hZ1 (ExS.seq hZ2 (ExS.seq_ret
      (ExS.ite hlt (bc := true) (truthy_boolVal true) (ExS.seq hC ExS.ret_none)))), Or.inr rfl,
      ⟨bq2, ?_, ?_⟩, ⟨bR', hmR', by rw [Nat.mod_eq_of_lt hlt0]; exact hrR'⟩, ?_⟩
    · show sC.mem qb = _; rw [hfrC qb hqr]; exact hmq2
    · rw [Nat.div_eq_of_lt hlt0]; exact hrq2
    · intro x h1 h2 h3; show sC.mem x = _; rw [hfrC x h2]; exact hfr2 x h1 h3
  rw [show decide (bnSign VA VB < 0) = false from by
    simp [bnSign, hlt0]; split <;> simp] at hlt
  have hIte : ExS Gen.prog s2 (.ite (.bin .lt (some ⟨32, true⟩) (.call 68 [(.var 2), (.var 3)])
      (.const (.int ⟨32, true⟩ 0))) (.seq (.call none 62 [(.var 1), (.var 2)]) (.ret none)) .skip) .normal s2 :=
    ExS.ite hlt (bc := false) (truthy_boolVal false) ExS.skip
  -- topA = a->n * 32 - 1
  have hnE : EvE Gen.prog s2 (.load (.int ⟨32, true⟩) (.field (.var 2) 256)) (.int ⟨32, true⟩ na) :=
    EvE.load (fa_at s2 (.var 2) ab 256 blkA (EvE.var l2) hmA2 (by omega))
      (load_i32_at s2.mem ab 256 blkA na hmA2 (by omega) hnA (by omega))
  have hmul := EvE.bin (p := Gen.prog) hnE (EvE.const (.int ⟨32, true⟩ 32)) (i32_mul32_val na hna)
  have hsub := EvE.bin (p := Gen.prog) hmul (EvE.const (.int ⟨32, true⟩ 1))
    (i32_dec_idx_gen (32 * na + 1) (by omega) (by omega))
  simp only [Nat.add_sub_cancel] at hsub
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨32, true⟩ (bcIdx (32 * na))) }
  have hS3 : ExS Gen.prog s2 (.set 5 (.bin .sub (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩)
      (.load (.int ⟨32, true⟩) (.field (.var 2) 256)) (.const (.int ⟨32, true⟩ 32)))
      (.const (.int ⟨32, true⟩ 1)))) .normal s3 := ExS.set hsub
  have hVAlt : VA < bnB ^ na := by rw [← hvA]; exact bnValF_lt LA na (fun x hx => hLAb x (by omega))
  have hzero : VA / 2 ^ (32 * na) = 0 := by
    apply Nat.div_eq_of_lt; rw [pow_mul]; exact hVAlt
  obtain ⟨s4, T', hL0, hT', hT0, l54, hm4', hro4, hlo4⟩ :=
    dm_loop0 ab blkA LA na hLA hLAb hna hlA (32 * na) s3 (le_refl _) (by rw [hvA]; exact hzero)
      (by simpa [s3, Locals.upd] using l2) hmA2 (by simp [s3, Locals.upd])
  rw [hvA] at hT0
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int ⟨32, true⟩ (bcIdx T')) }
  have hS5 : ExS Gen.prog s4 (.set 6 (.var 5)) .normal s5 := ExS.set (EvE.var l54)
  have hlo5 : ∀ i, i ≤ 3 → s5.locals i = s0.locals i := by
    intro i hi
    simp only [s5, Locals.upd, show i ≠ 6 from by omega, if_false]
    rw [hlo4 i (by omega)]
    show (s2.locals.upd 5 _) i = _
    simp only [Locals.upd, show i ≠ 5 from by omega, if_false]
    rfl
  have hinv0 : DmInv mm qb rb ab bb blkA blkB VA VB T' s5 := by
    refine ⟨by rw [hlo5 0 (by omega)]; exact l0, by rw [hlo5 1 (by omega)]; exact l1,
      by rw [hlo5 2 (by omega)]; exact l2, by rw [hlo5 3 (by omega)]; exact l3,
      by simp [s5, Locals.upd], hro4, ?_, ?_, ⟨bq2, ?_, by rw [hT0, Nat.zero_div]; exact hrq2⟩,
      ⟨b41, ?_, by rw [hT0, Nat.zero_mod]; exact hr41⟩, ?_⟩
    · show s4.mem ab = _; rw [hm4']; exact hmA2
    · show s4.mem bb = _; rw [hm4']; exact hmB2
    · show s4.mem qb = _; rw [hm4']; exact hmq2
    · show s4.mem 1004 = _; rw [hm4']; exact hm42
    · intro x h1 h2; show s4.mem x = _; rw [hm4']; exact hfr2 x h1 h2
  obtain ⟨sF, hL3, hF⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (body := .ite (.bin .ge (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 0))) dmBody .brk)
    (step := dmStep6)
    (P := fun k s => k ≤ T' ∧ DmInv mm qb rb ab bb blkA blkB VA VB k s)
    (Q := DmInv mm qb rb ab bb blkA blkB VA VB 0) (n := T') (s := s5) ⟨le_refl _, hinv0⟩
    (by
      intro k s ⟨hk, hs⟩
      have l6 := hs.2.2.2.2.1
      have hge := EvE.bin (p := Gen.prog) (EvE.var l6) (EvE.const (.int ⟨32, true⟩ 0))
        (bcIdx_ge0 (k + 1) (by omega))
      rw [show decide (k + 1 ≠ 0) = true from by simp] at hge
      obtain ⟨s', hb, hinv', h6⟩ := dm_iter mm qb rb ab bb blkA blkB LA na VB hlA hLA hLAb hna hB hVB1 hVB
        (by rw [hvA]; exact hVAlt.trans_le (Nat.pow_le_pow_right (by decide) hna))
        hqr hqa hqb hq4 ha4 hb4 hab k (by omega) s (by rw [hvA]; exact hs)
      rw [hvA] at hinv'
      refine ⟨s', _, ExS.ite hge (bc := true) (truthy_boolVal true) hb, ?_, by omega, hinv'⟩
      unfold dmStep6
      exact ExS.set (bcIdx_dec_eval s' 6 k (by omega) (by rw [h6]; exact l6)))
    (by
      intro s hs
      have l6 := hs.2.2.2.2.2.1
      have hge := EvE.bin (p := Gen.prog) (EvE.var l6) (EvE.const (.int ⟨32, true⟩ 0))
        (bcIdx_ge0 0 (by omega))
      simp only [ne_eq, not_true_eq_false, decide_false] at hge
      exact ⟨s, ExS.ite hge (bc := false) (truthy_boolVal false) ExS.brk, hs.2⟩)
  obtain ⟨lF0, lF1, _, _, _, hroF, _, _, ⟨bqF, hmqF, hrqF⟩, ⟨brF, hmrF, hrrF⟩, hfrF⟩ := hF
  simp only [pow_zero, Nat.div_one, Nat.mod_one] at hrqF hrrF
  -- trim(q); copy(r, rem)
  obtain ⟨sT, hrT, ⟨bqT, hmqT, hrqT⟩, hfrT⟩ := tobj_bn_trim_rep sF.mem qb bqF _ hmqF hrqF
  have hT : ExS Gen.prog sF (.call none 61 [(.var 0)]) .normal { sF with mem := sT.mem } :=
    bn_call_void (EvArgs.cons (EvE.var lF0) EvArgs.nil) rfl rfl (by rw [hroF]; exact hrT)
  let s6 : State := { sF with mem := sT.mem }
  have hmR6 : s6.mem rb = some blkR := by
    show sT.mem rb = _; rw [hfrT rb (Ne.symm hqr), hfrF rb (Ne.symm hqr) hr4]; exact hmR
  have hm46 : s6.mem 1004 = some brF := by show sT.mem 1004 = _; rw [hfrT 1004 (Ne.symm hq4)]; exact hmrF
  obtain ⟨sC, hrC, ⟨bR', hmR', hrR'⟩, hfrC⟩ :=
    tobj_bn_copy_rep s6.mem rb 1004 blkR brF _ hr4 hmR6 hm46 hlR hrrF
  have hro6 : s6.ro = false := hroF
  have hC : ExS Gen.prog s6 (.call none 62 [(.var 1), (.const (.ptr 1004 0))]) .normal
      { s6 with mem := sC.mem } :=
    bn_call_void (EvArgs.cons (EvE.var lF1) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl
      (by rw [hro6]; exact hrC)
  refine ⟨{ s6 with mem := sC.mem }, .normal, ExS.seq hZ1 (ExS.seq hZ2 (ExS.seq hIte (ExS.seq hS3
    (ExS.seq hL0 (ExS.seq (ExS.seq hS5 hL3) (ExS.seq hT hC)))))), Or.inl rfl,
    ⟨bqT, ?_, hrqT⟩, ⟨bR', hmR', hrR'⟩, ?_⟩
  · show sC.mem qb = _; rw [hfrC qb hqr]; exact hmqT
  · intro x h1 h2 h3
    show sC.mem x = _; rw [hfrC x h2]; show sT.mem x = _; rw [hfrT x h1]; exact hfrF x h1 h3

end Obj.C.Proofs
