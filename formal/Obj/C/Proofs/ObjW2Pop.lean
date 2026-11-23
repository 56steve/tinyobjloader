import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Div10
import Obj.C.Proofs.ObjBnIsZero
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### The digit-pop loop of `tobj_w2_emit`

```
while (!tobj_bn_is_zero(&t) && nd < 18) { t /= 10 (rem); ds[nd] = rem; nd += 1; }
```
`t` is the static block 1008 and `ds` the local byte array 10004. Starting
from `t = D`, the loop runs `nDig D` times (the decimal length of `D`) and
leaves `ds[i] = (D / 10^i) % 10`. -/

def nDig (d : Nat) : Nat := if d = 0 then 0 else nDig (d / 10) + 1
termination_by d
decreasing_by omega

theorem nDig_zero : nDig 0 = 0 := by rw [nDig]; simp

theorem nDig_pos (d : Nat) (h : d ≠ 0) : nDig d = nDig (d / 10) + 1 := by
  rw [nDig]; simp [h]

theorem div_pow_succ' (d j : Nat) : d / 10 ^ (j + 1) = d / 10 / 10 ^ j := by
  rw [pow_succ', Nat.div_div_eq_div_mul]

theorem nDig_div : ∀ d, d / 10 ^ nDig d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : d = 0
    · subst h; simp
    · rw [nDig_pos d h, div_pow_succ']
      exact ih (d / 10) (by omega)

theorem nDig_ne : ∀ d j, j < nDig d → d / 10 ^ j ≠ 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hj
    by_cases h : d = 0
    · subst h; simp [nDig_zero] at hj
    · rw [nDig_pos d h] at hj
      cases j with
      | zero => simpa using h
      | succ j' => rw [div_pow_succ']; exact ih (d / 10) (by omega) j' (by omega)

theorem nDig_le : ∀ k d, d < 10 ^ k → nDig d ≤ k := by
  intro k
  induction k with
  | zero => intro d hd; have : d = 0 := by simpa using hd
            subst this; simp [nDig_zero]
  | succ k ih =>
    intro d hd
    by_cases h : d = 0
    · subst h; simp [nDig_zero]
    · rw [nDig_pos d h]
      have := ih (d / 10) (by rw [pow_succ] at hd; omega)
      omega

/-- A normalized bignum is zero iff `n = 1 ∧ d[0] = 0`. -/
theorem bnRep_isZero (blk : Block) (V : Nat) (h : BnRep blk V) :
    ∃ n d0, (blk.drop 256).take 4 = encodeLE 4 n ∧ (blk.drop 0).take 4 = encodeLE 4 d0 ∧
      n < 2147483648 ∧ d0 < 4294967296 ∧ bnIsZero n d0 = decide (V = 0) := by
  obtain ⟨hl, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := h
  refine ⟨n, L 0, hcnt, by simpa [bnLimbBytes] using hL 0 (by norm_num), by omega,
    hLb 0 (by norm_num), ?_⟩
  unfold bnIsZero
  by_cases h1 : n = 1
  · subst h1
    have : V = L 0 := by rw [← hv]; simp [bnValF]
    simp [this]
  · have h2 : 2 ≤ n := by have := hN.1; omega
    have := bnNorm_lower L n hN h2
    have : 0 < bnB ^ (n - 1) := pow_pos (by decide) _
    simp [h1]; omega

theorem cast_u8_u64 (r : Nat) (hr : r < 256) :
    evalCast ⟨8, false⟩ (.int ⟨64, false⟩ r) = .ok (.int ⟨8, false⟩ r) := by
  simp [evalCast, IntTy.modulus]; omega

theorem idx_byte_i32 (s : State) (b : Nat) (blk : Block) (j : Nat) (ie : Expr)
    (hm : s.mem b = some blk) (hj : j ≤ blk.length) (hj2 : j < 2147483648)
    (hie : EvE Gen.prog s ie (.int ⟨32, true⟩ j)) :
    EvE Gen.prog s (.index (.const (.ptr b 0)) ie 1) (.ptr b j) := by
  refine EvE.index (EvE.const _) hie ?_
  have htoInt : IntTy.toInt ⟨32, true⟩ j = (j : Int) := by simp [IntTy.toInt]; omega
  simp only [ite_true]
  rw [htoInt]
  simp only [ptrAdd, hm]
  rw [if_pos ⟨by omega, by push_cast; omega⟩]
  congr 2; omega

def popBody : Stmt :=
  .ite (.land (.un .lnot ⟨32, true⟩ (.call 64 [(.const (.ptr 1008 0))]))
      (.bin .lt (some ⟨32, true⟩) (.var 5) (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 17))
        (.const (.int ⟨32, true⟩ 1)))))
    (.seq (.set 9 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
      (.seq (.seq (.set 10 (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1008 0)) 256))
          (.const (.int ⟨32, true⟩ 1)))) (.loop dvBody dvStep))
        (.seq (.call none 61 [(.const (.ptr 1008 0))])
          (.seq (.store (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) (.var 5) 1) (.cast ⟨8, false⟩ (.var 9)))
            (.set 5 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5))
              (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))))))))
    .brk

theorem w2_loop1_ast : Gen.tobj_w2_emit_loop1 = .loop popBody .skip := rfl

/-- `ds[i]` holds digit `i` (least significant first). -/
def DsLow (db : Block) (D j : Nat) : Prop := ∀ i, i < j → db[i]? = some ((D / 10 ^ i % 10).toUInt8)

def PopInv (mm : Mem) (D : Nat) (s0 : State) (k : Nat) (s : State) : Prop :=
  k ≤ nDig D ∧ s.locals 5 = some (.int ⟨32, true⟩ (nDig D - k)) ∧ s.ro = false ∧
  (∀ i, i ≠ 5 → i ≠ 9 → i ≠ 10 → i ≠ 11 → s.locals i = s0.locals i) ∧
  (∃ bt, s.mem 1008 = some bt ∧ BnRep bt (D / 10 ^ (nDig D - k))) ∧
  (∃ db, s.mem 10004 = some db ∧ 19 ≤ db.length ∧ DsLow db D (nDig D - k)) ∧
  ∀ x, x ≠ 1008 → x ≠ 10004 → s.mem x = mm x

theorem pop_loop (mm : Mem) (D : Nat) (hD : D < 10 ^ 17) (s0 s1 : State)
    (hinv : PopInv mm D s0 (nDig D) s1) :
    ∃ sf, ExS Gen.prog s1 (.loop popBody .skip) .normal sf ∧ PopInv mm D s0 0 sf := by
  have hnd : nDig D ≤ 17 := nDig_le 17 D hD
  have hstep : ∀ k s, PopInv mm D s0 (k + 1) s → ∃ t1 t2,
      ExS Gen.prog s popBody .normal t1 ∧ ExS Gen.prog t1 .skip .normal t2 ∧ PopInv mm D s0 k t2 := by
    intro k s hs
    obtain ⟨hk, l5, hro, hlo, ⟨bt, hmt, hrt⟩, ⟨db, hmd, hdl, hds⟩, hfr⟩ := hs
    set j := nDig D - (k + 1) with hj
    have hjd : j < nDig D := by omega
    set V := D / 10 ^ j with hV
    have hV0 : V ≠ 0 := nDig_ne D j hjd
    -- loop test
    obtain ⟨nz, d0, hzn, hzd, hzn32, hzd32, hz⟩ := bnRep_isZero bt V hrt
    have hzE : EvE Gen.prog s (.call 64 [(.const (.ptr 1008 0))]) (boolVal (bnIsZero nz d0)) :=
      EvE.call (f := 64) (EvArgs.cons (EvE.const _) EvArgs.nil) rfl rfl
        (tobj_bn_is_zero_refines s.mem 1008 nz d0 bt true hmt hrt.1 (by omega) hzn32 hzd32 hzn hzd)
    rw [hz, show decide (V = 0) = false from by simpa using hV0] at hzE
    have hnot := lnot_bool_eval s false _ hzE
    have h18 := EvE.bin (p := Gen.prog) (EvE.const (s := s) (.int ⟨32, true⟩ 17))
      (EvE.const (.int ⟨32, true⟩ 1)) (i32_add1_val 17 (by norm_num))
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l5) h18 (i32_lt_val j (17 + 1) (by omega) (by norm_num))
    rw [show decide (j < 17 + 1) = true from by simp; omega] at hlt
    have hland := EvE.land_true hnot (by simp [truthy, boolVal]) hlt (truthy_boolVal true)
    -- rem = 0; i = t.n - 1
    obtain ⟨hlt0, L, n, hL, hLb, hcnt, hN, hn64, hv⟩ := hrt
    let s1 : State := { s with locals := s.locals.upd 9 (.int ⟨64, false⟩ 0) }
    have hS1 : ExS Gen.prog s (.set 9 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal s1 :=
      ExS.set (EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by norm_num)))
    have hnE : EvE Gen.prog s1 (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1008 0)) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s1 _ 1008 256 bt (EvE.const _) hmt (by omega))
        (load_i32_at s1.mem 1008 256 bt n hmt (by omega) hcnt (by omega))
    have hsubE := EvE.bin (p := Gen.prog) hnE (EvE.const (.int ⟨32, true⟩ 1))
      (i32_dec_idx_gen (n + 1) (by omega) (by omega))
    simp only [Nat.add_sub_cancel] at hsubE
    let s2 : State := { s1 with locals := s1.locals.upd 10 (.int ⟨32, true⟩ (bcIdx n)) }
    have hS2 : ExS Gen.prog s1 (.set 10 (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩)
        (.field (.const (.ptr 1008 0)) 256)) (.const (.int ⟨32, true⟩ 1)))) .normal s2 := ExS.set hsubE
    have hdv0 : DvInv s.mem bt L n s2 n s2 := by
      refine ⟨le_refl _, by simp [s2, Locals.upd], ?_, hro, fun _ _ _ _ => rfl,
        ⟨bt, hmt, rfl, ?_, hcnt⟩, fun _ _ => rfl⟩
      · simp [s2, s1, Locals.upd, hiV_top]
      · intro x hx; rw [hL x hx]; simp only [dvCells]; rw [if_neg (by omega)]
    obtain ⟨s3, hL0, hdv⟩ := dv_loop s.mem bt L n hlt0 hn64 hLb s2 s2 hdv0
    obtain ⟨_, l10_3, l9_3, hro3, hlo3, ⟨b3, hm3, hl3, hc3, hn3⟩, hfr3⟩ := hdv
    rw [hiV_zero, hv] at l9_3
    -- trim(t)
    obtain ⟨s4, htr, ⟨b4, hm4, hl4, hc4, hn4⟩, hfr4⟩ :=
      tobj_bn_trim_refines s3.mem 1008 b3 (dvCells L n 0) n hm3 (by omega) hc3
        (dvCells_bound L n 0 hLb) hn3 hN.1 hn64
    have hC4 : ExS Gen.prog s3 (.call none 61 [(.const (.ptr 1008 0))]) .normal { s3 with mem := s4.mem } :=
      bn_call_void (EvArgs.cons (EvE.const _) EvArgs.nil) rfl rfl (by rw [hro3]; exact htr)
    let t4 : State := { s3 with mem := s4.mem }
    have hrep4 : BnRep b4 (D / 10 ^ (j + 1)) := by
      refine ⟨by omega, _, _, hc4, dvCells_bound L n 0 hLb, hn4, bnTrim_norm _ _ hN.1,
        le_trans (bnTrimLen_le _ _) hn64, ?_⟩
      rw [bnTrim_value]
      have := dv_value L n n 0 (by omega) (by omega)
      simp only [Nat.zero_add, Nat.sub_zero] at this
      rw [this, hiV_zero, hv, div_pow_succ', hV, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
        Nat.mul_comm]
    -- ds[nd] = rem
    have hmd4 : t4.mem 10004 = some db := by
      show s4.mem 10004 = _; rw [hfr4 10004 (by decide), hfr3 10004 (by decide)]; exact hmd
    have l5_4 : t4.locals 5 = some (.int ⟨32, true⟩ j) := by
      show s3.locals 5 = _; rw [hlo3 5 (by decide) (by decide) (by decide)]; simpa [s2, s1, Locals.upd] using l5
    have l9_4 : t4.locals 9 = some (.int ⟨64, false⟩ (V % 10)) := l9_3
    have hr10 : V % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have hidx := idx_byte_i32 t4 10004 db j _ hmd4 (by omega) (by omega) (EvE.var l5_4)
    have hst := store_int t4.mem 10004 j db hmd4 ⟨8, false⟩ (V % 10) (by simp [IntTy.bytes]; omega)
    let db5 := splice db j (encodeLE 1 (V % 10))
    let t5 : State := { t4 with mem := t4.mem.upd 10004 db5 }
    have hS5 : ExS Gen.prog t4 (.store (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) (.var 5) 1)
        (.cast ⟨8, false⟩ (.var 9))) .normal t5 :=
      ExS.store hidx (EvE.cast (EvE.var l9_4) (cast_u8_u64 _ (by omega))) hro3 (by simpa [IntTy.bytes] using hst)
    have hinc : EvE Gen.prog t5 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5))
        (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))) (.int ⟨32, true⟩ (j + 1)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var (s := t5) l5_4) (bnCast_i32_i32 j (by omega)))
        (EvE.cast (EvE.const _) (bnCast_i32_i32 1 (by norm_num))) (i32_add1_val j (by omega)))
        (bnCast_i32_i32 (j + 1) (by omega))
    let t6 : State := { t5 with locals := t5.locals.upd 5 (.int ⟨32, true⟩ (j + 1)) }
    have hbody : ExS Gen.prog s popBody .normal t6 := by
      unfold popBody
      exact ExS.ite hland (bc := true) (truthy_boolVal true)
        (ExS.seq hS1 (ExS.seq (ExS.seq hS2 hL0) (ExS.seq hC4 (ExS.seq hS5 (ExS.set hinc)))))
    have e : nDig D - k = j + 1 := by omega
    refine ⟨t6, t6, hbody, ExS.skip, by omega, by simp [t6, Locals.upd, e], hro3, ?_, ⟨b4, ?_, ?_⟩,
      ⟨db5, (Mem.upd_same _ _ _ : (t4.mem.upd 10004 db5) 10004 = some db5), ?_, ?_⟩, ?_⟩
    · intro i h5 h9 h10 h11
      simp only [t6, t5, t4, Locals.upd, h5, if_false]
      rw [hlo3 i h9 h10 h11]; simp [s2, s1, Locals.upd, h9, h10]; exact hlo i h5 h9 h10 h11
    · show (t4.mem.upd 10004 db5) 1008 = _; rw [Mem.upd_ne _ _ (by decide)]; exact hm4
    · rw [e]; exact hrep4
    · show 19 ≤ (splice db j (encodeLE 1 (V % 10))).length
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hdl
    · rw [e]; intro i hi
      show (splice db j (encodeLE 1 (V % 10)))[i]? = _
      rw [splice_getElem? _ _ _ (by rw [encodeLE_length]; omega)]
      by_cases hij : i < j
      · rw [if_pos hij]; exact hds i hij
      · rw [if_neg hij, if_pos (by rw [encodeLE_length]; omega)]
        have : i = j := by omega
        subst this
        simp [encodeLE, hV, Nat.mod_eq_of_lt (show D / 10 ^ j % 10 < 256 by omega)]
    · intro x h1 h2
      show (t4.mem.upd 10004 db5) x = _
      rw [Mem.upd_ne _ _ h2]; show s4.mem x = _; rw [hfr4 x h1, hfr3 x h1]; exact hfr x h1 h2
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := PopInv mm D s0) (Q := PopInv mm D s0 0)
    (n := nDig D) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hk, l5, hro, hlo, ⟨bt, hmt, hrt⟩, hdb, hfr⟩ := hs
      have hV0 : D / 10 ^ (nDig D - 0) = 0 := by simpa using nDig_div D
      obtain ⟨nz, d0, hzn, hzd, hzn32, hzd32, hz⟩ := bnRep_isZero bt _ hrt
      have hzE : EvE Gen.prog s (.call 64 [(.const (.ptr 1008 0))]) (boolVal (bnIsZero nz d0)) :=
        EvE.call (f := 64) (EvArgs.cons (EvE.const _) EvArgs.nil) rfl rfl
          (tobj_bn_is_zero_refines s.mem 1008 nz d0 bt true hmt hrt.1 (by omega) hzn32 hzd32 hzn hzd)
      rw [hz, show decide (D / 10 ^ (nDig D - 0) = 0) = true from by simpa using hV0] at hzE
      have hnot := lnot_bool_eval s true _ hzE
      have hland := EvE.land_false (b := .bin .lt (some ⟨32, true⟩) (.var 5) (.bin .add (some ⟨32, true⟩)
        (.const (.int ⟨32, true⟩ 17)) (.const (.int ⟨32, true⟩ 1)))) hnot (by simp [truthy, boolVal])
      exact ⟨s, by unfold popBody; exact ExS.ite hland (bc := false) (truthy_boolVal false) ExS.brk,
        ⟨hk, l5, hro, hlo, ⟨bt, hmt, hrt⟩, hdb, hfr⟩⟩)

end Obj.C.Proofs
