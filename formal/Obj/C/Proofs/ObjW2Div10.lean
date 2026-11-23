import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Byte
import Obj.C.Proofs.ObjFmtUint
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### In-place division by ten (the inner loop of `tobj_w2_emit`)

```
rem = 0;
for (i = t.n - 1; i >= 0; i--) { cur = (rem << 32) | t.d[i]; t.d[i] = cur / 10; rem = cur % 10; }
```
Long division from the top limb. `hiV L n x` is the value of the limbs at and
above `x`. Once the limbs `≥ k` are processed, `rem = hiV k % 10`. -/

def hiV (L : Nat → Nat) (n x : Nat) : Nat := bnValF (fun j => L (x + j)) (n - x)

theorem hiV_top (L : Nat → Nat) (n : Nat) : hiV L n n = 0 := by simp [hiV, bnValF]

theorem hiV_step (L : Nat → Nat) (n x : Nat) (hx : x < n) :
    hiV L n x = L x + bnB * hiV L n (x + 1) := by
  unfold hiV
  obtain ⟨t, ht⟩ : ∃ t, n - x = 1 + t := ⟨n - x - 1, by omega⟩
  have hf : (fun i => (fun j => L (x + j)) (1 + i)) = (fun j => L (x + 1 + j)) :=
    funext fun j => by simp only; congr 1; omega
  rw [ht, bnValF_split _ 1 t, show n - (x + 1) = t from by omega, hf]
  simp [bnValF]

theorem hiV_zero (L : Nat → Nat) (n : Nat) : hiV L n 0 = bnValF L n := by
  simp [hiV]

def dvQ (L : Nat → Nat) (n x : Nat) : Nat := ((hiV L n (x + 1) % 10) * bnB + L x) / 10

def dvCells (L : Nat → Nat) (n k : Nat) (x : Nat) : Nat :=
  if k ≤ x ∧ x < n then dvQ L n x else L x

theorem dvQ_lt (L : Nat → Nat) (n x : Nat) (hL : L x < bnB) : dvQ L n x < bnB := by
  unfold dvQ
  have : hiV L n (x + 1) % 10 < 10 := Nat.mod_lt _ (by norm_num)
  apply (Nat.div_lt_iff_lt_mul (by norm_num)).mpr
  nlinarith

theorem dv_rem_step (L : Nat → Nat) (n x : Nat) (hx : x < n) :
    ((hiV L n (x + 1) % 10) * bnB + L x) % 10 = hiV L n x % 10 := by
  rw [hiV_step L n x hx, Nat.add_comm, Nat.add_mod, Nat.mul_comm, Nat.mul_mod, Nat.mod_mod,
    ← Nat.mul_mod, ← Nat.add_mod]

theorem dv_value (L : Nat → Nat) (n : Nat) : ∀ m k, n - k = m → k ≤ n →
    bnValF (fun j => dvCells L n k (k + j)) (n - k) = hiV L n k / 10 := by
  intro m
  induction m with
  | zero =>
    intro k hm hk
    have : k = n := by omega
    subst this
    simp [bnValF, hiV_top]
  | succ m ih =>
    intro k hm hk
    have hkn : k < n := by omega
    rw [hm]
    have hcon : ∀ j, dvCells L n k (k + 1 + j) = dvCells L n (k + 1) (k + 1 + j) := by
      intro j; simp only [dvCells]
      by_cases h : k + 1 + j < n
      · simp [h, show k ≤ k + 1 + j from by omega]
      · simp [h]
    have hsplit := bnValF_split (fun j => dvCells L n k (k + j)) 1 m
    rw [Nat.add_comm 1 m] at hsplit
    rw [hsplit]
    have h1 : bnValF (fun i => (fun j => dvCells L n k (k + j)) (1 + i)) m =
        bnValF (fun j => dvCells L n (k + 1) (k + 1 + j)) (n - (k + 1)) := by
      rw [show n - (k + 1) = m from by omega]
      apply bnValF_congr; intro i _
      simp only; rw [show k + (1 + i) = k + 1 + i from by omega, hcon]
    rw [h1, ih (k + 1) (by omega) (by omega)]
    have hc0 : dvCells L n k (k + 0) = dvQ L n k := by simp [dvCells, hkn]
    simp only [bnValF, pow_one, Nat.zero_add, hc0]
    -- (L k + B*H)/10 = ((H%10)*B + L k)/10 + B*(H/10)
    rw [hiV_step L n k hkn]
    unfold dvQ
    set H := hiV L n (k + 1)
    have hH := Nat.div_add_mod H 10
    have e : L k + bnB * H = ((H % 10) * bnB + L k) + 10 * (bnB * (H / 10)) := by
      conv_lhs => rw [← hH]
      ring
    rw [e, Nat.add_mul_div_left _ _ (by norm_num)]
    ring

theorem dvCells_bound (L : Nat → Nat) (n k : Nat) (hL : ∀ x, x < 64 → L x < bnB) :
    ∀ x, x < 64 → dvCells L n k x < bnB := by
  intro x hx
  unfold dvCells; split
  · exact dvQ_lt L n x (hL x hx)
  · exact hL x hx

/-! #### u64 helpers -/

theorem u64_shl32_val (r : Nat) (hr : r < 4294967296) :
    evalBin .shl (some ⟨64, false⟩) (.int ⟨64, false⟩ r) (.int ⟨32, true⟩ 32) =
      .ok (.int ⟨64, false⟩ (r * 4294967296)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind, guard]
  omega

theorem cat_or (r l : Nat) (hl : l < 4294967296) : r * 4294967296 ||| l = r * 4294967296 + l := by
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 32) hl r
  rw [Nat.shiftLeft_eq] at this
  simpa using this.symm

/-! #### The loop -/

def dvBody : Stmt :=
  .ite (.bin .ge (some ⟨32, true⟩) (.var 10) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 11 (.bin .bor (some ⟨64, false⟩) (.bin .shl (some ⟨64, false⟩) (.var 9) (.const (.int ⟨32, true⟩ 32)))
        (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.index (.field (.const (.ptr 1008 0)) 0) (.var 10) 4)))))
      (.seq (.store (.int ⟨32, false⟩) (.index (.field (.const (.ptr 1008 0)) 0) (.var 10) 4)
          (.cast ⟨32, false⟩ (.bin .div (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))))
        (.set 9 (.bin .mod (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10)))))))
    .brk

def dvStep : Stmt :=
  .set 10 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 10)) (.const (.int ⟨32, true⟩ 1))))

theorem w2_loop0_ast : Gen.tobj_w2_emit_loop0 = .loop dvBody dvStep := rfl

def DvInv (mm : Mem) (blk : Block) (L : Nat → Nat) (n : Nat) (s0 : State) (k : Nat) (s : State) : Prop :=
  k ≤ n ∧ s.locals 10 = some (.int ⟨32, true⟩ (bcIdx k)) ∧
  s.locals 9 = some (.int ⟨64, false⟩ (hiV L n k % 10)) ∧ s.ro = false ∧
  (∀ i, i ≠ 9 → i ≠ 10 → i ≠ 11 → s.locals i = s0.locals i) ∧
  (∃ b', s.mem 1008 = some b' ∧ b'.length = blk.length ∧ BnCells b' (dvCells L n k) 64 ∧ BnCount b' n) ∧
  ∀ x, x ≠ 1008 → s.mem x = mm x

theorem dv_loop (mm : Mem) (blk : Block) (L : Nat → Nat) (n : Nat) (hlen : 260 ≤ blk.length)
    (hn : n ≤ 64) (hLb : ∀ x, x < 64 → L x < bnB) (s0 s1 : State)
    (hinv : DvInv mm blk L n s0 n s1) :
    ∃ sf, ExS Gen.prog s1 (.loop dvBody dvStep) .normal sf ∧ DvInv mm blk L n s0 0 sf := by
  have hstep : ∀ k s, DvInv mm blk L n s0 (k + 1) s → ∃ t1 t2,
      ExS Gen.prog s dvBody .normal t1 ∧ ExS Gen.prog t1 dvStep .normal t2 ∧ DvInv mm blk L n s0 k t2 := by
    intro k s hs
    obtain ⟨hk, l10, l9, hro, hlo, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
    have hk64 : k < 64 := by omega
    have hkn : k < n := by omega
    have hbl' : 260 ≤ b'.length := by omega
    have l10' : s.locals 10 = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using l10
    have hge := EvE.bin (p := Gen.prog) (EvE.var l10) (EvE.const (.int ⟨32, true⟩ 0))
      (bcIdx_ge0 (k + 1) (by omega))
    rw [show decide (k + 1 ≠ 0) = true from by simp] at hge
    have hcellk : dvCells L n (k + 1) k = L k := by simp [dvCells]
    have hLk := hLb k hk64
    have hidx : ∀ t : State, t.mem 1008 = some b' → t.locals 10 = some (.int ⟨32, true⟩ k) →
        EvE Gen.prog t (.index (.field (.const (.ptr 1008 0)) 0) (.var 10) 4) (.ptr 1008 (4 * k)) :=
      fun t hm hl => bn_limb_index_p t _ 1008 b' k _ (EvE.const _) hm hbl' hk64 (EvE.var hl)
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.const (.ptr 1008 0)) 0) (.var 10) 4))
        (.int ⟨32, false⟩ (L k)) := by
      have := EvE.load (hidx s hmb l10') (load_u32_at s.mem 1008 (4 * k) b' (dvCells L n (k + 1) k) hmb
        (by omega) (hcells k hk64) (by rw [hcellk]; exact hLk))
      rwa [hcellk] at this
    set r := hiV L n (k + 1) % 10 with hr
    have hr10 : r < 10 := Nat.mod_lt _ (by norm_num)
    set cur := r * 4294967296 + L k with hcur
    have hcurlt : cur < 18446744073709551616 := by
      have : L k < 4294967296 := hLk
      omega
    have hcurE : EvE Gen.prog s (.bin .bor (some ⟨64, false⟩) (.bin .shl (some ⟨64, false⟩) (.var 9)
        (.const (.int ⟨32, true⟩ 32))) (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩)
          (.index (.field (.const (.ptr 1008 0)) 0) (.var 10) 4)))) (.int ⟨64, false⟩ cur) := by
      have := EvE.bin (p := Gen.prog) (EvE.bin (EvE.var l9) (EvE.const _) (u64_shl32_val r (by omega)))
        (EvE.cast hld (cast_u64_u32 (L k) hLk)) (u64_bor_val _ _)
      rwa [cat_or r (L k) hLk] at this
    let t1 : State := { s with locals := s.locals.upd 11 (.int ⟨64, false⟩ cur) }
    have l11 : t1.locals 11 = some (.int ⟨64, false⟩ cur) := by simp [t1, Locals.upd]
    have l10t1 : t1.locals 10 = some (.int ⟨32, true⟩ k) := by simpa [t1, Locals.upd] using l10'
    have hq : cur / 10 = dvQ L n k := rfl
    have hqlt : dvQ L n k < bnB := dvQ_lt L n k hLk
    have hten : EvE Gen.prog t1 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))) (.int ⟨64, false⟩ 10) :=
      EvE.cast (EvE.const _) cast_u64_u32_const10
    have hqE : EvE Gen.prog t1 (.cast ⟨32, false⟩ (.bin .div (some ⟨64, false⟩) (.var 11)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))) (.int ⟨32, false⟩ (dvQ L n k)) := by
      have := EvE.cast (EvE.bin (p := Gen.prog) (EvE.var l11) hten (u64_div_val cur 10 (by norm_num) hcurlt (by norm_num)))
        (cast_u32_u64 (cur / 10))
      rwa [hq, Nat.mod_eq_of_lt (show dvQ L n k < 4294967296 from hqlt)] at this
    have hst := store_int t1.mem 1008 (4 * k) b' hmb ⟨32, false⟩ (dvQ L n k) (by simp [IntTy.bytes]; omega)
    let b2 := splice b' (4 * k) (encodeLE 4 (dvQ L n k))
    let t2 : State := { t1 with mem := t1.mem.upd 1008 b2 }
    have hS2 : ExS Gen.prog t1 (.store (.int ⟨32, false⟩) (.index (.field (.const (.ptr 1008 0)) 0) (.var 10) 4)
        (.cast ⟨32, false⟩ (.bin .div (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))))
        .normal t2 := ExS.store (hidx t1 hmb l10t1) hqE hro (by simpa [IntTy.bytes] using hst)
    have hmE : EvE Gen.prog t2 (.bin .mod (some ⟨64, false⟩) (.var 11) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 10))))
        (.int ⟨64, false⟩ (hiV L n k % 10)) := by
      have l11t2 : t2.locals 11 = some (.int ⟨64, false⟩ cur) := l11
      have := EvE.bin (p := Gen.prog) (EvE.var l11t2) (EvE.cast (EvE.const _) cast_u64_u32_const10)
        (u64_mod_val cur 10 (by norm_num))
      rwa [show cur % 10 = hiV L n k % 10 from dv_rem_step L n k hkn] at this
    let t3 : State := { t2 with locals := t2.locals.upd 9 (.int ⟨64, false⟩ (hiV L n k % 10)) }
    have hbody : ExS Gen.prog s dvBody .normal t3 := by
      unfold dvBody
      exact ExS.ite hge (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hcurE) (ExS.seq hS2 (ExS.set hmE)))
    have l10t3 : t3.locals 10 = some (.int ⟨32, true⟩ (bcIdx (k + 1))) := by
      simpa [t3, t2, t1, Locals.upd] using l10
    let t4 : State := { t3 with locals := t3.locals.upd 10 (.int ⟨32, true⟩ (bcIdx k)) }
    have hst4 : ExS Gen.prog t3 dvStep .normal t4 := by
      unfold dvStep; exact ExS.set (bcIdx_dec_eval t3 10 k (by omega) l10t3)
    refine ⟨t3, t4, hbody, hst4, by omega, by simp [t4, Locals.upd], by simp [t4, t3, Locals.upd], hro,
      ?_, ⟨b2, (Mem.upd_same _ _ _ : (t1.mem.upd 1008 b2) 1008 = some b2), ?_, ?_, ?_⟩, ?_⟩
    · intro i h9 h10 h11
      simp only [t4, t3, t2, t1, Locals.upd, h9, h10, h11, if_false]
      exact hlo i h9 h10 h11
    · show (splice b' (4 * k) (encodeLE 4 (dvQ L n k))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro x hx
      show bnLimbBytes (splice b' (4 * k) (encodeLE 4 (dvQ L n k))) x = _
      by_cases hxk : x = k
      · subst hxk
        rw [bnLimb_write_same b' x _ (by omega)]
        simp [dvCells, hkn]
      · rw [bnLimb_write_other b' k x _ (by omega) hxk, hcells x hx]
        simp only [dvCells]
        by_cases h1 : k + 1 ≤ x ∧ x < n
        · rw [if_pos h1, if_pos ⟨by omega, h1.2⟩]
        · rw [if_neg h1, if_neg (by omega)]
    · show ((splice b' (4 * k) (encodeLE 4 (dvQ L n k))).drop 256).take 4 = _
      rw [bnCount_write_limb b' k _ hk64 hbl']; exact hcnt
    · intro x hx
      show (t1.mem.upd 1008 b2) x = _
      rw [Mem.upd_ne _ _ hx]; exact hrest x hx
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := DvInv mm blk L n s0)
    (Q := DvInv mm blk L n s0 0) (n := n) (s := s1) hinv hstep (by
      intro s hs
      have hge := EvE.bin (p := Gen.prog) (EvE.var hs.2.1) (EvE.const (.int ⟨32, true⟩ 0))
        (bcIdx_ge0 0 (by omega))
      simp only [ne_eq, not_true_eq_false, decide_false] at hge
      exact ⟨s, by unfold dvBody; exact ExS.ite hge (bc := false) (truthy_boolVal false) ExS.brk, hs⟩)

end Obj.C.Proofs
