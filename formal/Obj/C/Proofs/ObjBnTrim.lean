import Obj.C.Proofs.ObjBnCopy
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_trim` (fid 61)

```
while (a->n > 1 && a->d[a->n - 1] == 0u) a->n--;
```
`bnTrimLen L n` is the pure count after trimming limbs `L` from count `n`: the
translated loop leaves the limbs alone and writes exactly that count. -/

/-- Pure trimmed count: drop zero top limbs, never below one. -/
def bnTrimLen (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => if L (k + 1) = 0 then bnTrimLen L (k + 1) else k + 2

theorem bnTrimLen_le (L : Nat → Nat) : ∀ n, bnTrimLen L n ≤ n
  | 0 => Nat.le_refl _
  | 1 => Nat.le_refl _
  | k + 2 => by
    simp only [bnTrimLen]
    split
    · have := bnTrimLen_le L (k + 1); omega
    · omega

theorem bnTrimLen_pos (L : Nat → Nat) : ∀ n, 1 ≤ n → 1 ≤ bnTrimLen L n
  | 0 => by intro h; omega
  | 1 => by intro _; simp [bnTrimLen]
  | k + 2 => by
    intro _
    simp only [bnTrimLen]
    split
    · exact bnTrimLen_pos L (k + 1) (by omega)
    · omega

/-- Every limb between the trimmed count and the original count is zero. -/
theorem bnTrimLen_zero_between (L : Nat → Nat) : ∀ n i, bnTrimLen L n ≤ i → i < n → L i = 0
  | 0 => by intro i _ h; omega
  | 1 => by intro i h1 h2; simp [bnTrimLen] at h1; omega
  | k + 2 => by
    intro i h1 h2
    simp only [bnTrimLen] at h1
    split at h1
    · rename_i hz
      by_cases hik : i = k + 1
      · subst hik; exact hz
      · exact bnTrimLen_zero_between L (k + 1) i h1 (by omega)
    · omega

/-- The trimmed count stops at one or at a nonzero top limb. -/
theorem bnTrimLen_stop (L : Nat → Nat) : ∀ n, 1 ≤ n →
    bnTrimLen L n = 1 ∨ (2 ≤ bnTrimLen L n ∧ L (bnTrimLen L n - 1) ≠ 0)
  | 0 => by intro h; omega
  | 1 => by intro _; left; rfl
  | k + 2 => by
    intro _
    simp only [bnTrimLen]
    split
    · exact bnTrimLen_stop L (k + 1) (by omega)
    · rename_i hz; right; exact ⟨by omega, by simpa using hz⟩

theorem i32_gt_val (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    evalBin .gt (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ c) =
      .ok (boolVal (decide (a > c))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]
  have ha' : ¬ 2147483648 ≤ a := by omega
  have hc' : ¬ 2147483648 ≤ c := by omega
  simp only [ha', hc', if_false]
  simp

/-- `&a->d[e]` for an `int` index expression `e` evaluating in range. -/
theorem bn_limb_index_e (s : State) (v ab : Nat) (blk : Block) (i : Nat) (ie : Expr)
    (hv : s.locals v = some (.ptr ab 0)) (hm : s.mem ab = some blk)
    (hlen : 260 ≤ blk.length) (hi : i < 64) (hie : EvE Gen.prog s ie (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.index (.field (.var v) 0) ie 4) (.ptr ab (4 * i)) := by
  have hf : EvE Gen.prog s (.field (.var v) 0) (.ptr ab 0) :=
    fa_at s (.var v) ab 0 blk (EvE.var hv) hm (by omega)
  refine EvE.index hf hie ?_
  have htoInt : IntTy.toInt ⟨32, true⟩ i = (i : Int) := by
    simp [IntTy.toInt]; omega
  simp only [ite_true]
  rw [htoInt]
  simp only [ptrAdd, hm]
  have h1 : (0 : Int) ≤ ((0 : Nat) : Int) + (i : Int) * ((4 : Nat) : Int) := by omega
  have h2 : ((0 : Nat) : Int) + (i : Int) * ((4 : Nat) : Int) ≤ (blk.length : Int) := by omega
  rw [if_pos ⟨h1, h2⟩]
  congr 2
  omega

def btGuard : Expr :=
  .land (.bin .gt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
      (.const (.int ⟨32, true⟩ 1)))
    (.bin .eq (some ⟨32, false⟩)
      (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
        (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
          (.const (.int ⟨32, true⟩ 1))) 4))
      (.const (.int ⟨32, false⟩ 0)))

def btDec : Stmt :=
  .store (.int ⟨32, true⟩) (.field (.var 0) 256)
    (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
      (.const (.int ⟨32, true⟩ 1))))

theorem bt_loop_ast : Gen.tobj_bn_trim_loop0 = .loop (.ite btGuard btDec .brk) .skip := rfl

/-- Loop invariant: `k` decrements remain before the trimmed count `T`. -/
def BtInv (m : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (T n : Nat) (k : Nat)
    (s : State) : Prop :=
  T + k ≤ n ∧ s.locals 0 = some (.ptr ab 0) ∧ s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧ BnCells b' L 64 ∧ BnCount b' (T + k)) ∧
  ∀ x, x ≠ ab → s.mem x = m x

/-- **`tobj_bn_trim` writes the trimmed count.** For limbs `L` (each a `u32`)
    and a count `1 ≤ n ≤ 64`, the translated loop terminates with the count cell
    holding `bnTrimLen L n`, the limbs and block length unchanged, and every other
    block untouched. -/
theorem tobj_bn_trim_refines (m : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (n : Nat)
    (hm : m ab = some blk) (hlen : 260 ≤ blk.length)
    (hL : BnCells blk L 64) (hLb : ∀ i, i < 64 → L i < 4294967296)
    (hcnt : BnCount blk n) (hn1 : 1 ≤ n) (hn64 : n ≤ 64) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_trim.params [.ptr ab 0], m, false⟩
      Gen.tobj_bn_trim.body .normal s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧
        BnCells b' L 64 ∧ BnCount b' (bnTrimLen L n)) ∧
      (∀ x, x ≠ ab → s'.mem x = m x) := by
  have hTle : bnTrimLen L n ≤ n := bnTrimLen_le L n
  have hT1 : 1 ≤ bnTrimLen L n := bnTrimLen_pos L n hn1
  let s0 : State := ⟨frameLocals Gen.tobj_bn_trim.params [.ptr ab 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_trim, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hinv : BtInv m ab blk L (bnTrimLen L n) n (n - bnTrimLen L n) s0 := by
    have e : bnTrimLen L n + (n - bnTrimLen L n) = n := by omega
    refine ⟨by omega, l0, rfl, ⟨blk, hm, rfl, hL, ?_⟩, fun _ _ => rfl⟩
    rw [e]; exact hcnt
  have hcount_eval : ∀ (s : State) (b' : Block) (c : Nat), s.locals 0 = some (.ptr ab 0) →
      s.mem ab = some b' → 260 ≤ b'.length → BnCount b' c → c < 2147483648 →
      EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ c) := by
    intro s b' c hl0 hmb hbl hc hcb
    exact EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var hl0) hmb (by omega))
      (load_i32_at s.mem ab 256 b' c hmb (by omega) hc (by omega))
  have hstep : ∀ k s, BtInv m ab blk L (bnTrimLen L n) n (k + 1) s → ∃ s1 s2,
      ExS Gen.prog s (.ite btGuard btDec .brk) .normal s1 ∧
      ExS Gen.prog s1 .skip .normal s2 ∧ BtInv m ab blk L (bnTrimLen L n) n k s2 := by
    intro k s hs
    obtain ⟨hk, hl0, hro, ⟨b', hmb, hbl, hcells, hc⟩, hrest⟩ := hs
    have hbl' : 260 ≤ b'.length := by omega
    generalize hcdef : bnTrimLen L n + (k + 1) = c at hc
    have hc2 : 2 ≤ c := by omega
    have hcn : c ≤ n := by omega
    have hcE := hcount_eval s b' c hl0 hmb hbl' hc (by omega)
    have h1 : EvE Gen.prog s (.bin .gt (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))
        (boolVal true) := by
      have := EvE.bin hcE (EvE.const _) (i32_gt_val c 1 (by omega) (by omega))
      simpa [show c > 1 from by omega] using this
    have hsub : EvE Gen.prog s (.bin .sub (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))
        (.int ⟨32, true⟩ (c - 1)) :=
      EvE.bin hcE (EvE.const _) (i32_sub_val c 1 (by omega) (by omega) (by omega))
    have hidx := bn_limb_index_e s 0 ab b' (c - 1) _ hl0 hmb hbl' (by omega) hsub
    have hzero : L (c - 1) = 0 :=
      bnTrimLen_zero_between L n (c - 1) (by omega) (by omega)
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
        (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
          (.const (.int ⟨32, true⟩ 1))) 4)) (.int ⟨32, false⟩ (L (c - 1))) :=
      EvE.load hidx (load_u32_at s.mem ab (4 * (c - 1)) b' (L (c - 1)) hmb (by omega)
        (hcells (c - 1) (by omega)) (hLb (c - 1) (by omega)))
    have h2 : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
          (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
            (.const (.int ⟨32, true⟩ 1))) 4))
        (.const (.int ⟨32, false⟩ 0))) (boolVal true) := by
      have := EvE.bin hld (EvE.const _) (eq_u32 (L (c - 1)) 0)
      simpa [hzero] using this
    have hg : EvE Gen.prog s btGuard (boolVal true) := by
      unfold btGuard
      exact EvE.land_true h1 (truthy_boolVal true) h2 (truthy_boolVal true)
    have hval : EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
        (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (c - 1)) :=
      EvE.cast (EvE.bin (EvE.cast hcE (bnCast_i32_i32 c (by omega))) (EvE.const _)
        (i32_sub_val c 1 (by omega) (by omega) (by omega))) (bnCast_i32_i32 (c - 1) (by omega))
    have hst := store_int s.mem ab 256 b' hmb ⟨32, true⟩ (c - 1) (by simp [IntTy.bytes]; omega)
    let s1 : State := { s with mem := s.mem.upd ab (splice b' 256 (encodeLE 4 (c - 1))) }
    have hdec : ExS Gen.prog s btDec .normal s1 := by
      unfold btDec
      exact ExS.store (fa_at s (.var 0) ab 256 b' (EvE.var hl0) hmb (by omega)) hval hro
        (by simpa [IntTy.bytes] using hst)
    refine ⟨s1, s1, ExS.ite hg (bc := true) (truthy_boolVal true) hdec, ExS.skip, ?_⟩
    refine ⟨by omega, hl0, hro, ⟨splice b' 256 (encodeLE 4 (c - 1)), Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
    · rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro i hi
      rw [bnLimb_write_count b' i (c - 1) hi hbl']
      exact hcells i hi
    · have e : bnTrimLen L n + k = c - 1 := by omega
      rw [e]; exact bnCount_write_same b' (c - 1) hbl'
    · intro x hx
      show (s.mem.upd ab _) x = _
      rw [Mem.upd_ne _ _ hx]
      exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BtInv m ab blk L (bnTrimLen L n) n)
    (Q := BtInv m ab blk L (bnTrimLen L n) n 0) (n := n - bnTrimLen L n) (s := s0) hinv hstep (by
      intro s hs
      obtain ⟨hk, hl0, hro, ⟨b', hmb, hbl, hcells, hc⟩, hrest⟩ := hs
      have hbl' : 260 ≤ b'.length := by omega
      have hc0 : BnCount b' (bnTrimLen L n) := by simpa using hc
      have hcE := hcount_eval s b' (bnTrimLen L n) hl0 hmb hbl' hc0 (by omega)
      have hg : EvE Gen.prog s btGuard (boolVal false) := by
        unfold btGuard
        rcases bnTrimLen_stop L n hn1 with hT | ⟨hT2, hnz⟩
        · have h1 : EvE Gen.prog s (.bin .gt (some ⟨32, true⟩)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))
              (boolVal false) := by
            have := EvE.bin hcE (EvE.const _) (i32_gt_val (bnTrimLen L n) 1 (by omega) (by omega))
            simpa [hT] using this
          exact EvE.land_false h1 (truthy_boolVal false)
        · have h1 : EvE Gen.prog s (.bin .gt (some ⟨32, true⟩)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))
              (boolVal true) := by
            have := EvE.bin hcE (EvE.const _) (i32_gt_val (bnTrimLen L n) 1 (by omega) (by omega))
            simpa [show bnTrimLen L n > 1 from by omega] using this
          have hsub : EvE Gen.prog s (.bin .sub (some ⟨32, true⟩)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))
              (.int ⟨32, true⟩ (bnTrimLen L n - 1)) :=
            EvE.bin hcE (EvE.const _) (i32_sub_val _ 1 (by omega) (by omega) (by omega))
          have hidx := bn_limb_index_e s 0 ab b' (bnTrimLen L n - 1) _ hl0 hmb hbl' (by omega) hsub
          have hld := EvE.load hidx (load_u32_at s.mem ab (4 * (bnTrimLen L n - 1)) b'
            (L (bnTrimLen L n - 1)) hmb (by omega)
            (hcells (bnTrimLen L n - 1) (by omega)) (hLb (bnTrimLen L n - 1) (by omega)))
          have h2 := EvE.bin hld (EvE.const (v := .int ⟨32, false⟩ 0))
            (eq_u32 (L (bnTrimLen L n - 1)) 0)
          rw [show decide (L (bnTrimLen L n - 1) = 0) = false from by simpa using hnz] at h2
          exact EvE.land_true h1 (truthy_boolVal true) h2 (truthy_boolVal false)
      refine ⟨s, ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk, ?_⟩
      exact ⟨hk, hl0, hro, ⟨b', hmb, hbl, hcells, hc⟩, hrest⟩)
  obtain ⟨_, _, _, ⟨bf, hmf, hbfl, hcf, hcntf⟩, hrestf⟩ := hq
  refine ⟨sf, ?_, ⟨bf, hmf, hbfl, hcf, by simpa using hcntf⟩, hrestf⟩
  have hbody : Gen.tobj_bn_trim.body = .loop (.ite btGuard btDec .brk) .skip := rfl
  rw [hbody]
  exact hl

end Obj.C.Proofs
