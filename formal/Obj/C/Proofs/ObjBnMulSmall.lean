import Obj.C.Proofs.ObjBnSetU64
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_mul_small` (fid 65)

```
uint64_t carry = 0u;
for (int i = 0; i < a->n; i++) {
  uint64_t p = (uint64_t)a->d[i] * m + carry;
  a->d[i] = (uint32_t)(p & 0xFFFFFFFFu);
  carry = p >> 32;
}
while (carry != 0u) {
  if (a->n >= 64) return 0;
  a->d[a->n] = (uint32_t)(carry & 0xFFFFFFFFu);
  carry >>= 32;
  a->n++;
}
return 1;
```
`bmCarry L m i` is the carry entering limb `i`; it stays below `2^32`, so the
propagation loop runs at most once. -/

def bmCarry (L : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => (L i * m + bmCarry L m i) / 4294967296

theorem bmCarry_lt (L : Nat → Nat) (m : Nat) (hm : m < 4294967296)
    (hL : ∀ x, x < 64 → L x < 4294967296) : ∀ i, i ≤ 64 → bmCarry L m i < 4294967296
  | 0 => by intro _; simp [bmCarry]
  | i + 1 => by
    intro hi
    have ih := bmCarry_lt L m hm hL i (by omega)
    have hLi := hL i (by omega)
    simp only [bmCarry]
    have hprod : L i * m ≤ 4294967295 * 4294967295 :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

theorem bm_prod_lt (a m c : Nat) (ha : a < 4294967296) (hm : m < 4294967296)
    (hc : c < 4294967296) : a * m + c < 18446744073709551616 := by
  have : a * m ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Cells after the multiply loop has processed `i` limbs. -/
def bmCellsAt (L : Nat → Nat) (m i : Nat) (x : Nat) : Nat :=
  if x < i then (L x * m + bmCarry L m x) % 4294967296 else L x

theorem u64_add_val' (a c : Nat) (h : a + c < 18446744073709551616) :
    evalBin .add (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ c) =
      .ok (.int ⟨64, false⟩ (a + c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind]
  omega

def bmBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
    (.seq (.set 4 (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)))
        (.cast ⟨64, false⟩ (.var 1))) (.var 2)))
      (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)
          (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 4)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295))))))
        (.set 2 (.bin .shr (some ⟨64, false⟩) (.var 4) (.const (.int ⟨32, true⟩ 32)))))) .brk

def bmStep : Stmt :=
  .set 3 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
    (.const (.int ⟨32, true⟩ 1))))

theorem bm_loop0_ast : Gen.tobj_bn_mul_small_loop0 = .loop bmBody bmStep := rfl

/-- Invariant of the multiply loop: `k` limbs remain. -/
def BmInv (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (m n : Nat) (k : Nat)
    (s : State) : Prop :=
  k ≤ n ∧ s.locals 0 = some (.ptr ab 0) ∧ s.locals 1 = some (.int ⟨32, false⟩ m) ∧
  s.locals 2 = some (.int ⟨64, false⟩ (bmCarry L m (n - k))) ∧
  s.locals 3 = some (.int ⟨32, true⟩ (n - k)) ∧ s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧
    BnCells b' (bmCellsAt L m (n - k)) 64 ∧ BnCount b' n) ∧
  ∀ x, x ≠ ab → s.mem x = mm x

theorem bm_loop0 (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (m n : Nat)
    (hlen : 260 ≤ blk.length) (hm : m < 4294967296) (hn64 : n ≤ 64)
    (hLb : ∀ x, x < 64 → L x < 4294967296)
    (s1 : State) (hinv : BmInv mm ab blk L m n n s1) :
    ∃ sf, ExS Gen.prog s1 (.loop bmBody bmStep) .normal sf ∧ BmInv mm ab blk L m n 0 sf := by
  have hstep : ∀ k s, BmInv mm ab blk L m n (k + 1) s → ∃ s1 s2,
      ExS Gen.prog s bmBody .normal s1 ∧ ExS Gen.prog s1 bmStep .normal s2 ∧
      BmInv mm ab blk L m n k s2 := by
    intro k s hs
    obtain ⟨hk, l0, l1, l2, l3, hro, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
    generalize hid : n - (k + 1) = i at l2 l3 hcells
    have hi : i < n := by omega
    have hi64 : i < 64 := by omega
    have hbl' : 260 ≤ b'.length := by omega
    have hc := bmCarry_lt L m hm hLb i (by omega)
    have hLi := hLb i hi64
    have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hmb (by omega))
        (load_i32_at s.mem ab 256 b' n hmb (by omega) hcnt (by omega))
    have hg := EvE.bin (p := Gen.prog) (EvE.var l3) hnE (i32_lt_val i n (by omega) (by omega))
    rw [show decide (i < n) = true from by simpa using hi] at hg
    have hidx := bn_limb_index s 0 ab b' i l0 hmb hbl' hi64 3 l3
    have hcell_i : bmCellsAt L m i i = L i := by simp [bmCellsAt]
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4))
        (.int ⟨32, false⟩ (L i)) := by
      have := EvE.load hidx (load_u32_at s.mem ab (4 * i) b' (bmCellsAt L m i i) hmb (by omega)
        (hcells i hi64) (by rw [hcell_i]; exact hLi))
      rwa [hcell_i] at this
    have hprod : L i * m < 18446744073709551616 := by
      have := bm_prod_lt (L i) m 0 hLi hm (by omega); omega
    have hsum := bm_prod_lt (L i) m (bmCarry L m i) hLi hm hc
    let p := L i * m + bmCarry L m i
    have hpE : EvE Gen.prog s (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)))
        (.cast ⟨64, false⟩ (.var 1))) (.var 2)) (.int ⟨64, false⟩ p) :=
      EvE.bin (EvE.bin (EvE.cast hld (cast_u64_u32_const (L i) hLi))
        (EvE.cast (EvE.var l1) (cast_u64_u32_const m hm)) (u64_mul_val (L i) m hprod))
        (EvE.var l2) (u64_add_val' _ _ hsum)
    let s1 : State := { s with locals := s.locals.upd 4 (.int ⟨64, false⟩ p) }
    have hS1 : ExS Gen.prog s (.set 4 (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)))
        (.cast ⟨64, false⟩ (.var 1))) (.var 2))) .normal s1 := ExS.set hpE
    have l4s1 : s1.locals 4 = some (.int ⟨64, false⟩ p) := by simp [s1, Locals.upd]
    have l0s1 : s1.locals 0 = some (.ptr ab 0) := by simpa [s1, Locals.upd] using l0
    have l3s1 : s1.locals 3 = some (.int ⟨32, true⟩ i) := by simpa [s1, Locals.upd] using l3
    have hidx1 := bn_limb_index s1 0 ab b' i l0s1 hmb hbl' hi64 3 l3s1
    have hst := store_int s1.mem ab (4 * i) b' hmb ⟨32, false⟩ (p % 4294967296)
      (by simp [IntTy.bytes]; omega)
    let b2 := splice b' (4 * i) (encodeLE 4 (p % 4294967296))
    let s2 : State := { s1 with mem := s1.mem.upd ab b2 }
    have hS2 : ExS Gen.prog s1 (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)
        (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 4)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295)))))) .normal s2 :=
      ExS.store hidx1 (low32_eval s1 4 p l4s1) hro (by simpa [IntTy.bytes] using hst)
    have l4s2 : s2.locals 4 = some (.int ⟨64, false⟩ p) := l4s1
    let s3 : State := { s2 with locals := s2.locals.upd 2 (.int ⟨64, false⟩ (p / 2 ^ 32)) }
    have hS3 : ExS Gen.prog s2 (.set 2 (.bin .shr (some ⟨64, false⟩) (.var 4)
        (.const (.int ⟨32, true⟩ 32)))) .normal s3 :=
      ExS.set (EvE.bin (EvE.var l4s2) (EvE.const _) (evalBin_shr_u64_32 p hsum))
    have hbody : ExS Gen.prog s bmBody .normal s3 := by
      unfold bmBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true) (ExS.seq hS1 (ExS.seq hS2 hS3))
    have l3s3 : s3.locals 3 = some (.int ⟨32, true⟩ i) := by
      simpa [s3, s2, Locals.upd] using l3s1
    have hadd : EvE Gen.prog s3 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l3s3) (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    have hstepS : ExS Gen.prog s3 bmStep .normal
        { s3 with locals := s3.locals.upd 3 (.int ⟨32, true⟩ (i + 1)) } := by
      unfold bmStep
      exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    refine ⟨s3, _, hbody, hstepS, ?_⟩
    have e : n - k = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, hro, ⟨b2, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [s3, s2, s1, Locals.upd] using l0
    · simpa [s3, s2, s1, Locals.upd] using l1
    · simp only [s3, Locals.upd, e]
      simp [bmCarry, p]
    · simp [Locals.upd, e]
    · show (s1.mem.upd ab b2) ab = _
      exact Mem.upd_same _ _ _
    · show (splice b' (4 * i) (encodeLE 4 (p % 4294967296))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro x hx
      rw [e]
      show bnLimbBytes (splice b' (4 * i) (encodeLE 4 (p % 4294967296))) x = _
      by_cases hxi : x = i
      · subst hxi
        rw [bnLimb_write_same b' x _ (by omega)]
        simp [bmCellsAt, p]
      · rw [bnLimb_write_other b' i x _ (by omega) hxi, hcells x hx]
        simp only [bmCellsAt]
        by_cases hxl : x < i
        · simp [hxl, show x < i + 1 from by omega]
        · simp [hxl, show ¬ x < i + 1 from by omega]
    · show ((splice b' (4 * i) (encodeLE 4 (p % 4294967296))).drop 256).take 4 = _
      rw [bnCount_write_limb b' i _ hi64 hbl']; exact hcnt
    · intro x hx
      show (s1.mem.upd ab b2) x = _
      rw [Mem.upd_ne _ _ hx]; exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BmInv mm ab blk L m n) (Q := BmInv mm ab blk L m n 0) (n := n) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hk, l0, l1, l2, l3, hro, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
      have hbl' : 260 ≤ b'.length := by omega
      have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hmb (by omega))
          (load_i32_at s.mem ab 256 b' n hmb (by omega) hcnt (by omega))
      have hg := EvE.bin (p := Gen.prog) (EvE.var l3) hnE (i32_lt_val (n - 0) n (by omega) (by omega))
      rw [show decide (n - 0 < n) = false from by simp] at hg
      refine ⟨s, ?_, ⟨hk, l0, l1, l2, l3, hro, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩⟩
      unfold bmBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk)
  exact ⟨sf, hl, hq⟩

/-- Final limbs, count and return value of `tobj_bn_mul_small`. -/
def bmFinalCells (L : Nat → Nat) (m n : Nat) (x : Nat) : Nat :=
  if x = n ∧ bmCarry L m n ≠ 0 ∧ n < 64 then bmCarry L m n else bmCellsAt L m n x

def bmFinalCount (L : Nat → Nat) (m n : Nat) : Nat :=
  if bmCarry L m n ≠ 0 ∧ n < 64 then n + 1 else n

def bmRet (L : Nat → Nat) (m n : Nat) : Nat :=
  if bmCarry L m n ≠ 0 ∧ 64 ≤ n then 0 else 1

theorem i32_ge_val (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (boolVal (decide (a ≥ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ a from by omega, show ¬ 2147483648 ≤ b from by omega]

def bmL1Body : Stmt :=
  .ite (.bin .ne (some ⟨64, false⟩) (.var 2) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
    (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
          (.const (.int ⟨32, true⟩ 64))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
      (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
            (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) 4)
          (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 2)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295))))))
        (.seq (.set 2 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2))
            (.const (.int ⟨32, true⟩ 32)))))
          (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
            (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
              (.const (.int ⟨32, true⟩ 1)))))))) .brk

theorem bm_loop1_ast : Gen.tobj_bn_mul_small_loop1 = .loop bmL1Body .skip := rfl

/-- **`tobj_bn_mul_small` refines `bmFinalCells` / `bmFinalCount` / `bmRet`.**
    For limbs `L` (each a `u32`), count `n ≤ 64` and multiplier `m < 2^32`, the
    body returns `bmRet L m n` (0 only when the carry does not fit), leaving the
    block with limbs `bmFinalCells L m n` and count `bmFinalCount L m n`. -/
theorem tobj_bn_mul_small_refines (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat)
    (m n : Nat) (hmb : mm ab = some blk) (hlen : 260 ≤ blk.length)
    (hL : BnCells blk L 64) (hLb : ∀ x, x < 64 → L x < 4294967296)
    (hcnt : BnCount blk n) (hn64 : n ≤ 64) (hm : m < 4294967296) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_mul_small.params [.ptr ab 0, .int ⟨32, false⟩ m], mm, false⟩
      Gen.tobj_bn_mul_small.body (.ret (some (.int ⟨32, true⟩ (bmRet L m n)))) s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧
        BnCells b' (bmFinalCells L m n) 64 ∧ BnCount b' (bmFinalCount L m n)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  let s0 : State :=
    ⟨frameLocals Gen.tobj_bn_mul_small.params [.ptr ab 0, .int ⟨32, false⟩ m], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_mul_small, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, false⟩ m) := by
    simp [s0, frameLocals, Gen.tobj_bn_mul_small, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hS0 : ExS Gen.prog s0 (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))) .normal
      { s0 with locals := s0.locals.upd 2 (.int ⟨64, false⟩ 0) } :=
    ExS.set (EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨64, false⟩ 0) }
  have hS1 : ExS Gen.prog s1 (.set 3 (.const (.int ⟨32, true⟩ 0))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) } := ExS.set (EvE.const _)
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have hinv : BmInv mm ab blk L m n n s2 := by
    refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, rfl, ⟨blk, hmb, rfl, ?_, hcnt⟩, fun _ _ => rfl⟩
    · simpa [s2, s1, Locals.upd] using l0
    · simpa [s2, s1, Locals.upd] using l1
    · simp [s2, s1, Locals.upd, bmCarry]
    · simp [s2, Locals.upd]
    · intro x hx; simpa [bmCellsAt] using hL x hx
  obtain ⟨sl, hl0, hq⟩ := bm_loop0 mm ab blk L m n hlen hm hn64 hLb s2 hinv
  obtain ⟨_, l0l, _, l2l, _, hrol, ⟨bl, hml, hll, hcl, hnl⟩, hfrl⟩ := hq
  simp only [Nat.sub_zero] at l2l hcl
  have hbl : 260 ≤ bl.length := by omega
  have hc := bmCarry_lt L m hm hLb n hn64
  have hbody : Gen.tobj_bn_mul_small.body =
      .seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.seq (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) (.loop bmBody bmStep))
          (.seq (.loop bmL1Body .skip) (.ret (some (.const (.int ⟨32, true⟩ 1)))))) := rfl
  rw [hbody]
  have hzero : EvE Gen.prog sl (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
      (.int ⟨64, false⟩ 0) := EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
  have hne := EvE.bin (p := Gen.prog) (EvE.var l2l) hzero (u64_ne_val (bmCarry L m n) 0)
  by_cases hc0 : bmCarry L m n = 0
  · -- no carry
    rw [show decide (bmCarry L m n ≠ 0) = false from by simpa using hc0] at hne
    have hloop : ExS Gen.prog sl (.loop bmL1Body .skip) .normal sl :=
      ExS.loop_brk (by unfold bmL1Body; exact ExS.ite hne (bc := false) (truthy_boolVal false) ExS.brk)
    have hret : ExS Gen.prog sl (.ret (some (.const (.int ⟨32, true⟩ 1))))
        (.ret (some (.int ⟨32, true⟩ (bmRet L m n)))) sl := by
      have : bmRet L m n = 1 := by simp [bmRet, hc0]
      rw [this]; exact ExS.ret (EvE.const _)
    refine ⟨sl, ExS.seq hS0 (ExS.seq (ExS.seq hS1 hl0) (ExS.seq hloop hret)),
      ⟨bl, hml, hll, ?_, ?_⟩, hfrl⟩
    · intro x hx; rw [hcl x hx]; simp [bmFinalCells, hc0]
    · simpa [bmFinalCount, hc0] using hnl
  · rw [show decide (bmCarry L m n ≠ 0) = true from by simpa using hc0] at hne
    have hnE : EvE Gen.prog sl (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at sl (.var 0) ab 256 bl (EvE.var l0l) hml (by omega))
        (load_i32_at sl.mem ab 256 bl n hml (by omega) hnl (by omega))
    have hge := EvE.bin (p := Gen.prog) hnE (EvE.const (.int ⟨32, true⟩ 64))
      (i32_ge_val n 64 (by omega) (by omega))
    by_cases hfull : 64 ≤ n
    · -- capacity overflow: return 0
      rw [show decide (n ≥ 64) = true from by simpa using hfull] at hge
      have hb : ExS Gen.prog sl bmL1Body (.ret (some (.int ⟨32, true⟩ 0))) sl := by
        unfold bmL1Body
        exact ExS.ite hne (bc := true) (truthy_boolVal true)
          (ExS.seq_ret (ExS.ite hge (bc := true) (truthy_boolVal true) (ExS.ret (EvE.const _))))
      have hr : bmRet L m n = 0 := by simp [bmRet, hc0, hfull]
      refine ⟨sl, ?_, ⟨bl, hml, hll, ?_, ?_⟩, hfrl⟩
      · rw [hr]
        exact ExS.seq hS0 (ExS.seq (ExS.seq hS1 hl0) (ExS.seq_ret (ExS.loop_ret hb)))
      · intro x hx; rw [hcl x hx]; simp [bmFinalCells, show ¬ n < 64 from by omega]
      · simpa [bmFinalCount, show ¬ n < 64 from by omega] using hnl
    · -- room for one more limb
      have hn : n < 64 := by omega
      rw [show decide (n ≥ 64) = false from by simpa using hfull] at hge
      have hidx := bn_limb_index_e sl 0 ab bl n _ l0l hml hbl hn hnE
      have hlow := low32_eval sl 2 (bmCarry L m n) l2l
      rw [Nat.mod_eq_of_lt hc] at hlow
      have hst := store_int sl.mem ab (4 * n) bl hml ⟨32, false⟩ (bmCarry L m n)
        (by simp [IntTy.bytes]; omega)
      let b1 := splice bl (4 * n) (encodeLE 4 (bmCarry L m n))
      let t1 : State := { sl with mem := sl.mem.upd ab b1 }
      have hT1 : ExS Gen.prog sl (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
          (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) 4)
          (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.var 2)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 4294967295)))))) .normal t1 :=
        ExS.store hidx hlow hrol (by simpa [IntTy.bytes] using hst)
      have l2t1 : t1.locals 2 = some (.int ⟨64, false⟩ (bmCarry L m n)) := l2l
      have hshr : EvE Gen.prog t1 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 2)) (.const (.int ⟨32, true⟩ 32)))) (.int ⟨64, false⟩ 0) := by
        have h := EvE.cast (p := Gen.prog) (EvE.bin (EvE.cast (EvE.var l2t1) (cast_u64_u64 _ (by omega)))
          (EvE.const _) (evalBin_shr_u64_32 _ (by omega))) (cast_u64_u64 _ (by omega))
        rwa [show bmCarry L m n / 2 ^ 32 = 0 from by omega] at h
      let t2 : State := { t1 with locals := t1.locals.upd 2 (.int ⟨64, false⟩ 0) }
      have hT2 : ExS Gen.prog t1 (.set 2 (.cast ⟨64, false⟩ (.bin .shr (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 2)) (.const (.int ⟨32, true⟩ 32))))) .normal t2 := ExS.set hshr
      have hb1l : 260 ≤ b1.length := by
        show 260 ≤ (splice bl (4 * n) (encodeLE 4 (bmCarry L m n))).length
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
      have hm2 : t2.mem ab = some b1 := Mem.upd_same _ _ _
      have l0t2 : t2.locals 0 = some (.ptr ab 0) := by simpa [t2, Locals.upd] using l0l
      have hn1 : BnCount b1 n := by
        show ((splice bl (4 * n) (encodeLE 4 (bmCarry L m n))).drop 256).take 4 = _
        rw [bnCount_write_limb bl n _ hn hbl]; exact hnl
      have hnE2 : EvE Gen.prog t2 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at t2 (.var 0) ab 256 b1 (EvE.var l0t2) hm2 (by omega))
          (load_i32_at t2.mem ab 256 b1 n hm2 (by omega) hn1 (by omega))
      have hval : EvE Gen.prog t2 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256))) (.const (.int ⟨32, true⟩ 1))))
          (.int ⟨32, true⟩ (n + 1)) :=
        EvE.cast (EvE.bin (EvE.cast hnE2 (bnCast_i32_i32 n (by omega))) (EvE.const _)
          (i32_add1_val n (by omega))) (bnCast_i32_i32 (n + 1) (by omega))
      have hst2 := store_int t2.mem ab 256 b1 hm2 ⟨32, true⟩ (n + 1) (by simp [IntTy.bytes]; omega)
      let b2 := splice b1 256 (encodeLE 4 (n + 1))
      let t3 : State := { t2 with mem := t2.mem.upd ab b2 }
      have hT3 : ExS Gen.prog t2 (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
            (.const (.int ⟨32, true⟩ 1))))) .normal t3 :=
        ExS.store (fa_at t2 (.var 0) ab 256 b1 (EvE.var l0t2) hm2 (by omega)) hval hrol
          (by simpa [IntTy.bytes] using hst2)
      have hb1 : ExS Gen.prog sl bmL1Body .normal t3 := by
        unfold bmL1Body
        exact ExS.ite hne (bc := true) (truthy_boolVal true)
          (ExS.seq (ExS.ite hge (bc := false) (truthy_boolVal false) ExS.skip)
            (ExS.seq hT1 (ExS.seq hT2 hT3)))
      have l2t3 : t3.locals 2 = some (.int ⟨64, false⟩ 0) := by simp [t3, t2, Locals.upd]
      have hzero3 : EvE Gen.prog t3 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))
          (.int ⟨64, false⟩ 0) := EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
      have hne3 := EvE.bin (p := Gen.prog) (EvE.var l2t3) hzero3 (u64_ne_val 0 0)
      rw [show decide ((0 : Nat) ≠ 0) = false from by decide] at hne3
      have hb2 : ExS Gen.prog t3 bmL1Body .brk t3 := by
        unfold bmL1Body; exact ExS.ite hne3 (bc := false) (truthy_boolVal false) ExS.brk
      have hloop : ExS Gen.prog sl (.loop bmL1Body .skip) .normal t3 :=
        ExS.loop_next hb1 (Or.inl rfl) ExS.skip (ExS.loop_brk hb2)
      have hr : bmRet L m n = 1 := by simp [bmRet, hc0, show ¬ 64 ≤ n from by omega]
      refine ⟨t3, ?_, ⟨b2, Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
      · rw [hr]
        exact ExS.seq hS0 (ExS.seq (ExS.seq hS1 hl0) (ExS.seq hloop (ExS.ret (EvE.const _))))
      · show (splice b1 256 (encodeLE 4 (n + 1))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice bl (4 * n) (encodeLE 4 (bmCarry L m n))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hll
      · intro x hx
        show bnLimbBytes (splice b1 256 (encodeLE 4 (n + 1))) x = _
        rw [bnLimb_write_count b1 x _ hx hb1l]
        show bnLimbBytes (splice bl (4 * n) (encodeLE 4 (bmCarry L m n))) x = _
        by_cases hxn : x = n
        · subst hxn
          rw [bnLimb_write_same bl x _ (by omega)]
          simp [bmFinalCells, hc0, hn]
        · rw [bnLimb_write_other bl n x _ (by omega) hxn, hcl x hx]
          simp [bmFinalCells, hxn]
      · simpa [bmFinalCount, hc0, hn] using bnCount_write_same b1 (n + 1) hb1l
      · intro x hx
        show (t2.mem.upd ab b2) x = _
        rw [Mem.upd_ne _ _ hx]
        show (sl.mem.upd ab b1) x = _
        rw [Mem.upd_ne _ _ hx]; exact hfrl x hx

end Obj.C.Proofs
