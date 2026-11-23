import Obj.C.Proofs.ObjBnCmp
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_add1` (fid 70)

```
for (int i = 0; i < a->n; i++) {
  if (a->d[i] != 0xFFFFFFFFu) { a->d[i]++; return; }
  a->d[i] = 0u;
}
if (a->n < 64) { a->d[a->n] = 1u; a->n++; }
```
`bnFirstNotMax L i r` is the first index in `[i, i + r)` whose limb is not all
ones (or `i + r` if there is none). The loop zeroes the all-ones limbs below it
and either increments that limb and returns, or falls through to grow the
count. -/

def bnMaxLimb : Nat := 4294967295

def bnFirstNotMax (L : Nat → Nat) : Nat → Nat → Nat
  | i, 0 => i
  | i, r + 1 => if L i ≠ bnMaxLimb then i else bnFirstNotMax L (i + 1) r

theorem bnFirstNotMax_ge (L : Nat → Nat) : ∀ r i, i ≤ bnFirstNotMax L i r
  | 0, i => by simp [bnFirstNotMax]
  | r + 1, i => by
    simp only [bnFirstNotMax]
    split
    · exact Nat.le_refl _
    · have := bnFirstNotMax_ge L r (i + 1); omega

theorem bnFirstNotMax_le (L : Nat → Nat) : ∀ r i, bnFirstNotMax L i r ≤ i + r
  | 0, i => by simp [bnFirstNotMax]
  | r + 1, i => by
    simp only [bnFirstNotMax]
    split
    · omega
    · have := bnFirstNotMax_le L r (i + 1); omega

/-- Limbs below the first non-maximal index are all ones. -/
theorem bnFirstNotMax_below (L : Nat → Nat) : ∀ r i x, i ≤ x → x < bnFirstNotMax L i r →
    L x = bnMaxLimb
  | 0, i, x => by intro h1 h2; simp [bnFirstNotMax] at h2; omega
  | r + 1, i, x => by
    intro h1 h2
    simp only [bnFirstNotMax] at h2
    split at h2
    · omega
    · rename_i hm
      by_cases hx : x = i
      · subst hx; simpa using hm
      · exact bnFirstNotMax_below L r (i + 1) x (by omega) h2

/-- The limb at the first non-maximal index (when it is in range) is not all ones. -/
theorem bnFirstNotMax_at (L : Nat → Nat) : ∀ r i, bnFirstNotMax L i r < i + r →
    L (bnFirstNotMax L i r) ≠ bnMaxLimb
  | 0, i => by intro h; simp [bnFirstNotMax] at h
  | r + 1, i => by
    intro h
    simp only [bnFirstNotMax] at h ⊢
    split
    · rename_i hm; exact hm
    · rename_i hm
      rw [if_neg hm] at h
      exact bnFirstNotMax_at L r (i + 1) (by omega)

/-- Cells after `tobj_bn_add1` with first non-maximal index `j` and count `n`. -/
def bnAdd1Cells (L : Nat → Nat) (n : Nat) (x : Nat) : Nat :=
  let j := bnFirstNotMax L 0 n
  if x < j then 0
  else if x = j then (if j < n then L j + 1 else if n < 64 then 1 else L j)
  else L x

def bnAdd1Count (L : Nat → Nat) (n : Nat) : Nat :=
  if bnFirstNotMax L 0 n < n then n else if n < 64 then n + 1 else n

def ba1Body : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 1) (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
    (.seq (.ite (.bin .ne (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4))
          (.const (.int ⟨32, false⟩ 4294967295)))
        (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)
            (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩
              (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)))
              (.const (.int ⟨32, false⟩ 1)))))
          (.ret none)) .skip)
      (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)
        (.const (.int ⟨32, false⟩ 0)))) .brk

def ba1Step : Stmt :=
  .set 1 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
    (.const (.int ⟨32, true⟩ 1))))

theorem ba1_loop_ast : Gen.tobj_bn_add1_loop0 = .loop ba1Body ba1Step := rfl

/-- Cells while scanning: limbs below `i` cleared. -/
def ba1Z (L : Nat → Nat) (i : Nat) (x : Nat) : Nat := if x < i then 0 else L x

/-- Outcome and final cells of the scan from index `i` with `r` limbs left. -/
def ba1Out (L : Nat → Nat) (i r : Nat) : Outcome :=
  if bnFirstNotMax L i r < i + r then .ret none else .normal

def ba1Cells (L : Nat → Nat) (i r : Nat) (x : Nat) : Nat :=
  let j := bnFirstNotMax L i r
  if x < j then 0 else if x = j ∧ j < i + r then L j + 1 else L x

theorem ba1_scan (ab : Nat) (L : Nat → Nat) (n : Nat) (hn64 : n ≤ 64)
    (hLb : ∀ x, x < 64 → L x < 4294967296) :
    ∀ r i s b', i + r = n → s.locals 0 = some (.ptr ab 0) →
      s.locals 1 = some (.int ⟨32, true⟩ i) → s.ro = false →
      s.mem ab = some b' → 260 ≤ b'.length → BnCells b' (ba1Z L i) 64 → BnCount b' n →
      ∃ s' b'', ExS Gen.prog s (.loop ba1Body ba1Step) (ba1Out L i r) s' ∧
        s'.mem ab = some b'' ∧ b''.length = b'.length ∧
        BnCells b'' (ba1Cells L i r) 64 ∧ BnCount b'' n ∧
        (∀ x, x ≠ ab → s'.mem x = s.mem x) ∧ s'.locals 0 = s.locals 0 ∧ s'.ro = s.ro := by
  intro r
  induction r with
  | zero =>
    intro i s b' hin l0 l1 hro hm hbl hcells hcnt
    have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hm (by omega))
        (load_i32_at s.mem ab 256 b' n hm (by omega) hcnt (by omega))
    have hg := EvE.bin (p := Gen.prog) (EvE.var l1) hnE (i32_lt_val i n (by omega) (by omega))
    rw [show decide (i < n) = false from by simp; omega] at hg
    have hb : ExS Gen.prog s ba1Body .brk s := by
      unfold ba1Body; exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk
    refine ⟨s, b', ?_, hm, rfl, ?_, hcnt, fun _ _ => rfl, rfl, rfl⟩
    · have hout : ba1Out L i 0 = .normal := by simp [ba1Out, bnFirstNotMax]
      rw [hout]; exact ExS.loop_brk hb
    · intro x hx
      rw [hcells x hx]
      simp [ba1Z, ba1Cells, bnFirstNotMax]
  | succ r ih =>
    intro i s b' hin l0 l1 hro hm hbl hcells hcnt
    have hi : i < 64 := by omega
    have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hm (by omega))
        (load_i32_at s.mem ab 256 b' n hm (by omega) hcnt (by omega))
    have hg := EvE.bin (p := Gen.prog) (EvE.var l1) hnE (i32_lt_val i n (by omega) (by omega))
    rw [show decide (i < n) = true from by simp; omega] at hg
    have hidx := bn_limb_index s 0 ab b' i l0 hm hbl hi 1 l1
    have hLi : ba1Z L i i = L i := by simp [ba1Z]
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4))
        (.int ⟨32, false⟩ (L i)) := by
      have := EvE.load hidx (load_u32_at s.mem ab (4 * i) b' (ba1Z L i i) hm (by omega)
        (hcells i hi) (by rw [hLi]; exact hLb i hi))
      rwa [hLi] at this
    have hne := EvE.bin hld (EvE.const (.int ⟨32, false⟩ 4294967295)) (ne_u32 (L i) 4294967295)
    by_cases hmax : L i ≠ bnMaxLimb
    · -- increment and return
      have hmax' : L i ≠ 4294967295 := hmax
      rw [show decide (L i ≠ 4294967295) = true from by simpa using hmax'] at hne
      have hlt : L i + 1 < 4294967296 := by have := hLb i hi; omega
      have hval : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩
          (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)))
          (.const (.int ⟨32, false⟩ 1)))) (.int ⟨32, false⟩ (L i + 1)) :=
        EvE.cast (EvE.bin (EvE.cast hld (cast_u32_u32 (L i) (by omega))) (EvE.const _)
          (u32_add_val (L i) 1 hlt)) (cast_u32_u32 (L i + 1) hlt)
      have hst := store_int s.mem ab (4 * i) b' hm ⟨32, false⟩ (L i + 1)
        (by simp [IntTy.bytes]; omega)
      let s1 : State := { s with mem := s.mem.upd ab (splice b' (4 * i) (encodeLE 4 (L i + 1))) }
      have hstore : ExS Gen.prog s (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)
          (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩
            (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)))
            (.const (.int ⟨32, false⟩ 1))))) .normal s1 :=
        ExS.store hidx hval hro (by simpa [IntTy.bytes] using hst)
      have hb : ExS Gen.prog s ba1Body (.ret none) s1 := by
        unfold ba1Body
        exact ExS.ite hg (bc := true) (truthy_boolVal true)
          (ExS.seq_ret (ExS.ite hne (bc := true) (truthy_boolVal true)
            (ExS.seq hstore (ExS.ret_none))))
      have hj : bnFirstNotMax L i (r + 1) = i := by simp [bnFirstNotMax, hmax]
      refine ⟨s1, splice b' (4 * i) (encodeLE 4 (L i + 1)), ?_, Mem.upd_same _ _ _, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · have hout : ba1Out L i (r + 1) = .ret none := by
          simp [ba1Out, hj]
        rw [hout]; exact ExS.loop_ret hb
      · exact splice_length _ _ _ (by rw [encodeLE_length]; omega)
      · intro x hx
        by_cases hxi : x = i
        · subst hxi
          rw [bnLimb_write_same b' x (L x + 1) (by omega)]
          simp [ba1Cells, hj]
        · rw [bnLimb_write_other b' i x (L i + 1) (by omega) hxi, hcells x hx]
          simp only [ba1Z, ba1Cells, hj]
          by_cases hxl : x < i
          · simp [hxl]
          · simp [hxl, hxi]
      · unfold BnCount
        rw [bnCount_write_limb b' i (L i + 1) hi hbl]; exact hcnt
      · intro x hx
        show (s.mem.upd ab _) x = _
        exact Mem.upd_ne _ _ hx
    · -- clear and continue
      have hmaxe : L i = bnMaxLimb := by simpa using hmax
      have hmax' : L i = 4294967295 := hmaxe
      rw [show decide (L i ≠ 4294967295) = false from by simpa using hmax'] at hne
      have hst := store_int s.mem ab (4 * i) b' hm ⟨32, false⟩ 0 (by simp [IntTy.bytes]; omega)
      let s1 : State := { s with mem := s.mem.upd ab (splice b' (4 * i) (encodeLE 4 0)) }
      have hstore : ExS Gen.prog s (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)
          (.const (.int ⟨32, false⟩ 0))) .normal s1 :=
        ExS.store hidx (EvE.const _) hro (by simpa [IntTy.bytes] using hst)
      have hb : ExS Gen.prog s ba1Body .normal s1 := by
        unfold ba1Body
        exact ExS.ite hg (bc := true) (truthy_boolVal true)
          (ExS.seq (ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip) hstore)
      have l1' : s1.locals 1 = some (.int ⟨32, true⟩ i) := l1
      have hadd : EvE Gen.prog s1 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
          (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
        EvE.bin (EvE.cast (EvE.var l1') (bnCast_i32_i32 i (by omega))) (EvE.const _)
          (i32_add1_val i (by omega))
      let s2 : State := { s1 with locals := s1.locals.upd 1 (.int ⟨32, true⟩ (i + 1)) }
      have hstepS : ExS Gen.prog s1 ba1Step .normal s2 := by
        unfold ba1Step
        exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
      have hb2l : 260 ≤ (splice b' (4 * i) (encodeLE 4 0)).length := by
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
      have hcells2 : BnCells (splice b' (4 * i) (encodeLE 4 0)) (ba1Z L (i + 1)) 64 := by
        intro x hx
        by_cases hxi : x = i
        · subst hxi; rw [bnLimb_write_same b' x 0 (by omega)]; simp [ba1Z]
        · rw [bnLimb_write_other b' i x 0 (by omega) hxi, hcells x hx]
          simp only [ba1Z]
          by_cases hxl : x < i
          · simp [hxl, show x < i + 1 from by omega]
          · simp [hxl, show ¬ x < i + 1 from by omega]
      have hcnt2 : BnCount (splice b' (4 * i) (encodeLE 4 0)) n := by
        unfold BnCount; rw [bnCount_write_limb b' i 0 hi hbl]; exact hcnt
      obtain ⟨s', b'', hl, hm', hl', hc', hn', hfr, hl0', hro'⟩ :=
        ih (i + 1) s2 (splice b' (4 * i) (encodeLE 4 0)) (by omega)
          (by simpa [s2, s1, Locals.upd] using l0) (by simp [s2, Locals.upd]) hro
          (Mem.upd_same _ _ _) hb2l hcells2 hcnt2
      have hj : bnFirstNotMax L i (r + 1) = bnFirstNotMax L (i + 1) r := by
        simp [bnFirstNotMax, hmaxe]
      refine ⟨s', b'', ?_, hm', ?_, ?_, hn', ?_, ?_, hro'⟩
      · have hout : ba1Out L i (r + 1) = ba1Out L (i + 1) r := by
          simp only [ba1Out, hj, show i + (r + 1) = i + 1 + r from by omega]
        rw [hout]; exact ExS.loop_next hb (Or.inl rfl) hstepS hl
      · rw [hl', splice_length _ _ _ (by rw [encodeLE_length]; omega)]
      · have hc : ba1Cells L (i + 1) r = ba1Cells L i (r + 1) := by
          funext x
          simp only [ba1Cells, hj, show i + (r + 1) = i + 1 + r from by omega]
        rw [← hc]; exact hc'
      · intro x hx
        rw [hfr x hx]
        show (s.mem.upd ab _) x = _
        exact Mem.upd_ne _ _ hx
      · rw [hl0']; simpa [s2, s1, Locals.upd] using l0

/-- **`tobj_bn_add1` refines `bnAdd1Cells` / `bnAdd1Count`.** For limbs `L`
    (each a `u32`) and a count `n ≤ 64`, the body either returns early or falls
    through; in both cases the block holds `bnAdd1Cells L n` with count
    `bnAdd1Count L n`, and no other block changes. -/
theorem tobj_bn_add1_refines (m : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (n : Nat)
    (hm : m ab = some blk) (hlen : 260 ≤ blk.length)
    (hL : BnCells blk L 64) (hLb : ∀ i, i < 64 → L i < 4294967296)
    (hcnt : BnCount blk n) (hn64 : n ≤ 64) :
    ∃ s' o, ExS Gen.prog ⟨frameLocals Gen.tobj_bn_add1.params [.ptr ab 0], m, false⟩
      Gen.tobj_bn_add1.body o s' ∧ (o = .normal ∨ o = .ret none) ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧
        BnCells b' (bnAdd1Cells L n) 64 ∧ BnCount b' (bnAdd1Count L n)) ∧
      (∀ x, x ≠ ab → s'.mem x = m x) := by
  let s0 : State := ⟨frameLocals Gen.tobj_bn_add1.params [.ptr ab 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_add1, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hs1 : ExS Gen.prog s0 (.set 1 (.const (.int ⟨32, true⟩ 0))) .normal
      { s0 with locals := s0.locals.upd 1 (.int ⟨32, true⟩ 0) } := ExS.set (EvE.const _)
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int ⟨32, true⟩ 0) }
  have hZ : BnCells blk (ba1Z L 0) 64 := by
    intro x hx; simpa [ba1Z] using hL x hx
  obtain ⟨sl, bl, hloop, hml, hll, hcl, hnl, hfrl, hl0l, hrol⟩ :=
    ba1_scan ab L n hn64 hLb n 0 s1 blk (by omega) (by simpa [s1, Locals.upd] using l0)
      (by simp [s1, Locals.upd]) rfl hm hlen hZ hcnt
  have hbody : Gen.tobj_bn_add1.body =
      .seq (.seq (.set 1 (.const (.int ⟨32, true⟩ 0))) (.loop ba1Body ba1Step))
        (.ite (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
            (.const (.int ⟨32, true⟩ 64)))
          (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) 4) (.const (.int ⟨32, false⟩ 1)))
            (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
              (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
                (.const (.int ⟨32, true⟩ 1)))))) .skip) := rfl
  have hfr0 : ∀ x, x ≠ ab → sl.mem x = m x := fun x hx => hfrl x hx
  have hl0 : sl.locals 0 = some (.ptr ab 0) := by
    rw [hl0l]; simpa [s1, Locals.upd] using l0
  have hrosl : sl.ro = false := hrol
  have hj0 : bnFirstNotMax L 0 n ≤ n := by simpa using bnFirstNotMax_le L n 0
  by_cases hj : bnFirstNotMax L 0 n < n
  · -- early return
    have hout : ba1Out L 0 n = .ret none := by simp [ba1Out, hj]
    rw [hout] at hloop
    refine ⟨sl, .ret none, ?_, Or.inr rfl, ⟨bl, hml, hll, ?_, ?_⟩, hfr0⟩
    · rw [hbody]; exact ExS.seq_ret (ExS.seq hs1 hloop)
    · intro x hx
      rw [hcl x hx]
      simp only [ba1Cells, bnAdd1Cells, Nat.zero_add, hj, and_true]
      by_cases hxl : x < bnFirstNotMax L 0 n
      · simp [hxl]
      · simp only [hxl, if_false]
        by_cases hxe : x = bnFirstNotMax L 0 n
        · simp [hxe, hj]
        · simp [hxe]
    · simpa [bnAdd1Count, hj] using hnl
  · have hjn : bnFirstNotMax L 0 n = n := by omega
    have hout : ba1Out L 0 n = .normal := by simp [ba1Out, hj]
    rw [hout] at hloop
    have hbl : 260 ≤ bl.length := by omega
    have hnE : EvE Gen.prog sl (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at sl (.var 0) ab 256 bl (EvE.var hl0) hml (by omega))
        (load_i32_at sl.mem ab 256 bl n hml (by omega) hnl (by omega))
    have hg := EvE.bin (p := Gen.prog) hnE (EvE.const (.int ⟨32, true⟩ 64))
      (i32_lt64_val n (by omega))
    have hcellsN : ∀ x, x < 64 → ba1Cells L 0 n x = if x < n then 0 else L x := by
      intro x _
      simp only [ba1Cells, hjn, Nat.zero_add]
      by_cases hxl : x < n
      · simp [hxl]
      · simp [hxl]
    by_cases hn : n < 64
    · rw [show decide (n < 64) = true from by simpa using hn] at hg
      have hidx := bn_limb_index_e sl 0 ab bl n _ hl0 hml hbl hn hnE
      have hst1 := store_int sl.mem ab (4 * n) bl hml ⟨32, false⟩ 1 (by simp [IntTy.bytes]; omega)
      let b1 := splice bl (4 * n) (encodeLE 4 1)
      let t1 : State := { sl with mem := sl.mem.upd ab b1 }
      have hS1 : ExS Gen.prog sl (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
          (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) 4) (.const (.int ⟨32, false⟩ 1))) .normal t1 :=
        ExS.store hidx (EvE.const _) hrosl (by simpa [IntTy.bytes] using hst1)
      have hb1l : 260 ≤ b1.length := by
        show 260 ≤ (splice bl (4 * n) (encodeLE 4 1)).length
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
      have hm1 : t1.mem ab = some b1 := Mem.upd_same _ _ _
      have hn1 : BnCount b1 n := by
        show ((splice bl (4 * n) (encodeLE 4 1)).drop 256).take 4 = _
        rw [bnCount_write_limb bl n 1 hn hbl]; exact hnl
      have hnE1 : EvE Gen.prog t1 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at t1 (.var 0) ab 256 b1 (EvE.var hl0) hm1 (by omega))
          (load_i32_at t1.mem ab 256 b1 n hm1 (by omega) hn1 (by omega))
      have hval : EvE Gen.prog t1 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256))) (.const (.int ⟨32, true⟩ 1))))
          (.int ⟨32, true⟩ (n + 1)) :=
        EvE.cast (EvE.bin (EvE.cast hnE1 (bnCast_i32_i32 n (by omega))) (EvE.const _)
          (i32_add1_val n (by omega))) (bnCast_i32_i32 (n + 1) (by omega))
      have hst2 := store_int t1.mem ab 256 b1 hm1 ⟨32, true⟩ (n + 1) (by simp [IntTy.bytes]; omega)
      let b2 := splice b1 256 (encodeLE 4 (n + 1))
      have hS2 : ExS Gen.prog t1 (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
            (.const (.int ⟨32, true⟩ 1))))) .normal { t1 with mem := t1.mem.upd ab b2 } :=
        ExS.store (fa_at t1 (.var 0) ab 256 b1 (EvE.var hl0) hm1 (by omega)) hval hrosl
          (by simpa [IntTy.bytes] using hst2)
      refine ⟨{ t1 with mem := t1.mem.upd ab b2 }, .normal, ?_, Or.inl rfl,
        ⟨b2, Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
      · rw [hbody]
        exact ExS.seq (ExS.seq hs1 hloop)
          (ExS.ite hg (bc := true) (truthy_boolVal true) (ExS.seq hS1 hS2))
      · show (splice b1 256 (encodeLE 4 (n + 1))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice bl (4 * n) (encodeLE 4 1)).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hll
      · intro x hx
        show bnLimbBytes (splice b1 256 (encodeLE 4 (n + 1))) x = _
        rw [bnLimb_write_count b1 x (n + 1) hx hb1l]
        show bnLimbBytes (splice bl (4 * n) (encodeLE 4 1)) x = _
        by_cases hxn : x = n
        · subst hxn
          rw [bnLimb_write_same bl x 1 (by omega)]
          simp [bnAdd1Cells, hjn, hn]
        · rw [bnLimb_write_other bl n x 1 (by omega) hxn, hcl x hx, hcellsN x hx]
          simp only [bnAdd1Cells, hjn]
          by_cases hxl : x < n
          · simp [hxl]
          · simp [hxl, hxn]
      · simpa [bnAdd1Count, hj, hn] using bnCount_write_same b1 (n + 1) hb1l
      · intro x hx
        show (t1.mem.upd ab b2) x = _
        rw [Mem.upd_ne _ _ hx]
        show (sl.mem.upd ab b1) x = _
        rw [Mem.upd_ne _ _ hx]; exact hfr0 x hx
    · rw [show decide (n < 64) = false from by simpa using hn] at hg
      refine ⟨sl, .normal, ?_, Or.inl rfl, ⟨bl, hml, hll, ?_, ?_⟩, hfr0⟩
      · rw [hbody]
        exact ExS.seq (ExS.seq hs1 hloop) (ExS.ite hg (bc := false) (truthy_boolVal false) ExS.skip)
      · intro x hx
        rw [hcl x hx, hcellsN x hx]
        simp only [bnAdd1Cells, hjn]
        by_cases hxl : x < n
        · simp [hxl]
        · have hxn : x ≠ n := by omega
          simp [hxl, hxn]
      · simpa [bnAdd1Count, hj, hn] using hnl

end Obj.C.Proofs
