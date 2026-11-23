import Obj.C.Proofs.ObjBnCells
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_zero` (fid 60)

```
for (int i = 0; i < 64; i++) a->d[i] = 0u;
a->n = 1;
```
The translated body clears all 64 limbs and sets the count to one: the result
represents the bignum zero (`bnVal … 1 = 0`). Only the struct's block changes,
and its length is preserved. -/

def bzBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 64)))
    (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)
      (.const (.int ⟨32, false⟩ 0))) .brk

def bzStep : Stmt :=
  .set 1 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
    (.const (.int ⟨32, true⟩ 1))))

theorem bz_loop_ast : Gen.tobj_bn_zero_loop0 = .loop bzBody bzStep := rfl

/-- Loop invariant: `j` iterations remain, limbs below `64 - j` are zero, the
    count cell and length are those of the original block, other blocks are
    untouched. -/
def BzInv (m : Mem) (ab : Nat) (blk : Block) (j : Nat) (s : State) : Prop :=
  j ≤ 64 ∧ s.locals 0 = some (.ptr ab 0) ∧ s.locals 1 = some (.int ⟨32, true⟩ (64 - j)) ∧
  s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧
    BnCells b' (fun _ => 0) (64 - j) ∧ (b'.drop 256).take 4 = (blk.drop 256).take 4) ∧
  ∀ x, x ≠ ab → s.mem x = m x

theorem bz_loop (m : Mem) (ab : Nat) (blk : Block) (hlen : 260 ≤ blk.length)
    (s1 : State) (hinv : BzInv m ab blk 64 s1) :
    ∃ sf, ExS Gen.prog s1 (.loop bzBody bzStep) .normal sf ∧ BzInv m ab blk 0 sf := by
  have hstep : ∀ j s, BzInv m ab blk (j + 1) s → ∃ s1 s2,
      ExS Gen.prog s bzBody .normal s1 ∧ ExS Gen.prog s1 bzStep .normal s2 ∧
      BzInv m ab blk j s2 := by
    intro j s hs
    obtain ⟨hj, l0, l1, hro, ⟨b', hm, hbl, hcells, hcnt⟩, hrest⟩ := hs
    generalize hid : 64 - (j + 1) = i at l1 hcells
    have hi : i < 64 := by omega
    have hblen : 260 ≤ b'.length := by omega
    have hidx := bn_limb_index s 0 ab b' i l0 hm hblen hi 1 l1
    have hst := store_int s.mem ab (4 * i) b' hm ⟨32, false⟩ 0
      (by simp [IntTy.bytes]; omega)
    have hstore : ExS Gen.prog s
        (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 1) 4)
          (.const (.int ⟨32, false⟩ 0))) .normal
        { s with mem := s.mem.upd ab (splice b' (4 * i) (encodeLE 4 0)) } := by
      exact ExS.store hidx (EvE.const _) hro (by simpa [IntTy.bytes] using hst)
    have hlt : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 64)))
        (boolVal (decide (i < 64))) := EvE.bin (EvE.var l1) (EvE.const _) (i32_lt64_val i (by omega))
    let s1' : State := { s with mem := s.mem.upd ab (splice b' (4 * i) (encodeLE 4 0)) }
    have hbody : ExS Gen.prog s bzBody .normal s1' := by
      unfold bzBody
      exact ExS.ite hlt (bc := true) (by simp [truthy, boolVal, hi]) hstore
    have l1' : s1'.locals 1 = some (.int ⟨32, true⟩ i) := l1
    have hadd : EvE Gen.prog s1' (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l1') (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    have hstepS : ExS Gen.prog s1' bzStep .normal
        { s1' with locals := s1'.locals.upd 1 (.int ⟨32, true⟩ (i + 1)) } := by
      unfold bzStep
      exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    refine ⟨s1', _, hbody, hstepS, ?_⟩
    have e : 64 - j = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, hro, ⟨splice b' (4 * i) (encodeLE 4 0), ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [s1', Locals.upd] using l0
    · simp [s1', Locals.upd, e]
    · show (s.mem.upd ab _) ab = _
      exact Mem.upd_same _ _ _
    · rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro k hk
      rw [e] at hk
      by_cases hki : k = i
      · subst hki; exact bnLimb_write_same b' k 0 (by omega)
      · rw [bnLimb_write_other b' i k 0 (by omega) hki]
        exact hcells k (by omega)
    · rw [bnCount_write_limb b' i 0 hi hblen]; exact hcnt
    · intro x hx
      show (s.mem.upd ab _) x = _
      rw [Mem.upd_ne _ _ hx]
      exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BzInv m ab blk) (Q := BzInv m ab blk 0) (n := 64) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨_, l0, l1, hro, hblk, hrest⟩ := hs
      have hlt : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.var 1)
          (.const (.int ⟨32, true⟩ 64))) (boolVal (decide (64 - 0 < 64))) :=
        EvE.bin (EvE.var l1) (EvE.const _) (i32_lt64_val (64 - 0) (by omega))
      refine ⟨s, ?_, ⟨by omega, l0, l1, hro, hblk, hrest⟩⟩
      unfold bzBody
      apply ExS.ite hlt (bc := false) (by simp [truthy, boolVal])
      simpa using (ExS.brk (p := Gen.prog) (s := s)))
  exact ⟨sf, hl, hq⟩

/-- **`tobj_bn_zero` produces the bignum zero.** From any 260-byte-or-larger
    block, the translated body leaves all 64 limbs zero and the count one,
    keeps the block length, and changes no other block. -/
theorem tobj_bn_zero_refines (m : Mem) (ab : Nat) (blk : Block)
    (hm : m ab = some blk) (hlen : 260 ≤ blk.length) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_zero.params [.ptr ab 0], m, false⟩
      Gen.tobj_bn_zero.body (.normal) s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧
        BnCells b' (fun _ => 0) 64 ∧ BnCount b' 1) ∧
      (∀ x, x ≠ ab → s'.mem x = m x) ∧
      s'.locals 0 = some (.ptr ab 0) := by
  let s0 : State := ⟨frameLocals Gen.tobj_bn_zero.params [.ptr ab 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_zero, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hs1 : ExS Gen.prog s0 (.set 1 (.const (.int ⟨32, true⟩ 0))) .normal
      { s0 with locals := s0.locals.upd 1 (.int ⟨32, true⟩ 0) } := ExS.set (EvE.const _)
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int ⟨32, true⟩ 0) }
  have hinv : BzInv m ab blk 64 s1 := by
    refine ⟨Nat.le_refl _, ?_, ?_, rfl, ⟨blk, hm, rfl, ?_, rfl⟩, fun _ _ => rfl⟩
    · simpa [s1, Locals.upd] using l0
    · simp [s1, Locals.upd]
    · intro i hi; omega
  obtain ⟨sf, hl, hq⟩ := bz_loop m ab blk hlen s1 hinv
  obtain ⟨_, lf0, _, hrof, ⟨bz, hmz, hbzl, hzc, _⟩, hrestf⟩ := hq
  have hbzlen : 260 ≤ bz.length := by omega
  have hfield : EvE Gen.prog sf (.field (.var 0) 256) (.ptr ab 256) :=
    fa_at sf (.var 0) ab 256 bz (EvE.var lf0) hmz (by omega)
  have hst := store_int sf.mem ab 256 bz hmz ⟨32, true⟩ 1 (by simp [IntTy.bytes]; omega)
  have hstore : ExS Gen.prog sf
      (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.const (.int ⟨32, true⟩ 1))) .normal
      { sf with mem := sf.mem.upd ab (splice bz 256 (encodeLE 4 1)) } :=
    ExS.store hfield (EvE.const _) hrof (by simpa [IntTy.bytes] using hst)
  refine ⟨{ sf with mem := sf.mem.upd ab (splice bz 256 (encodeLE 4 1)) }, ?_,
    ⟨splice bz 256 (encodeLE 4 1), Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hbody : Gen.tobj_bn_zero.body =
        .seq (.seq (.set 1 (.const (.int ⟨32, true⟩ 0))) (.loop bzBody bzStep))
          (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.const (.int ⟨32, true⟩ 1))) := rfl
    rw [hbody]
    exact ExS.seq (ExS.seq hs1 hl) hstore
  · rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbzl
  · intro i hi
    rw [bnLimb_write_count bz i 1 hi hbzlen]
    exact hzc i (by omega)
  · exact bnCount_write_same bz 1 hbzlen
  · intro x hx
    show (sf.mem.upd ab _) x = _
    rw [Mem.upd_ne _ _ hx]
    exact hrestf x hx
  · exact lf0

/-- The cells left by `tobj_bn_zero` denote zero. -/
theorem bnZero_cells_val : bnVal (List.replicate 64 0) 1 = 0 := by decide

end Obj.C.Proofs
