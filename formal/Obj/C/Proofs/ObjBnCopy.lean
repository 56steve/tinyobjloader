import Obj.C.Proofs.ObjBnZero
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_copy` (fid 62)

```
for (int i = 0; i < 64; i++) dst->d[i] = src->d[i];
dst->n = src->n;
```
For distinct blocks, the destination ends with exactly the source's limbs and
count; only the destination block changes. -/

def bcBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 64)))
    (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 2) 4)
      (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4))) .brk

def bcStep : Stmt :=
  .set 2 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
    (.const (.int ⟨32, true⟩ 1))))

theorem bc_loop_ast : Gen.tobj_bn_copy_loop0 = .loop bcBody bcStep := rfl

def BcInv (m : Mem) (db sb : Nat) (dblk : Block) (L : Nat → Nat) (j : Nat) (s : State) : Prop :=
  j ≤ 64 ∧ s.locals 0 = some (.ptr db 0) ∧ s.locals 1 = some (.ptr sb 0) ∧
  s.locals 2 = some (.int ⟨32, true⟩ (64 - j)) ∧ s.ro = false ∧
  (∃ b', s.mem db = some b' ∧ b'.length = dblk.length ∧ BnCells b' L (64 - j)) ∧
  ∀ x, x ≠ db → s.mem x = m x

theorem bc_loop (m : Mem) (db sb : Nat) (dblk sblk : Block) (L : Nat → Nat)
    (hne : db ≠ sb) (hs : m sb = some sblk) (hslen : 260 ≤ sblk.length)
    (hdlen : 260 ≤ dblk.length) (hL : BnCells sblk L 64) (hLb : ∀ i, i < 64 → L i < 4294967296)
    (s1 : State) (hinv : BcInv m db sb dblk L 64 s1) :
    ∃ sf, ExS Gen.prog s1 (.loop bcBody bcStep) .normal sf ∧ BcInv m db sb dblk L 0 sf := by
  have hstep : ∀ j s, BcInv m db sb dblk L (j + 1) s → ∃ s1 s2,
      ExS Gen.prog s bcBody .normal s1 ∧ ExS Gen.prog s1 bcStep .normal s2 ∧
      BcInv m db sb dblk L j s2 := by
    intro j s hs'
    obtain ⟨hj, l0, l1, l2, hro, ⟨b', hm, hbl, hcells⟩, hrest⟩ := hs'
    generalize hid : 64 - (j + 1) = i at l2 hcells
    have hi : i < 64 := by omega
    have hblen : 260 ≤ b'.length := by omega
    have hsm : s.mem sb = some sblk := by rw [hrest sb (Ne.symm hne)]; exact hs
    have hdidx := bn_limb_index s 0 db b' i l0 hm hblen hi 2 l2
    have hsidx := bn_limb_index s 1 sb sblk i l1 hsm hslen hi 2 l2
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4))
        (.int ⟨32, false⟩ (L i)) :=
      EvE.load hsidx (load_u32_at s.mem sb (4 * i) sblk (L i) hsm (by omega) (hL i hi) (hLb i hi))
    have hst := store_int s.mem db (4 * i) b' hm ⟨32, false⟩ (L i)
      (by simp [IntTy.bytes]; omega)
    have hstore : ExS Gen.prog s
        (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 2) 4)
          (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4))) .normal
        { s with mem := s.mem.upd db (splice b' (4 * i) (encodeLE 4 (L i))) } :=
      ExS.store hdidx hld hro (by simpa [IntTy.bytes] using hst)
    have hlt : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 64)))
        (boolVal (decide (i < 64))) := EvE.bin (EvE.var l2) (EvE.const _) (i32_lt64_val i (by omega))
    let s1' : State := { s with mem := s.mem.upd db (splice b' (4 * i) (encodeLE 4 (L i))) }
    have hbody : ExS Gen.prog s bcBody .normal s1' := by
      unfold bcBody
      exact ExS.ite hlt (bc := true) (by simp [truthy, boolVal, hi]) hstore
    have l2' : s1'.locals 2 = some (.int ⟨32, true⟩ i) := l2
    have hadd : EvE Gen.prog s1' (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l2') (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    have hstepS : ExS Gen.prog s1' bcStep .normal
        { s1' with locals := s1'.locals.upd 2 (.int ⟨32, true⟩ (i + 1)) } := by
      unfold bcStep
      exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    refine ⟨s1', _, hbody, hstepS, ?_⟩
    have e : 64 - j = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, hro, ⟨splice b' (4 * i) (encodeLE 4 (L i)), ?_, ?_, ?_⟩, ?_⟩
    · simpa [Locals.upd] using l0
    · simpa [Locals.upd] using l1
    · simp [Locals.upd, e]
    · show (s.mem.upd db _) db = _
      exact Mem.upd_same _ _ _
    · rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro k hk
      rw [e] at hk
      by_cases hki : k = i
      · subst hki; exact bnLimb_write_same b' k (L k) (by omega)
      · rw [bnLimb_write_other b' i k (L i) (by omega) hki]
        exact hcells k (by omega)
    · intro x hx
      show (s.mem.upd db _) x = _
      rw [Mem.upd_ne _ _ hx]
      exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BcInv m db sb dblk L) (Q := BcInv m db sb dblk L 0) (n := 64) (s := s1) hinv hstep (by
      intro s hs'
      obtain ⟨_, l0, l1, l2, hro, hblk, hrest⟩ := hs'
      have hlt : EvE Gen.prog s (.bin .lt (some ⟨32, true⟩) (.var 2)
          (.const (.int ⟨32, true⟩ 64))) (boolVal (decide (64 - 0 < 64))) :=
        EvE.bin (EvE.var l2) (EvE.const _) (i32_lt64_val (64 - 0) (by omega))
      refine ⟨s, ?_, ⟨by omega, l0, l1, l2, hro, hblk, hrest⟩⟩
      unfold bcBody
      apply ExS.ite hlt (bc := false) (by simp [truthy, boolVal])
      simpa using (ExS.brk (p := Gen.prog) (s := s)))
  exact ⟨sf, hl, hq⟩

/-- **`tobj_bn_copy` copies a bignum.** For distinct 260-byte blocks, the
    destination ends with the source's 64 limbs and its count; the source and
    every other block are unchanged. -/
theorem tobj_bn_copy_refines (m : Mem) (db sb : Nat) (dblk sblk : Block)
    (L : Nat → Nat) (n : Nat)
    (hne : db ≠ sb) (hd : m db = some dblk) (hs : m sb = some sblk)
    (hdlen : 260 ≤ dblk.length) (hslen : 260 ≤ sblk.length)
    (hL : BnCells sblk L 64) (hLb : ∀ i, i < 64 → L i < 4294967296)
    (hn : BnCount sblk n) (hnb : n < 4294967296) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_copy.params [.ptr db 0, .ptr sb 0], m, false⟩
      Gen.tobj_bn_copy.body .normal s' ∧
      (∃ b', s'.mem db = some b' ∧ b'.length = dblk.length ∧
        BnCells b' L 64 ∧ BnCount b' n) ∧
      (∀ x, x ≠ db → s'.mem x = m x) := by
  let s0 : State := ⟨frameLocals Gen.tobj_bn_copy.params [.ptr db 0, .ptr sb 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr db 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_copy, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr sb 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_copy, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hs1 : ExS Gen.prog s0 (.set 2 (.const (.int ⟨32, true⟩ 0))) .normal
      { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) } := ExS.set (EvE.const _)
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ 0) }
  have hinv : BcInv m db sb dblk L 64 s1 := by
    refine ⟨Nat.le_refl _, ?_, ?_, ?_, rfl, ⟨dblk, hd, rfl, ?_⟩, fun _ _ => rfl⟩
    · simpa [s1, Locals.upd] using l0
    · simpa [s1, Locals.upd] using l1
    · simp [s1, Locals.upd]
    · intro i hi; omega
  obtain ⟨sf, hl, hq⟩ := bc_loop m db sb dblk sblk L hne hs hslen hdlen hL hLb s1 hinv
  obtain ⟨_, lf0, lf1, _, hrof, ⟨bc, hmc, hbcl, hcc⟩, hrestf⟩ := hq
  have hbclen : 260 ≤ bc.length := by omega
  have hsm : sf.mem sb = some sblk := by rw [hrestf sb (Ne.symm hne)]; exact hs
  have hdf : EvE Gen.prog sf (.field (.var 0) 256) (.ptr db 256) :=
    fa_at sf (.var 0) db 256 bc (EvE.var lf0) hmc (by omega)
  have hsf : EvE Gen.prog sf (.field (.var 1) 256) (.ptr sb 256) :=
    fa_at sf (.var 1) sb 256 sblk (EvE.var lf1) hsm (by omega)
  have hld : EvE Gen.prog sf (.load (.int ⟨32, true⟩) (.field (.var 1) 256)) (.int ⟨32, true⟩ n) :=
    EvE.load hsf (load_i32_at sf.mem sb 256 sblk n hsm (by omega) hn hnb)
  have hst := store_int sf.mem db 256 bc hmc ⟨32, true⟩ n (by simp [IntTy.bytes]; omega)
  have hstore : ExS Gen.prog sf
      (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
      .normal { sf with mem := sf.mem.upd db (splice bc 256 (encodeLE 4 n)) } :=
    ExS.store hdf hld hrof (by simpa [IntTy.bytes] using hst)
  refine ⟨{ sf with mem := sf.mem.upd db (splice bc 256 (encodeLE 4 n)) }, ?_,
    ⟨splice bc 256 (encodeLE 4 n), Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
  · have hbody : Gen.tobj_bn_copy.body =
        .seq (.seq (.set 2 (.const (.int ⟨32, true⟩ 0))) (.loop bcBody bcStep))
          (.store (.int ⟨32, true⟩) (.field (.var 0) 256)
            (.load (.int ⟨32, true⟩) (.field (.var 1) 256))) := rfl
    rw [hbody]
    exact ExS.seq (ExS.seq hs1 hl) hstore
  · rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbcl
  · intro i hi
    rw [bnLimb_write_count bc i n hi hbclen]
    exact hcc i (by omega)
  · exact bnCount_write_same bc n hbclen
  · intro x hx
    show (sf.mem.upd db _) x = _
    rw [Mem.upd_ne _ _ hx]
    exact hrestf x hx

end Obj.C.Proofs
