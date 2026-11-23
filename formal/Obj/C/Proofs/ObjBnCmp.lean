import Obj.C.Proofs.ObjBnTrim
import Obj.C.Proofs.ObjRun2dPred
import Obj.C.Proofs.ObjScale2d
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_cmp` (fid 68)

```
if (a->n != b->n) return a->n < b->n ? -1 : 1;
for (int i = a->n - 1; i >= 0; i--)
  if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
return 0;
```
The translated function is read-only; it returns `bnSignVal (bnCmpSpec …)`. -/

/-- An `int` result in `{-1, 0, 1}` as the translated `i32` value. -/
def bnSignVal (r : Int) : Val := .int ⟨32, true⟩ (if r < 0 then 4294967295 else r.toNat)

/-- Compare limbs `k-1 … 0` from the top. -/
def bnCmpFrom (LA LB : Nat → Nat) : Nat → Int
  | 0 => 0
  | k + 1 => if LA k ≠ LB k then (if LA k < LB k then -1 else 1) else bnCmpFrom LA LB k

/-- Pure `tobj_bn_cmp`: limb counts first, then limbs from the top. -/
def bnCmpSpec (LA LB : Nat → Nat) (na nb : Nat) : Int :=
  if na ≠ nb then (if na < nb then -1 else 1) else bnCmpFrom LA LB na

theorem i32_neg1_val :
    evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ 1) = .ok (.int ⟨32, true⟩ 4294967295) := by
  simp [evalUn, intOf, arith, IntTy.toInt, IntTy.inRange, IntTy.minVal, IntTy.maxVal,
    IntTy.wrap, IntTy.modulus]

theorem i32_ne_val (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ne (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (boolVal (decide (a ≠ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ a from by omega, show ¬ 2147483648 ≤ b from by omega]
  by_cases h : a = b
  · simp [h]
  · have h' : (a : Int) ≠ (b : Int) := by omega
    simp [h, h']

theorem i32_lt_val (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (boolVal (decide (a < b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ a from by omega, show ¬ 2147483648 ≤ b from by omega]

/-- The scan index `k - 1` as the translated `i32` (`-1` when `k = 0`). -/
def bcIdx (k : Nat) : Nat := if k = 0 then 4294967295 else k - 1

theorem i32_ge0_val (k : Nat) (hk : k ≤ 64) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ (bcIdx k)) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (k ≠ 0))) := by
  unfold bcIdx
  by_cases h : k = 0
  · subst h
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind]
  · simp only [h, ite_false]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
      show ¬ 2147483648 ≤ k - 1 from by omega, h]

theorem i32_dec_idx (k : Nat) (hk : k ≤ 64) (hk0 : k ≠ 0) :
    evalBin .sub (some ⟨32, true⟩) (.int ⟨32, true⟩ (k - 1)) (.int ⟨32, true⟩ 1) =
      .ok (.int ⟨32, true⟩ (bcIdx (k - 1))) := by
  unfold bcIdx
  by_cases h : k - 1 = 0
  · rw [if_pos h, h]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
      IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind]
  · rw [if_neg h]
    exact i32_sub_val (k - 1) 1 (by omega) (by omega) (by omega)

def bcmpBody : Stmt :=
  .ite (.bin .ge (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 0)))
    (.ite (.bin .ne (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 2) 4))
        (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4)))
      (.ret (some (.cond (.bin .lt (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 2) 4))
          (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4)))
        (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 1)))))
      .skip) .brk

def bcmpStep : Stmt :=
  .set 2 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
    (.const (.int ⟨32, true⟩ 1))))

theorem bcmp_loop_ast : Gen.tobj_bn_cmp_loop0 = .loop bcmpBody bcmpStep := rfl

/-- Outcome of the scan loop from `k` remaining limbs. -/
def bcOut (LA LB : Nat → Nat) (k : Nat) : Outcome :=
  if bnCmpFrom LA LB k = 0 then .normal else .ret (some (bnSignVal (bnCmpFrom LA LB k)))

theorem bcmp_scan (ab bb : Nat) (blkA blkB : Block) (LA LB : Nat → Nat)
    (hA : BnCells blkA LA 64) (hB : BnCells blkB LB 64)
    (hAb : ∀ i, i < 64 → LA i < 4294967296) (hBb : ∀ i, i < 64 → LB i < 4294967296)
    (hla : 260 ≤ blkA.length) (hlb : 260 ≤ blkB.length) :
    ∀ k s, k ≤ 64 → s.locals 0 = some (.ptr ab 0) → s.locals 1 = some (.ptr bb 0) →
      s.locals 2 = some (.int ⟨32, true⟩ (bcIdx k)) →
      s.mem ab = some blkA → s.mem bb = some blkB →
      ∃ s', ExS Gen.prog s (.loop bcmpBody bcmpStep) (bcOut LA LB k) s' ∧ s'.mem = s.mem := by
  intro k
  induction k with
  | zero =>
    intro s _ l0 l1 l2 hma hmb
    have hg : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 0)))
        (boolVal false) := by
      have := EvE.bin (p := Gen.prog) (EvE.var l2) (EvE.const _) (i32_ge0_val 0 (by omega))
      simpa using this
    refine ⟨s, ?_, rfl⟩
    have hb : ExS Gen.prog s bcmpBody .brk s := by
      unfold bcmpBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk
    simpa [bcOut, bnCmpFrom] using ExS.loop_brk (step := bcmpStep) hb
  | succ k ih =>
    intro s hk l0 l1 l2 hma hmb
    have hk' : k < 64 := by omega
    have l2' : s.locals 2 = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using l2
    have hg : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 0)))
        (boolVal true) := by
      have := EvE.bin (p := Gen.prog) (EvE.var l2) (EvE.const _) (i32_ge0_val (k + 1) hk)
      simpa using this
    have hia := bn_limb_index s 0 ab blkA k l0 hma hla hk' 2 l2'
    have hib := bn_limb_index s 1 bb blkB k l1 hmb hlb hk' 2 l2'
    have hlda : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 2) 4))
        (.int ⟨32, false⟩ (LA k)) :=
      EvE.load hia (load_u32_at s.mem ab (4 * k) blkA (LA k) hma (by omega) (hA k hk') (hAb k hk'))
    have hldb : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4))
        (.int ⟨32, false⟩ (LB k)) :=
      EvE.load hib (load_u32_at s.mem bb (4 * k) blkB (LB k) hmb (by omega) (hB k hk') (hBb k hk'))
    have hne := EvE.bin hlda hldb (ne_u32 (LA k) (LB k))
    by_cases hd : LA k ≠ LB k
    · -- early return
      rw [show decide (LA k ≠ LB k) = true from by simpa using hd] at hne
      have hlt := EvE.bin hlda hldb (lt_u32 (LA k) (LB k))
      have hval : EvE Gen.prog s (.cond (.bin .lt (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 2) 4))
          (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 2) 4)))
          (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 1)))
          (bnSignVal (if LA k < LB k then -1 else 1)) := by
        refine EvE.cond hlt (truthy_boolVal _) ?_
        by_cases hl : LA k < LB k
        · simp only [hl, decide_true, ite_true]
          simpa [bnSignVal] using EvE.un (EvE.const (s := s) (p := Gen.prog) _) i32_neg1_val
        · simp only [hl, decide_false, if_false]
          simpa [bnSignVal] using (EvE.const (s := s) (p := Gen.prog) (.int ⟨32, true⟩ 1))
      have hb : ExS Gen.prog s bcmpBody
          (.ret (some (bnSignVal (if LA k < LB k then -1 else 1)))) s := by
        unfold bcmpBody
        exact ExS.ite hg (bc := true) (truthy_boolVal true)
          (ExS.ite hne (bc := true) (truthy_boolVal true) (ExS.ret hval))
      refine ⟨s, ?_, rfl⟩
      have hspec : bnCmpFrom LA LB (k + 1) = if LA k < LB k then -1 else 1 := by
        simp [bnCmpFrom, hd]
      have hnz : bnCmpFrom LA LB (k + 1) ≠ 0 := by
        rw [hspec]; split <;> decide
      have hout : bcOut LA LB (k + 1) =
          .ret (some (bnSignVal (if LA k < LB k then -1 else 1))) := by
        unfold bcOut; rw [if_neg hnz, hspec]
      rw [hout]
      exact ExS.loop_ret hb
    · -- equal limb: continue with `k`
      have hdeq : LA k = LB k := by simpa using hd
      rw [show decide (LA k ≠ LB k) = false from by simpa using hdeq] at hne
      have hb : ExS Gen.prog s bcmpBody .normal s := by
        unfold bcmpBody
        exact ExS.ite hg (bc := true) (truthy_boolVal true)
          (ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip)
      have hsub : EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.var 2)) (.const (.int ⟨32, true⟩ 1))))
          (.int ⟨32, true⟩ (bcIdx k)) := by
        have h1 := EvE.bin (p := Gen.prog) (EvE.cast (EvE.var l2') (bnCast_i32_i32 k (by omega)))
          (EvE.const (.int ⟨32, true⟩ 1)) (i32_dec_idx (k + 1) hk (by omega))
        simp only [Nat.add_sub_cancel] at h1
        refine EvE.cast h1 ?_
        unfold bcIdx
        split
        · simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
        · exact bnCast_i32_i32 (k - 1) (by omega)
      let s2 : State := { s with locals := s.locals.upd 2 (.int ⟨32, true⟩ (bcIdx k)) }
      have hst : ExS Gen.prog s bcmpStep .normal s2 := by
        unfold bcmpStep; exact ExS.set hsub
      obtain ⟨s', hl, hm'⟩ := ih s2 (by omega) (by simpa [s2, Locals.upd] using l0)
        (by simpa [s2, Locals.upd] using l1) (by simp [s2, Locals.upd]) hma hmb
      refine ⟨s', ?_, hm'⟩
      have hout : bcOut LA LB (k + 1) = bcOut LA LB k := by
        simp [bcOut, bnCmpFrom, hdeq]
      rw [hout]
      exact ExS.loop_next hb (Or.inl rfl) hst hl

/-- **`tobj_bn_cmp` refines `bnCmpSpec`.** For bignums held in two 260-byte
    blocks (cells `LA`, `LB`, counts `na`, `nb ≤ 64`), the translated body returns
    `bnSignVal (bnCmpSpec LA LB na nb)` in any read-only mode and changes no memory. -/
theorem tobj_bn_cmp_refines (m : Mem) (ro : Bool) (ab bb : Nat) (blkA blkB : Block)
    (LA LB : Nat → Nat) (na nb : Nat)
    (hma : m ab = some blkA) (hmb : m bb = some blkB)
    (hla : 260 ≤ blkA.length) (hlb : 260 ≤ blkB.length)
    (hA : BnCells blkA LA 64) (hB : BnCells blkB LB 64)
    (hAb : ∀ i, i < 64 → LA i < 4294967296) (hBb : ∀ i, i < 64 → LB i < 4294967296)
    (hna : BnCount blkA na) (hnb : BnCount blkB nb) (hna64 : na ≤ 64) (hnb64 : nb ≤ 64) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_cmp.params [.ptr ab 0, .ptr bb 0], m, ro⟩
      Gen.tobj_bn_cmp.body (.ret (some (bnSignVal (bnCmpSpec LA LB na nb)))) s' ∧
      s'.mem = m := by
  let s0 : State := ⟨frameLocals Gen.tobj_bn_cmp.params [.ptr ab 0, .ptr bb 0], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_cmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr bb 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_cmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hnaE : EvE Gen.prog s0 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ na) :=
    EvE.load (fa_at s0 (.var 0) ab 256 blkA (EvE.var l0) hma (by omega))
      (load_i32_at m ab 256 blkA na hma (by omega) hna (by omega))
  have hnbE : EvE Gen.prog s0 (.load (.int ⟨32, true⟩) (.field (.var 1) 256)) (.int ⟨32, true⟩ nb) :=
    EvE.load (fa_at s0 (.var 1) bb 256 blkB (EvE.var l1) hmb (by omega))
      (load_i32_at m bb 256 blkB nb hmb (by omega) hnb (by omega))
  have hneq := EvE.bin hnaE hnbE (i32_ne_val na nb (by omega) (by omega))
  have hbody : Gen.tobj_bn_cmp.body =
      .seq (.ite (.bin .ne (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
          (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
        (.ret (some (.cond (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
            (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
          (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 1))))) .skip)
        (.seq (.seq (.set 2 (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
            (.const (.int ⟨32, true⟩ 1)))) (.loop bcmpBody bcmpStep))
          (.ret (some (.const (.int ⟨32, true⟩ 0))))) := rfl
  rw [hbody]
  by_cases hcnt : na ≠ nb
  · rw [show decide (na ≠ nb) = true from by simpa using hcnt] at hneq
    have hlt := EvE.bin hnaE hnbE (i32_lt_val na nb (by omega) (by omega))
    have hval : EvE Gen.prog s0 (.cond (.bin .lt (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
        (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 1)))
        (bnSignVal (bnCmpSpec LA LB na nb)) := by
      refine EvE.cond hlt (truthy_boolVal _) ?_
      by_cases hl : na < nb
      · simp only [hl, decide_true, ite_true]
        simpa [bnSignVal, bnCmpSpec, hcnt, hl] using
          EvE.un (EvE.const (s := s0) (p := Gen.prog) _) i32_neg1_val
      · simp only [hl, decide_false, if_false]
        simpa [bnSignVal, bnCmpSpec, hcnt, hl] using
          (EvE.const (s := s0) (p := Gen.prog) (.int ⟨32, true⟩ 1))
    exact ⟨s0, ExS.seq_ret (ExS.ite hneq (bc := true) (truthy_boolVal true) (ExS.ret hval)), rfl⟩
  · have heq : na = nb := by simpa using hcnt
    rw [show decide (na ≠ nb) = false from by simpa using heq] at hneq
    have hspec : bnCmpSpec LA LB na nb = bnCmpFrom LA LB na := by simp [bnCmpSpec, heq]
    -- initial index `na - 1`, i.e. `bcIdx na`
    have hidx : EvE Gen.prog s0 (.bin .sub (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))
        (.int ⟨32, true⟩ (bcIdx na)) := by
      by_cases h0 : na = 0
      · subst h0
        have := EvE.bin hnaE (EvE.const (.int ⟨32, true⟩ 1)) (by
          show evalBin .sub (some ⟨32, true⟩) (.int ⟨32, true⟩ 0) (.int ⟨32, true⟩ 1) =
            .ok (.int ⟨32, true⟩ 4294967295)
          simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
            IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind])
        simpa [bcIdx] using this
      · have := EvE.bin hnaE (EvE.const (.int ⟨32, true⟩ 1))
          (i32_sub_val na 1 (by omega) (by omega) (by omega))
        rw [show bcIdx na = na - 1 from by simp [bcIdx, h0]]
        exact this
    let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ (bcIdx na)) }
    have hset : ExS Gen.prog s0 (.set 2 (.bin .sub (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 1)))) .normal s1 :=
      ExS.set hidx
    have hpre : ExS Gen.prog s0 (.ite (.bin .ne (some ⟨32, true⟩)
        (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
        (.ret (some (.cond (.bin .lt (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
            (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
          (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 1))))) .skip)
        .normal s0 := ExS.ite hneq (bc := false) (truthy_boolVal false) ExS.skip
    obtain ⟨s', hl, hm'⟩ := bcmp_scan ab bb blkA blkB LA LB hA hB hAb hBb hla hlb na s1 hna64
      (by simpa [s1, Locals.upd] using l0) (by simpa [s1, Locals.upd] using l1)
      (by simp [s1, Locals.upd]) hma hmb
    by_cases hz : bnCmpFrom LA LB na = 0
    · have hout : bcOut LA LB na = .normal := by simp [bcOut, hz]
      rw [hout] at hl
      have hret : ExS Gen.prog s' (.ret (some (.const (.int ⟨32, true⟩ 0))))
          (.ret (some (bnSignVal (bnCmpSpec LA LB na nb)))) s' := by
        rw [hspec, hz]
        simpa [bnSignVal] using ExS.ret (EvE.const (s := s') (p := Gen.prog) (.int ⟨32, true⟩ 0))
      exact ⟨s', ExS.seq hpre (ExS.seq (ExS.seq hset hl) hret), hm'⟩
    · have hout : bcOut LA LB na = .ret (some (bnSignVal (bnCmpSpec LA LB na nb))) := by
        simp [bcOut, hz, hspec]
      rw [hout] at hl
      exact ⟨s', ExS.seq hpre (ExS.seq_ret (ExS.seq hset hl)), hm'⟩

end Obj.C.Proofs
