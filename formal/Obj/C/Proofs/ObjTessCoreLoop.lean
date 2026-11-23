import Obj.C.Proofs.ObjTessCoreErr
import Obj.C.Proofs.ObjScale2d
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### The `is_finite` prepass loop of `tobj_tess_polygon_core_d` (loop 0)

`for (i = 0; i < 3*n; i++) if (!is_finite(desc->points[i])) return 2;`
Proved on the all-finite path: the loop exits normally with `i = 3*n`. -/

/-- Body of the prepass loop (generated). -/
def coreLoopBody : Stmt :=
  .ite (.bin .lt (some ⟨32, false⟩) (.var 3)
      (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
    (.ite (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f64
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))]))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
    .brk

/-- Step of the prepass loop (generated). -/
def coreLoopStep : Stmt :=
  .set 3 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 3))
    (.const (.int ⟨32, false⟩ 1))))

theorem coreLoop_eq : Gen.tobj_tess_polygon_core_d_loop0 = .loop coreLoopBody coreLoopStep := rfl

/-- **Prepass loop, all-finite path.**  Every `points[i]` (`i < 3n`) holds a finite
    binary64 value, so the loop never returns and exits with `i = 3n`. -/
theorem core_d_loop0_ok (s0 : State) (db pb n : Nat) (dblk pblk : Block) (gp : Nat → Nat)
    (l0 : s0.locals 0 = some (.ptr db 0)) (l2 : s0.locals 2 = some (.int ⟨32, false⟩ n))
    (l3 : s0.locals 3 = some (.int ⟨32, false⟩ 0))
    (hdb : s0.mem db = some dblk) (hdl : 8 ≤ dblk.length)
    (hdpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpb : s0.mem pb = some pblk) (hpbl : 8 * (3 * n) ≤ pblk.length)
    (hpbb : pb < 4294967295)
    (hcell : ∀ i, i < 3 * n → (pblk.drop (i * 8)).take 8 = encodeLE 8 (gp i))
    (hgb : ∀ i, gp i < 2 ^ 64) (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hn : 3 * n < 4294967296) (hro : s0.ro = false) :
    ∃ s', ExS Gen.prog s0 Gen.tobj_tess_polygon_core_d_loop0 .normal s' ∧
      s'.locals 3 = some (.int ⟨32, false⟩ (3 * n)) ∧ s'.mem = s0.mem ∧ s'.ro = false ∧
      (∀ t, t ≠ 3 → s'.locals t = s0.locals t) := by
  -- one iteration with 0 <= i < 3n: the body completes normally, state unchanged
  have body_ok : ∀ i s, i < 3 * n → s.locals 3 = some (.int ⟨32, false⟩ i) →
      s.locals 2 = some (.int ⟨32, false⟩ n) → s.locals 0 = some (.ptr db 0) →
      s.mem = s0.mem → ExS Gen.prog s coreLoopBody .normal s := by
    intro i s hi l3s l2s l0s hmem
    have hdbs : s.mem db = some dblk := by rw [hmem]; exact hdb
    have hpbs : s.mem pb = some pblk := by rw [hmem]; exact hpb
    have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 3)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
        (boolVal (decide (i < 3 * n))) :=
      EvE.bin (EvE.var l3s)
        (EvE.bin (EvE.const _) (EvE.var l2s) (u32_mul_val 3 n (by omega) (by omega) (by omega)))
        (u32_lt_val i (3 * n) (by omega) (by omega))
    have hd : decide (i < 3 * n) = true := by simpa using hi
    have hpt : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
      EvE.load (fa_at s (.var 0) db 0 dblk (EvE.var l0s) hdbs (by omega))
        (load_ptr_at_drop s.mem db 0 dblk pb 0 hdbs hpbb (by omega) (by omega) hdpts)
    have hidx : EvE Gen.prog s (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8)
        (.ptr pb (0 + i * 8)) :=
      EvE.index hpt (EvE.var l3s)
        (by simp [ptrAddN, hpbs]; omega)
    have hld : EvE Gen.prog s (.load .f64 (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))
        (.f64 (gp i)) :=
      EvE.load hidx (load_f64_bits s.mem pb pblk (0 + i * 8) (gp i) hpbs (hgb i)
        (by rw [Nat.zero_add]; exact hcell i hi))
    have hcall := is_finite_call s _ (gp i) hld
    rw [if_pos (hfin i hi)] at hcall
    have hnot : EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f64
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))])) (boolVal false) :=
      EvE.un hcall (by simp [evalUn, truthy, boolVal])
    have inner : ExS Gen.prog s (.ite (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f64
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))]))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip) .normal s :=
      ExS.ite hnot (truthy_boolVal_cdx false) ExS.skip
    unfold coreLoopBody
    rw [hd] at hcond
    exact ExS.ite hcond (truthy_boolVal_cdx true) inner
  -- invariant: i = 3n - k, frame, memory and ro preserved, k <= 3n
  let P : Nat → State → Prop := fun k s =>
    s.locals 3 = some (.int ⟨32, false⟩ (3 * n - k)) ∧
    (∀ t, t ≠ 3 → s.locals t = s0.locals t) ∧ s.mem = s0.mem ∧ s.ro = false ∧ k ≤ 3 * n
  have hinv : P (3 * n) s0 := by
    refine ⟨?_, fun _ _ => rfl, rfl, hro, Nat.le_refl _⟩
    rw [Nat.sub_self]; exact l3
  have hstep : ∀ k s, P (k + 1) s → ∃ s1 s2,
      ExS Gen.prog s coreLoopBody .normal s1 ∧ ExS Gen.prog s1 coreLoopStep .normal s2 ∧
      P k s2 := by
    intro k s hP
    obtain ⟨hl3, hfr, hmem, hro', hk⟩ := hP
    have hi : 3 * n - (k + 1) < 3 * n := by omega
    have hbody := body_ok (3 * n - (k + 1)) s hi hl3 (by rw [hfr 2 (by omega)]; exact l2) (by rw [hfr 0 (by omega)]; exact l0) hmem
    have hs : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 3)) (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨32, false⟩ (3 * n - (k + 1) + 1)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var hl3) (cast_u32_u32 _ (by omega)))
        (EvE.const _) (u32_add_val _ 1 (by omega))) (cast_u32_u32 _ (by omega))
    obtain ⟨s2, h2, hm2, hr2, l3_2, k2⟩ := set1_exs 3 _ _ s hs
    refine ⟨s, s2, hbody, h2, ?_⟩
    have e : 3 * n - (k + 1) + 1 = 3 * n - k := by omega
    refine ⟨?_, fun t ht => (k2 t ht).trans (hfr t ht), hm2.trans hmem, hr2.trans hro', by omega⟩
    rw [l3_2, e]
  have hexit : ∀ s, P 0 s → ∃ s1, ExS Gen.prog s coreLoopBody .brk s1 ∧ (P 0 s1) := by
    intro s hP
    have hl3 : s.locals 3 = some (.int ⟨32, false⟩ (3 * n)) := by
      have h := hP.1
      rw [Nat.sub_zero] at h
      exact h
    have hl2 : s.locals 2 = some (.int ⟨32, false⟩ n) := (hP.2.1 2 (by decide)).trans l2
    have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 3)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
        (boolVal (decide (3 * n < 3 * n))) :=
      EvE.bin (EvE.var hl3)
        (EvE.bin (EvE.const _) (EvE.var hl2) (u32_mul_val 3 n (by omega) (by omega) (by omega)))
        (u32_lt_val (3 * n) (3 * n) (by omega) (by omega))
    have hf : decide (3 * n < 3 * n) = false := by simp
    refine ⟨s, ?_, hP⟩
    unfold coreLoopBody
    refine ExS.ite hcond (truthy_boolVal_cdx _) ?_
    rw [hf]
    exact ExS.brk
  obtain ⟨s', hloop, hQ⟩ := ExS.loop_decreasing_post (p := Gen.prog) (body := coreLoopBody)
    (step := coreLoopStep) (P := P) (Q := P 0) (n := 3 * n) (s := s0) hinv hstep hexit
  refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
  · rw [coreLoop_eq]; exact hloop
  · obtain ⟨hl3, _, _, _, _⟩ := hQ; rw [Nat.sub_zero] at hl3; exact hl3
  · exact hQ.2.2.1
  · exact hQ.2.2.2.1
  · exact hQ.2.1

end Obj.C.Proofs
