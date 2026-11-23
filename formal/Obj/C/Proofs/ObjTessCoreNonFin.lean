import Obj.C.Proofs.ObjTessCoreLoop
namespace Obj.C.Proofs
open Obj.C Obj

/-- **Prepass loop, non-finite path.**  The first non-finite `points[i0]` makes the
    loop body return 2, so the whole loop returns 2. -/
theorem core_d_loop0_nonfinite (s0 : State) (db pb n i0 : Nat) (dblk pblk : Block)
    (gp : Nat → Nat)
    (l0 : s0.locals 0 = some (.ptr db 0)) (l2 : s0.locals 2 = some (.int ⟨32, false⟩ n))
    (l3 : s0.locals 3 = some (.int ⟨32, false⟩ 0))
    (hdb : s0.mem db = some dblk) (hdl : 8 ≤ dblk.length)
    (hdpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpb : s0.mem pb = some pblk) (hpbl : 8 * (3 * n) ≤ pblk.length)
    (hpbb : pb < 4294967295)
    (hcell : ∀ i, i < 3 * n → (pblk.drop (i * 8)).take 8 = encodeLE 8 (gp i))
    (hgb : ∀ i, gp i < 2 ^ 64)
    (hn : 3 * n < 4294967296) (hro : s0.ro = false)
    (hi0 : i0 < 3 * n) (hfin : ∀ i, i < i0 → isFiniteBits (gp i) = true)
    (hnon : isFiniteBits (gp i0) = false) :
    ∃ s', ExS Gen.prog s0 Gen.tobj_tess_polygon_core_d_loop0
      (.ret (some (.int ⟨32, false⟩ 2))) s' ∧ s'.mem = s0.mem := by
  -- an iteration with a finite element completes normally
  have body_normal : ∀ i s, i < 3 * n → isFiniteBits (gp i) = true →
      s.locals 3 = some (.int ⟨32, false⟩ i) → s.locals 2 = some (.int ⟨32, false⟩ n) →
      s.locals 0 = some (.ptr db 0) → s.mem = s0.mem →
      ExS Gen.prog s coreLoopBody .normal s := by
    intro i s hi hfi l3s l2s l0s hmem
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
      EvE.index hpt (EvE.var l3s) (by simp [ptrAddN, hpbs]; omega)
    have hld : EvE Gen.prog s (.load .f64 (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))
        (.f64 (gp i)) :=
      EvE.load hidx (load_f64_bits s.mem pb pblk (0 + i * 8) (gp i) hpbs (hgb i)
        (by rw [Nat.zero_add]; exact hcell i hi))
    have hcall := is_finite_call s _ (gp i) hld
    rw [if_pos hfi] at hcall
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
  -- the element i0 is non-finite: the body returns 2
  have body_ret : ∀ s, s.locals 3 = some (.int ⟨32, false⟩ i0) →
      s.locals 2 = some (.int ⟨32, false⟩ n) → s.locals 0 = some (.ptr db 0) →
      s.mem = s0.mem → ExS Gen.prog s coreLoopBody (.ret (some (.int ⟨32, false⟩ 2))) s := by
    intro s l3s l2s l0s hmem
    have hdbs : s.mem db = some dblk := by rw [hmem]; exact hdb
    have hpbs : s.mem pb = some pblk := by rw [hmem]; exact hpb
    have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 3)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
        (boolVal (decide (i0 < 3 * n))) :=
      EvE.bin (EvE.var l3s)
        (EvE.bin (EvE.const _) (EvE.var l2s) (u32_mul_val 3 n (by omega) (by omega) (by omega)))
        (u32_lt_val i0 (3 * n) (by omega) (by omega))
    have hd : decide (i0 < 3 * n) = true := by simpa using hi0
    have hpt : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
      EvE.load (fa_at s (.var 0) db 0 dblk (EvE.var l0s) hdbs (by omega))
        (load_ptr_at_drop s.mem db 0 dblk pb 0 hdbs hpbb (by omega) (by omega) hdpts)
    have hidx : EvE Gen.prog s (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8)
        (.ptr pb (0 + i0 * 8)) :=
      EvE.index hpt (EvE.var l3s) (by simp [ptrAddN, hpbs]; omega)
    have hld : EvE Gen.prog s (.load .f64 (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))
        (.f64 (gp i0)) :=
      EvE.load hidx (load_f64_bits s.mem pb pblk (0 + i0 * 8) (gp i0) hpbs (hgb i0)
        (by rw [Nat.zero_add]; exact hcell i0 hi0))
    have hcall := is_finite_call s _ (gp i0) hld
    rw [if_neg (by simp [hnon])] at hcall
    have hnot : EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f64
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))])) (boolVal true) :=
      EvE.un hcall (by simp [evalUn, truthy, boolVal])
    have inner : ExS Gen.prog s (.ite (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f64
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 8))]))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
        (.ret (some (.int ⟨32, false⟩ 2))) s :=
      ExS.ite hnot (truthy_boolVal_cdx true)
        (ExS.ret (EvE.cast (EvE.const _) (cast_u32_i32_const 2 (by omega))))
    unfold coreLoopBody
    rw [hd] at hcond
    exact ExS.ite hcond (truthy_boolVal_cdx true) inner
  -- induction on the number of iterations still to run before i0
  have key : ∀ d s, d ≤ i0 → s.locals 3 = some (.int ⟨32, false⟩ (i0 - d)) →
      s.locals 2 = some (.int ⟨32, false⟩ n) → s.locals 0 = some (.ptr db 0) →
      s.mem = s0.mem →
      ∃ s', ExS Gen.prog s (.loop coreLoopBody coreLoopStep) (.ret (some (.int ⟨32, false⟩ 2))) s' ∧
        s'.mem = s0.mem := by
    intro d
    induction d with
    | zero =>
      intro s _ hl3 hl2 hl0 hm
      refine ⟨s, ExS.loop_ret ?_, hm⟩
      rw [Nat.sub_zero] at hl3
      exact body_ret s hl3 hl2 hl0 hm
    | succ d ih =>
      intro s hd hl3 hl2 hl0 hm
      have hb := body_normal (i0 - (d + 1)) s (by omega) (hfin _ (by omega)) hl3 hl2 hl0 hm
      have hs : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 3)) (.const (.int ⟨32, false⟩ 1))))
          (.int ⟨32, false⟩ (i0 - (d + 1) + 1)) :=
        EvE.cast (EvE.bin (EvE.cast (EvE.var hl3) (cast_u32_u32 _ (by omega)))
          (EvE.const _) (u32_add_val _ 1 (by omega))) (cast_u32_u32 _ (by omega))
      obtain ⟨s2, h2, hm2, hr2, l3_2, k2⟩ := set1_exs 3 _ _ s hs
      have e : i0 - (d + 1) + 1 = i0 - d := by omega
      have l3' : s2.locals 3 = some (.int ⟨32, false⟩ (i0 - d)) := by rw [l3_2, e]
      have l2' : s2.locals 2 = some (.int ⟨32, false⟩ n) := (k2 2 (by omega)).trans hl2
      have l0' : s2.locals 0 = some (.ptr db 0) := (k2 0 (by omega)).trans hl0
      have hm' : s2.mem = s0.mem := hm2.trans hm
      obtain ⟨s', hl, hms⟩ := ih s2 (by omega) l3' l2' l0' hm'
      exact ⟨s', ExS.loop_next hb (Or.inl rfl) h2 hl, hms⟩
  obtain ⟨s', hl, hms⟩ := key i0 s0 (Nat.le_refl _) (by rw [Nat.sub_self]; exact l3) l2 l0 rfl
  exact ⟨s', by rw [coreLoop_eq]; exact hl, hms⟩

end Obj.C.Proofs
