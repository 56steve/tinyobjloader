import Obj.C.Proofs.ObjTessCoreBodyCheck
namespace Obj.C.Proofs
open Obj.C Obj

/-- The n=3 status value `if triDegenerate(...) then 1 else 0` (local 12 after the n=3 branch). -/
def n3Status (g : Nat → Nat × Nat) : Nat :=
  if triDegenerate (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2))
      (scaleFold g 0 3) then 1 else 0

/-- **n=3 tail of `tobj_tess_polygon_core_d` (after the projection).**  Given the n=3
    preconditions of `n3_then_exs` (on the state after the `*1013 = 0` store), the tail
    returns the epilogue status. -/
theorem core_tail_n3_with (s : State) (ob wb pb po rb oo kk : Nat)
    (tail oblk pblk rblk : Block) (gpts : Nat → Nat) (g : Nat → Nat × Nat) (B : Bool) (N4 : Stmt)
    (l1 : s.locals 1 = some (.ptr rb 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ 3))
    (l4 : s.locals 4 = some (.int ⟨32, false⟩ (3 - 2)))
    (l6 : s.locals 6 = some (.ptr ob oo))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (l11 : s.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hpo : pb ≠ ob) (hpk : pb ≠ 1013) (hwo : wb ≠ ob) (hwk : wb ≠ 1013)
    (hlenp : po + 16 * 3 ≤ pblk.length)
    (hloadx : ∀ i, i < 3 → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < 3 → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hob : s.mem ob = some oblk) (hlen : 12 * (0 + 1) ≤ oblk.length)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne : ob ≠ 1013) (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob)
    (hoo0 : oo = 0) (hk4 : (3 - 2) < 4294967296) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (coreTailTopWith n3ThenGen N4 run54Gen)
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n3Status g = 0)) then 1 else n3Status g))))
      s' := by
  subst hoo0
  -- *(1013) = 0
  have hv0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) cast_u32_i32_zero
  obtain ⟨s1, h1, hm1, hr1, lk1⟩ :=
    store_intK_exs s ⟨32, false⟩ 4 rfl (.const (.ptr 1013 0))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) 1013 0 (encodeLE 4 kk) 0
      (EvE.const _) hv0 hkb (by rw [encodeLE_length]; omega) hro
  have hd1 : (encodeLE 4 kk).drop (0 + 4) = [] :=
    List.drop_eq_nil_of_le (by rw [encodeLE_length]; omega)
  have hmem1013 : s1.mem 1013 = some (encodeLE 4 0) := by
    rw [hm1, Mem.upd_same, hd1]
    simp
  have hmo : ∀ b, b ≠ 1013 → s1.mem b = s.mem b := fun b hb' => by rw [hm1, Mem.upd_ne _ _ hb']
  have hro1 : s1.ro = false := by rw [hr1, hro]
  have l1_1 : s1.locals 1 = some (.ptr rb 0) := by rw [lk1]; exact l1
  have l2_1 : s1.locals 2 = some (.int ⟨32, false⟩ 3) := by rw [lk1]; exact l2
  have l4_1 : s1.locals 4 = some (.int ⟨32, false⟩ (3 - 2)) := by rw [lk1]; exact l4
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := by rw [lk1]; exact l6
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := by rw [lk1]; exact l9
  have l11_1 : s1.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) := by rw [lk1]; exact l11
  -- the n=3 branch (k = 0)
  have hmwb : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hmo wb hwk]; exact hm
  have hmpb1 : s1.mem pb = some pblk := by rw [hmo pb hpk]; exact hmpb
  have hob1 : s1.mem ob = some oblk := by rw [hmo ob hne]; exact hob
  obtain ⟨s2, hn3, hm2, hr2, hl12, hl14, hl15, hfr2⟩ :=
    n3_then_exs s1 ob pb wb po oblk pblk tail g 3 0 (by omega) (by omega) l2_1 l6_1 l9_1
      hmwb hmpb1 hb ho hpo hpk hwo hwk hne hob1 hmem1013 (by omega) hlen hlenp
      hloadx hloady hbits hx hy hro1
  have hrb2 : s2.mem rb = some rblk := by
    rw [hm2, Mem.upd_ne _ _ hrb1013, Mem.upd_ne _ _ hrbob, hmo rb hrb1013]
    exact hrb
  have hro2' : s2.ro = false := by rw [hr2, hro1]
  have l1_2 : s2.locals 1 = some (.ptr rb 0) := (hfr2 1 (by omega) (by omega) (by omega)).trans l1_1
  have l4_2 : s2.locals 4 = some (.int ⟨32, false⟩ (3 - 2)) :=
    (hfr2 4 (by omega) (by omega) (by omega)).trans l4_1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) := (hfr2 6 (by omega) (by omega) (by omega)).trans l6_1
  have l11_2 : s2.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) :=
    (hfr2 11 (by omega) (by omega) (by omega)).trans l11_1
  have hl12' : s2.locals 12 = some (.int ⟨32, false⟩ (n3Status g)) := hl12
  have hst : n3Status g < 4294967296 := by
    unfold n3Status; split <;> omega
  obtain ⟨sE, hE, _⟩ := core_d_epilogue s2 rb ob 0 (3 - 2) (n3Status g) B rblk l1_2 l4_2 l6_2 l11_2
    hl12' hrb2 hrl hro2' hst (by omega)
  have hITE : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      n3ThenGen
      (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        N4 run54Gen)) .normal s2 := by
    have c3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 2)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (boolVal (decide (3 = 3))) :=
      EvE.bin (EvE.var l2_1) (EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega)))
        (eq_u32 3 3)
    have ht3 : decide (3 = 3) = true := by decide
    refine ExS.ite c3 (truthy_boolVal_cdx _) ?_
    rw [ht3]
    simp only [↓reduceIte]
    exact hn3
  exact ⟨sE, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) hITE hE)⟩

theorem core_d_tail_n3 (s : State) (ob wb pb po rb oo kk : Nat)
    (tail oblk pblk rblk : Block) (gpts : Nat → Nat) (g : Nat → Nat × Nat) (B : Bool)
    (l1 : s.locals 1 = some (.ptr rb 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ 3))
    (l4 : s.locals 4 = some (.int ⟨32, false⟩ (3 - 2)))
    (l6 : s.locals 6 = some (.ptr ob oo))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (l11 : s.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hpo : pb ≠ ob) (hpk : pb ≠ 1013) (hwo : wb ≠ ob) (hwk : wb ≠ 1013)
    (hlenp : po + 16 * 3 ≤ pblk.length)
    (hloadx : ∀ i, i < 3 → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < 3 → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hob : s.mem ob = some oblk) (hlen : 12 * (0 + 1) ≤ oblk.length)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne : ob ≠ 1013) (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob)
    (hoo0 : oo = 0) (hk4 : (3 - 2) < 4294967296) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (coreTailTop n3ThenGen run54Gen)
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n3Status g = 0)) then 1 else n3Status g))))
      s' :=
  core_tail_n3_with s ob wb pb po rb oo kk tail oblk pblk rblk gpts g B n4ThenStmt l1 l2 l4 l6 l9 l11 hm hmpb hb ho hpo hpk hwo hwk hlenp hloadx hloady hbits hx hy hob hlen hrb hrl hkb hne hrb1013 hrbob hoo0 hk4 hro

end Obj.C.Proofs
