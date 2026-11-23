import Obj.C.Proofs.ObjTessCoreEpi
import Obj.C.Proofs.ObjFrame
import Obj.C.Proofs.ObjTessProject
namespace Obj.C.Proofs
open Obj.C Obj

/-- The n=4 status value `if (!d02 && !d13) then 1 else 0` (local 12 after the n=4 branch). -/
def n4Status (g : Nat → Nat × Nat) : Nat :=
  if (!(quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
        (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))
      && !(quadD (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)
        (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2) (n4Eps g)))
  then 1 else 0

/-- The generated tail of `tobj_tess_polygon_core_d` after the projection call:
    `*(1013) = 0`, the n==3 / n==4 / run2d dispatch, then the epilogue. -/
def coreTailTopWith (N3 N4 RUN : Stmt) : Stmt :=
  .seq (.store (.int ⟨32, false⟩) (.const (.ptr 1013 0)) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
  (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      N3
      (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        N4 RUN))
    coreEpilogue)

def coreTailTop (N3 RUN : Stmt) : Stmt := coreTailTopWith N3 n4ThenStmt RUN

theorem load_congr (m1 m2 : Mem) (b : Nat) (h : m1 b = m2 b) (ty : Ty) (o : Nat) :
    load m1 ty (.ptr b o) = load m2 ty (.ptr b o) := by
  simp only [load, readBytes, h]

/-- **n=4 tail of `tobj_tess_polygon_core_d` (after the projection).**  Given the n=4
    preconditions of `n4_then_exs` (on the state after the `*1013 = 0` store), the tail
    returns the epilogue status. -/
theorem core_d_tail_n4 (s : State) (N3 RUN : Stmt) (ob wb pb po db qb rb oo k4 kk : Nat)
    (tail oblk pblk dblk qblk rblk : Block) (gpts : Nat → Nat) (g : Nat → Nat × Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ 4)) (l4 : s.locals 4 = some (.int ⟨32, false⟩ k4))
    (l6 : s.locals 6 = some (.ptr ob oo)) (l9 : s.locals 9 = some (.ptr wb 0))
    (l11 : s.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlenp : po + 16 * 4 ≤ pblk.length)
    (hloadx : ∀ i, i < 4 → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < 4 → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
    (hdb : s.mem db = some dblk) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hqb : qb < 4294967295)
    (hmq : s.mem qb = some qblk) (hb12 : 11 * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk gpts)
    (hob : s.mem ob = some oblk) (hlen : 12 * (0 + 2) ≤ oblk.length)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hqb1013 : qb ≠ 1013) (hpb1013 : pb ≠ 1013)
    (hwb1013 : wb ≠ 1013) (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob)
    (hoo0 : oo = 0) (hk4 : k4 < 4294967296) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (coreTailTop N3 RUN)
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
      s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → s'.mem b = s.mem b) ∧
      (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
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
  have l0_1 : s1.locals 0 = some (.ptr db 0) := by rw [lk1]; exact l0
  have l1_1 : s1.locals 1 = some (.ptr rb 0) := by rw [lk1]; exact l1
  have l2_1 : s1.locals 2 = some (.int ⟨32, false⟩ 4) := by rw [lk1]; exact l2
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := by rw [lk1]; exact l6
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := by rw [lk1]; exact l9
  -- the n=4 branch on s1 (k = 0)
  have hm1wb : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hmo wb hwb1013]; exact hm
  have hmpb1 : s1.mem pb = some pblk := by rw [hmo pb hpb1013]; exact hmpb
  have hdb1' : s1.mem db = some dblk := by rw [hmo db hdb1013]; exact hdb
  have hmq1 : s1.mem qb = some qblk := by rw [hmo qb hqb1013]; exact hmq
  have hob1 : s1.mem ob = some oblk := by rw [hmo ob hne]; exact hob
  have hload1 : PtsLoad s1.mem qb 8 qblk gpts := fun t ht =>
    (load_congr s1.mem s.mem qb (hmo qb hqb1013) .f64 (t * 8)).trans (hload t ht)
  obtain ⟨s2, hn4, hw12, hm2013, hmem2, hro2, ts4, out4, hout4, hc4, htv4⟩ :=
    n4_then_exs s1 ob wb pb po db qb tail oblk pblk dblk qblk gpts g 0 l0_1 l2_1 l6_1 l9_1
      hm1wb hmpb1 hb ho hlenp hloadx hloady hbits hx hy hn012 hn023 hn123 hn130 hneps
      hdb1' hd8 hcell hqb hmq1 hb12 hload1 hne hob1 hmem1013 (by omega) hlen hro1
  -- locals and memory after the n=4 branch
  have hF1 : s2.locals 1 = s1.locals 1 := ExS.frame hn4 1 (by decide)
  have hF4 : s2.locals 4 = s1.locals 4 := ExS.frame hn4 4 (by decide)
  have hF6 : s2.locals 6 = s1.locals 6 := ExS.frame hn4 6 (by decide)
  have hF11 : s2.locals 11 = s1.locals 11 := ExS.frame hn4 11 (by decide)
  have l4_1 : s1.locals 4 = some (.int ⟨32, false⟩ k4) := by rw [lk1]; exact l4
  have l11_1 : s1.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) := by rw [lk1]; exact l11
  have l1_2 : s2.locals 1 = some (.ptr rb 0) := hF1.trans l1_1
  have l4_2 : s2.locals 4 = some (.int ⟨32, false⟩ k4) := hF4.trans l4_1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) := hF6.trans l6_1
  have l11_2 : s2.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) := hF11.trans l11_1
  have hrb2 : s2.mem rb = some rblk := by
    rw [hmem2 rb hrbob hrb1013, hmo rb hrb1013]; exact hrb
  have hw12' : s2.locals 12 = some (.int ⟨32, false⟩ (n4Status g)) := hw12
  have hst : n4Status g < 4294967296 := by
    unfold n4Status; split <;> omega
  obtain ⟨sE, hE, hEfr⟩ := core_d_epilogue s2 rb ob 0 k4 (n4Status g) B rblk l1_2 l4_2 l6_2 l11_2
    hw12' hrb2 hrl (hro2.trans hro1) hst hk4
  -- dispatch: n == 3 (not taken), n == 4 (taken)
  have hITE : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      N3
      (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        n4ThenStmt RUN)) .normal s2 := by
    have c3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 2)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (boolVal (decide (4 = 3))) :=
      EvE.bin (EvE.var l2_1) (EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega)))
        (eq_u32 4 3)
    have c4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 2)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        (boolVal (decide (4 = 4))) :=
      EvE.bin (EvE.var l2_1) (EvE.cast (EvE.const _) (cast_u32_i32_const 4 (by omega)))
        (eq_u32 4 4)
    have hf3 : decide (4 = 3) = false := by decide
    have ht4 : decide (4 = 4) = true := by decide
    refine ExS.ite c3 (truthy_boolVal_cdx _) ?_
    rw [hf3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ExS.ite c4 (truthy_boolVal_cdx _) ?_
    rw [ht4]
    simp only [↓reduceIte]
    exact hn4
  refine ⟨sE, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) hITE hE), fun b b1 b2 b3 => ?_,
    ts4, out4, by rw [hEfr ob (Ne.symm hrbob)]; exact hout4, by simpa using hc4, htv4⟩
  rw [hEfr b b3, hmem2 b b2 b1, hmo b b1]

end Obj.C.Proofs
