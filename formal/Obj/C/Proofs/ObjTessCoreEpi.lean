import Obj.C.Proofs.ObjTessCoreNonFin
namespace Obj.C.Proofs
open Obj.C Obj

/-- The generated epilogue of `tobj_tess_polygon_core_d` after the n-branches:
    `if (!proj_ok && status == 0) status = 1;` then the four result stores and `return status`. -/
def coreEpilogue : Stmt :=
  .seq (.ite (.land (.un .lnot ⟨32, true⟩ (.var 11))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 12))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))))
    (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .skip)
  (.seq (.store .ptr (.field (.var 1) 0) (.var 6))
  (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 8) (.var 4))
  (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 12) (.const (.int ⟨32, true⟩ 0)))
  (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16) (.var 12))
    (.ret (some (.var 12)))))))

/-- The four result stores and the return of the epilogue, with status `fin` in local 12.
    Writes only the result block; every other block is preserved. -/
theorem epi_tail (s : State) (rb ob oo k4 fin : Nat) (rblk : Block)
    (l1 : s.locals 1 = some (.ptr rb 0)) (l4 : s.locals 4 = some (.int ⟨32, false⟩ k4))
    (l6 : s.locals 6 = some (.ptr ob oo)) (l12 : s.locals 12 = some (.int ⟨32, false⟩ fin))
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length) (hro : s.ro = false)
    (hfin : fin < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ s', ExS Gen.prog s (.seq (.store .ptr (.field (.var 1) 0) (.var 6))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 8) (.var 4))
      (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 12) (.const (.int ⟨32, true⟩ 0)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16) (.var 12))
        (.ret (some (.var 12))))))) (.ret (some (.int ⟨32, false⟩ fin))) s' ∧
      (∀ b, b ≠ rb → s'.mem b = s.mem b) := by
  -- 0: result->out = (ob, oo)
  have ha0 : EvE Gen.prog s (.field (.var 1) 0) (.ptr rb 0) :=
    fa_at s (.var 1) rb 0 rblk (EvE.var l1) hrb (by omega)
  obtain ⟨s6, h6, hm6, hr6, lk6⟩ :=
    store_ptrv_exs s (.field (.var 1) 0) (.var 6) rb 0 (.ptr ob oo) rblk ha0 (EvE.var l6)
      hrb (by omega) hro
  have hB0 : s6.mem rb = some (rblk.take 0 ++ encodeLE 8 (ptrPack (.ptr ob oo)) ++ rblk.drop (0 + 8)) := by
    rw [hm6]; exact Mem.upd_same _ _ _
  have lB0 : (rblk.take 0 ++ encodeLE 8 (ptrPack (.ptr ob oo)) ++ rblk.drop (0 + 8)).length = rblk.length :=
    wk_len rblk _ 0 8 (encodeLE_length 8 _) (by omega)
  generalize (rblk.take 0 ++ encodeLE 8 (ptrPack (.ptr ob oo)) ++ rblk.drop (0 + 8)) = B0 at hB0 lB0
  have hro6 : s6.ro = false := by rw [hr6, hro]
  have l1_6 : s6.locals 1 = some (.ptr rb 0) := by rw [lk6]; exact l1
  have l4_6 : s6.locals 4 = some (.int ⟨32, false⟩ k4) := by rw [lk6]; exact l4
  have l6_6 : s6.locals 6 = some (.ptr ob oo) := by rw [lk6]; exact l6
  have l12_6 : s6.locals 12 = some (.int ⟨32, false⟩ fin) := by rw [lk6]; exact l12
  -- 1: result->n = k4 (u32 at 8)
  have ha1 : EvE Gen.prog s6 (.field (.var 1) 8) (.ptr rb 8) :=
    fa_at s6 (.var 1) rb 8 _ (EvE.var l1_6) hB0 (by omega)
  obtain ⟨s7, h7, hm7, hr7, lk7⟩ :=
    store_intK_exs s6 ⟨32, false⟩ 4 rfl (.field (.var 1) 8) (.var 4) rb 8 B0 k4 ha1
      (EvE.var l4_6) hB0 (by omega) hro6
  have hB1 : s7.mem rb = some (B0.take 8 ++ encodeLE 4 k4 ++ B0.drop (8 + 4)) := by
    rw [hm7]; exact Mem.upd_same _ _ _
  have lB1 : (B0.take 8 ++ encodeLE 4 k4 ++ B0.drop (8 + 4)).length = rblk.length :=
    (wk_len B0 _ 8 4 (encodeLE_length 4 _) (by omega)).trans lB0
  generalize (B0.take 8 ++ encodeLE 4 k4 ++ B0.drop (8 + 4)) = B1 at hB1 lB1
  have hro7 : s7.ro = false := by rw [hr7, hro6]
  have l1_7 : s7.locals 1 = some (.ptr rb 0) := by rw [lk7]; exact l1_6
  have l12_7 : s7.locals 12 = some (.int ⟨32, false⟩ fin) := by rw [lk7]; exact l12_6
  -- 2: result->pad (i32 at 12) = 0
  have ha2 : EvE Gen.prog s7 (.field (.var 1) 12) (.ptr rb 12) :=
    fa_at s7 (.var 1) rb 12 _ (EvE.var l1_7) hB1 (by omega)
  have hv2 : EvE Gen.prog s7 (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) := EvE.const _
  obtain ⟨s8, h8, hm8, hr8, lk8⟩ :=
    store_intK_exs s7 ⟨32, true⟩ 4 rfl (.field (.var 1) 12) (.const (.int ⟨32, true⟩ 0)) rb 12 B1 0
      ha2 hv2 hB1 (by omega) hro7
  have hB2 : s8.mem rb = some (B1.take 12 ++ encodeLE 4 0 ++ B1.drop (12 + 4)) := by
    rw [hm8]; exact Mem.upd_same _ _ _
  have lB2 : (B1.take 12 ++ encodeLE 4 0 ++ B1.drop (12 + 4)).length = rblk.length :=
    (wk_len B1 _ 12 4 (encodeLE_length 4 _) (by omega)).trans lB1
  generalize (B1.take 12 ++ encodeLE 4 0 ++ B1.drop (12 + 4)) = B2 at hB2 lB2
  have hro8 : s8.ro = false := by rw [hr8, hro7]
  have l1_8 : s8.locals 1 = some (.ptr rb 0) := by rw [lk8]; exact l1_7
  have l12_8 : s8.locals 12 = some (.int ⟨32, false⟩ fin) := by rw [lk8]; exact l12_7
  -- 3: result->status = fin (u32 at 16); return fin
  have ha3 : EvE Gen.prog s8 (.field (.var 1) 16) (.ptr rb 16) :=
    fa_at s8 (.var 1) rb 16 _ (EvE.var l1_8) hB2 (by omega)
  obtain ⟨s9, h9, hm9, hr9, lk9⟩ :=
    store_intK_exs s8 ⟨32, false⟩ 4 rfl (.field (.var 1) 16) (.var 12) rb 16 B2 fin ha3
      (EvE.var l12_8) hB2 (by omega) hro8
  have l12_9 : s9.locals 12 = some (.int ⟨32, false⟩ fin) := by rw [lk9]; exact l12_8
  have hret : ExS Gen.prog s9 (.ret (some (.var 12))) (.ret (some (.int ⟨32, false⟩ fin))) s9 :=
    ExS.ret (EvE.var l12_9)
  refine ⟨s9, ExS.seq h6 (ExS.seq h7 (ExS.seq h8 (ExS.seq h9 hret))), ?_⟩
  intro b hb
  rw [hm9, hm8, hm7, hm6]
  simp only [Mem.upd_ne _ _ hb]

/-- **The whole epilogue.**  `if (!proj_ok && status == 0) status = 1;`, the four
    result stores and `return status`; the returned value is the post-`I5` status.
    The result-block writes preserve every other block; the frame fact is exposed. -/
theorem core_d_epilogue (s : State) (rb ob oo k4 st : Nat) (B : Bool) (rblk : Block)
    (l1 : s.locals 1 = some (.ptr rb 0)) (l4 : s.locals 4 = some (.int ⟨32, false⟩ k4))
    (l6 : s.locals 6 = some (.ptr ob oo))
    (l11 : s.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ st))
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length) (hro : s.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ s', ExS Gen.prog s coreEpilogue
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (st = 0)) then 1 else st)))) s' ∧
      (∀ b, b ≠ rb → s'.mem b = s.mem b) := by
  -- the condition `!proj_ok && status == 0`
  have hn11 : EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.var 11)) (boolVal (!B)) :=
    EvE.un (EvE.var l11) (by cases B <;> simp [evalUn, truthy, boolVal])
  have he12 : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 12)) (.int ⟨32, false⟩ st) :=
    EvE.cast (EvE.var l12) (cast_u32_u32 st hst)
  have heq : EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 12))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal (decide (st = 0))) :=
    EvE.bin he12 (EvE.cast (EvE.const _) cast_u32_i32_zero) (eq_u32 st 0)
  have hcond : EvE Gen.prog s (.land (.un .lnot ⟨32, true⟩ (.var 11))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 12))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))))
      (boolVal (!B && decide (st = 0))) := by
    cases B with
    | true => exact EvE.land_false hn11 (by simp [truthy, boolVal])
    | false => exact EvE.land_true hn11 (by simp [truthy, boolVal]) heq (truthy_boolVal_cdx _)
  by_cases hc : (!B && decide (st = 0)) = true
  · -- I5 taken: status := 1
    have hset : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, false⟩ 1) :=
      EvE.cast (EvE.const _) cast_u32_i32_one
    obtain ⟨s5, h5, hm5, hr5, l12_5, k5⟩ := set1_exs 12 _ _ s hset
    have hI5 : ExS Gen.prog s (.ite (.land (.un .lnot ⟨32, true⟩ (.var 11))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 12))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))))
        (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s5 := by
      refine ExS.ite hcond (truthy_boolVal_cdx _) ?_
      rw [hc]
      exact h5
    have l1_5 : s5.locals 1 = some (.ptr rb 0) := (k5 1 (by omega)).trans l1
    have l4_5 : s5.locals 4 = some (.int ⟨32, false⟩ k4) := (k5 4 (by omega)).trans l4
    have l6_5 : s5.locals 6 = some (.ptr ob oo) := (k5 6 (by omega)).trans l6
    have hrb5 : s5.mem rb = some rblk := by rw [hm5]; exact hrb
    have hro5 : s5.ro = false := by rw [hr5]; exact hro
    have hm5' : ∀ b, b ≠ rb → s5.mem b = s.mem b := by
      intro b _; rw [hm5]
    obtain ⟨sE, hE, hFrameE⟩ := epi_tail s5 rb ob oo k4 1 rblk l1_5 l4_5 l6_5 l12_5 hrb5 hrl hro5
      (by omega) hk4
    rw [if_pos hc]
    exact ⟨sE, ExS.seq (p := Gen.prog) hI5 hE,
      fun b hb => (hFrameE b hb).trans (hm5' b hb)⟩
  · -- I5 not taken: status unchanged
    have hI5 : ExS Gen.prog s (.ite (.land (.un .lnot ⟨32, true⟩ (.var 11))
        (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 12))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))))
        (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s := by
      have hf : (!B && decide (st = 0)) = false := by simpa using hc
      refine ExS.ite hcond (truthy_boolVal_cdx _) ?_
      rw [hf]
      exact ExS.skip
    rw [if_neg hc]
    obtain ⟨sE, hE, hFrameE⟩ := epi_tail s rb ob oo k4 st rblk l1 l4 l6 l12 hrb hrl hro hst hk4
    exact ⟨sE, ExS.seq (p := Gen.prog) hI5 hE, hFrameE⟩

end Obj.C.Proofs
