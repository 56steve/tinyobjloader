import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Tail
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_w2_emit` (fid 78) -/

/-- Decimal digit `i` of `D` counted from the most significant one. -/
def msd (D nd : Nat) (i : Nat) : Nat := D / 10 ^ (nd - 1 - i) % 10

/-- **The bytes `tobj_w2_emit` prints** for sign flag `neg`, digit integer `D`, exponent `dexp`. -/
def emitModel (neg : Bool) (D : Nat) (dexp : Int) : List Nat :=
  if D = 0 then [48] else
    (if neg then [45] else []) ++
      tailM (msd D (nDig D)) (trimN (msd D (nDig D)) (nDig D)) (dexp + ((nDig D - 1 : Nat) : Int))

theorem msd_top (D : Nat) (hD : D ≠ 0) : msd D (nDig D) 0 ≠ 0 := by
  unfold msd
  have hnd : 1 ≤ nDig D := by rw [nDig_pos D hD]; omega
  have h1 : D / 10 ^ (nDig D - 1 - 0) ≠ 0 := nDig_ne D _ (by omega)
  have h2 : D / 10 ^ (nDig D - 1 - 0) / 10 = 0 := by
    rw [div_pow_succ'', show nDig D - 1 - 0 + 1 = nDig D from by omega]; exact nDig_div D
  omega

def emitTail : Stmt := .ite (.land (.bin .ge (some ⟨32, true⟩) (.var 7) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 4))))
        (.bin .lt (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 17))))
      (.ite (.bin .lt (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))])
          (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
            (.seq (.seq (.set 14 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop4)
              (.seq (.set 15 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop5))))
        (.seq (.seq (.set 16 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop6)
          (.seq (.set 17 (.var 6)) Gen.tobj_w2_emit_loop7)))
      (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 48)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.const (.ptr 10004 0)) (.const (.int ⟨32, true⟩ 0)) 1)))))])
        (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
            (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
              (.seq (.set 18 (.const (.int ⟨32, true⟩ 1))) Gen.tobj_w2_emit_loop8)) .skip)
          (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 101)))])
            (.seq (.set 19 (.var 7))
              (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
                  (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))])
                    (.set 19 (.un .neg ⟨32, true⟩ (.var 19))))
                  (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 43)))]))
                expTail)))))

theorem w2_emit_body : Gen.tobj_w2_emit.body =
    .seq (.set 5 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.seq (.call none 62 [(.const (.ptr 1008 0)), (.var 2)]) (.loop popBody .skip))
        (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))]) (.ret none)) .skip)
          (.seq (.seq (.set 12 (.const (.int ⟨32, true⟩ 0))) (.loop revBody (incStep 12)))
            (.seq (.set 6 (.var 5))
              (.seq (.loop trBody .skip)
                (.seq (.ite (.land (.bin .eq (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
                      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
                        (.index (.const (.ptr 10004 0)) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 0))))
                    (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))]) (.ret none)) .skip)
                  (.seq (.set 7 (.bin .add (some ⟨32, true⟩) (.var 3) (.bin .sub (some ⟨32, true⟩) (.var 5)
                      (.const (.int ⟨32, true⟩ 1)))))
                    (.seq (.ite (.var 1) (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))]) .skip)
                      emitTail)))))))) := rfl

/-- **`tobj_w2_emit` prints `emitModel`.** -/
theorem tobj_w2_emit_rep (mm : Mem) (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (out : List Nat)
    (neg gb : Nat) (gblk : Block) (D : Nat) (dexp : Int)
    (hW : W2 mm wb bufv cap blk0 out) (hlen : out.length + 200 < 2 ^ 40)
    (hmg : mm gb = some gblk) (hrep : BnRep gblk D) (hD : D < 10 ^ 17) (hdexp : -400 ≤ dexp ∧ dexp ≤ 400)
    (b8 : Block) (h8 : mm 1008 = some b8) (hl8 : 260 ≤ b8.length) (hg8 : gb ≠ 1008)
    (db : Block) (h4 : mm 10004 = some db) (hdl : 19 ≤ db.length)
    (tb : Block) (h20 : mm 10020 = some tb) (htl : 8 ≤ tb.length)
    (hk8 : BlkOK wb bufv 1008) (hk4 : BlkOK wb bufv 10004) (hk20 : BlkOK wb bufv 10020) :
    ∃ s' o, ExS Gen.prog ⟨frameLocals Gen.tobj_w2_emit.params
        [.ptr wb 0, .int ⟨32, true⟩ neg, .ptr gb 0, .int ⟨32, true⟩ (w32 dexp)], mm, false⟩
      Gen.tobj_w2_emit.body o s' ∧ (o = .normal ∨ o = .ret none) ∧
      W2 s'.mem wb bufv cap blk0 (out ++ emitModel (neg ≠ 0) D dexp) ∧
      (∀ y, y ≠ wb → (∀ bb, bufv = .ptr bb 0 → y ≠ bb) → y ≠ 1008 → y ≠ 10004 → y ≠ 10020 → s'.mem y = mm y) := by
  let s0 : State := ⟨frameLocals Gen.tobj_w2_emit.params
    [.ptr wb 0, .int ⟨32, true⟩ neg, .ptr gb 0, .int ⟨32, true⟩ (w32 dexp)], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_w2_emit, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ neg) := by
    simp [s0, frameLocals, Gen.tobj_w2_emit, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr gb 0) := by
    simp [s0, frameLocals, Gen.tobj_w2_emit, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3 : s0.locals 3 = some (.int ⟨32, true⟩ (w32 dexp)) := by
    simp [s0, frameLocals, Gen.tobj_w2_emit, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hnd17 : nDig D ≤ 17 := nDig_le 17 D hD
  set nd := nDig D with hnd
  -- nd = 0; copy(t, digits)
  let s1 : State := { s0 with locals := s0.locals.upd 5 (.int ⟨32, true⟩ 0) }
  obtain ⟨sC, hrC, ⟨bt, hmt, hrt⟩, hfrC⟩ := tobj_bn_copy_rep mm 1008 gb b8 gblk D (Ne.symm hg8) h8 hmg hl8 hrep
  have hC : ExS Gen.prog s1 (.call none 62 [(.const (.ptr 1008 0)), (.var 2)]) .normal { s1 with mem := sC.mem } :=
    bn_call_void (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var (by simpa [s1, Locals.upd] using l2)) EvArgs.nil))
      rfl rfl hrC
  let s2 : State := { s1 with mem := sC.mem }
  have hinv : PopInv sC.mem D s2 nd s2 := by
    refine ⟨le_rfl, by simp [s2, s1, Locals.upd, ← hnd], rfl, fun _ _ _ _ _ => rfl,
      ⟨bt, hmt, by rw [← hnd, Nat.sub_self, pow_zero, Nat.div_one]; exact hrt⟩,
      ⟨db, ?_, hdl, fun i hi => by rw [← hnd, Nat.sub_self] at hi; omega⟩, fun _ _ _ => rfl⟩
    show sC.mem 10004 = _; rw [hfrC 10004 (by decide)]; exact h4
  obtain ⟨s3, hP, ⟨_, l5_3, hro3, hlo3, _, ⟨db3, hmd3, hdl3, hds3⟩, hfr3⟩⟩ := pop_loop sC.mem D hD s2 s2 hinv
  simp only [Nat.sub_zero] at l5_3 hds3
  -- writer state survives
  have hfr3' : ∀ y, y ≠ 1008 → y ≠ 10004 → s3.mem y = mm y := by
    intro y a b; rw [hfr3 y a b]; exact hfrC y a
  have hW3 : W2 s3.mem wb bufv cap blk0 out :=
    w2_congr _ _ wb bufv cap blk0 out hW (hfr3' wb hk8.1 hk4.1) (fun bb hb => hfr3' bb (hk8.2 bb hb) (hk4.2 bb hb))
  have l0_3 : s3.locals 0 = some (.ptr wb 0) := by
    rw [hlo3 0 (by decide) (by decide) (by decide) (by decide)]; simpa [s2, s1, Locals.upd] using l0
  have hWS3 : WS wb bufv cap blk0 s3 out := ⟨l0_3, hro3, hW3, by omega⟩
  have heq0 := EvE.bin (p := Gen.prog) (EvE.var l5_3) (EvE.const (.int ⟨32, true⟩ 0)) (evalBin_eq_i32 nd 0 (by omega) (by norm_num))
  rw [w2_emit_body]
  by_cases hD0 : D = 0
  · -- zero: print "0"
    have hnd0 : nd = 0 := by rw [hnd, hD0, nDig_zero]
    rw [show decide (nd = 0) = true from by simpa using hnd0] at heq0
    obtain ⟨m', hc, hW', hfr'⟩ := emit1 s3 _ 48 wb bufv cap blk0 out (chr_const_eval s3 48 (by norm_num)) hWS3 (by omega)
    refine ⟨_, .ret none, ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.seq hC hP) (ExS.seq_ret
      (ExS.ite heq0 (bc := true) (truthy_boolVal true) (ExS.seq hc ExS.ret_none)))), Or.inr rfl, ?_, ?_⟩
    · simp only [emitModel, hD0, if_true]; exact hW'.2.2.1
    · intro y a b c d _
      show m' y = _; rw [hfr' y a b, hfr3' y c d]
  have hnd1 : 1 ≤ nd := by rw [hnd, nDig_pos D hD0]; omega
  rw [show decide (nd = 0) = false from by simp; omega] at heq0
  -- reverse
  let s4 : State := { s3 with locals := s3.locals.upd 12 (.int ⟨32, true⟩ 0) }
  have l5_4 : s4.locals 5 = some (.int ⟨32, true⟩ nd) := by simpa [s4, Locals.upd] using l5_3
  obtain ⟨s5, hR, ⟨_, _, hro5, hlo5, ⟨db5, hmd5, hdl5, hds5⟩, hfr5⟩⟩ :=
    rev_loop s4.mem (fun i => D / 10 ^ i % 10) nd hnd17 (fun i => Nat.mod_lt _ (by norm_num)) s4 s4 l5_4
      ⟨le_rfl, by simp [s4, Locals.upd], hro3, fun _ _ _ => rfl, ⟨db3, hmd3, hdl3,
        dsF_congr _ _ _ _ hds3 (fun i hi => by unfold revF; rw [if_neg (by omega)])⟩, fun _ _ => rfl⟩
  simp only [Nat.sub_zero] at hds5
  set g := msd D nd with hg
  have hgb : ∀ i, g i < 10 := fun i => Nat.mod_lt _ (by norm_num)
  have hdsg : DsF db5 g nd := dsF_congr _ _ _ _ hds5 (fun i hi => by rw [revF_full _ nd i hi, hg]; rfl)
  -- trim
  have l5_5 : s5.locals 5 = some (.int ⟨32, true⟩ nd) := by rw [hlo5 5 (by decide) (by decide)]; exact l5_4
  let s6 : State := { s5 with locals := s5.locals.upd 6 (.int ⟨32, true⟩ nd) }
  obtain ⟨s7, hT7, hm7, hro7, l6_7, hlo7⟩ :=
    trim_loop g nd db5 hdsg hgb (by omega) hdl5 nd s6 hnd1 le_rfl (by simp [s6, Locals.upd]) hmd5
  set ndig := trimN g nd with hndig
  obtain ⟨hndig1, hndig2⟩ := trimN_pos g nd hnd1
  have hg0 : g 0 ≠ 0 := by rw [hg, hnd]; exact msd_top D hD0
  have hm7d : s7.mem 10004 = some db5 := by rw [hm7]; exact hmd5
  have heq6 := EvE.bin (p := Gen.prog) (EvE.var l6_7) (EvE.const (.int ⟨32, true⟩ 1)) (evalBin_eq_i32 ndig 1 (by omega) (by norm_num))
  have hz : EvE Gen.prog s7 (.land (.bin .eq (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩)
        (.index (.const (.ptr 10004 0)) (.const (.int ⟨32, true⟩ 0)) 1))) (.const (.int ⟨32, false⟩ 0)))) (boolVal false) := by
    by_cases h1 : ndig = 1
    · rw [show decide (ndig = 1) = true from by simpa using h1] at heq6
      have hld := EvE.load (idx_byte_i32 s7 10004 db5 0 _ hm7d (by omega) (by norm_num) (EvE.const _))
        (load_ds s7.mem db5 g nd 0 hm7d hdsg (by omega) (by have := hgb 0; omega) (by omega))
      have he2 := EvE.bin (p := Gen.prog) (EvE.cast hld (cast_u32_of_u8 _ (by have := hgb 0; omega)))
        (EvE.const (.int ⟨32, false⟩ 0)) (eq_u32 (g 0) 0)
      rw [show decide (g 0 = 0) = false from by simpa using hg0] at he2
      exact EvE.land_true heq6 (truthy_boolVal true) he2 (truthy_boolVal false)
    · rw [show decide (ndig = 1) = false from by simpa using h1] at heq6
      exact EvE.land_false heq6 (truthy_boolVal false)
  -- e10 = dexp + (nd - 1)
  have hlo7' : ∀ i, i ≠ 5 → i ≠ 6 → i ≠ 9 → i ≠ 10 → i ≠ 11 → i ≠ 12 → i ≠ 13 → s7.locals i = s0.locals i := by
    intro i a b c d e f g'
    rw [hlo7 i b]; simp only [s6, Locals.upd, b, if_false]
    rw [hlo5 i f g']; simp only [s4, Locals.upd, f, if_false]
    rw [hlo3 i a c d e]; simp only [s2, s1, Locals.upd, a, if_false]
  have l3_7 : s7.locals 3 = some (.int ⟨32, true⟩ (w32 dexp)) := by
    rw [hlo7' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l3
  have l5_7 : s7.locals 5 = some (.int ⟨32, true⟩ nd) := by
    rw [hlo7 5 (by decide)]; simpa [s6, Locals.upd] using l5_5
  set e10 : Int := dexp + ((nd - 1 : Nat) : Int) with he10
  have hsub := EvE.bin (p := Gen.prog) (EvE.var l5_7) (EvE.const (.int ⟨32, true⟩ 1)) (i32_sub_val nd 1 (by omega) (by omega) (by omega))
  rw [← w32_nat_eq (nd - 1) (by omega)] at hsub
  have hadd := EvE.bin (p := Gen.prog) (EvE.var l3_7) hsub
    (i32_binop_w .add dexp ((nd - 1 : Nat) : Int) e10 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      (Or.inl ⟨rfl, rfl⟩))
  let s8 : State := { s7 with locals := s7.locals.upd 7 (.int ⟨32, true⟩ (w32 e10)) }
  -- sign
  have l1_8 : s8.locals 1 = some (.int ⟨32, true⟩ neg) := by
    simp only [s8, Locals.upd]; simp
    rw [hlo7' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l1
  have hmem7 : s7.mem = s5.mem := hm7
  have hWS8 : WS wb bufv cap blk0 s8 out := by
    refine ⟨?_, by rw [show s8.ro = s7.ro from rfl, hro7]; exact hro5, ?_, by omega⟩
    · simp only [s8, Locals.upd]; simp
      rw [hlo7' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l0
    · show W2 s7.mem wb bufv cap blk0 out
      rw [hmem7]
      exact w2_congr _ _ wb bufv cap blk0 out hW3 (hfr5 wb hk4.1) (fun bb hb => hfr5 bb (hk4.2 bb hb))
  have hsg : ∃ s9, ExS Gen.prog s8 (.ite (.var 1) (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))]) .skip)
      .normal s9 ∧ WS wb bufv cap blk0 s9 (out ++ (if neg ≠ 0 then [45] else [])) ∧ s9.locals = s8.locals ∧
      W2Fr wb bufv s8.mem s9.mem := by
    by_cases hn : neg ≠ 0
    · obtain ⟨m', hc, hW', hfr'⟩ := emit1 s8 _ 45 wb bufv cap blk0 out (chr_const_eval s8 45 (by norm_num)) hWS8 (by omega)
      exact ⟨_, ExS.ite (EvE.var l1_8) (bc := true) (by simp [truthy, hn]) hc, by rw [if_pos hn]; exact hW', rfl, hfr'⟩
    · exact ⟨s8, ExS.ite (EvE.var l1_8) (bc := false) (by simp [truthy]; omega) ExS.skip,
        by rw [if_neg hn]; simpa using hWS8, rfl, w2fr_refl _ _ _⟩
  obtain ⟨s9, hS9, hWS9, hl9, hfr9⟩ := hsg
  -- notation tail
  have hm20_7 : s7.mem 10020 = some tb := by
    rw [hmem7, hfr5 10020 (by decide), show s4.mem = s3.mem from rfl, hfr3' 10020 (by decide) (by decide)]; exact h20
  have C : TailCtx wb bufv cap blk0 g nd ndig e10 db5 tb s9 := by
    refine ⟨?_, ?_, ?_, hdsg, hgb, ⟨hndig1, hndig2, hnd17⟩, hdl5, ?_, htl, hk4, hk20, ⟨by omega, by omega⟩⟩
    · rw [hl9]; simp only [s8, Locals.upd]; simp; exact l6_7
    · rw [hl9]; simp [s8, Locals.upd]
    · rw [w2fr_keep wb bufv s8.mem s9.mem 10004 hk4 hfr9]; exact hm7d
    · rw [w2fr_keep wb bufv s8.mem s9.mem 10020 hk20 hfr9]; exact hm20_7
  obtain ⟨sf, hTf, hWf, hfrf⟩ := tail_all wb bufv cap blk0 g nd ndig e10 db5 tb s9 _ C hWS9 (by split <;> simp <;> omega)
    emitTail rfl
  refine ⟨sf, .normal, ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.seq hC hP)
    (ExS.seq (ExS.ite heq0 (bc := false) (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.seq (ExS.set (EvE.const _)) hR) (ExS.seq (ExS.set (EvE.var l5_5)) (ExS.seq hT7
        (ExS.seq (ExS.ite hz (bc := false) (truthy_boolVal false) ExS.skip)
          (ExS.seq (ExS.set hadd) (ExS.seq hS9 hTf)))))))), Or.inl rfl, ?_, ?_⟩
  · have : out ++ emitModel (neg ≠ 0) D dexp = out ++ (if neg ≠ 0 then [45] else []) ++ tailM g ndig e10 := by
      unfold emitModel
      rw [if_neg hD0, ← hnd, ← hg, ← hndig, ← he10]
      by_cases hn : neg ≠ 0 <;> simp [hn]
    rw [this]; exact hWf.2.2.1
  · intro y a b c d e
    rw [hfrf y a b e, hfr9 y a b]
    show s7.mem y = _
    rw [hmem7, hfr5 y d, show s4.mem = s3.mem from rfl, hfr3' y c d]

end Obj.C.Proofs
