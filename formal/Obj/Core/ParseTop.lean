import Obj.Core.Parse
/-!
# `tobj_core_parse` refines `parseM`

The verified core: for an input buffer of `len` bytes, `tobj_core_parse`
terminates, returns `parseM`'s result code, writes `*nrec` and `*err_line`,
and leaves the records `parseM` predicts in the caller's output array
(the first `cap` of them, if an array is given).
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

theorem shape_get {m m' : Mem} (h : Obj.C.Shape m m') {b : Nat} {B : Block} (hb : m b = some B) :
    ∃ B', m' b = some B' ∧ B'.length = B.length := by
  have := h b; rw [hb] at this
  cases h' : m' b with
  | none => rw [h'] at this; cases this
  | some B' => rw [h'] at this; simp at this; exact ⟨B', rfl, this.symm⟩

theorem ptrAddN_upd_other (m : Mem) (b : Nat) (X : Block) (b' o k : Nat) (h : b' ≠ b) :
    ptrAddN (m.upd b X) (.ptr b' o) k = ptrAddN m (.ptr b' o) k := by
  simp [ptrAddN, Mem.upd, h]

theorem load_upd_other (m : Mem) (b : Nat) (X : Block) (b' o : Nat) (ty : Ty) (h : b' ≠ b) :
    load (m.upd b X) ty (.ptr b' o) = load m ty (.ptr b' o) := by
  simp [load, readBytes, Mem.upd, h]

set_option maxHeartbeats 64000000 in
theorem parse_run (m : Mem) (blk : Block) (vb lb lo nb eb len cap LV LA LL : Nat) (LB SB0 NB EB : Block)
    (outv : Val)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals) (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length) (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hout : outv = .null ∨ ∃ ob OB, outv = .ptr ob 0 ∧ m ob = some OB ∧ 112 * cap ≤ OB.length ∧
      ob ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds ∧ ob < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧ [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧ len < 2 ^ 56 ∧
      blk.length < 2 ^ 64 ∧ cap < 2 ^ 57) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 len, .ptr lb lo, outv, .int u64 cap, .ptr nb 0, .ptr eb 0],
        m, false⟩ Gen.tobj_core_parse.body =
        .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo outv cap).1)), s')) ∧
      (parseM blk len LV LA LL vb lb lo outv cap).2.2.1 = (parseM blk len LV LA LL vb lb lo outv cap).2.1.length ∧
      (∃ NB', s'.mem nb = some NB' ∧ Cell NB' 0 8 (parseM blk len LV LA LL vb lb lo outv cap).2.2.1) ∧
      (∃ EB', s'.mem eb = some EB' ∧ Cell EB' 0 8 (parseM blk len LV LA LL vb lb lo outv cap).2.2.2) ∧
      (∀ ob, outv = .ptr ob 0 → ∃ OB', s'.mem ob = some OB' ∧ OutAt OB' cap (parseM blk len LV LA LL vb lb lo outv cap).2.1) := by
  obtain ⟨d1, d2, d3, d4, hnd⟩ := hdis
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hbd
  have h1207 : (1207 : Nat) ∉ synIds := by simp [synIds, SynSz]
  rcases hout with rfl | ⟨ob, OB, rfl, hOB, hOBl, hob, hob32⟩
  · -- no output array
    have s0 := store_ptr_cell m 1207 0 (.ptr vb 0) SB0 hS (by omega)
    have l1 : (splice SB0 0 (encodeLE 8 (ptrPack (.ptr vb 0)))).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega)]
    generalize hX1 : splice SB0 0 (encodeLE 8 (ptrPack (.ptr vb 0))) = X1 at s0 l1
    have s1 := store_ptr_upd m 1207 8 (.ptr lb lo) X1 (by omega)
    have l2 : (splice X1 8 (encodeLE 8 (ptrPack (.ptr lb lo)))).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l1]
    generalize hX2 : splice X1 8 (encodeLE 8 (ptrPack (.ptr lb lo))) = X2 at s1 l2
    have s2 := store_ptr_upd m 1207 16 (.null) X2 (by omega)
    have l3 : (splice X2 16 (encodeLE 8 (ptrPack (.null)))).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l2]
    generalize hX3 : splice X2 16 (encodeLE 8 (ptrPack (.null))) = X3 at s2 l3
    have s3 := store_int_upd m 1207 24 u64 0 X3 (by simp; omega)
    simp only [Nat.reduceDiv] at s3
    have l4 : (splice X3 24 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l3]
    generalize hX4 : splice X3 24 (encodeLE 8 0) = X4 at s3 l4
    have s4 := store_int_upd m 1207 32 u64 0 X4 (by simp; omega)
    simp only [Nat.reduceDiv] at s4
    have l5 : (splice X4 32 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l4]
    generalize hX5 : splice X4 32 (encodeLE 8 0) = X5 at s4 l5
    have s5 := store_int_upd m 1207 40 u64 0 X5 (by simp; omega)
    simp only [Nat.reduceDiv] at s5
    have l6 : (splice X5 40 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l5]
    generalize hX6 : splice X5 40 (encodeLE 8 0) = X6 at s5 l6
    have s6 := store_int_upd m 1207 48 u64 0 X6 (by simp; omega)
    simp only [Nat.reduceDiv] at s6
    have l7 : (splice X6 48 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l6]
    generalize hX7 : splice X6 48 (encodeLE 8 0) = X7 at s6 l7
    have s7 := store_int_upd m 1207 56 u64 0 X7 (by simp; omega)
    simp only [Nat.reduceDiv] at s7
    have l8 : (splice X7 56 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l7]
    generalize hX8 : splice X7 56 (encodeLE 8 0) = X8 at s7 l8
    have s8 := store_int_upd m 1207 64 u64 0 X8 (by simp; omega)
    simp only [Nat.reduceDiv] at s8
    have l9 : (splice X8 64 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l8]
    generalize hX9 : splice X8 64 (encodeLE 8 0) = X9 at s8 l9
    have s9 := store_int_upd m 1207 72 u64 0 X9 (by simp; omega)
    simp only [Nat.reduceDiv] at s9
    have l10 : (splice X9 72 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l9]
    generalize hX10 : splice X9 72 (encodeLE 8 0) = X10 at s9 l10
    have s10 := store_int_upd m 1207 80 u64 0 X10 (by simp; omega)
    simp only [Nat.reduceDiv] at s10
    have l11 : (splice X10 80 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l10]
    generalize hX11 : splice X10 80 (encodeLE 8 0) = X11 at s10 l11
    have s11 := store_int_upd m 1207 88 ⟨32, false⟩ 0 X11 (by simp; omega)
    simp only [Nat.reduceDiv] at s11
    have l12 : (splice X11 88 (encodeLE 4 0)).length = SB0.length := by rw [splice_length' _ _ 4 _ (by omega), l11]
    generalize hX12 : splice X11 88 (encodeLE 4 0) = X12 at s11 l12
    have s12 := store_int_upd m 1207 92 ⟨32, false⟩ 0 X12 (by simp; omega)
    simp only [Nat.reduceDiv] at s12
    have l13 : (splice X12 92 (encodeLE 4 0)).length = SB0.length := by rw [splice_length' _ _ 4 _ (by omega), l12]
    generalize hX13 : splice X12 92 (encodeLE 4 0) = X13 at s12 l13
    have hfX : X13 = spliceW SB0 (coreInit vb lb lo .null cap).fields := by
      rw [← hX13, ← hX12, ← hX11, ← hX10, ← hX9, ← hX8, ← hX7, ← hX6, ← hX5, ← hX4, ← hX3, ← hX2, ← hX1]
      simp only [spliceW, CSt.fields, coreInit, ↓reduceIte, reduceCtorEq, ite_true, ite_false]
    have hwok : WOk SB0.length (coreInit vb lb lo .null cap).fields :=
      wok_fields _ _ hS96 (by simp [coreInit, ptrPack] <;> omega) (by simp [coreInit, ptrPack] <;> omega) (by simp [coreInit, ptrPack] <;> omega) (by simp [coreInit] <;> omega) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit])
    have hst0 : StAt X13 0 (coreInit vb lb lo .null cap) := by rw [hfX]; exact stAt_spliceW SB0 _ hS96 hwok
    have hsh0 : Obj.C.Shape m (m.upd 1207 X13) := shape_upd m 1207 SB0 X13 hS l13
    have hfr0 : ∀ b, b ≠ 1207 → (m.upd 1207 X13) b = m b := fun b hb => by simp [Mem.upd, hb]
    have hE0 : Env blk vb 1207 0 lb lo LB LV LA LL (m.upd 1207 X13) (coreInit vb lb lo .null cap) [] := by
      refine ⟨by rw [hfr0 vb (by omega)]; exact hvb, by rw [hfr0 4096 (by decide)]; exact hL,
        by rw [hfr0 lb (by omega)]; exact hLB, hlim, ⟨X13, by simp [Mem.upd], hst0⟩, rfl, rfl, ?_, rfl,
        scrOK_shape _ _ _ hsyn hsh0⟩
      trivial
    have hd0 : EnvDis vb 1207 0 lb lo (coreInit vb lb lo .null cap) := by
      refine ⟨d1, h1207, d2, by omega, by decide, by omega, by omega, by omega, by decide, b3, by omega, by omega, ?_⟩
      intro ob' o' ho' x hx
      simp [coreInit] at ho'
    have hm0 : (m.upd 1207 X13) vb = some blk := by rw [hfr0 vb (by omega)]; exact hvb
    have gp : ∀ (X : Block) k, X.length = SB0.length → k ≤ 96 →
        ptrAddN (m.upd 1207 X) (.ptr 1207 0) k = .ok (.ptr 1207 k) := fun X k h1 h2 => by
      rw [ptrAddN_upd m 1207 0 k X (by omega)]; simp
    have gp0 := fun k (hk : k ≤ 96) => ptrAddN_ptr m 1207 0 k SB0 hS (by omega)
    simp only [Nat.zero_add] at gp0
    obtain ⟨Kb, hbom⟩ := tobj_skip_bom_refines (m.upd 1207 X13) vb blk len (blk[0]'(by omega)).toNat
      (blk[1]'(by omega)).toNat (blk[2]'(by omega)).toNat true hm0 b5 rfl rfl rfl (UInt8.toNat_lt _) (UInt8.toNat_lt _)
      (UInt8.toNat_lt _)
    simp only [params_tobj_skip_bom, Obj.C.Proofs.u64] at hbom
    have hi0 : bomSkip blk len = skipBomVal len (blk[0]'(by omega)).toNat (blk[1]'(by omega)).toNat
        (blk[2]'(by omega)).toNat := by
      simp [bomSkip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < blk.length by omega),
        List.getElem?_eq_getElem (show 1 < blk.length by omega), List.getElem?_eq_getElem (show 2 < blk.length by omega)]
    have hi0l : bomSkip blk len ≤ len := by
      rw [hi0]; unfold skipBomVal isBom; split
      · rename_i h; simp at h; omega
      · omega
    rw [← hi0] at hbom
    have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 len, .ptr lb lo, .null,
        .int u64 cap, .ptr nb 0, .ptr eb 0] := ⟨_, rfl⟩
    obtain ⟨L0, hL0⟩ := hL0
    have hinv : PInv blk vb lb lo LB LV LA LL len (coreInit vb lb lo .null cap) (bomSkip blk len) (some (.ptr nb 0)) (some (.ptr eb 0))
        ⟨(L0.upd 8 (.int u64 (bomSkip blk len))).upd 9 (.int ⟨8, false⟩ 1), m.upd 1207 X13, false⟩ := by
      refine ⟨bomSkip blk len, coreInit vb lb lo .null cap, true, [], (pF blk LV LA LL len (coreInit vb lb lo .null cap)
        (bomSkip blk len)).2.2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hi0l, hE0, rfl, rfl, ?_, fun _ => ⟨rfl, by simp⟩, fun h => absurd h (by simp)⟩
      · subst hL0; mc_simp
      · subst hL0; mc_simp
      · mc_simp
      · mc_simp
      · subst hL0; mc_simp
      · subst hL0; mc_simp
      · refine ⟨rfl, by simp [coreInit], by simp [coreInit], by simp [coreInit], by simp [coreInit], by simp [coreInit],
          by simp [coreInit], by simp [coreInit], by simp [coreInit], by simp [coreInit], ?_⟩
        simp [coreInit]
    obtain ⟨Kl, s', hl, h9', h5', h6', hro', hEF, hpbF, hoF, hcF⟩ := loop_meas (p := Gen.prog) (body := loopBody Gen.tobj_core_parse_loop0)
      _ _ (pMeasure len) (fun s hs => parse_step blk vb lb lo LB LV LA LL len _ _ _ _ hd0 b6 b4 b7 s hs) _ hinv
    have hl' : ∀ n, Kl ≤ n → execStmt Gen.prog n ⟨(L0.upd 8 (.int u64 (bomSkip blk len))).upd 9 (.int ⟨8, false⟩ 1),
        m.upd 1207 X13, false⟩ Gen.tobj_core_parse_loop0 = .ok (.normal, s') := hl
    have hdF := envDis_congr vb 1207 0 lb lo _ _ hd0 hoF
    generalize hF : pF blk LV LA LL len (coreInit vb lb lo .null cap) (bomSkip blk len) = F at h9' hEF hpbF hoF hcF hdF
    have hpm : parseM blk len LV LA LL vb lb lo .null cap =
        (if F.1 then 0 else F.2.1.err, F.2.2, F.2.1.nrec, if F.1 then 0 else F.2.1.line) := by
      simp only [parseM, ← hF, pF]
    rw [hpm]
    obtain ⟨pa, _, _, _, _, lnrec, _, _, _, _, lline, _, _, lerr, _⟩ :=
      env_loads blk vb 1207 0 lb lo LB LV LA LL s'.mem _ _ hEF hdF
    simp only [Nat.zero_add] at pa lnrec lline lerr
    have hsh := shape_trans hsh0 (exec_shape_of hl')
    obtain ⟨NB', hNB', hNBl'⟩ := shape_get hsh hNB
    obtain ⟨EB', hEB', hEBl'⟩ := shape_get hsh hEB
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hpbF
    have hsn := store_int_cell s'.mem nb 0 F.2.1.nrec u64 NB' hNB' (by simp [IntTy.bytes]; omega)
    simp only [IntTy.bytes] at hsn
    have hlen := hEF.2.2.2.2.2.2.2.2.1
    cases hF1 : F.1 with
    | true =>
      have hse := store_int_cell (s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))) eb 0 0 u64 EB'
        (by simp [Mem.upd]; rw [if_neg (by omega)]; exact hEB') (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at hse
      rw [hF1] at h9'
      simp only [↓reduceIte]
      refine ⟨Kb + Kl + 400, ⟨s'.locals,
        ((s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))).upd eb (splice EB' 0 (encodeLE 8 0))), false⟩,
        fun n hn => ?_, by simpa using hlen.symm, ⟨splice NB' 0 (encodeLE 8 F.2.1.nrec), by simp [Mem.upd]; omega,
          cell_splice_same _ _ _ _ (by omega) (by simp only [Nat.reducePow]; omega)⟩,
          ⟨splice EB' 0 (encodeLE 8 0), by simp [Mem.upd], cell_splice_same _ _ _ _ (by omega) (by decide)⟩, ?_⟩
      · obtain ⟨n, rfl⟩ : ∃ j, n = j + Kb + Kl + 400 := ⟨n - (Kb + Kl + 400), by omega⟩
        have hs' : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro']
        rw [hs'] at hl'
        subst hL0
        mc_simp [Gen.tobj_core_parse, gp, gp0, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, hbom, hl', h9', h5', h6', pa, lnrec,
          lline, lerr, hsn, hse, ptrAddN_upd_other, load_upd_other]
        done
      · intro ob' h; cases h
    | false =>
      have hse := store_int_cell (s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))) eb 0 F.2.1.line u64 EB'
        (by simp [Mem.upd]; rw [if_neg (by omega)]; exact hEB') (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at hse
      rw [hF1] at h9'
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Kb + Kl + 400, ⟨s'.locals,
        ((s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))).upd eb (splice EB' 0 (encodeLE 8 F.2.1.line))), false⟩,
        fun n hn => ?_, by simpa using hlen.symm, ⟨splice NB' 0 (encodeLE 8 F.2.1.nrec), by simp [Mem.upd]; omega,
          cell_splice_same _ _ _ _ (by omega) (by simp only [Nat.reducePow]; omega)⟩,
          ⟨splice EB' 0 (encodeLE 8 F.2.1.line), by simp [Mem.upd], cell_splice_same _ _ _ _ (by omega)
            (by simp only [Nat.reducePow]; omega)⟩, ?_⟩
      · obtain ⟨n, rfl⟩ : ∃ j, n = j + Kb + Kl + 400 := ⟨n - (Kb + Kl + 400), by omega⟩
        have hs' : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro']
        rw [hs'] at hl'
        subst hL0
        mc_simp [Gen.tobj_core_parse, gp, gp0, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, hbom, hl', h9', h5', h6', pa, lnrec,
          lline, lerr, hsn, hse, ptrAddN_upd_other, load_upd_other]
        done
      · intro ob' h; cases h
  · -- output array
    have s0 := store_ptr_cell m 1207 0 (.ptr vb 0) SB0 hS (by omega)
    have l1 : (splice SB0 0 (encodeLE 8 (ptrPack (.ptr vb 0)))).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega)]
    generalize hX1 : splice SB0 0 (encodeLE 8 (ptrPack (.ptr vb 0))) = X1 at s0 l1
    have s1 := store_ptr_upd m 1207 8 (.ptr lb lo) X1 (by omega)
    have l2 : (splice X1 8 (encodeLE 8 (ptrPack (.ptr lb lo)))).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l1]
    generalize hX2 : splice X1 8 (encodeLE 8 (ptrPack (.ptr lb lo))) = X2 at s1 l2
    have s2 := store_ptr_upd m 1207 16 ((.ptr ob 0)) X2 (by omega)
    have l3 : (splice X2 16 (encodeLE 8 (ptrPack ((.ptr ob 0))))).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l2]
    generalize hX3 : splice X2 16 (encodeLE 8 (ptrPack ((.ptr ob 0)))) = X3 at s2 l3
    have s3 := store_int_upd m 1207 24 u64 cap X3 (by simp; omega)
    simp only [Nat.reduceDiv] at s3
    have l4 : (splice X3 24 (encodeLE 8 cap)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l3]
    generalize hX4 : splice X3 24 (encodeLE 8 cap) = X4 at s3 l4
    have s4 := store_int_upd m 1207 32 u64 0 X4 (by simp; omega)
    simp only [Nat.reduceDiv] at s4
    have l5 : (splice X4 32 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l4]
    generalize hX5 : splice X4 32 (encodeLE 8 0) = X5 at s4 l5
    have s5 := store_int_upd m 1207 40 u64 0 X5 (by simp; omega)
    simp only [Nat.reduceDiv] at s5
    have l6 : (splice X5 40 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l5]
    generalize hX6 : splice X5 40 (encodeLE 8 0) = X6 at s5 l6
    have s6 := store_int_upd m 1207 48 u64 0 X6 (by simp; omega)
    simp only [Nat.reduceDiv] at s6
    have l7 : (splice X6 48 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l6]
    generalize hX7 : splice X6 48 (encodeLE 8 0) = X7 at s6 l7
    have s7 := store_int_upd m 1207 56 u64 0 X7 (by simp; omega)
    simp only [Nat.reduceDiv] at s7
    have l8 : (splice X7 56 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l7]
    generalize hX8 : splice X7 56 (encodeLE 8 0) = X8 at s7 l8
    have s8 := store_int_upd m 1207 64 u64 0 X8 (by simp; omega)
    simp only [Nat.reduceDiv] at s8
    have l9 : (splice X8 64 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l8]
    generalize hX9 : splice X8 64 (encodeLE 8 0) = X9 at s8 l9
    have s9 := store_int_upd m 1207 72 u64 0 X9 (by simp; omega)
    simp only [Nat.reduceDiv] at s9
    have l10 : (splice X9 72 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l9]
    generalize hX10 : splice X9 72 (encodeLE 8 0) = X10 at s9 l10
    have s10 := store_int_upd m 1207 80 u64 0 X10 (by simp; omega)
    simp only [Nat.reduceDiv] at s10
    have l11 : (splice X10 80 (encodeLE 8 0)).length = SB0.length := by rw [splice_length' _ _ 8 _ (by omega), l10]
    generalize hX11 : splice X10 80 (encodeLE 8 0) = X11 at s10 l11
    have s11 := store_int_upd m 1207 88 ⟨32, false⟩ 0 X11 (by simp; omega)
    simp only [Nat.reduceDiv] at s11
    have l12 : (splice X11 88 (encodeLE 4 0)).length = SB0.length := by rw [splice_length' _ _ 4 _ (by omega), l11]
    generalize hX12 : splice X11 88 (encodeLE 4 0) = X12 at s11 l12
    have s12 := store_int_upd m 1207 92 ⟨32, false⟩ 0 X12 (by simp; omega)
    simp only [Nat.reduceDiv] at s12
    have l13 : (splice X12 92 (encodeLE 4 0)).length = SB0.length := by rw [splice_length' _ _ 4 _ (by omega), l12]
    generalize hX13 : splice X12 92 (encodeLE 4 0) = X13 at s12 l13
    have hfX : X13 = spliceW SB0 (coreInit vb lb lo (.ptr ob 0) cap).fields := by
      rw [← hX13, ← hX12, ← hX11, ← hX10, ← hX9, ← hX8, ← hX7, ← hX6, ← hX5, ← hX4, ← hX3, ← hX2, ← hX1]
      simp only [spliceW, CSt.fields, coreInit, ↓reduceIte, reduceCtorEq, ite_true, ite_false]
    have hwok : WOk SB0.length (coreInit vb lb lo (.ptr ob 0) cap).fields :=
      wok_fields _ _ hS96 (by simp [coreInit, ptrPack] <;> omega) (by simp [coreInit, ptrPack] <;> omega) (by simp [coreInit, ptrPack] <;> omega) (by simp [coreInit] <;> omega) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit]) (by simp [coreInit])
    have hst0 : StAt X13 0 (coreInit vb lb lo (.ptr ob 0) cap) := by rw [hfX]; exact stAt_spliceW SB0 _ hS96 hwok
    have hsh0 : Obj.C.Shape m (m.upd 1207 X13) := shape_upd m 1207 SB0 X13 hS l13
    have hfr0 : ∀ b, b ≠ 1207 → (m.upd 1207 X13) b = m b := fun b hb => by simp [Mem.upd, hb]
    have hE0 : Env blk vb 1207 0 lb lo LB LV LA LL (m.upd 1207 X13) (coreInit vb lb lo (.ptr ob 0) cap) [] := by
      refine ⟨by rw [hfr0 vb (by omega)]; exact hvb, by rw [hfr0 4096 (by decide)]; exact hL,
        by rw [hfr0 lb (by omega)]; exact hLB, hlim, ⟨X13, by simp [Mem.upd], hst0⟩, rfl, rfl, ?_, rfl,
        scrOK_shape _ _ _ hsyn hsh0⟩
      exact ⟨OB, by rw [hfr0 ob (by intro h; apply hob; simp [h])]; exact hOB, by simp [coreInit]; omega, fun j hj => absurd hj (by simp)⟩
    have hd0 : EnvDis vb 1207 0 lb lo (coreInit vb lb lo (.ptr ob 0) cap) := by
      refine ⟨d1, h1207, d2, by omega, by decide, by omega, by omega, by omega, by decide, b3, by omega, by omega, ?_⟩
      intro ob' o' ho' x hx
      simp [coreInit] at ho'; obtain ⟨rfl, rfl⟩ := ho'; intro h; subst h; apply hob; simp at hx ⊢; tauto
    have hm0 : (m.upd 1207 X13) vb = some blk := by rw [hfr0 vb (by omega)]; exact hvb
    have gp : ∀ (X : Block) k, X.length = SB0.length → k ≤ 96 →
        ptrAddN (m.upd 1207 X) (.ptr 1207 0) k = .ok (.ptr 1207 k) := fun X k h1 h2 => by
      rw [ptrAddN_upd m 1207 0 k X (by omega)]; simp
    have gp0 := fun k (hk : k ≤ 96) => ptrAddN_ptr m 1207 0 k SB0 hS (by omega)
    simp only [Nat.zero_add] at gp0
    obtain ⟨Kb, hbom⟩ := tobj_skip_bom_refines (m.upd 1207 X13) vb blk len (blk[0]'(by omega)).toNat
      (blk[1]'(by omega)).toNat (blk[2]'(by omega)).toNat true hm0 b5 rfl rfl rfl (UInt8.toNat_lt _) (UInt8.toNat_lt _)
      (UInt8.toNat_lt _)
    simp only [params_tobj_skip_bom, Obj.C.Proofs.u64] at hbom
    have hi0 : bomSkip blk len = skipBomVal len (blk[0]'(by omega)).toNat (blk[1]'(by omega)).toNat
        (blk[2]'(by omega)).toNat := by
      simp [bomSkip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < blk.length by omega),
        List.getElem?_eq_getElem (show 1 < blk.length by omega), List.getElem?_eq_getElem (show 2 < blk.length by omega)]
    have hi0l : bomSkip blk len ≤ len := by
      rw [hi0]; unfold skipBomVal isBom; split
      · rename_i h; simp at h; omega
      · omega
    rw [← hi0] at hbom
    have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr vb 0, .int u64 len, .ptr lb lo, (.ptr ob 0),
        .int u64 cap, .ptr nb 0, .ptr eb 0] := ⟨_, rfl⟩
    obtain ⟨L0, hL0⟩ := hL0
    have hinv : PInv blk vb lb lo LB LV LA LL len (coreInit vb lb lo (.ptr ob 0) cap) (bomSkip blk len) (some (.ptr nb 0)) (some (.ptr eb 0))
        ⟨(L0.upd 8 (.int u64 (bomSkip blk len))).upd 9 (.int ⟨8, false⟩ 1), m.upd 1207 X13, false⟩ := by
      refine ⟨bomSkip blk len, coreInit vb lb lo (.ptr ob 0) cap, true, [], (pF blk LV LA LL len (coreInit vb lb lo (.ptr ob 0) cap)
        (bomSkip blk len)).2.2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hi0l, hE0, rfl, rfl, ?_, fun _ => ⟨rfl, by simp⟩, fun h => absurd h (by simp)⟩
      · subst hL0; mc_simp
      · subst hL0; mc_simp
      · mc_simp
      · mc_simp
      · subst hL0; mc_simp
      · subst hL0; mc_simp
      · refine ⟨rfl, by simp [coreInit], by simp [coreInit], by simp [coreInit], by simp [coreInit], by simp [coreInit],
          by simp [coreInit], by simp [coreInit], by simp [coreInit], by simp [coreInit], ?_⟩
        simp [coreInit]; omega
    obtain ⟨Kl, s', hl, h9', h5', h6', hro', hEF, hpbF, hoF, hcF⟩ := loop_meas (p := Gen.prog) (body := loopBody Gen.tobj_core_parse_loop0)
      _ _ (pMeasure len) (fun s hs => parse_step blk vb lb lo LB LV LA LL len _ _ _ _ hd0 b6 b4 b7 s hs) _ hinv
    have hl' : ∀ n, Kl ≤ n → execStmt Gen.prog n ⟨(L0.upd 8 (.int u64 (bomSkip blk len))).upd 9 (.int ⟨8, false⟩ 1),
        m.upd 1207 X13, false⟩ Gen.tobj_core_parse_loop0 = .ok (.normal, s') := hl
    have hdF := envDis_congr vb 1207 0 lb lo _ _ hd0 hoF
    generalize hF : pF blk LV LA LL len (coreInit vb lb lo (.ptr ob 0) cap) (bomSkip blk len) = F at h9' hEF hpbF hoF hcF hdF
    have hpm : parseM blk len LV LA LL vb lb lo (.ptr ob 0) cap =
        (if F.1 then 0 else F.2.1.err, F.2.2, F.2.1.nrec, if F.1 then 0 else F.2.1.line) := by
      simp only [parseM, ← hF, pF]
    rw [hpm]
    obtain ⟨pa, _, _, _, _, lnrec, _, _, _, _, lline, _, _, lerr, _⟩ :=
      env_loads blk vb 1207 0 lb lo LB LV LA LL s'.mem _ _ hEF hdF
    simp only [Nat.zero_add] at pa lnrec lline lerr
    have hsh := shape_trans hsh0 (exec_shape_of hl')
    obtain ⟨NB', hNB', hNBl'⟩ := shape_get hsh hNB
    obtain ⟨EB', hEB', hEBl'⟩ := shape_get hsh hEB
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hpbF
    have hsn := store_int_cell s'.mem nb 0 F.2.1.nrec u64 NB' hNB' (by simp [IntTy.bytes]; omega)
    simp only [IntTy.bytes] at hsn
    have hlen := hEF.2.2.2.2.2.2.2.2.1
    cases hF1 : F.1 with
    | true =>
      have hse := store_int_cell (s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))) eb 0 0 u64 EB'
        (by simp [Mem.upd]; rw [if_neg (by omega)]; exact hEB') (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at hse
      rw [hF1] at h9'
      simp only [↓reduceIte]
      refine ⟨Kb + Kl + 400, ⟨s'.locals,
        ((s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))).upd eb (splice EB' 0 (encodeLE 8 0))), false⟩,
        fun n hn => ?_, by simpa using hlen.symm, ⟨splice NB' 0 (encodeLE 8 F.2.1.nrec), by simp [Mem.upd]; omega,
          cell_splice_same _ _ _ _ (by omega) (by simp only [Nat.reducePow]; omega)⟩,
          ⟨splice EB' 0 (encodeLE 8 0), by simp [Mem.upd], cell_splice_same _ _ _ _ (by omega) (by decide)⟩, ?_⟩
      · obtain ⟨n, rfl⟩ : ∃ j, n = j + Kb + Kl + 400 := ⟨n - (Kb + Kl + 400), by omega⟩
        have hs' : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro']
        rw [hs'] at hl'
        subst hL0
        mc_simp [Gen.tobj_core_parse, gp, gp0, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, hbom, hl', h9', h5', h6', pa, lnrec,
          lline, lerr, hsn, hse, ptrAddN_upd_other, load_upd_other]
        done
      · intro ob' h
        simp at h; subst h
        have hor := hEF.2.2.2.2.2.2.2.1
        unfold OutRel at hor; rw [hoF] at hor; simp only [coreInit] at hor
        obtain ⟨OB', hOB', hoa⟩ := hor
        refine ⟨OB', ?_, by rw [hcF] at hoa; simpa [coreInit] using hoa⟩
        simp [Mem.upd]; rw [if_neg (by intro h; apply hob; simp [h]), if_neg (by intro h; apply hob; simp [h])]; exact hOB'
    | false =>
      have hse := store_int_cell (s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))) eb 0 F.2.1.line u64 EB'
        (by simp [Mem.upd]; rw [if_neg (by omega)]; exact hEB') (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at hse
      rw [hF1] at h9'
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Kb + Kl + 400, ⟨s'.locals,
        ((s'.mem.upd nb (splice NB' 0 (encodeLE 8 F.2.1.nrec))).upd eb (splice EB' 0 (encodeLE 8 F.2.1.line))), false⟩,
        fun n hn => ?_, by simpa using hlen.symm, ⟨splice NB' 0 (encodeLE 8 F.2.1.nrec), by simp [Mem.upd]; omega,
          cell_splice_same _ _ _ _ (by omega) (by simp only [Nat.reducePow]; omega)⟩,
          ⟨splice EB' 0 (encodeLE 8 F.2.1.line), by simp [Mem.upd], cell_splice_same _ _ _ _ (by omega)
            (by simp only [Nat.reducePow]; omega)⟩, ?_⟩
      · obtain ⟨n, rfl⟩ : ∃ j, n = j + Kb + Kl + 400 := ⟨n - (Kb + Kl + 400), by omega⟩
        have hs' : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro']
        rw [hs'] at hl'
        subst hL0
        mc_simp [Gen.tobj_core_parse, gp, gp0, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, hbom, hl', h9', h5', h6', pa, lnrec,
          lline, lerr, hsn, hse, ptrAddN_upd_other, load_upd_other]
        done
      · intro ob' h
        simp at h; subst h
        have hor := hEF.2.2.2.2.2.2.2.1
        unfold OutRel at hor; rw [hoF] at hor; simp only [coreInit] at hor
        obtain ⟨OB', hOB', hoa⟩ := hor
        refine ⟨OB', ?_, by rw [hcF] at hoa; simpa [coreInit] using hoa⟩
        simp [Mem.upd]; rw [if_neg (by intro h; apply hob; simp [h]), if_neg (by intro h; apply hob; simp [h])]; exact hOB'

end Obj.Core
