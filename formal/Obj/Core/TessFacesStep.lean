import Obj.Core.TessFaces
/-! # One iteration of the `tobj_tess_faces_f` loop -/
namespace Obj.Core
open Obj.C

namespace FCtx
variable (X : FCtx)

set_option maxHeartbeats 32000000 in
/-- The polygon arm succeeded: finish the iteration (reload `ntri`, advance, re-establish `Inv`). -/
theorem poly_tail (h : X.Hyp) (rs : List FaceRes) (s : State) (hs : X.InvR rs s) (hlt : rs.length < X.nf)
    (h3 : ¬ X.a rs.length < 3) (hcap : ¬ X.outcap < kOf rs + 3 * (X.a rs.length - 2)) (hn3 : ¬ X.a rs.length = 3)
    (hq : ¬ X.q rs.length = 0) (M2 : Mem) (D F : Block) (v Kp : Nat) (sP : State)
    (hPx : ∀ j, Kp ≤ j → execStmt Gen.prog j ⟨(s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
      (.int ⟨32, false⟩ (X.a rs.length - 2)), s.mem, false⟩ faceP_f = .ok (.normal, sP))
    (hloc : ∀ i, i < 22 → sP.locals i = ((s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
      (.int ⟨32, false⟩ (X.a rs.length - 2))) i) (hroP : sP.ro = false)
    (hpre : X.PolyPre rs.length M2) (hDl : D.length = X.D0len)
    (hDc : ∀ c ∈ descCells X.ringb (X.a rs.length) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2)
    (hvF : X.vF rs.length M2 D = v) (hv3 : v ≠ 3) (hFm : (X.sF rs.length M2 D).mem X.ob = some F)
    (o1 : sP.mem X.outb = some (splice (spliceB X.O0 (outW rs)) (kOf rs * 4) (F.take (12 * faceNtri v (X.a rs.length)))))
    (o2 : sP.mem X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 (faceNtri v (X.a rs.length)))))
    (o3 : sP.mem X.stb = some (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 (faceSt v))))
    (o4 : ∀ b, b ≠ X.outb → b ≠ X.ntb → b ≠ X.stb → b ≠ 1010 → b ≠ 1011 → b ≠ 1013 → b ≠ 1004 → b ≠ X.ob →
      b ≠ X.sb → b ≠ X.ringb → sP.mem b = s.mem b)
    (hrgP : ∃ R, sP.mem X.ringb = some R ∧ RingFin R) :
    ∃ K s', ∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_f) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep facesLoop_f) = .ok (.normal, s')) ∧
        X.Inv s' ∧ X.μ s' < X.μ s := by
  have h4 : 4 ≤ X.a rs.length := by omega
  obtain ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩ := hs
  have hL' := hL
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hL'
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnfb := h.hnf
  have hocb := h.hocap
  have hnf64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  have hAf := h.hAc _ hlt
  have pA : ptrAddN s.mem (.ptr X.ab 0) (rs.length * 4) = .ok (.ptr X.ab (rs.length * 4)) := by
    rw [ptrAddN_ptr s.mem X.ab 0 _ X.AB hin.2.2.1 (by have := hAf.1; omega)]; simp
  have lA : load s.mem (.int ⟨32, false⟩) (.ptr X.ab (rs.length * 4)) = .ok (.int ⟨32, false⟩ (X.a rs.length)) :=
    load_int_cell s.mem X.ab _ _ ⟨32, false⟩ X.AB hin.2.2.1 hAf
  have hn2 : (if 2 ≤ X.a rs.length then X.a rs.length - 2 else 0) = X.a rs.length - 2 := if_pos (by omega)
  have har := h.har _ hlt
  have hm1 : (X.a rs.length - 2) % 18446744073709551616 = X.a rs.length - 2 := Nat.mod_eq_of_lt (by omega)
  have hm2 : 3 * (X.a rs.length - 2) % 18446744073709551616 = 3 * (X.a rs.length - 2) := Nat.mod_eq_of_lt (by omega)
  have hm3 : (kOf rs + 3 * (X.a rs.length - 2)) % 18446744073709551616 = kOf rs + 3 * (X.a rs.length - 2) :=
    Nat.mod_eq_of_lt (by omega)
  have hQf := h.hQc _ hlt
  have pQ : ptrAddN s.mem (.ptr X.qb 0) rs.length = .ok (.ptr X.qb rs.length) := by
    rw [ptrAddN_ptr s.mem X.qb 0 _ X.QB hin.2.2.2 (by have := hQf.1; omega)]; simp
  have lQ : load s.mem (.int ⟨8, false⟩) (.ptr X.qb rs.length) = .ok (.int ⟨8, false⟩ (X.q rs.length)) :=
    load_int_cell s.mem X.qb _ _ ⟨8, false⟩ X.QB hin.2.2.2 hQf
  obtain ⟨NT, hNT', hNTl⟩ := shape_get hsh h.hNT
  rw [hnt] at hNT'; cases hNT'
  have hNL := h.hNTl
  have hcst : cStart X.a rs.length + X.a rs.length ≤ X.ncor := by
    have : cStart X.a (rs.length + 1) ≤ cStart X.a X.nf := cStart_mono X.a (by omega)
    have := h.hcor
    simp only [cStart] at *; omega
  have hncor := h.hncor
  have hc64 : (cStart X.a rs.length + X.a rs.length) % 18446744073709551616 = cStart X.a rs.length + X.a rs.length :=
    Nat.mod_eq_of_lt (by omega)
  have hf1 : (rs.length + 1) % 18446744073709551616 = rs.length + 1 := Nat.mod_eq_of_lt (by omega)
  have hnt3 : faceNtri v (X.a rs.length) ≤ X.a rs.length - 2 := by unfold faceNtri; split <;> omega
  have sl14 : sP.locals 14 = some (.ptr X.ntb 0) := by rw [hloc 14 (by omega)]; mc_simp [l14]
  have sl17 : sP.locals 17 = some (.int u64 (kOf rs)) := by rw [hloc 17 (by omega)]; mc_simp [l17]
  have sl18 : sP.locals 18 = some (.int u64 (cStart X.a rs.length)) := by rw [hloc 18 (by omega)]; mc_simp [l18]
  have sl19 : sP.locals 19 = some (.int u64 rs.length) := by rw [hloc 19 (by omega)]; mc_simp [l19]
  have sl20 : sP.locals 20 = some (.int ⟨32, false⟩ (X.a rs.length)) := by rw [hloc 20 (by omega)]; mc_simp
  have pN : ptrAddN sP.mem (.ptr X.ntb 0) (rs.length * 4) = .ok (.ptr X.ntb (rs.length * 4)) := by
    rw [ptrAddN_ptr _ X.ntb 0 _ _ o2 (by rw [splice_length' _ _ _ _ (by rw [hNTl]; omega), hNTl]; omega)]; simp
  have lN : load sP.mem (.int ⟨32, false⟩) (.ptr X.ntb (rs.length * 4)) =
      .ok (.int ⟨32, false⟩ (faceNtri v (X.a rs.length))) :=
    load_int_cell _ X.ntb _ _ ⟨32, false⟩ _ o2 (cell_splice_same _ _ 4 _ (by rw [hNTl]; omega) (by simp; omega))
  have hkv : (kOf rs + 3 * faceNtri v (X.a rs.length)) % 18446744073709551616 =
      kOf rs + 3 * faceNtri v (X.a rs.length) := Nat.mod_eq_of_lt (by omega)
  have hkv3 : 3 * faceNtri v (X.a rs.length) % 18446744073709551616 = 3 * faceNtri v (X.a rs.length) :=
    Nat.mod_eq_of_lt (by omega)
  have hkv1 : faceNtri v (X.a rs.length) % 18446744073709551616 = faceNtri v (X.a rs.length) :=
    Nat.mod_eq_of_lt (by omega)
  have hsP : sP = ⟨sP.locals, sP.mem, false⟩ := by rw [← hroP]
  rw [hsP] at hPx
  have hshP : Obj.C.Shape s.mem sP.mem := by
    have := Obj.C.exec_shape Gen.prog _ _ _ _ _ (hPx Kp (le_refl _)); exact this
  refine ⟨Kp + 60, ⟨((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18 (.int u64 (cStart X.a rs.length + X.a rs.length))).upd 19 (.int u64 (rs.length + 1)), sP.mem, false⟩,
    ⟨((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18 (.int u64 (cStart X.a rs.length + X.a rs.length))), sP.mem, false⟩, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kp + 60 := ⟨f - (Kp + 60), by omega⟩
    rw [hs0]
    mc_simp [loopBody, facesLoop_f, l4, l5, l6, l13, l17, l19, hnf64, hlt, pA, lA, hn2, hm1, hm2,
      hm3, hcap, hn3, pQ, lQ, hq, hPx, h3, sl14, sl17, sl18, sl19, sl20, pN, lN, hkv, hkv3, hkv1, hc64]
  · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kp + 60 := ⟨f - (Kp + 60), by omega⟩
    mc_simp [loopStep, facesLoop_f, sl19, hf1]
  · have hstat := h.hstat
    have hp := hstat _ (Or.inl rfl)
    have hc' := hstat _ (Or.inr (Or.inl rfl))
    have ha' := hstat _ (Or.inr (Or.inr (Or.inl rfl)))
    have hq' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hk' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    refine ⟨rs ++ [⟨[(kOf rs * 4, F.take (12 * faceNtri v (X.a rs.length)))], faceNtri v (X.a rs.length),
      faceSt v⟩], ?_⟩
    refine X.inv_next rs _ (((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18 (.int u64 (cStart X.a rs.length + X.a rs.length))).upd 19 (.int u64 (rs.length + 1))) sP.mem ?_ (by mc_simp) (by mc_simp) (by mc_simp) hlt
      (by simp; omega) hok (Or.inr (Or.inr ⟨h4, hq, M2, D, F, hpre, hDl, hDc, by rw [hvF]; exact hv3, hFm,
        by rw [hvF]⟩)) (shape_trans hsh hshP) ?_ ?_ (by rw [o1]; rfl) o2 o3 hrgP
    · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := hL
      have e : ∀ i, i < 17 → (((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18
          (.int u64 (cStart X.a rs.length + X.a rs.length))).upd 19 (.int u64 (rs.length + 1))) i = s.locals i := by
        intro i hi
        rw [Locals.upd_ne _ _ (by omega), Locals.upd_ne _ _ (by omega), Locals.upd_ne _ _ (by omega),
          hloc i (by omega), Locals.upd_ne _ _ (by omega), Locals.upd_ne _ _ (by omega)]
      exact ⟨(e 0 (by omega)).trans q0, (e 1 (by omega)).trans q1, (e 2 (by omega)).trans q2,
        (e 3 (by omega)).trans q3, (e 4 (by omega)).trans q4, (e 5 (by omega)).trans q5, (e 6 (by omega)).trans q6,
        (e 7 (by omega)).trans q7, (e 8 (by omega)).trans q8, (e 9 (by omega)).trans q9,
        (e 10 (by omega)).trans q10, (e 11 (by omega)).trans q11, (e 12 (by omega)).trans q12,
        (e 13 (by omega)).trans q13, (e 14 (by omega)).trans q14, (e 15 (by omega)).trans q15,
        (e 16 (by omega)).trans q16⟩
    · obtain ⟨i1, i2, i3, i4⟩ := hin
      exact ⟨(o4 _ hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2 hp.1).trans i1,
        (o4 _ hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2.1 hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2.1
          hc'.2.2.2.2.2.2.2.1 hc'.2.2.2.2.2.2.2.2.1 hc'.2.2.2.2.2.2.2.2.2 hc'.1).trans i2,
        (o4 _ ha'.2.1 ha'.2.2.1 ha'.2.2.2.1 ha'.2.2.2.2.1 ha'.2.2.2.2.2.1 ha'.2.2.2.2.2.2.1
          ha'.2.2.2.2.2.2.2.1 ha'.2.2.2.2.2.2.2.2.1 ha'.2.2.2.2.2.2.2.2.2 ha'.1).trans i3,
        (o4 _ hq'.2.1 hq'.2.2.1 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2.1 hq'.2.2.2.2.2.2.1
          hq'.2.2.2.2.2.2.2.1 hq'.2.2.2.2.2.2.2.2.1 hq'.2.2.2.2.2.2.2.2.2 hq'.1).trans i4⟩
    · exact (o4 _ hk'.2.1 hk'.2.2.1 hk'.2.2.2.1 hk'.2.2.2.2.1 hk'.2.2.2.2.2.1 hk'.2.2.2.2.2.2.1
        hk'.2.2.2.2.2.2.2.1 hk'.2.2.2.2.2.2.2.2.1 hk'.2.2.2.2.2.2.2.2.2 hk'.1).trans hcnt
  · mc_simp [μ, l19]
    omega
end FCtx

namespace FCtx
variable (X : FCtx)

set_option maxHeartbeats 32000000 in
theorem faces_step (h : X.Hyp) (s : State) (hs : X.Inv s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_f) = .ok (.brk, s')) ∧ X.Post s') ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_f) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep facesLoop_f) = .ok (.normal, s')) ∧
        X.Inv s' ∧ X.μ s' < X.μ s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_f) = .ok (.ret v, s')) ∧ FCtx.PostR v s') := by
  obtain ⟨rs, hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩ := hs
  have hL' := hL
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hL'
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnfb := h.hnf
  have hocb := h.hocap
  have hnf64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  by_cases hlt : rs.length < X.nf
  · have hAf := h.hAc _ hlt
    have pA : ptrAddN s.mem (.ptr X.ab 0) (rs.length * 4) = .ok (.ptr X.ab (rs.length * 4)) := by
      rw [ptrAddN_ptr s.mem X.ab 0 _ X.AB hin.2.2.1 (by have := hAf.1; omega)]; simp
    have lA : load s.mem (.int ⟨32, false⟩) (.ptr X.ab (rs.length * 4)) = .ok (.int ⟨32, false⟩ (X.a rs.length)) :=
      load_int_cell s.mem X.ab _ _ ⟨32, false⟩ X.AB hin.2.2.1 hAf
    by_cases h3 : X.a rs.length < 3
    · refine ⟨30, ⟨s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length)), s.mem, false⟩,
        Or.inr (Or.inr ⟨_, fun f hf => ?_, rfl⟩)⟩
      obtain ⟨f, rfl⟩ : ∃ i, f = i + 30 := ⟨f - 30, by omega⟩
      rw [hs0]
      mc_simp [loopBody, facesLoop_f, l4, l6, l19, hnf64, hlt, pA, lA, h3]
    · have hn2 : (if 2 ≤ X.a rs.length then X.a rs.length - 2 else 0) = X.a rs.length - 2 := if_pos (by omega)
      have har := h.har _ hlt
      have hkn : kOf rs + 3 * (X.a rs.length - 2) < 2 ^ 62 := by have := h.hocap; have := h.hnf; omega
      have hm1 : (X.a rs.length - 2) % 18446744073709551616 = X.a rs.length - 2 := Nat.mod_eq_of_lt (by omega)
      have hm2 : 3 * (X.a rs.length - 2) % 18446744073709551616 = 3 * (X.a rs.length - 2) := Nat.mod_eq_of_lt (by omega)
      have hm3 : (kOf rs + 3 * (X.a rs.length - 2)) % 18446744073709551616 = kOf rs + 3 * (X.a rs.length - 2) :=
        Nat.mod_eq_of_lt (by omega)
      by_cases hcap : X.outcap < kOf rs + 3 * (X.a rs.length - 2)
      · refine ⟨40, ⟨(s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
          (.int ⟨32, false⟩ (X.a rs.length - 2)), s.mem, false⟩,
          Or.inr (Or.inr ⟨some (.int ⟨32, true⟩ 4294967295), fun f hf => ?_, rfl⟩)⟩
        obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
        rw [hs0]
        mc_simp [loopBody, facesLoop_f, l4, l6, l13, l17, l19, hnf64, hlt, pA, lA, h3, hn2, hm1, hm2, hm3, hcap]
      -- common facts for the three arms
      obtain ⟨O, hO', hOl⟩ := shape_get hsh h.hO
      obtain ⟨NT, hNT', hNTl⟩ := shape_get hsh h.hNT
      obtain ⟨ST, hST', hSTl⟩ := shape_get hsh h.hST
      rw [hout] at hO'; cases hO'
      rw [hnt] at hNT'; cases hNT'
      rw [hst] at hST'; cases hST'
      have hOL := h.hOl
      have hNL := h.hNTl
      have hSL := h.hSTl
      have hcs := h.hcor
      have hcst : cStart X.a rs.length + X.a rs.length ≤ X.ncor := by
        have : cStart X.a (rs.length + 1) ≤ cStart X.a X.nf := cStart_mono X.a (by omega)
        simp only [cStart] at this; omega
      have hncor := h.hncor
      have hc64 : (cStart X.a rs.length + X.a rs.length) % 18446744073709551616 = cStart X.a rs.length + X.a rs.length :=
        Nat.mod_eq_of_lt (by omega)
      have hf1 : (rs.length + 1) % 18446744073709551616 = rs.length + 1 := Nat.mod_eq_of_lt (by have := h.hnf; omega)
      have hstat := h.hstat
      have hdis := h.hdis
      by_cases hn3 : X.a rs.length = 3
      · have hL1 : ∃ L1 : Locals, L1 = (s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
            (.int ⟨32, false⟩ (X.a rs.length - 2)) := ⟨_, rfl⟩
        obtain ⟨L1, hL1⟩ := hL1
        obtain ⟨Kt, hTri⟩ := tri_run L1 s.mem _ _ _ X.outb X.ntb X.stb (kOf rs) rs.length
          (by subst hL1; mc_simp [l12]) (by subst hL1; mc_simp [l14]) (by subst hL1; mc_simp [l15])
          (by subst hL1; mc_simp [l17]) (by subst hL1; mc_simp [l19]) hout hnt hst
          (by rw [hOl]; omega) (by rw [hNTl]; omega) (by rw [hSTl]; omega) (by omega) (by have := h.hnf; omega)
          h.hon h.hos h.hns
        subst hL1
        generalize hM' : ((s.mem.upd X.outb (spliceB (spliceB X.O0 (outW rs))
          (wB [(kOf rs * 4, 4, 0), ((kOf rs + 1) * 4, 4, 1), ((kOf rs + 2) * 4, 4, 2)]))).upd X.ntb
          (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 1))).upd X.stb
          (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 0)) = M' at hTri
        have hMn : M' X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 1)) := by
          rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same]
        have pN : ptrAddN M' (.ptr X.ntb 0) (rs.length * 4) = .ok (.ptr X.ntb (rs.length * 4)) := by
          rw [ptrAddN_ptr _ X.ntb 0 _ _ hMn (by rw [splice_length' _ _ _ _ (by rw [hNTl]; omega), hNTl]; omega)]; simp
        have lN : load M' (.int ⟨32, false⟩) (.ptr X.ntb (rs.length * 4)) = .ok (.int ⟨32, false⟩ 1) :=
          load_int_cell M' X.ntb _ 1 ⟨32, false⟩ _ hMn (cell_splice_same _ _ 4 1 (by rw [hNTl]; omega) (by decide))
        simp only [hn3] at hTri hm1 hm2 hm3 hn2 hcap hc64 ⊢
        refine ⟨Kt + 60, ?_, Or.inr (Or.inl ⟨?_, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
        rotate_left 2
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
          rw [hs0]
          have hk3 : (kOf rs + 3) % 18446744073709551616 = kOf rs + 3 := Nat.mod_eq_of_lt (by omega)
          mc_simp [loopBody, facesLoop_f, l4, l6, l13, l14, l17, l18, l19, hnf64, hlt, pA, lA, hn3, hm1, hm2, hm3,
            hcap, hTri, pN, lN, hk3, hc64]
          rfl
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
          mc_simp [loopStep, facesLoop_f, l19, hf1]
          rfl
        · refine ⟨rs ++ [⟨wB [(kOf rs * 4, 4, 0), ((kOf rs + 1) * 4, 4, 1), ((kOf rs + 2) * 4, 4, 2)], 1, 0⟩], ?_⟩
          refine X.inv_next rs _ _ M' ?_ (by mc_simp) (by mc_simp [hn3]) (by mc_simp) hlt (by simp; omega) hok
            (Or.inl ⟨hn3, rfl⟩) ?_ ?_ ?_ ?_ (by rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same])
            (by rw [← hM', Mem.upd_same])
            (by obtain ⟨R, hR, hRf⟩ := hrg
                exact ⟨R, by rw [← hM', Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inr rfl))).2.2.2.2.2.2.symm,
                  Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inl rfl))).2.2.2.2.2.2.symm,
                  Mem.upd_ne _ _ (hdis _ (Or.inl rfl)).2.2.2.2.2.2.symm]; exact hR, hRf⟩)
          · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := hL
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              mc_simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · exact shape_trans hsh (Obj.C.exec_shape Gen.prog _ _ _ _ _ (hTri Kt (le_refl _)))
          · obtain ⟨i1, i2, i3, i4⟩ := hin
            have hs := fun b hb => hstat b hb
            refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hM'] <;> simp only [Mem.upd]
            · rw [if_neg (hs _ (Or.inl rfl)).2.2.2.1, if_neg (hs _ (Or.inl rfl)).2.2.1, if_neg (hs _ (Or.inl rfl)).2.1]; exact i1
            · rw [if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.1,
                if_neg (hs _ (Or.inr (Or.inl rfl))).2.1]; exact i2
            · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1,
                if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.1]; exact i3
            · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2.1,
                if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1,
                if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1]; exact i4
          · have hc := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            rw [← hM', Mem.upd_ne _ _ hc.2.2.2.1, Mem.upd_ne _ _ hc.2.2.1, Mem.upd_ne _ _ hc.2.1, hcnt]
          · rw [← hM', Mem.upd_ne _ _ h.hos, Mem.upd_ne _ _ h.hon, Mem.upd_same]
        · mc_simp [μ, l19]
          omega
      · have hn4 : 4 ≤ X.a rs.length := by omega
        have hQf := h.hQc _ hlt
        have pQ : ptrAddN s.mem (.ptr X.qb 0) rs.length = .ok (.ptr X.qb rs.length) := by
          rw [ptrAddN_ptr s.mem X.qb 0 _ X.QB hin.2.2.2 (by have := hQf.1; omega)]; simp
        have lQ : load s.mem (.int ⟨8, false⟩) (.ptr X.qb rs.length) = .ok (.int ⟨8, false⟩ (X.q rs.length)) :=
          load_int_cell s.mem X.qb _ _ ⟨8, false⟩ X.QB hin.2.2.2 hQf
        have hq256 : X.q rs.length < 256 := by have := hQf.2.2; simpa using this
        have hL1 : ∃ L1 : Locals, L1 = (s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
            (.int ⟨32, false⟩ (X.a rs.length - 2)) := ⟨_, rfl⟩
        obtain ⟨L1, hL1⟩ := hL1
        by_cases hq : X.q rs.length = 0
        · obtain ⟨Kt, hFan⟩ := fan_run L1 s.mem _ _ _ X.outb X.ntb X.stb (kOf rs) rs.length (X.a rs.length - 2)
            (by subst hL1; mc_simp [l12]) (by subst hL1; mc_simp [l14]) (by subst hL1; mc_simp [l15])
            (by subst hL1; mc_simp [l17]) (by subst hL1; mc_simp [l19]) (by subst hL1; mc_simp)
            hout hnt hst (by rw [hOl]; omega) (by rw [hNTl]; omega) (by rw [hSTl]; omega) (by omega) (by omega)
            (by omega) h.hon h.hos h.hns
          subst hL1
          generalize hM' : ((s.mem.upd X.outb (spliceB (spliceB X.O0 (outW rs))
            (wB (fanW (kOf rs) (X.a rs.length - 2))))).upd X.ntb
            (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 (X.a rs.length - 2)))).upd X.stb
            (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 3)) = M' at hFan
          have hMn : M' X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4)
              (encodeLE 4 (X.a rs.length - 2))) := by
            rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same]
          have pN : ptrAddN M' (.ptr X.ntb 0) (rs.length * 4) = .ok (.ptr X.ntb (rs.length * 4)) := by
            rw [ptrAddN_ptr _ X.ntb 0 _ _ hMn (by rw [splice_length' _ _ _ _ (by rw [hNTl]; omega), hNTl]; omega)]; simp
          have lN : load M' (.int ⟨32, false⟩) (.ptr X.ntb (rs.length * 4)) =
              .ok (.int ⟨32, false⟩ (X.a rs.length - 2)) :=
            load_int_cell M' X.ntb _ _ ⟨32, false⟩ _ hMn
              (cell_splice_same _ _ 4 _ (by rw [hNTl]; omega) (by simp; omega))
          have hq0 : X.q rs.length % 4294967296 = 0 := by rw [hq]
          refine ⟨Kt + 60, ?_, Or.inr (Or.inl ⟨?_, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
          rotate_left 2
          · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
            rw [hs0]
            mc_simp [loopBody, facesLoop_f, l4, l5, l6, l13, l14, l17, l18, l19, hnf64, hlt, pA, lA, hn2, hm1, hm2,
              hm3, hcap, hn3, pQ, lQ, hq, hFan, pN, lN, hc64, h3]
            rfl
          · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
            mc_simp [loopStep, facesLoop_f, l19, hf1]
            rfl
          · refine ⟨rs ++ [⟨wB (fanW (kOf rs) (X.a rs.length - 2)), X.a rs.length - 2, 3⟩], ?_⟩
            refine X.inv_next rs _ _ M' ?_ (by mc_simp) (by mc_simp) (by mc_simp) hlt (by simp; omega) hok
              (Or.inr (Or.inl ⟨hn4, hq, rfl⟩)) ?_ ?_ ?_ ?_ (by rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same])
              (by rw [← hM', Mem.upd_same])
              (by obtain ⟨R, hR, hRf⟩ := hrg
                  exact ⟨R, by rw [← hM', Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inr rfl))).2.2.2.2.2.2.symm,
                    Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inl rfl))).2.2.2.2.2.2.symm,
                    Mem.upd_ne _ _ (hdis _ (Or.inl rfl)).2.2.2.2.2.2.symm]; exact hR, hRf⟩)
            · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := hL
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                mc_simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · exact shape_trans hsh (Obj.C.exec_shape Gen.prog _ _ _ _ _ (hFan Kt (le_refl _)))
            · obtain ⟨i1, i2, i3, i4⟩ := hin
              have hs := fun b hb => hstat b hb
              refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hM'] <;> simp only [Mem.upd]
              · rw [if_neg (hs _ (Or.inl rfl)).2.2.2.1, if_neg (hs _ (Or.inl rfl)).2.2.1, if_neg (hs _ (Or.inl rfl)).2.1]; exact i1
              · rw [if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.1,
                  if_neg (hs _ (Or.inr (Or.inl rfl))).2.1]; exact i2
              · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1,
                  if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.1]; exact i3
              · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2.1,
                  if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1,
                  if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1]; exact i4
            · have hc := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              rw [← hM', Mem.upd_ne _ _ hc.2.2.2.1, Mem.upd_ne _ _ hc.2.2.1, Mem.upd_ne _ _ hc.2.1, hcnt]
            · rw [← hM', Mem.upd_ne _ _ h.hos, Mem.upd_ne _ _ h.hon, Mem.upd_same]
          · mc_simp [μ, l19]
            omega
        · obtain ⟨R0, hR0m, hR0l, -⟩ := h.hR
          obtain ⟨R, hRm, hRl⟩ := shape_get hsh hR0m
          obtain ⟨D00, hD00m, hD00l⟩ := h.hD
          obtain ⟨D0, hD0m, hD0l⟩ := shape_get hsh hD00m
          have hD72 := h.hD72
          have hPl := h.hPl
          have hncs := h.hncs
          have hrcap := h.hrcap
          have hnpts := h.hnpts
          have hss := h.hss
          have hp := hstat _ (Or.inl rfl)
          have hc' := hstat _ (Or.inr (Or.inl rfl))
          have ha' := hstat _ (Or.inr (Or.inr (Or.inl rfl)))
          have hq' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have hk' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          have hdo := hdis _ (Or.inl rfl)
          have hdn := hdis _ (Or.inr (Or.inl rfl))
          have hds := hdis _ (Or.inr (Or.inr rfl))
          have hcm : (cStart X.a rs.length + X.a rs.length) * X.cs ≤ X.ncor * X.cs := Nat.mul_le_mul_right _ hcst
          generalize hM2 : s.mem.upd X.ringb (spliceB R (gatherW X.P (fun i => X.cv (cStart X.a rs.length + i))
            (X.a rs.length))) = M2
          have hRGF : 3 * X.a rs.length ≤ X.ringcap →
              (∀ j, j < X.a rs.length → CvOk X.npts (X.cv (cStart X.a rs.length + j))) →
              RingFin (spliceB R (gatherW X.P (fun i => X.cv (cStart X.a rs.length + i)) (X.a rs.length))) := by
            intro hc3 hv
            obtain ⟨R', hR', hRf'⟩ := hrg
            rw [hRm] at hR'
            have e : R = R' := Option.some.inj hR'
            subst e
            have h12 : 12 * X.a rs.length ≤ R.length := by omega
            exact ringFin_gather X.P R _ h.hPfin _ (fun j hj => by have := (hv j hj).2; omega) h12 hRf'
          have hpreF : 3 * X.a rs.length ≤ X.ringcap →
              (∀ j, j < X.a rs.length → CvOk X.npts (X.cv (cStart X.a rs.length + j))) →
              X.PolyPre rs.length M2 := by
            intro hc3 hv
            refine ⟨?_, ?_, R, by rw [← hM2, Mem.upd_same], hRGF hc3 hv⟩
            · rw [← hM2]
              exact shape_trans hsh (shape_upd s.mem X.ringb R _ hRm (spliceB_len R _ (fun w hw => by
                have := gatherW_bound' X.P _ _ w hw; omega)))
            · obtain ⟨i1, i2, i3, i4⟩ := hin
              rw [← hM2]
              exact ⟨by rw [Mem.upd_ne _ _ hp.1]; exact i1, by rw [Mem.upd_ne _ _ hc'.1]; exact i2,
                by rw [Mem.upd_ne _ _ ha'.1]; exact i3, by rw [Mem.upd_ne _ _ hq'.1]; exact i4⟩
          have hcoreF : 3 * X.a rs.length ≤ X.ringcap →
              (∀ j, j < X.a rs.length → CvOk X.npts (X.cv (cStart X.a rs.length + j))) → ∀ D, D.length = D0.length →
              (∀ c ∈ descCells X.ringb (X.a rs.length) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2) →
              CoreSpec M2 X.sb X.ob (X.a rs.length) D (X.vF rs.length M2 D) (X.sF rs.length M2 D) := by
            intro hc3 hv D hD hDc
            exact h.hcore rs.length M2 hlt hn4 hq (hpreF hc3 hv) D (by rw [hD, hD0l, hD00l]) hDc
          rw [← hM2] at hcoreF hpreF
          obtain ⟨o, Kp, sP, hPx, hPpost⟩ := poly_run (L := L1) (M := s.mem) (pb := X.pb) (cb := X.cb)
            (ringb := X.ringb) (outb := X.outb) (sb := X.sb) (ob := X.ob) (ntb := X.ntb) (stb := X.stb)
            (P := X.P) (CB := X.CB) (R := R) (D0 := D0) (O := spliceB X.O0 (outW rs))
            (NT := spliceB X.NT0 (ntW rs 0)) (ST := spliceB X.ST0 (stW rs 0)) (npts := X.npts) (cs := X.cs)
            (c := cStart X.a rs.length) (n := X.a rs.length) (ringcap := X.ringcap) (k := kOf rs) (ss := X.ss)
            (fi := rs.length) (cv := fun i => X.cv (cStart X.a rs.length + i))
            (by subst hL1; mc_simp [l0]) (by subst hL1; mc_simp [l1]) (by subst hL1; mc_simp [l2])
            (by subst hL1; mc_simp [l3]) (by subst hL1; mc_simp [l7]) (by subst hL1; mc_simp [l8])
            (by subst hL1; mc_simp [l9]) (by subst hL1; mc_simp [l10]) (by subst hL1; mc_simp [l11])
            (by subst hL1; mc_simp [l12]) (by subst hL1; mc_simp [l14]) (by subst hL1; mc_simp [l15])
            (by subst hL1; mc_simp [l17]) (by subst hL1; mc_simp [l18]) (by subst hL1; mc_simp [l19])
            (by subst hL1; mc_simp)
            hin.1 hin.2.1 hRm hD0m hout hnt hst hp.1.symm hc'.1.symm
            (fun j hj => h.hCc _ (by omega))
            (fun j hj hv => by have := hv.2; omega)
            (by omega) (by omega) (by omega) hnpts (by omega) (by rw [hOl]; omega) (by rw [hNTl]; omega)
            (by rw [hSTl]; omega) hn4 (by omega) (by omega) (by omega) hss hrcap h.hrgb h.hobb h.hsbb
            (fun b hb => by obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hdis b hb; exact ⟨a1, a2, a3, a4, a5, a6⟩)
            ⟨hdo.2.2.2.2.2.2, hdn.2.2.2.2.2.2, hds.2.2.2.2.2.2, h.hr1010⟩ h.hring h.hon h.hos h.hns
            (X.vF rs.length (s.mem.upd X.ringb (spliceB R (gatherW X.P (fun i => X.cv (cStart X.a rs.length + i))
              (X.a rs.length)))))
            (X.sF rs.length (s.mem.upd X.ringb (spliceB R (gatherW X.P (fun i => X.cv (cStart X.a rs.length + i))
              (X.a rs.length)))))
            hcoreF
          subst hL1
          have hq0 : ¬ X.q rs.length = 0 := hq
          rcases hPpost with rfl | ⟨rfl, hloc, hroP, hcap3, hokc, hring2, D, hDl, hDc, hv3, hF⟩
          · refine ⟨Kp + 60, sP, Or.inr (Or.inr ⟨some (.int ⟨32, true⟩ 4294967295), fun f hf => ?_, rfl⟩)⟩
            obtain ⟨f, rfl⟩ : ∃ i, f = i + Kp + 60 := ⟨f - (Kp + 60), by omega⟩
            rw [hs0]
            mc_simp [loopBody, facesLoop_f, l4, l5, l6, l13, l17, l19, hnf64, hlt, pA, lA, hn2, hm1, hm2,
              hm3, hcap, hn3, pQ, lQ, hq0, hPx, h3]
          · obtain ⟨-, -, -, F, hFm, -⟩ := hcoreF hcap3 hokc D hDl hDc
            obtain ⟨o1, o2, o3, o4⟩ := hF F hFm
            obtain ⟨K, s', s1, e1, e2, e3, e4⟩ := X.poly_tail h rs s
              ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩ hlt h3 hcap hn3 hq _ D F _ Kp sP
              hPx hloc hroP (hpreF hcap3 hokc) (by rw [hDl, hD0l, hD00l]) hDc rfl hv3 hFm o1 o2 o3 o4
              ⟨_, hring2, hRGF hcap3 hokc⟩
            exact ⟨K, s', Or.inr (Or.inl ⟨s1, e1, e2, e3, e4⟩)⟩
  · refine ⟨20, s, Or.inl ⟨fun f hf => ?_, rs, ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩,
      by omega⟩⟩
    obtain ⟨f, rfl⟩ : ∃ i, f = i + 20 := ⟨f - 20, by omega⟩
    rw [hs0]
    mc_simp [loopBody, facesLoop_f, l6, l19, hnf64, hlt]
end FCtx

namespace FCtx
variable (X : FCtx)

/-- The arguments of `tobj_tess_faces_f`. -/
def args : List Val :=
  [.ptr X.pb 0, .int u64 X.npts, .ptr X.cb 0, .int u64 X.cs, .ptr X.ab 0, .ptr X.qb 0, .int u64 X.nf,
   .ptr X.ringb 0, .int u64 X.ringcap, .ptr X.sb 0, .int u64 X.ss, .ptr X.ob 0, .ptr X.outb 0,
   .int u64 X.outcap, .ptr X.ntb 0, .ptr X.stb 0, .ptr X.cntb 0]

set_option maxHeartbeats 16000000 in
/-- **`tobj_tess_faces_f`**: returns 0 with every face's triangles/count/status written
(`FacesOK`) and `*out_count = kOf rs`, or returns −1. -/
theorem faces_run (h : X.Hyp) (CNT : Block) (hCN : X.m0 X.cntb = some CNT) (hCNl : 8 ≤ CNT.length)
    (hcd : X.cntb ≠ X.pb ∧ X.cntb ≠ X.cb ∧ X.cntb ≠ X.ab ∧ X.cntb ≠ X.qb) :
    ∃ K s' r, (∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] X.args, X.m0, false⟩
        Gen.tobj_tess_faces_f.body = .ok (.ret (some (.int ⟨32, true⟩ r)), s')) ∧
      (r = 0 → ∃ rs, rs.length = X.nf ∧ X.FacesOK rs ∧ Obj.C.Shape X.m0 s'.mem ∧ X.Inputs s'.mem ∧
        s'.mem X.outb = some (spliceB X.O0 (outW rs)) ∧ s'.mem X.ntb = some (spliceB X.NT0 (ntW rs 0)) ∧
        s'.mem X.stb = some (spliceB X.ST0 (stW rs 0)) ∧
        s'.mem X.cntb = some (splice CNT 0 (encodeLE 8 (kOf rs)))) ∧
      (r ≠ 0 → r = 4294967295) := by
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] X.args :=
    ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : X.Inv ⟨((L0.upd 17 (.int u64 0)).upd 18 (.int u64 0)).upd 19 (.int u64 0), X.m0, false⟩ := by
    refine ⟨[], ?_, ?_, ?_, ?_, by simp, by simp [kOf], rfl, fun j hj => absurd hj (by simp), shape_refl _,
      ⟨h.hP, h.hC, h.hA, h.hQ⟩, rfl, h.hO, h.hNT, h.hST,
      by obtain ⟨R, hRm, -, hRf⟩ := h.hR; exact ⟨R, hRm, hRf⟩⟩
    · subst hL0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> mc_simp [args]
    all_goals (subst hL0; mc_simp [kOf, cStart])
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody facesLoop_f)
    (step := loopStep facesLoop_f) X.Inv X.Post FCtx.PostR X.μ (fun s hs => X.faces_step h s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n
      ⟨((L0.upd 17 (.int u64 0)).upd 18 (.int u64 0)).upd 19 (.int u64 0), X.m0, false⟩
      Gen.tobj_tess_faces_f_loop0 = .ok (o, s') := by
    intro n hn; rw [facesLoop_f_eq]; exact hl n hn
  rcases hres with ⟨rfl, rs, ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩, hrl⟩ |
    ⟨v, rfl, rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l16⟩ := hL
    have hc' : s'.mem X.cntb = some CNT := by rw [hcnt, hCN]
    have hs0 : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro]
    have sC : store s'.mem (.int u64) (.ptr X.cntb 0) (.int u64 (kOf rs)) =
        .ok (s'.mem.upd X.cntb (splice CNT 0 (encodeLE 8 (kOf rs)))) :=
      store_int_cell _ X.cntb 0 _ u64 CNT hc' (by simp [IntTy.bytes, u64]; omega)
    refine ⟨K + 20, ⟨s'.locals, s'.mem.upd X.cntb (splice CNT 0 (encodeLE 8 (kOf rs))), false⟩, 0,
      fun j hj => ?_, fun _ => ⟨rs, hrl, hok, ?_, ?_, ?_, ?_, ?_, by simp⟩, fun h0 => absurd rfl h0⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 20 := ⟨j - (K + 20), by omega⟩
      rw [hs0] at hl'
      subst hL0
      mc_simp [Gen.tobj_tess_faces_f, hl', l16, l17, sC]
    · exact shape_trans hsh (shape_upd _ _ _ _ hc' (splice_length' CNT 0 8 (kOf rs) (by omega)))
    · obtain ⟨i1, i2, i3, i4⟩ := hin
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (s'.mem.upd X.cntb _) X.pb = _
        rw [Mem.upd_ne _ _ hcd.1.symm]; exact i1
      · show (s'.mem.upd X.cntb _) X.cb = _
        rw [Mem.upd_ne _ _ hcd.2.1.symm]; exact i2
      · show (s'.mem.upd X.cntb _) X.ab = _
        rw [Mem.upd_ne _ _ hcd.2.2.1.symm]; exact i3
      · show (s'.mem.upd X.cntb _) X.qb = _
        rw [Mem.upd_ne _ _ hcd.2.2.2.symm]; exact i4
    · have hk := h.hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      show (s'.mem.upd X.cntb _) X.outb = _
      rw [Mem.upd_ne _ _ hk.2.1.symm]; exact hout
    · have hk := h.hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      show (s'.mem.upd X.cntb _) X.ntb = _
      rw [Mem.upd_ne _ _ hk.2.2.1.symm]; exact hnt
    · have hk := h.hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      show (s'.mem.upd X.cntb _) X.stb = _
      rw [Mem.upd_ne _ _ hk.2.2.2.1.symm]; exact hst
  · refine ⟨K + 20, s', 4294967295, fun j hj => ?_, fun h0 => absurd h0 (by decide), fun _ => rfl⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 20 := ⟨j - (K + 20), by omega⟩
    subst hL0
    mc_simp [Gen.tobj_tess_faces_f, hl']
end FCtx

end Obj.Core
