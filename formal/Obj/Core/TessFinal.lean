import Obj.Core.TessCapstone
/-!
# End-to-end: `tobj_tess_faces_f` with the real polygon core

`faces_run` is stated for an arbitrary oracle (`FCtx.vF/sF` + `Hyp.hcore`).
Here the oracle is the polygon core's own result (`coreRes`, chosen from
`core_spec_of`), `Hyp.hcore` is *proved* from global facts (`CapHyp`), and every
polygon face is shown to produce a valid tessellation.
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-- The proposition `core_spec_of` establishes. -/
def CoreOK (M : Mem) (D : Block) (sb ob n : Nat) (v : Nat) (s' : State) : Prop :=
  CoreSpec M sb ob n D v s' ∧
    (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts)

/-- The polygon core's status and final state (when `core_spec_of` applies). -/
noncomputable def coreRes (M : Mem) (D : Block) (sb ob n : Nat) : Nat × State :=
  open Classical in
  if h : ∃ v s', CoreOK M D sb ob n v s' then (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (0, ⟨fun _ => none, fun _ => none, false⟩)

theorem coreRes_spec (M : Mem) (D : Block) (sb ob n : Nat) (h : ∃ v s', CoreOK M D sb ob n v s') :
    CoreOK M D sb ob n (coreRes M D sb ob n).1 (coreRes M D sb ob n).2 := by
  unfold coreRes; rw [dif_pos h]; exact Classical.choose_spec (Classical.choose_spec h)

namespace FCtx

/-- The batch context whose polygon oracle is the real core. -/
noncomputable def withCore (Y : FCtx) : FCtx :=
  { Y with vF := fun j M D => (coreRes M D Y.sb Y.ob (Y.a j)).1,
           sF := fun j M D => (coreRes M D Y.sb Y.ob (Y.a j)).2 }

/-- Global facts from which the core oracle is derived. -/
structure CapHyp (Y : FCtx) : Prop extends Y.BaseHyp where
  hrcap3 : ∀ j, j < Y.nf → 3 * Y.a j ≤ Y.ringcap
  hR4 : ∀ R, Y.m0 Y.ringb = some R → R.length % 4 = 0
  h1011 : ∃ B, Y.m0 1011 = some B ∧ 20 ≤ B.length
  h1013 : ∃ B, Y.m0 1013 = some B ∧ B.length = 4
  h1004 : ∃ B, Y.m0 1004 = some B ∧ B.length = 4
  hsbk : ∃ B, Y.m0 Y.sb = some B ∧ (∀ j, j < Y.nf → scratchRef (Y.a j) ≤ B.length) ∧ B.length < 4294967296
  hobk : ∃ B, Y.m0 Y.ob = some B ∧ ∀ j, j < Y.nf → 12 * (Y.a j - 2) ≤ B.length
  hssr : ∀ j, j < Y.nf → scratchRef (Y.a j) ≤ Y.ss
  hd2 : Y.sb ≠ 1010 ∧ Y.sb ≠ 1011 ∧ Y.sb ≠ 1013 ∧ Y.sb ≠ 1004 ∧ Y.ob ≠ 1010 ∧ Y.ob ≠ 1011 ∧ Y.ob ≠ 1013 ∧
    Y.ob ≠ 1004 ∧ Y.ob ≠ Y.sb
  /-- Numeric well-definedness of the core on every polygon face (depends only on its 3n coordinates). -/
  hnum : ∀ j, j < Y.nf → 4 ≤ Y.a j → Y.q j ≠ 0 → ∀ R,
    PolyNum (gpOf (spliceB R (gatherW Y.P (fun i => Y.cv (cStart Y.a j + i)) (Y.a j)))) (Y.a j)

set_option maxHeartbeats 4000000 in
/-- `core_spec_of` applies at every polygon call the batch makes. -/
theorem core_exists (Y : FCtx) (h : Y.CapHyp) (j : Nat) (M : Mem) (hj : j < Y.nf) (h4 : 4 ≤ Y.a j)
    (hq : Y.q j ≠ 0) (hpre : Y.PolyPre j M) (D : Block) (hDl : D.length = Y.D0len)
    (hDc : ∀ c ∈ descCells Y.ringb (Y.a j) Y.ob Y.sb Y.ss, Cell D c.1 c.2.1 c.2.2) :
    ∃ v s', CoreOK M D Y.sb Y.ob (Y.a j) v s' := by
  have b := h.toBaseHyp
  have hD72 := b.hD72
  have har := b.har j hj
  have hrc := h.hrcap3 j hj
  have hss := h.hssr j hj
  obtain ⟨hsh, -, R, hRm, hRf⟩ := hpre
  obtain ⟨R0, hR0, hR0l, -⟩ := b.hR
  obtain ⟨R0', hR0', hR0l'⟩ := shape_get hsh hR0
  rw [hRm] at hR0'
  have e := Option.some.inj hR0'
  have hR4 := h.hR4 R0 hR0
  have hRBl : 12 * Y.a j ≤ (spliceB R (gatherW Y.P (fun i => Y.cv (cStart Y.a j + i)) (Y.a j))).length := by
    rw [e, hR0l']; omega
  have hRB4 : (spliceB R (gatherW Y.P (fun i => Y.cv (cStart Y.a j + i)) (Y.a j))).length % 4 = 0 := by
    rw [e, hR0l']; exact hR4
  obtain ⟨K1, hK1, hK1l⟩ := h.h1011
  obtain ⟨K1', hK1', hK1l'⟩ := shape_get hsh hK1
  obtain ⟨K3, hK3, hK3l⟩ := h.h1013
  obtain ⟨K3', hK3', hK3l'⟩ := shape_get hsh hK3
  obtain ⟨K4, hK4, hK4l⟩ := h.h1004
  obtain ⟨K4', hK4', hK4l'⟩ := shape_get hsh hK4
  obtain ⟨SB, hSB, hSBl, hSBl'⟩ := h.hsbk
  obtain ⟨SB', hSB', hSBl2⟩ := shape_get hsh hSB
  obtain ⟨OB, hOB, hOBl⟩ := h.hobk
  obtain ⟨OB', hOB', hOBl2⟩ := shape_get hsh hOB
  have hS1 := hSBl j hj
  have hO1 := hOBl j hj
  obtain ⟨v, s', hok, h5⟩ := core_spec_of M D _ K1' K3' K4' SB' OB' Y.ringb Y.sb Y.ob Y.ss (Y.a j)
    (by omega) hDc hRm hRBl hRB4 hRf hK1' (by omega) hK3' (by omega) hK4' (by omega)
    hSB' (by omega) (by omega) hOB' (by omega) hss b.hss h4 (by omega) b.hrgb b.hobb b.hsbb
    ⟨b.hr1010, b.hring.1, b.hring.2.1, b.hring.2.2.1, b.hring.2.2.2.2, b.hring.2.2.2.1,
      h.hd2.1, h.hd2.2.1, h.hd2.2.2.1, h.hd2.2.2.2.1, h.hd2.2.2.2.2.1, h.hd2.2.2.2.2.2.1,
      h.hd2.2.2.2.2.2.2.1, h.hd2.2.2.2.2.2.2.2.1, h.hd2.2.2.2.2.2.2.2.2⟩
    (h.hnum j hj h4 hq R)
  exact ⟨v, s', hok, h5⟩

/-- **The batch hypotheses hold with the real polygon core as oracle.** -/
theorem hyp_withCore (Y : FCtx) (h : Y.CapHyp) : (Y.withCore).Hyp :=
  { toBaseHyp := ⟨h.hP, h.hC, h.hA, h.hQ, h.hO, h.hNT, h.hST, h.hR, h.hPfin, h.hring, h.hD, h.hD72, h.hAc, h.hQc, h.hCc, h.hcor, h.hPl, h.hOl, h.hNTl, h.hSTl, h.hncs, h.hncor, h.hnf, h.hnpts, h.hocap, h.hrcap, h.hss, h.har, h.hrgb, h.hobb, h.hsbb, h.hdis, h.hr1010, h.hon, h.hos, h.hns, h.hstat⟩,
    hcore := fun j M hj h4 hq hpre D hDl hDc =>
      (coreRes_spec M D Y.sb Y.ob (Y.a j) (Y.core_exists h j M hj h4 hq hpre D hDl hDc)).1 }


set_option maxHeartbeats 4000000 in
/-- **End to end, `tobj_tess_faces_f`**: with the real polygon core, a 0 return means every
face's triangles/count/status are written per `FacesOK`, and every polygon (`posok`) face
produced a valid tessellation; otherwise it returns −1. -/
theorem faces_capstone (Y : FCtx) (h : Y.CapHyp) (CNT : Block) (hCN : Y.m0 Y.cntb = some CNT)
    (hCNl : 8 ≤ CNT.length) (hcd : Y.cntb ≠ Y.pb ∧ Y.cntb ≠ Y.cb ∧ Y.cntb ≠ Y.ab ∧ Y.cntb ≠ Y.qb) :
    ∃ K s' r, (∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] Y.args, Y.m0, false⟩
        Gen.tobj_tess_faces_f.body = .ok (.ret (some (.int ⟨32, true⟩ r)), s')) ∧
      (r = 0 → ∃ rs, rs.length = Y.nf ∧ Y.withCore.FacesOK rs ∧ Obj.C.Shape Y.m0 s'.mem ∧
        Y.withCore.Inputs s'.mem ∧
        s'.mem Y.outb = some (spliceB Y.O0 (outW rs)) ∧ s'.mem Y.ntb = some (spliceB Y.NT0 (ntW rs 0)) ∧
        s'.mem Y.stb = some (spliceB Y.ST0 (stW rs 0)) ∧
        s'.mem Y.cntb = some (splice CNT 0 (encodeLE 8 (kOf rs))) ∧
        ∀ j (hj : j < rs.length), 4 ≤ Y.a j → Y.q j ≠ 0 → ∃ F ts,
          rs[j].ws = [(kOf (rs.take j) * 4, F.take (12 * rs[j].ntri))] ∧ OutCells F 0 ts ∧ TessValid (Y.a j) ts) ∧
      (r ≠ 0 → r = 4294967295) := by
  obtain ⟨K, s', r, hex, hok, herr⟩ := (Y.withCore).faces_run (Y.hyp_withCore h) CNT hCN hCNl hcd
  refine ⟨K, s', r, hex, fun hr0 => ?_, herr⟩
  obtain ⟨rs, hlen, hfok, hsh, hin, ho, hn, hs, hc⟩ := hok hr0
  refine ⟨rs, hlen, hfok, hsh, hin, ho, hn, hs, hc, fun j hj h4' hq => ?_⟩
  have hjn : j < Y.nf := hlen ▸ hj
  rcases hfok j hj with ⟨h3, -⟩ | ⟨-, hq0, -⟩ | ⟨h4, -, M, D, F, hpre, hDl, hDc, -, hFm, hr⟩
  · exact absurd h3 (by show ¬ Y.a j = 3; omega)
  · exact absurd hq0 hq
  · obtain ⟨-, h5'⟩ := coreRes_spec M D Y.sb Y.ob (Y.a j) (Y.core_exists h j M hjn h4 hq hpre D hDl hDc)
    obtain ⟨ts, out, hout, hcells, htv⟩ := h5'
    have e : out = F := by
      have : (coreRes M D Y.sb Y.ob (Y.a j)).2.mem Y.ob = some F := hFm
      rw [hout] at this; exact Option.some.inj this
    subst e
    refine ⟨out, ts, ?_, hcells, htv⟩
    rw [hr]

end FCtx
end Obj.Core
