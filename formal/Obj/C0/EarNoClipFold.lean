import Obj.C0.EarMemLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! One executed no-clip iteration: guard block, geometry block, no-clip
decision, then the no-clip body. The resulting state has `cur` advanced to the
stored next vertex, the following vertex loaded from `N`, and the guard
incremented, ready to re-enter the loop. -/

theorem ear_mem_iter_noclip (n : Nat) (s : State)
    (ob oo kb ko nb no pb po p2b p2o : Nat) (O K N P P2 : Block)
    (prev cur next d rem g raw wind eps blocked deg convex clip : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo)) (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no)) (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (h60 : s.locals 60 = some (.int IntTy.u32 0))
    (h61 : s.locals 61 = some (.int IntTy.u32 0))
    (h62 : s.locals 62 = some (.int IntTy.u32 g))
    (h63 : s.locals 63 = some (.int IntTy.u32 0))
    (h66 : s.locals 66 = some (.f64 wind)) (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (h81 : s.locals 81 = some (.ptr p2b p2o))
    (hN : s.mem nb = some N) (hP2 : s.mem p2b = some P2)
    (hcellNext : Cell N (no + next * 4) 4 d)
    (hp2idx : ∀ j ≤ n, p2o + j * 8 + 12 ≤ P2.length)
    (hprev : prev ≤ n) (hcur : cur ≤ n) (hnext : next ≤ n)
    (hgt : 3 < rem) (hg32 : g + 1 < 2 ^ 32)
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclipEq : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hclip0 : clip = 0)
    (hrawEq : raw = earRaw P2 p2o prev cur next)
    (hro : s.ro = false) :
    ∃ sD sGeo sD' sF,
      RunsCall earMemLoopProg s (earMemLoopFunc.block 0) (.jump 5) sD ∧
      RunsCall earMemLoopProg sD (earMemLoopFunc.block 5) (.jump 1) sGeo ∧
      RunsCall earMemLoopProg sGeo (earMemLoopFunc.block 1) (.jump 4) sD' ∧
      RunsCall earMemLoopProg sD' (earMemLoopFunc.block 4) (.jump 0) sF ∧
      sF.locals 21 = some (.int IntTy.u32 next) ∧
      sF.locals 15 = some (.int IntTy.u32 next) ∧
      sF.locals 22 = some (.int IntTy.u32 d) ∧
      sF.locals 62 = some (.int IntTy.u32 (g + 1)) ∧
      sF.locals 12 = some (.int IntTy.u32 rem) ∧
      sF.mem nb = some N ∧ sF.mem p2b = some P2 ∧ sF.ro = s.ro := by
  obtain ⟨sD, hG, _, _, _, _, hlocG, hmD, hroD⟩ :=
    ear_mem_guard_continue_canon s rem 0 0 g 0 h12 hgt h60 h61 h62 h63
      (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) hro
  obtain ⟨sGeo, hGeo, h65Geo, _, _, _, _, hmemGeo, hroGeo, hlocGeo⟩ :=
    ear_geometry_step sD ob oo kb ko nb no pb po p2b p2o O K N P P2
      prev cur next
      (pf64d P2 p2o (prev * 8)) (pf64d P2 p2o (prev * 8 + 4))
      (pf64d P2 p2o (cur * 8)) (pf64d P2 p2o (cur * 8 + 4))
      (pf64d P2 p2o (next * 8)) (pf64d P2 p2o (next * 8 + 4)) raw
      (by rw [hlocG 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0) (by rw [hlocG 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h1)
      (by rw [hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h2) (by rw [hlocG 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3)
      (by rw [hlocG 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h20) (by rw [hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22) (by rw [hlocG 81 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h81)
      (by simpa [hmD] using hP2)
      (hp2idx prev hprev) (hp2idx cur hcur) (hp2idx next hnext)
      rfl rfl rfl rfl rfl rfl (by simpa [earRaw] using hrawEq)
      (by rw [hroD]; exact hro)
  obtain ⟨sD', hDisc, h38D, hlocD', hmemD', hroD'⟩ :=
    ear_mem_decision_step_noclip sGeo raw wind eps blocked deg convex clip
      h65Geo
      (by rw [hlocGeo 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 66 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h66)
      (by rw [hlocGeo 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 67 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h67)
      (by rw [hlocGeo 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 68 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h68)
      hblocked hdeg hconv hclipEq hclip0 (by rw [hroGeo, hroD]; exact hro)
  obtain ⟨sN, hBody, h21N, h15N, h22N, h62N, hmemN, hroN, hlocN⟩ :=
    ear_mem_no_clip_step sD' nb no N cur next d g
      (by simpa [hlocD' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h2)
      (by rw [hlocD' 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21)
      (by rw [hlocD' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22)
      (by simpa [hlocD' 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] using h62)
      (by simpa [hmemD', hmemGeo, hmD] using hN) hcellNext hg32
  refine ⟨sD, sGeo, sD', sN, hG, hGeo, hDisc, hBody, h21N, h15N, h22N, h62N, ?_, ?_, ?_, ?_⟩
  · rw [hlocN 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocD' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocGeo 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlocG 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h12
  · simpa [hmemN, hmemD', hmemGeo, hmD] using hN
  · simpa [hmemN, hmemD', hmemGeo, hmD] using hP2
  · simpa [hroN, hroD', hroGeo, hroD] using hro

end Obj.C0
