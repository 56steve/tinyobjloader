import Obj.C0.EarDecisionTail

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! The f64 comparison prefix of the decision block: dabs, wind*raw, and the
two comparisons, producing the bits consumed by `ear_decision_tail`. -/

def earCompareInstrs : List Instr :=
  [.call (some 70) 9 #[65],
   .fbin 71 .mul .f64 66 65,
   .fbin 72 .le .f64 70 67,
   .fbin 73 .gt .f64 71 67]

theorem ear_compare_step (s : State) (raw wind eps deg convex : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hro : s.ro = false) :
    ∃ sC, RunsCall earMemLoopProg s earCompareInstrs .normal sC ∧
      sC.locals 72 = some (.int IntTy.i32 deg) ∧
      sC.locals 73 = some (.int IntTy.i32 convex) ∧
      sC.mem = s.mem ∧ sC.ro = s.ro ∧
      (∀ r, r ≠ 70 → r ≠ 71 → r ≠ 72 → r ≠ 73 → sC.locals r = s.locals r) := by
  let u1 := { s with locals := s.locals.upd 70 (.f64 (dabsM raw)) }
  have hDabs0 : StepCall prog s (.call (some 70) 9 #[65]) .normal u1 := by
    simpa [u1] using tobj_dabs_call_summary s 70 65 raw h65 hro
  have hDabs : StepCall earMemLoopProg s (.call (some 70) 9 #[65]) .normal u1 := by
    change StepCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc])
      s (.call (some 70) 9 #[65]) .normal u1
    exact stepCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]) hDabs0
  let u2 := { u1 with locals := u1.locals.upd 71 (.f64 (fmulBits wind raw)) }
  have hmul : StepCall earMemLoopProg u1 (.fbin 71 .mul .f64 66 65) .normal u2 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 wind) (vb := .f64 raw) (v := .f64 (fmulBits wind raw))
    · simpa [u2, u1, Locals.upd] using h66
    · simpa [u2, u1, Locals.upd] using h65
    · simp [Memory.evalFBin, fmulBits]
  let u3 := { u2 with locals := u2.locals.upd 72 (.int IntTy.i32 deg) }
  have hle : StepCall earMemLoopProg u2 (.fbin 72 .le .f64 70 67) .normal u3 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (dabsM raw)) (vb := .f64 eps) (v := .int IntTy.i32 deg)
    · simp [u3, u2, u1, Locals.upd]
    · simpa [u3, u2, u1, Locals.upd] using h67
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fle, hdeg]
      rfl
  let u4 := { u3 with locals := u3.locals.upd 73 (.int IntTy.i32 convex) }
  have hgt : StepCall earMemLoopProg u3 (.fbin 73 .gt .f64 71 67) .normal u4 := by
    apply StepCall.lift
    apply StepF.fbin (va := .f64 (fmulBits wind raw)) (vb := .f64 eps) (v := .int IntTy.i32 convex)
    · simp [u4, u3, u2, Locals.upd]
    · simpa [u4, u3, u2, u1, Locals.upd] using h67
    · simp [Memory.evalFBin, Memory.fcmp, Memory.boolVal, fgt', hconv]
      rfl
  refine ⟨u4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [earCompareInstrs]
    exact RunsCall.step hDabs (RunsCall.step hmul
      (RunsCall.step hle (RunsCall.step hgt RunsCall.nil)))
  · rfl
  · rfl
  · rfl
  · rfl
  · intro r h70 h71 h72 h73
    simp [u4, u3, u2, u1, Locals.upd, h70, h71, h72, h73]



theorem ear_mem_decision_general (s : State)
    (raw wind eps blocked deg convex clip : Nat)
    (h65 : s.locals 65 = some (.f64 raw))
    (h66 : s.locals 66 = some (.f64 wind))
    (h67 : s.locals 67 = some (.f64 eps))
    (h68 : s.locals 68 = some (.int IntTy.i32 blocked))
    (hblocked : blocked = 0 ∨ blocked = 1)
    (hdeg : deg = if fle (dabsM raw) eps then 1 else 0)
    (hconv : convex = if fgt' (fmulBits wind raw) eps then 1 else 0)
    (hclip : clip = Nat.lor deg (Nat.land convex (1 - blocked)))
    (hro : s.ro = false) :
    (clip = 1 → ∃ sD, RunsCall earMemLoopProg s
      (earCompareInstrs ++ earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4])
      (.jump 3) sD ∧ sD.locals 38 = some (.int IntTy.i32 clip)) ∧
    (clip = 0 → ∃ sD, RunsCall earMemLoopProg s
      (earCompareInstrs ++ earDecisionTailInstrs ++ [.mov 38 77, .branch 38 3 4])
      (.jump 4) sD ∧ sD.locals 38 = some (.int IntTy.i32 clip)) := by
  obtain ⟨sC, hC, h72, h73, hmemC, hroC, hlocC⟩ :=
    ear_compare_step s raw wind eps deg convex h65 h66 h67 hdeg hconv hro
  have h68C : sC.locals 68 = some (.int IntTy.i32 blocked) := by
    simpa [hlocC 68 (by decide) (by decide) (by decide) (by decide)] using h68
  have hres := ear_decision_tail sC deg convex blocked clip h72 h73 h68C hblocked hclip
  constructor
  · intro hc1
    obtain ⟨sD, hD, hv⟩ := hres.1 hc1
    exact ⟨sD, RunsCall.append_normal hC hD, hv⟩
  · intro hc0
    obtain ⟨sD, hD, hv⟩ := hres.2 hc0
    exact ⟨sD, RunsCall.append_normal hC hD, hv⟩

end Obj.C0
