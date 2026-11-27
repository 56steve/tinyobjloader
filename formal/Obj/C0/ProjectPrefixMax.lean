import Obj.C0.ProjectPrefix
import Obj.C0.CoordMaxLoop

set_option linter.unusedSimpArgs false

/-!
# Projection prefix plus coordinate-max call
-/
namespace Obj.C0

open Obj.C0.Gen

def projectPrefixMax : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .field 6 0 0,
      .load 7 (.f32) 6,
      .fcast 8 .f64 7,
      .field 9 0 4,
      .load 10 (.f32) 9,
      .fcast 11 .f64 10,
      .field 12 0 8,
      .load 13 (.f32) 12,
      .fcast 14 .f64 13,
      .const 15 (.f64 0),
      .call (some 16) 12 #[0, 1],
      .ret none
    ]
  ]

theorem project_prefix_max_refines
    (s : State) (pb po n : Nat) (P : Block) (FO : FloatOrder)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn32 : n < 2 ^ 32)
    (hP : s.mem pb = some P)
    (hlen : po + 12 ≤ P.length)
    (hlenCM : po + 4 * scanLimit n ≤ P.length)
    (hro : s.ro = false) :
    ∃ sF, BlockRunsCall prog s projectPrefixMax 0 (.ret none) sF ∧
      sF.locals 8 = some (.f64 (pf64 P po 0)) ∧
      sF.locals 11 = some (.f64 (pf64 P po 4)) ∧
      sF.locals 14 = some (.f64 (pf64 P po 8)) ∧
      sF.locals 15 = some (.f64 0) ∧
      sF.locals 16 = some (.f64 (cmMax P po (scanLimit n))) ∧
      sF.mem = s.mem := by
  let s1 : State := { s with locals := s.locals.upd 6 (.ptr pb po) }
  let s2 : State := { s1 with locals := s1.locals.upd 7 (.f32 (pf32 P po 0)) }
  let s3 : State := { s2 with locals := s2.locals.upd 8 (.f64 (pf64 P po 0)) }
  let s4 : State := { s3 with locals := s3.locals.upd 9 (.ptr pb (po + 4)) }
  let s5 : State := { s4 with locals := s4.locals.upd 10 (.f32 (pf32 P po 4)) }
  let s6 : State := { s5 with locals := s5.locals.upd 11 (.f64 (pf64 P po 4)) }
  let s7 : State := { s6 with locals := s6.locals.upd 12 (.ptr pb (po + 8)) }
  let s8 : State := { s7 with locals := s7.locals.upd 13 (.f32 (pf32 P po 8)) }
  let s9 : State := { s8 with locals := s8.locals.upd 14 (.f64 (pf64 P po 8)) }
  let s10 : State := { s9 with locals := s9.locals.upd 15 (.f64 0) }
  let s11 : State := { s10 with locals := s10.locals.upd 16 (.f64 (cmMax P po (scanLimit n))) }
  have hb0 : po + 0 + 4 ≤ P.length := by omega
  have hb4 : po + 4 + 4 ≤ P.length := by omega
  have hb8 : po + 8 + 4 ≤ P.length := by omega
  have hf1 : StepF prog s (.field 6 0 0) .normal s1 := by
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb po)
    · exact h0
    · simp [Memory.ptrAddN, hP, hlen]; omega
  have hl1 : StepF prog s1 (.load 7 .f32 6) .normal s2 := by
    apply StepF.load (pv := .ptr pb po) (v := .f32 (pf32 P po 0))
    · simp [s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s1, hP, hb0]
  have hc1 : StepF prog s2 (.fcast 8 .f64 7) .normal s3 := by
    apply StepF.fcast (va := .f32 (pf32 P po 0)) (v := .f64 (pf64 P po 0))
    · simp [s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf2 : StepF prog s3 (.field 9 0 4) .normal s4 := by
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 4))
    · simpa [s3, s2, s1, Locals.upd] using h0
    · simp [s3, s2, s1, Memory.ptrAddN, hP, hlen]; omega
  have hl2 : StepF prog s4 (.load 10 .f32 9) .normal s5 := by
    apply StepF.load (pv := .ptr pb (po + 4)) (v := .f32 (pf32 P po 4))
    · simp [s4, s3, s2, s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s4, s3, s2, s1, hP, hb4]
  have hc2 : StepF prog s5 (.fcast 11 .f64 10) .normal s6 := by
    apply StepF.fcast (va := .f32 (pf32 P po 4)) (v := .f64 (pf64 P po 4))
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hf3 : StepF prog s6 (.field 12 0 8) .normal s7 := by
    apply StepF.field (pv := .ptr pb po) (p' := .ptr pb (po + 8))
    · simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using h0
    · simp [s6, s5, s4, s3, s2, s1, Memory.ptrAddN, hP, hlen]; omega
  have hl3 : StepF prog s7 (.load 13 .f32 12) .normal s8 := by
    apply StepF.load (pv := .ptr pb (po + 8)) (v := .f32 (pf32 P po 8))
    · simp [s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.load, readBytes, pf32, s7, s6, s5, s4, s3, s2, s1, hP, hb8]
  have hc3 : StepF prog s8 (.fcast 14 .f64 13) .normal s9 := by
    apply StepF.fcast (va := .f32 (pf32 P po 8)) (v := .f64 (pf64 P po 8))
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalFCast, pf64]
  have hcm : StepF prog s9 (.const 15 (.f64 0)) .normal s10 := StepF.const
  have hcall : StepCall prog s10 (.call (some 16) 12 #[0, 1]) .normal s11 := by
    have h0' : s10.locals 0 = some (.ptr pb po) := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h0]
    have h1' : s10.locals 1 = some (.int IntTy.u32 n) := by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, h1]
    have hargs : readArgs s10.locals #[0, 1] =
        some #[.ptr pb po, .int IntTy.u32 n] := readArgs_pair h0' h1' 
    simpa [s11] using
      tobj_tess_coordmax_call_summary s10 16 0 1 pb po n P FO hargs hn32
        (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hP])
        hlenCM (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hro])
  have hret : StepCall prog s11 (.ret none) (.ret none) s11 :=
    StepCall.lift StepF.retNone
  have hrun : RunsCall prog s (projectPrefixMax.block 0) (.ret none) s11 := by
    simp only [projectPrefixMax]
    exact RunsCall.step (StepCall.lift hf1) (RunsCall.step (StepCall.lift hl1)
      (RunsCall.step (StepCall.lift hc1) (RunsCall.step (StepCall.lift hf2)
      (RunsCall.step (StepCall.lift hl2) (RunsCall.step (StepCall.lift hc2)
      (RunsCall.step (StepCall.lift hf3) (RunsCall.step (StepCall.lift hl3)
      (RunsCall.step (StepCall.lift hc3) (RunsCall.step (StepCall.lift hcm)
      (RunsCall.step hcall (RunsCall.stop hret (by simp))))))))))))
  refine ⟨s11, BlockRunsCall.ret hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]

end Obj.C0
