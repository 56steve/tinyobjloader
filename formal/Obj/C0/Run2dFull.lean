import Obj.C0.Run2dDispatch
import Obj.C0.EarLoopCore

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-! End-to-end run2d refinement over one canonical program. -/

def fid_earTop : Nat := prog.size + 1
def fid_fanTop : Nat := earCoreProg.size
def fid_run2dTop : Nat := earCoreProg.size + 1

def run2dTopFunc : Func where
  params := #[0, 1, 2, 31, 32, 12, 15]
  entry := 0
  blocks := #[
    [.bin 20 .band (some IntTy.u32) 31 32,
     .const 33 (.int IntTy.u32 0),
     .bin 21 .ne (some IntTy.u32) 20 33,
     .branch 21 1 2].toArray,
    [.call none fid_fanTop #[0, 1, 2], .ret none].toArray,
    [.call none fid_earTop #[12, 15], .ret none].toArray
  ]

def run2dFullProg : Prog := earCoreProg ++ #[fanLoop, run2dTopFunc]

theorem run2d_refines
    (s : State) (ob oo kb ko : Nat) (O K : Block) (n flags mask : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n))
    (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h15 : s.locals 15 = some (.int IntTy.u32 0))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1)
    (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2)
    (hb0 : ∀ j ≤ n, oo + emitI (j + 1) * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n, oo + emitI1 (j + 1) * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n, oo + emitI2 (j + 1) * 4 + 4 ≤ O.length)
    (hn3 : 3 ≤ n) (hn32 : n < 2 ^ 32)
    (hne : ob ≠ kb) (hro : s.ro = false) :
    ∃ sF b, BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none) sF ∧
      (b = 1 → sF.mem ob = some (fanFold O oo (n - 2)) ∧
               sF.mem kb = some (kFold K ko (n - 2))) ∧
      (b = 2 → sF.mem ob ≠ none ∧ sF.mem kb ≠ none) ∧ (b = 1 ∨ b = 2) ∧
      (b = 2 → (n - 3) + 1 = n - 2) := by
  let v := Nat.land flags mask
  by_cases hv0 : v = 0
  · -- dispatch to label 2
    let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 0) }
    have hband : StepCall run2dFullProg s (.bin 20 .band (some IntTy.u32) 31 32) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 0)
      · simpa [u1, Locals.upd] using h31
      · simpa [u1, Locals.upd] using h32
      · simpa [v, hv0, Memory.evalBin, IntTy.u32]
    let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
    have hc0 : StepCall run2dFullProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
      StepCall.lift StepF.const
    let u3 := { u2 with locals := u2.locals.upd 21 (.int IntTy.i32 0) }
    have hne' : StepCall run2dFullProg u2 (.bin 21 .ne (some IntTy.u32) 20 33) .normal u3 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 0) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 0)
      · rfl
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal]
    have hbr : StepCall run2dFullProg u3 (.branch 21 1 2) (.jump 2) u3 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 0) (b := false)
      · rfl
      · simp [Memory.truthy]
    have hdis : RunsCall run2dFullProg s (run2dTopFunc.block 0) (.jump 2) u3 :=
      RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
        (RunsCall.stop (rest := []) hbr (by simp))))
    -- ear branch: build a frame for earCoreFunc
    let vs : Array Val := #[.int IntTy.u32 n, .int IntTy.u32 0]
    have hfe : run2dFullProg.getFunc fid_earTop = some earCoreFunc := by
      simp [run2dFullProg, earCoreProg, Prog.getFunc, fid_earTop]
    have hargs : readArgs u3.locals #[12, 15] = some vs := by
      simp [vs, readArgs, h12, h15, u3, u2, u1, Locals.upd]
    let frame : State := ⟨frameLocals earCoreFunc.params vs, u3.mem, u3.ro⟩
    have hfr12 : frame.locals 12 = some (.int IntTy.u32 n) := by
      simp [frame, vs, earCoreFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr15 : frame.locals 15 = some (.int IntTy.u32 0) := by
      simp [frame, vs, earCoreFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    obtain ⟨sEframe, hEarFrame, h12E, hmemE, hroE⟩ :=
      ear_core_loop (n - 3) frame n 0 (by omega) hfr12 hfr15 hn32
        (by simpa [frame, u3, u2, u1] using hro)
    have hbody : BlockRunsCall run2dFullProg frame earCoreFunc 0 (.ret none) sEframe := by
      change BlockRunsCall (earCoreProg ++ #[fanLoop, run2dTopFunc]) frame earCoreFunc 0 (.ret none) sEframe
      exact blockRunsCall_weaken_append (p := earCoreProg) (q := #[fanLoop, run2dTopFunc]) hEarFrame
    have hcall : StepCall run2dFullProg u3 (.call none fid_earTop #[12, 15]) .normal
        { u3 with mem := sEframe.mem } := by
      exact StepCall.callNone (p := run2dFullProg) (f := fid_earTop)
        (args := #[12, 15]) (vs := vs) (fn := earCoreFunc) (v := none)
        (s' := sEframe) hargs hfe rfl hbody
    have hret : StepCall run2dFullProg { u3 with mem := sEframe.mem } (.ret none) (.ret none)
        { u3 with mem := sEframe.mem } := StepCall.lift StepF.retNone
    have hrun : BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none)
        { u3 with mem := sEframe.mem } := by
      unfold run2dTopFunc
      exact BlockRunsCall.jump hdis
        (BlockRunsCall.ret (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp))))
    refine ⟨{ u3 with mem := sEframe.mem }, 2, hrun, ?_, ?_, Or.inr rfl, ?_⟩
    · intro hb; omega
    · intro hb; exact ⟨by simp [hmemE, frame, u3, u2, u1, hO],
        by simp [hmemE, frame, u3, u2, u1, hK]⟩
    · intro hb; exact ear_triangle_count n (by omega)
  · -- dispatch to label 1
    let u1 := { s with locals := s.locals.upd 20 (.int IntTy.u32 v) }
    have hband : StepCall run2dFullProg s (.bin 20 .band (some IntTy.u32) 31 32) .normal u1 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 mask) (v := .int IntTy.u32 v)
      · simpa [u1, Locals.upd] using h31
      · simpa [u1, Locals.upd] using h32
      · simpa [v, Memory.evalBin, IntTy.u32]
    let u2 := { u1 with locals := u1.locals.upd 33 (.int IntTy.u32 0) }
    have hc0 : StepCall run2dFullProg u1 (.const 33 (.int IntTy.u32 0)) .normal u2 :=
      StepCall.lift StepF.const
    let u3 := { u2 with locals := u2.locals.upd 21 (.int IntTy.i32 1) }
    have hne' : StepCall run2dFullProg u2 (.bin 21 .ne (some IntTy.u32) 20 33) .normal u3 := by
      apply StepCall.lift
      apply StepF.bin (va := .int IntTy.u32 v) (vb := .int IntTy.u32 0) (v := .int IntTy.i32 1)
      · rfl
      · rfl
      · simp [Memory.evalBin, IntTy.u32, Memory.boolVal, hv0]
    have hbr : StepCall run2dFullProg u3 (.branch 21 1 2) (.jump 1) u3 := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.i32 1) (b := true)
      · rfl
      · simp [Memory.truthy]
    have hdis : RunsCall run2dFullProg s (run2dTopFunc.block 0) (.jump 1) u3 :=
      RunsCall.step hband (RunsCall.step hc0 (RunsCall.step hne'
        (RunsCall.stop (rest := []) hbr (by simp))))
    let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n]
    have hff : run2dFullProg.getFunc fid_fanTop = some fanLoop := by
      simp [run2dFullProg, Prog.getFunc, fid_fanTop]
    have hargs : readArgs u3.locals #[0, 1, 2] = some vs := by
      simp [vs, readArgs, h0, h1, h2, u3, u2, u1, Locals.upd]
    let frame : State := ⟨frameLocals fanLoop.params vs, u3.mem, u3.ro⟩
    have hfr0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hfr2 : frame.locals 2 = some (.int IntTy.u32 n) := by simp [frame, vs, fanLoop, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
    obtain ⟨sFframe, hFanFrame, hOF, hKF, _⟩ :=
      fan_loop_refines frame ob oo kb ko n O K hfr0 hfr1 hfr2
        (by simpa [frame, u3, u2, u1] using hO) (by simpa [frame, u3, u2, u1] using hK)
        hcnt hbk hkn
        (by intro j hj; simpa [frame] using hb0 j hj)
        (by intro j hj; simpa [frame] using hb1 j hj)
        (by intro j hj; simpa [frame] using hb2 j hj)
        hn3 hn32 (by simp [frame, hne]) (by simpa [frame, u3, u2, u1] using hro)
    have hbody : BlockRunsCall run2dFullProg frame fanLoop 0 (.ret none) sFframe := by
      change BlockRunsCall (fanStepProg ++ #[earCoreFunc, fanLoop, run2dTopFunc]) frame fanLoop 0 (.ret none) sFframe
      exact blockRunsCall_weaken_append (p := fanStepProg) (q := #[earCoreFunc, fanLoop, run2dTopFunc]) hFanFrame
    have hcall : StepCall run2dFullProg u3 (.call none fid_fanTop #[0, 1, 2]) .normal
        { u3 with mem := sFframe.mem } := by
      exact StepCall.callNone (p := run2dFullProg) (f := fid_fanTop)
        (args := #[0, 1, 2]) (vs := vs) (fn := fanLoop) (v := none)
        (s' := sFframe) hargs hff rfl hbody
    have hret : StepCall run2dFullProg { u3 with mem := sFframe.mem } (.ret none) (.ret none)
        { u3 with mem := sFframe.mem } := StepCall.lift StepF.retNone
    have hrun : BlockRunsCall run2dFullProg s run2dTopFunc 0 (.ret none)
        { u3 with mem := sFframe.mem } := by
      unfold run2dTopFunc
      exact BlockRunsCall.jump hdis
        (BlockRunsCall.ret (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp))))
    refine ⟨{ u3 with mem := sFframe.mem }, 1, hrun, ?_, ?_, Or.inl rfl, ?_⟩
    · intro hb
      exact ⟨by simpa using hOF, by simpa using hKF⟩
    · intro hb; omega
    · intro hb; omega

/-! Ear-branch triangle count: the folded loop performs `n - 3` clips and the
finish block emits one survivor triangle, so the general branch emits `n - 2`
triangles, matching the fan branch's postcondition. -/

theorem run2d_ear_branch_triangles (n : Nat) (hn : 3 ≤ n) :
    Ear.clipCount (fun _ => true) ⟨#[], #[], #[], n, 0, 0, 0, 0⟩ (n - 3) + 1 = n - 2 := by
  rw [Ear.clipCount_eq]
  · exact ear_triangle_count n hn
  · intro _; rfl

end Obj.C0
