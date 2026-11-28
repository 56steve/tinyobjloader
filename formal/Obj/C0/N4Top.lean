import Obj.C0.DiagTie
import Obj.C0.N4Bridge

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Full n==4: compute decisions from memory and call the bridge

Registers: 10..17 = 8 p2d f64 values, 40..51 = 12 point f64 values,
30 = eps. Results: d02 (64), d13 (65), tie (66).
-/

def fid_orient_top : Nat := n4BridgeProg.size
def fid_bridge_top : Nat := n4BridgeProg.size + 1

def n4TopFunc : Func where
  params := #[0, 1, 2]
  entry := 0
  blocks := #[
    [.call (some 60) fid_orient_top #[10, 11, 12, 13, 14, 15],
     .call (some 61) fid_orient_top #[10, 11, 14, 15, 16, 17],
     .call (some 62) fid_orient_top #[12, 13, 14, 15, 16, 17],
     .call (some 63) fid_orient_top #[12, 13, 16, 17, 10, 11],
     .mov 70 60, .mov 71 61, .mov 72 30,
     .call (some 64) fid_d02 #[70, 71, 72],
     .mov 70 62, .mov 71 63,
     .call (some 65) fid_d02 #[70, 71, 72],
     .call (some 66) fid_diagTie #[40,41,42,43,44,45,46,47,48,49,50,51],
     .call none fid_bridge_top #[0, 1, 2, 64, 65, 66],
     .ret none].toArray
  ]

def n4TopProg : Prog := n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc]

theorem orient2d_top_summary (s : State) (dst : Reg)
    (r0 r1 r2 r3 r4 r5 : Reg) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals r0 = some (.f64 a0)) (h1 : s.locals r1 = some (.f64 a1))
    (h2 : s.locals r2 = some (.f64 b0)) (h3 : s.locals r3 = some (.f64 b1))
    (h4 : s.locals r4 = some (.f64 c0)) (h5 : s.locals r5 = some (.f64 c1)) :
    StepCall n4TopProg s
      (.call (some dst) fid_orient_top #[r0, r1, r2, r3, r4, r5]) .normal
      { s with locals := s.locals.upd dst (.f64 (orient2d a0 a1 b0 b1 c0 c1)) } := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sF, hrun, hmem⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hrun2 : BlockRunsCall n4TopProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF := by
    change BlockRunsCall (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc]) frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sF
    exact blockRunsCall_weaken_append (p := n4BridgeProg) (q := #[orient2dFunc, n4BridgeFunc])
      (blockRunsCall_weaken_append (p := n4SplitProg) (q := #[n4Func, n4BridgeFunc])
        (blockRunsCall_weaken_append (p := d02Prog) (q := #[n4SplitFunc])
          (blockRunsCall_weaken_append (p := n4DecisionProg) (q := #[d02Func])
            (blockRunsCall_weaken_append (p := gtProg) (q := #[combineFunc])
              (blockRunsCall_weaken_append (p := prog) (q := #[gtFunc]) hrun)))))
  have hf : n4TopProg.getFunc fid_orient_top = some orient2dFunc := by
    change (n4BridgeProg ++ #[orient2dFunc, n4BridgeFunc])[n4BridgeProg.size]? = some orient2dFunc
    simp
  have hstep := StepCall.callSome (p := n4TopProg) (dst := dst) (f := fid_orient_top)
    (args := #[r0, r1, r2, r3, r4, r5]) (vs := vs) (fn := orient2dFunc)
    (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sF)
    (by simp [readArgs, vs, h0, h1, h2, h3, h4, h5]) hf rfl hrun2
  simpa [frame, hmem] using hstep

theorem n4_top_orients_refines
    (s : State) (q0 q1 q2 q3 q4 q5 q6 q7 : Nat)
    (h10 : s.locals 10 = some (.f64 q0)) (h11 : s.locals 11 = some (.f64 q1))
    (h12 : s.locals 12 = some (.f64 q2)) (h13 : s.locals 13 = some (.f64 q3))
    (h14 : s.locals 14 = some (.f64 q4)) (h15 : s.locals 15 = some (.f64 q5))
    (h16 : s.locals 16 = some (.f64 q6)) (h17 : s.locals 17 = some (.f64 q7)) :
    ∃ sF, RunsCall n4TopProg s
      [.call (some 60) fid_orient_top #[10, 11, 12, 13, 14, 15],
       .call (some 61) fid_orient_top #[10, 11, 14, 15, 16, 17],
       .call (some 62) fid_orient_top #[12, 13, 14, 15, 16, 17],
       .call (some 63) fid_orient_top #[12, 13, 16, 17, 10, 11]] .normal sF ∧
      sF.locals 60 = some (.f64 (orient2d q0 q1 q2 q3 q4 q5)) ∧
      sF.locals 61 = some (.f64 (orient2d q0 q1 q4 q5 q6 q7)) ∧
      sF.locals 62 = some (.f64 (orient2d q2 q3 q4 q5 q6 q7)) ∧
      sF.locals 63 = some (.f64 (orient2d q2 q3 q6 q7 q0 q1)) ∧
      sF.mem = s.mem := by
  let u1 := { s with locals := s.locals.upd 60 (.f64 (orient2d q0 q1 q2 q3 q4 q5)) }
  have h1 : StepCall n4TopProg s (.call (some 60) fid_orient_top #[10,11,12,13,14,15]) .normal u1 := by
    simpa [u1] using orient2d_top_summary s 60 10 11 12 13 14 15 q0 q1 q2 q3 q4 q5 h10 h11 h12 h13 h14 h15
  let u2 := { u1 with locals := u1.locals.upd 61 (.f64 (orient2d q0 q1 q4 q5 q6 q7)) }
  have h2 : StepCall n4TopProg u1 (.call (some 61) fid_orient_top #[10,11,14,15,16,17]) .normal u2 := by
    simpa [u2, u1, Locals.upd] using orient2d_top_summary u1 61 10 11 14 15 16 17
      q0 q1 q4 q5 q6 q7
      (by simpa [u1, Locals.upd] using h10) (by simpa [u1, Locals.upd] using h11)
      (by simpa [u1, Locals.upd] using h14) (by simpa [u1, Locals.upd] using h15)
      (by simpa [u1, Locals.upd] using h16) (by simpa [u1, Locals.upd] using h17)
  let u3 := { u2 with locals := u2.locals.upd 62 (.f64 (orient2d q2 q3 q4 q5 q6 q7)) }
  have h3 : StepCall n4TopProg u2 (.call (some 62) fid_orient_top #[12,13,14,15,16,17]) .normal u3 := by
    simpa [u3, u2, Locals.upd] using orient2d_top_summary u2 62 12 13 14 15 16 17
      q2 q3 q4 q5 q6 q7
      (by simpa [u2, u1, Locals.upd] using h12) (by simpa [u2, u1, Locals.upd] using h13)
      (by simpa [u2, u1, Locals.upd] using h14) (by simpa [u2, u1, Locals.upd] using h15)
      (by simpa [u2, u1, Locals.upd] using h16) (by simpa [u2, u1, Locals.upd] using h17)
  let u4 := { u3 with locals := u3.locals.upd 63 (.f64 (orient2d q2 q3 q6 q7 q0 q1)) }
  have h4 : StepCall n4TopProg u3 (.call (some 63) fid_orient_top #[12,13,16,17,10,11]) .normal u4 := by
    simpa [u4, u3, Locals.upd] using orient2d_top_summary u3 63 12 13 16 17 10 11
      q2 q3 q6 q7 q0 q1
      (by simpa [u3, u2, u1, Locals.upd] using h12) (by simpa [u3, u2, u1, Locals.upd] using h13)
      (by simpa [u3, u2, u1, Locals.upd] using h16) (by simpa [u3, u2, u1, Locals.upd] using h17)
      (by simpa [u3, u2, u1, Locals.upd] using h10) (by simpa [u3, u2, u1, Locals.upd] using h11)
  refine ⟨u4, (RunsCall.step h1 <| RunsCall.step h2 <|
    RunsCall.step h3 <| RunsCall.step h4 RunsCall.nil), ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [u4, u3, u2, u1]

end Obj.C0
