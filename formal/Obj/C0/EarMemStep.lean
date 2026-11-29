import Obj.C0.Orient2d
import Obj.C0.EarFlatDecision
import Obj.C0.SpliceLen
import Obj.C0.EarOneIter
import Obj.C0.EarFinish

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

/-!
# Memory-bearing ear loop body

One loop-body step calls the proved `earOneIterFunc` (emit + relink) and then
decrements `remaining` in the caller. This is the memory-bearing counterpart
of `earCoreFunc`'s remaining-only body.
-/

def fid_memIter : Nat := prog.size + 2

theorem fid_memIter_correct :
    earOneIterProg.getFunc fid_memIter = some earOneIterFunc := by
  simp [earOneIterProg, earClipStepProg, fid_memIter, Prog.getFunc]


def earMemLoopFunc : Func where
  params := #[0, 1, 2, 3, 12, 13, 14, 15, 20, 21, 22, 60, 61, 62, 63]
  entry := 0
  blocks := #[
    [.const 30 (.int IntTy.u32 1),
     .bin 31 .sub (some IntTy.u32) 30 60,
     .bin 32 .mul (some IntTy.u32) 62 31,
     .bin 33 .band (some IntTy.u32) 60 61,
     .bin 34 .add (some IntTy.u32) 63 30,
     .bin 35 .mul (some IntTy.u32) 34 33,
     .bin 36 .mul (some IntTy.u32) 63 31,
     .bin 37 .bor (some IntTy.u32) 35 36,
     .bin 39 .sub (some IntTy.u32) 30 61,
     .bin 38 .band (some IntTy.u32) 60 39,
     .mov 63 37,
     .const 50 (.int IntTy.u32 3),
     .bin 51 .gt (some IntTy.u32) 12 50,
     .branch 51 1 2].toArray,
    [.branch 38 3 4].toArray,
    [.mov 20 15,
     .index 30 2 20 4,
     .load 21 (.int IntTy.u32) 30,
     .index 31 2 21 4,
     .load 22 (.int IntTy.u32) 31,
     .call none 8 #[0, 1, 20, 21, 22],
     .ret none].toArray,
    [.call none fid_memIter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22],
     .const 64 (.int IntTy.u32 1),
     .bin 12 .sub (some IntTy.u32) 12 64,
     .jump 0].toArray,
    [.call none fid_memIter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22],
     .const 64 (.int IntTy.u32 1),
     .bin 12 .sub (some IntTy.u32) 12 64,
     .jump 0].toArray
  ]

def earMemLoopProg : Prog := earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]
def fid_earOrient2d : Nat := earOneIterProg.size + 1
def fid_earFlatDecisionCanon : Nat := earOneIterProg.size + 2

theorem fid_earFlatDecisionCanon_correct :
    earMemLoopProg.getFunc fid_earFlatDecisionCanon = some earFlatDecisionFunc := by
  simp [earMemLoopProg, fid_earFlatDecisionCanon, Prog.getFunc]

theorem fid_earOrient2d_correct :
    earMemLoopProg.getFunc fid_earOrient2d = some orient2dFunc := by
  simp [earMemLoopProg, fid_earOrient2d, Prog.getFunc]

theorem earMemLoopFunc_forced_body_eq :
    earMemLoopFunc.block 3 = earMemLoopFunc.block 4 := rfl

def earOFoldStep (O : Block) (oo k prev cur next : Nat) : Block :=
  let O1 := splice O (oo + emitI k * 4) (encodeLE 4 prev)
  let O2 := splice O1 (oo + emitI1 k * 4) (encodeLE 4 cur)
  splice O2 (oo + emitI2 k * 4) (encodeLE 4 next)

structure EarIterResult (s sf : State) (ob oo kb ko nb no pb po : Nat)
    (O K N P : Block) (rem k prev cur b c : Nat) : Prop where
  remLocal : sf.locals 12 = some (.int IntTy.u32 (rem - 1))
  progress : (rem - 1) < rem
  blocks : ∃ NF PF, sf.mem ob = some (earOFoldStep O oo k prev cur b) ∧
    sf.mem kb = some (splice K ko (encodeLE 4 (emitKN k))) ∧
    sf.mem nb = some NF ∧ sf.mem pb = some PF ∧
    ((sf.mem ob).getD ([] : Block)).length = O.length ∧
    ((sf.mem kb).getD ([] : Block)).length = K.length ∧
    ((sf.mem nb).getD ([] : Block)).length = N.length ∧
    ((sf.mem pb).getD ([] : Block)).length = P.length ∧
    Memory.load sf.mem (.int IntTy.u32) (.ptr kb ko) =
      .ok (.int IntTy.u32 (emitKN k)) ∧
    Cell NF (no + cur * 4) 4 b ∧ Cell NF (no + b * 4) 4 c
  pres : LocalPres sf s
  roSame : sf.ro = s.ro

theorem ear_mem_body_step
    (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur next d rem : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hnidx : no + prev * 4 + 4 ≤ N.length) (hcellCur : Cell N (no + cur * 4) 4 next)
    (hcellNext : Cell N (no + next * 4) 4 d)
    (hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4)
    (hposB : no + next * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + next * 4)
    (hpidx : po + next * 4 + 4 ≤ P.length)
    (hrem : 3 < rem) (hrem32 : rem < 2 ^ 32)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 4) (.jump 0) sF ∧
      EarIterResult s sF ob oo kb ko nb no pb po O K N P rem k prev cur next d := by
  -- call earOneIterFunc through a frame
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .ptr nb no, .ptr pb po,
    .int IntTy.u32 rem, .int IntTy.u32 0, .int IntTy.u32 0,
    .int IntTy.u32 prev, .int IntTy.u32 cur, .int IntTy.u32 next]
  have hf0 : earOneIterProg.getFunc fid_memIter = some earOneIterFunc := by
    simp [earOneIterProg, earClipStepProg, Prog.getFunc, fid_memIter]
  have hf : earMemLoopProg.getFunc fid_memIter = some earOneIterFunc := by
    exact getFunc_weaken_append (p := earOneIterProg) (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]) hf0
  have hargs : readArgs s.locals #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3, h12, h13, h14, h20, h21, h22]
  let frame : State := ⟨frameLocals earOneIterFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.ptr nb no) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.ptr pb po) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12 : frame.locals 12 = some (.int IntTy.u32 rem) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf20 : frame.locals 20 = some (.int IntTy.u32 prev) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf21 : frame.locals 21 = some (.int IntTy.u32 cur) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf22 : frame.locals 22 = some (.int IntTy.u32 next) := by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hOf, hKf, hNf, hPf, hLt⟩ :=
    ear_one_iter_refines frame ob oo kb ko nb no pb po O K N P k prev cur next rem
      hf0 hf1 hf2 hf3 hf12 (by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
      (by simp [frame, vs, earOneIterFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go])
      hf20 hf21 hf22
      (by simp [frame, hneON, hneKN, hO]) (by simp [frame, hneKN, hneKP, hK])
      (by simp [frame, hneON, hneNP, hN]) (by simp [frame, hneOP, hneKP, hP])
      (by simpa [frame] using hload) hb0 hb1 hb2 hbk hnidx hpidx
      hrem hrem32 hneOK hneON hneOP hneKN hneKP hneNP (by simp [frame, hro])
  have hBody' : BlockRunsCall earMemLoopProg frame earOneIterFunc 0 (.ret none) sB := by
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]) frame earOneIterFunc 0 (.ret none) sB
    exact blockRunsCall_weaken_append (p := earOneIterProg) (q := #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]) hBody
  have hcall : StepCall earMemLoopProg s
      (.call none fid_memIter #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) .normal
      { s with mem := sB.mem } := by
    exact StepCall.callNone (p := earMemLoopProg) (f := fid_memIter)
      (args := #[0, 1, 2, 3, 12, 13, 14, 20, 21, 22]) (vs := vs)
      (fn := earOneIterFunc) (v := none) (s' := sB) hargs hf rfl hBody'
  -- decrement in caller
  let u1 := { s with mem := sB.mem }
  have hu12 : u1.locals 12 = some (.int IntTy.u32 rem) := by simpa [u1] using h12
  let u2 := { u1 with locals := u1.locals.upd 64 (.int IntTy.u32 1) }
  have hc32 : StepCall earMemLoopProg u1 (.const 64 (.int IntTy.u32 1)) .normal u2 :=
    StepCall.lift StepF.const
  let u3 := { u2 with locals := u2.locals.upd 12 (.int IntTy.u32 (rem - 1)) }
  have hsub : StepCall earMemLoopProg u2 (.bin 12 .sub (some IntTy.u32) 12 64) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 rem) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (rem - 1))
    · simpa [u3, u2, u1, Locals.upd] using hu12
    · rfl
    · exact u32_sub_eval rem 1 (rem - 1) (by omega) rfl (by omega)
  have hj0 : StepCall earMemLoopProg u3 (.jump 0) (.jump 0) u3 :=
    StepCall.lift (StepF.jump (target := 0))
  refine ⟨u3, ?_, ?_⟩
  · exact RunsCall.step hcall (RunsCall.step hc32
      (RunsCall.step hsub (RunsCall.stop (rest := []) hj0 (by simp))))
  · refine ⟨rfl, Nat.sub_lt (by omega) (by decide), ?_, ?_, ?_⟩
    · exact ⟨_, _, by simpa [earOFoldStep, u3, u2, u1] using hOf,
        by simpa [u3, u2, u1] using hKf,
        by simpa [u3, u2, u1] using hNf,
        by simpa [u3, u2, u1] using hPf,
        by rw [show u3.mem ob = sB.mem ob by rfl, hOf]
           apply splice3_length <;> simp [encodeLE_length, hb0, hb1, hb2],
        by rw [show u3.mem kb = sB.mem kb by rfl, hKf]
           simpa [encodeLE_length] using splice_length K ko (encodeLE 4 (emitKN k)) hbk,
        by rw [show u3.mem nb = sB.mem nb by rfl, hNf]
           simpa [encodeLE_length] using splice_length N (no + prev * 4) (encodeLE 4 next) hnidx,
        by rw [show u3.mem pb = sB.mem pb by rfl, hPf]
           simpa [encodeLE_length] using splice_length P (po + next * 4) (encodeLE 4 prev) hpidx,
        by
          have hcell : Cell (splice K ko (encodeLE 4 (emitKN k))) ko 4 (emitKN k) := by
            refine ⟨?_, ?_, hk1lt⟩
            · rw [splice_length _ _ _ hbk]; exact hbk
            · simpa [encodeLE_length] using splice_inside K ko (encodeLE 4 (emitKN k)) hbk
          have hrb : readBytes u3.mem kb ko IntTy.u32.bytes =
              .ok (encodeLE IntTy.u32.bytes (emitKN k)) := by
            simpa [u3, u2, u1] using readBytes_cell u1.mem kb ko IntTy.u32.bytes
              (emitKN k) (splice K ko (encodeLE 4 (emitKN k)))
              (by simpa [u1] using hKf) (by simpa [IntTy.u32, IntTy.bytes] using hcell)
          rw [Memory.load, hrb]
          simp [IntTy.u32, IntTy.bytes, decodeLE_encodeLE]
          simpa using hk1lt,
        by
          have hsp : no + prev * 4 + 4 ≤ N.length := by simpa [encodeLE_length] using hnidx
          apply cell_splice_other N (no + prev * 4) (encodeLE 4 next) (no + cur * 4) 4 next
          · simpa [encodeLE_length] using hsp
          · exact hcellCur
          · simpa [encodeLE_length] using hposA,
        by
          have hsp : no + prev * 4 + 4 ≤ N.length := by simpa [encodeLE_length] using hnidx
          apply cell_splice_other N (no + prev * 4) (encodeLE 4 next) (no + next * 4) 4 d
          · simpa [encodeLE_length] using hsp
          · exact hcellNext
          · simpa [encodeLE_length] using hposB⟩
    · exact ⟨by
        intro r h12' h32'
        simp [u3, u2, u1, Locals.upd, h12', h32']⟩
    · rfl


/-! The new label-1 dispatcher selects the forced-clip body (label 3) when the
guard bit is set, and the normal body (label 4) otherwise. -/

theorem ear_mem_dispatch_step (s : State) (forced : Nat)
    (h38 : s.locals 38 = some (.int IntTy.u32 forced))
    (hbit : forced = 0 ∨ forced = 1) :
    (if forced = 1 then
       ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧ sD = s
     else
       ∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 4) sD ∧ sD = s) := by
  rcases hbit with h0 | h1
  · simp [h0]
    have hbr : StepCall earMemLoopProg s (.branch 38 3 4) (.jump 4) s := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.u32 0) (b := false)
      · simpa [h0] using h38
      · simp [Memory.truthy]
    change RunsCall earMemLoopProg s [.branch 38 3 4] (.jump 4) s
    exact RunsCall.stop (rest := []) hbr (by simp)
  · simp [h1]
    have hbr : StepCall earMemLoopProg s (.branch 38 3 4) (.jump 3) s := by
      apply StepCall.lift
      apply StepF.branch (v := .int IntTy.u32 1) (b := true)
      · simpa [h1] using h38
      · simp [Memory.truthy]
    change RunsCall earMemLoopProg s [.branch 38 3 4] (.jump 3) s
    exact RunsCall.stop (rest := []) hbr (by simp)


theorem ear_mem_dispatch_step_or (s : State) (forced : Nat)
    (h38 : s.locals 38 = some (.int IntTy.u32 forced))
    (hbit : forced = 0 ∨ forced = 1) :
    (∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 3) sD ∧ sD = s) ∨
    (∃ sD, RunsCall earMemLoopProg s (earMemLoopFunc.block 1) (.jump 4) sD ∧ sD = s) := by
  rcases hbit with h0 | h1
  · right
    simpa [h0] using ear_mem_dispatch_step s forced h38 (Or.inl h0)
  · left
    simpa [h1] using ear_mem_dispatch_step s forced h38 (Or.inr h1)



/-! Callable `orient2d` in the canonical ear program, ready for a future
geometric decision block. -/

theorem ear_orient2d_call
    (s : State) (a0 a1 b0 b1 c0 c1 : Nat)
    (h0 : s.locals 0 = some (.f64 a0))
    (h1 : s.locals 1 = some (.f64 a1))
    (h2 : s.locals 2 = some (.f64 b0))
    (h3 : s.locals 3 = some (.f64 b1))
    (h4 : s.locals 4 = some (.f64 c0))
    (h5 : s.locals 5 = some (.f64 c1)) :
    ∃ sF, StepCall earMemLoopProg s
      (.call (some 12) fid_earOrient2d #[0, 1, 2, 3, 4, 5]) .normal sF ∧
      sF.locals 12 = some (.f64 (orient2d a0 a1 b0 b1 c0 c1)) ∧ sF.mem = s.mem := by
  let vs : Array Val := #[.f64 a0, .f64 a1, .f64 b0, .f64 b1, .f64 c0, .f64 c1]
  have hargs : readArgs s.locals #[0, 1, 2, 3, 4, 5] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3, h4, h5]
  have hf : earMemLoopProg.getFunc fid_earOrient2d = some orient2dFunc := fid_earOrient2d_correct
  let frame : State := ⟨frameLocals orient2dFunc.params vs, s.mem, s.ro⟩
  have hf0 : frame.locals 0 = some (.f64 a0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1 : frame.locals 1 = some (.f64 a1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2 : frame.locals 2 = some (.f64 b0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3 : frame.locals 3 = some (.f64 b1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4 : frame.locals 4 = some (.f64 c0) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5 : frame.locals 5 = some (.f64 c1) := by simp [frame, vs, orient2dFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sB, hBody, hmemB⟩ := orient2d_refines frame a0 a1 b0 b1 c0 c1 hf0 hf1 hf2 hf3 hf4 hf5
  have hBody'' : BlockRunsCall earMemLoopProg frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB := by
    change BlockRunsCall (earOneIterProg ++ #[earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]) frame orient2dFunc 0
      (.ret (some (.f64 (orient2d a0 a1 b0 b1 c0 c1)))) sB
    exact blockRunsCall_weaken_append (p := prog)
      (q := #[fanStepFunc, earClipStepFunc, earOneIterFunc, earMemLoopFunc, orient2dFunc, earFlatDecisionFunc]) hBody
  have hstep : StepCall earMemLoopProg s
      (.call (some 12) fid_earOrient2d #[0, 1, 2, 3, 4, 5]) .normal
      { s with locals := s.locals.upd 12 (.f64 (orient2d a0 a1 b0 b1 c0 c1)), mem := sB.mem } := by
    exact StepCall.callSome (p := earMemLoopProg) (dst := 12) (f := fid_earOrient2d)
      (args := #[0, 1, 2, 3, 4, 5]) (vs := vs) (fn := orient2dFunc)
      (v := .f64 (orient2d a0 a1 b0 b1 c0 c1)) (s' := sB) hargs hf rfl hBody''
  refine ⟨{ s with locals := s.locals.upd 12 (.f64 (orient2d a0 a1 b0 b1 c0 c1)), mem := sB.mem },
    hstep, ?_, ?_⟩
  · simp [Locals.upd]
  · simpa [frame] using hmemB





/-! The forced-clip body (label 3) has exactly the same refinement as the
normal body (label 4), because the two blocks are definitionally equal. This
justifies the guard-driven dispatch: whichever way the guard bit selects, the
executed body refines `ear_mem_body_step`. -/

theorem ear_mem_body_step_forced
    (s : State) (ob oo kb ko nb no pb po : Nat) (O K N P : Block)
    (k prev cur next d rem : Nat)
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.ptr nb no))
    (h3 : s.locals 3 = some (.ptr pb po))
    (h12 : s.locals 12 = some (.int IntTy.u32 rem))
    (h13 : s.locals 13 = some (.int IntTy.u32 0))
    (h14 : s.locals 14 = some (.int IntTy.u32 0))
    (h20 : s.locals 20 = some (.int IntTy.u32 prev))
    (h21 : s.locals 21 = some (.int IntTy.u32 cur))
    (h22 : s.locals 22 = some (.int IntTy.u32 next))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hload : Memory.load s.mem (.int IntTy.u32) (.ptr kb ko) = .ok (.int IntTy.u32 k))
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length)
    (hbk : ko + 4 ≤ K.length) (hk1lt : emitKN k < 2 ^ 32)
    (hnidx : no + prev * 4 + 4 ≤ N.length) (hcellCur : Cell N (no + cur * 4) 4 next)
    (hcellNext : Cell N (no + next * 4) 4 d)
    (hposA : no + cur * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + cur * 4)
    (hposB : no + next * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + next * 4)
    (hpidx : po + next * 4 + 4 ≤ P.length)
    (hrem : 3 < rem) (hrem32 : rem < 2 ^ 32)
    (hneOK : ob ≠ kb) (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb)
    (hro : s.ro = false) :
    ∃ sF, RunsCall earMemLoopProg s (earMemLoopFunc.block 3) (.jump 0) sF ∧
      EarIterResult s sF ob oo kb ko nb no pb po O K N P rem k prev cur next d := by
  rw [earMemLoopFunc_forced_body_eq]
  exact ear_mem_body_step s ob oo kb ko nb no pb po O K N P k prev cur next d rem
    h0 h1 h2 h3 h12 h13 h14 h20 h21 h22 hO hK hN hP hload hb0 hb1 hb2
    hbk hk1lt hnidx hcellCur hcellNext hposA hposB hpidx hrem hrem32
    hneOK hneON hneOP hneKN hneKP hneNP hro

end Obj.C0
