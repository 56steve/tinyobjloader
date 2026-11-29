import Obj.C0.PolyTop

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0

open Obj.C0.Gen

def polyTopRunFunc : Func where
  params := #[30, 0, 1, 2, 31, 32, 12, 15]
  entry := 0
  blocks := #[
    [.const 20 (.int IntTy.u32 3),
     .bin 21 .lt (some IntTy.u32) 30 20,
     .branch 21 1 2].toArray,
    [.ret none].toArray,
    [.const 22 (.int IntTy.u32 4),
     .bin 23 .eq (some IntTy.u32) 30 22,
     .branch 23 3 4].toArray,
    [.ret none].toArray,
    [.const 24 (.int IntTy.u32 3),
     .bin 25 .eq (some IntTy.u32) 30 24,
     .branch 25 5 6].toArray,
    [.ret none].toArray,
    [.call none fid_run2dTop #[0, 1, 2, 3, 4, 5, 26, 27, 28, 31, 32, 12, 13, 14, 15],
     .ret none].toArray
  ]

def polyTopRunProg : Prog := polyTopProg ++ #[polyTopRunFunc]

theorem poly_top_run_ge5
    (s : State) (n : Nat) (ob oo kb ko : Nat) (O K : Block) (flags mask : Nat)
    (h30 : s.locals 30 = some (.int IntTy.u32 n))
    (h0 : s.locals 0 = some (.ptr ob oo))
    (h1 : s.locals 1 = some (.ptr kb ko))
    (h2 : s.locals 2 = some (.int IntTy.u32 n))
    (h31 : s.locals 31 = some (.int IntTy.u32 flags))
    (h32 : s.locals 32 = some (.int IntTy.u32 mask))
    (h12 : s.locals 12 = some (.int IntTy.u32 n))
    (h15 : s.locals 15 = some (.int IntTy.u32 0))
    (hO : s.mem ob = some O) (hK : s.mem kb = some K)
    (hcnt : List.take 4 (List.drop ko K) = encodeLE 4 1)
    (hbk : ko + 4 ≤ K.length)
    (hkn : ∀ j ≤ n, emitKN (j + 1) = j + 2)
    (hb0 : ∀ j ≤ n, oo + emitI (j + 1) * 4 + 4 ≤ O.length)
    (hb1 : ∀ j ≤ n, oo + emitI1 (j + 1) * 4 + 4 ≤ O.length)
    (hb2 : ∀ j ≤ n, oo + emitI2 (j + 1) * 4 + 4 ≤ O.length)
    (hn32 : n < 2 ^ 32) (hn5 : 5 ≤ n) (hne : ob ≠ kb) (hro : s.ro = false)
    (nb no pb po : Nat) (N P : Block) (prev d cc : Nat)
    (h3s : s.locals 3 = some (.int IntTy.u32 0))
    (h4s : s.locals 4 = some (.ptr nb no))
    (h5s : s.locals 5 = some (.ptr pb po))
    (h13s : s.locals 13 = some (.int IntTy.u32 0))
    (h14s : s.locals 14 = some (.int IntTy.u32 0))
    (h26s : s.locals 26 = some (.int IntTy.u32 prev))
    (h27s : s.locals 27 = some (.int IntTy.u32 0))
    (h28s : s.locals 28 = some (.int IntTy.u32 d))
    (hN : s.mem nb = some N) (hP : s.mem pb = some P)
    (hcellA0 : Cell N (no + 0 * 4) 4 d)
    (hcellB0 : Cell N (no + d * 4) 4 cc)
    (hnidx : ∀ j ≤ n, no + j * 4 + 4 ≤ N.length)
    (hpidx : ∀ j ≤ n, po + j * 4 + 4 ≤ P.length)
    (hprevn : prev ≤ n) (hdn : d ≤ n) (hccn : cc ≤ n)
    (hposA : no + 0 * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + 0 * 4)
    (hposB : no + d * 4 + 4 ≤ no + prev * 4 ∨ no + prev * 4 + 4 ≤ no + d * 4)
    (hneON : ob ≠ nb) (hneOP : ob ≠ pb)
    (hneKN : kb ≠ nb) (hneKP : kb ≠ pb) (hneNP : nb ≠ pb) :
    ∃ sF, BlockRunsCall polyTopRunProg s polyTopRunFunc 0 (.ret none) sF := by
  obtain ⟨sD1, hD1, hmemD1, hroD1, h30D1, hlocD1⟩ := poly_dispatch_ge3 s n h30 (by omega)
  obtain ⟨sD2, hD2, hmemD2, hroD2, h30D2, hlocD2⟩ :=
    poly_dispatch_ne4 sD1 n (by rw [h30D1]; exact h30) (by omega : n ≠ 4)
  let u1 := { sD2 with locals := sD2.locals.upd 24 (.int IntTy.u32 3) }
  have hc24 : StepCall polyTopRunProg sD2 (.const 24 (.int IntTy.u32 3)) .normal u1 :=
    StepCall.lift StepF.const
  let u2 := { u1 with locals := u1.locals.upd 25 (.int IntTy.i32 0) }
  have heq : StepCall polyTopRunProg u1 (.bin 25 .eq (some IntTy.u32) 30 24) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := .int IntTy.i32 0)
    · simpa [u2, u1, Locals.upd] using (by rw [h30D2, h30D1]; exact h30)
    · rfl
    · simp [Memory.evalBin, IntTy.u32, Memory.boolVal] <;> omega
  have hbr : StepCall polyTopRunProg u2 (.branch 25 5 6) (.jump 6) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 0) (b := false)
    · rfl
    · simp [Memory.truthy]
  have hD3 : RunsCall polyTopRunProg sD2 (polyTopRunFunc.block 4) (.jump 6) u2 :=
    RunsCall.step hc24 (RunsCall.step heq (RunsCall.stop (rest := []) hbr (by simp)))
  have hD1a : RunsCall polyDispatchProg s (polyTopRunFunc.block 0) (.jump 2) sD1 := by
    change RunsCall polyDispatchProg s (polyDispatchFunc.block 0) (.jump 2) sD1
    exact hD1
  have hD2a : RunsCall polyDispatchProg sD1 (polyTopRunFunc.block 2) (.jump 4) sD2 := by
    change RunsCall polyDispatchProg sD1 (polyDispatchFunc.block 2) (.jump 4) sD2
    exact hD2
  have hD1' : RunsCall polyTopRunProg s (polyTopRunFunc.block 0) (.jump 2) sD1 := by
    unfold polyTopRunProg polyTopProg polyDispatchProg
    exact runsCall_weaken_append
      (p := (run2dFullProg ++ #[polyDispatchFunc]) ++ #[polyTopFunc])
      (q := #[polyTopRunFunc])
      (runsCall_weaken_append (p := run2dFullProg ++ #[polyDispatchFunc]) (q := #[polyTopFunc])
        (by simpa [polyDispatchProg] using hD1a))
  have hD2' : RunsCall polyTopRunProg sD1 (polyTopRunFunc.block 2) (.jump 4) sD2 := by
    unfold polyTopRunProg polyTopProg polyDispatchProg
    exact runsCall_weaken_append
      (p := (run2dFullProg ++ #[polyDispatchFunc]) ++ #[polyTopFunc])
      (q := #[polyTopRunFunc])
      (runsCall_weaken_append (p := run2dFullProg ++ #[polyDispatchFunc]) (q := #[polyTopFunc])
        (by simpa [polyDispatchProg] using hD2a))
  let vs : Array Val := #[.ptr ob oo, .ptr kb ko, .int IntTy.u32 n,
    .int IntTy.u32 0, .ptr nb no, .ptr pb po,
    .int IntTy.u32 prev, .int IntTy.u32 0, .int IntTy.u32 d,
    .int IntTy.u32 flags, .int IntTy.u32 mask,
    .int IntTy.u32 n, .int IntTy.u32 0, .int IntTy.u32 0, .int IntTy.u32 0]
  have hf0 : run2dFullProg.getFunc fid_run2dTop = some run2dTopFunc := by
    simp [run2dFullProg, Prog.getFunc, fid_run2dTop]
  have hf : polyTopRunProg.getFunc fid_run2dTop = some run2dTopFunc := by
    unfold polyTopRunProg polyTopProg polyDispatchProg
    exact getFunc_weaken_append
      (p := (run2dFullProg ++ #[polyDispatchFunc]) ++ #[polyTopFunc]) (q := #[polyTopRunFunc])
      (getFunc_weaken_append (p := run2dFullProg ++ #[polyDispatchFunc]) (q := #[polyTopFunc])
        (getFunc_weaken_append (p := run2dFullProg) (q := #[polyDispatchFunc]) hf0))
  have h0u : u2.locals 0 = s.locals 0 := by
    calc u2.locals 0 = sD2.locals 0 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 0 := hlocD2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 0 := hlocD1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1u : u2.locals 1 = s.locals 1 := by
    calc u2.locals 1 = sD2.locals 1 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 1 := hlocD2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 1 := hlocD1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2u : u2.locals 2 = s.locals 2 := by
    calc u2.locals 2 = sD2.locals 2 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 2 := hlocD2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 2 := hlocD1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31u : u2.locals 31 = s.locals 31 := by
    calc u2.locals 31 = sD2.locals 31 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 31 := hlocD2 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 31 := hlocD1 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32u : u2.locals 32 = s.locals 32 := by
    calc u2.locals 32 = sD2.locals 32 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 32 := hlocD2 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 32 := hlocD1 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12u : u2.locals 12 = s.locals 12 := by
    calc u2.locals 12 = sD2.locals 12 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 12 := hlocD2 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 12 := hlocD1 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15u : u2.locals 15 = s.locals 15 := by
    calc u2.locals 15 = sD2.locals 15 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 15 := hlocD2 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 15 := hlocD1 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3u : u2.locals 3 = s.locals 3 := by
    calc u2.locals 3 = sD2.locals 3 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 3 := hlocD2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 3 := hlocD1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4u : u2.locals 4 = s.locals 4 := by
    calc u2.locals 4 = sD2.locals 4 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 4 := hlocD2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 4 := hlocD1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5u : u2.locals 5 = s.locals 5 := by
    calc u2.locals 5 = sD2.locals 5 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 5 := hlocD2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 5 := hlocD1 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13u : u2.locals 13 = s.locals 13 := by
    calc u2.locals 13 = sD2.locals 13 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 13 := hlocD2 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 13 := hlocD1 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h14u : u2.locals 14 = s.locals 14 := by
    calc u2.locals 14 = sD2.locals 14 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 14 := hlocD2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 14 := hlocD1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26u : u2.locals 26 = s.locals 26 := by
    calc u2.locals 26 = sD2.locals 26 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 26 := hlocD2 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 26 := hlocD1 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27u : u2.locals 27 = s.locals 27 := by
    calc u2.locals 27 = sD2.locals 27 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 27 := hlocD2 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 27 := hlocD1 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28u : u2.locals 28 = s.locals 28 := by
    calc u2.locals 28 = sD2.locals 28 := by simp [u2, u1, Locals.upd]
      _ = sD1.locals 28 := hlocD2 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      _ = s.locals 28 := hlocD1 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hargs : readArgs u2.locals
      #[0, 1, 2, 3, 4, 5, 26, 27, 28, 31, 32, 12, 13, 14, 15] = some vs := by
    simp [vs, readArgs, h0, h1, h2, h3s, h4s, h5s, h26s, h27s, h28s, h31, h32, h12, h13s, h14s, h15,
      h0u, h1u, h2u, h3u, h4u, h5u, h26u, h27u, h28u, h31u, h32u, h12u, h13u, h14u, h15u]
  let frame : State := ⟨frameLocals run2dTopFunc.params vs, u2.mem, u2.ro⟩
  have hf0l : frame.locals 0 = some (.ptr ob oo) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf1l : frame.locals 1 = some (.ptr kb ko) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf2l : frame.locals 2 = some (.int IntTy.u32 n) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf31l : frame.locals 31 = some (.int IntTy.u32 flags) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf32l : frame.locals 32 = some (.int IntTy.u32 mask) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf12l : frame.locals 12 = some (.int IntTy.u32 n) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf15l : frame.locals 15 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf3l : frame.locals 3 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf4l : frame.locals 4 = some (.ptr nb no) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf5l : frame.locals 5 = some (.ptr pb po) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf13l : frame.locals 13 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf14l : frame.locals 14 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf26l : frame.locals 26 = some (.int IntTy.u32 prev) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf27l : frame.locals 27 = some (.int IntTy.u32 0) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf28l : frame.locals 28 = some (.int IntTy.u32 d) := by simp [frame, vs, run2dTopFunc, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  obtain ⟨sR, bR, hRbody, hfanPost, hearPost, hbR12⟩ :=
    run2d_refines frame ob oo kb ko O K n flags mask
      hf0l hf1l hf2l hf12l hf15l hf31l hf32l
      (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hO))
      (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hK)) hcnt hbk hkn
      (by intro j hj; simpa [frame] using hb0 j hj)
      (by intro j hj; simpa [frame] using hb1 j hj)
      (by intro j hj; simpa [frame] using hb2 j hj)
      (by omega : 3 ≤ n) hn32 (by simp [frame, hne])
      (by simpa [frame, u2, u1] using (by rw [hroD2, hroD1]; exact hro))
      nb no pb po N P prev d cc
      hf3l hf4l hf5l hf13l hf14l hf26l hf27l hf28l
      (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hN))
      (by simpa [frame, u2, u1] using (by rw [hmemD2, hmemD1]; exact hP))
      (by simpa [frame] using hcellA0) (by simpa [frame] using hcellB0)
      (by intro j hj; simpa [frame] using hnidx j hj)
      (by intro j hj; simpa [frame] using hpidx j hj)
      hprevn hdn hccn hposA hposB hneON hneOP hneKN hneKP hneNP
  have hRbody' : BlockRunsCall polyTopRunProg frame run2dTopFunc 0 (.ret none) sR := by
    unfold polyTopRunProg polyTopProg polyDispatchProg
    exact blockRunsCall_weaken_append
      (p := (run2dFullProg ++ #[polyDispatchFunc]) ++ #[polyTopFunc]) (q := #[polyTopRunFunc])
      (blockRunsCall_weaken_append (p := run2dFullProg ++ #[polyDispatchFunc]) (q := #[polyTopFunc])
        (blockRunsCall_weaken_append (p := run2dFullProg) (q := #[polyDispatchFunc]) hRbody))
  have hcall : StepCall polyTopRunProg u2
      (.call none fid_run2dTop #[0, 1, 2, 3, 4, 5, 26, 27, 28, 31, 32, 12, 13, 14, 15]) .normal { u2 with mem := sR.mem } := by
    exact StepCall.callNone (p := polyTopRunProg) (f := fid_run2dTop)
      (args := #[0, 1, 2, 3, 4, 5, 26, 27, 28, 31, 32, 12, 13, 14, 15]) (vs := vs) (fn := run2dTopFunc) (v := none)
      (s' := sR) hargs hf rfl hRbody'
  have hret : StepCall polyTopRunProg { u2 with mem := sR.mem } (.ret none) (.ret none)
      { u2 with mem := sR.mem } := StepCall.lift StepF.retNone
  have hbody6 : BlockRunsCall polyTopRunProg u2 polyTopRunFunc 6 (.ret none)
      { u2 with mem := sR.mem } := by
    exact BlockRunsCall.ret (RunsCall.step hcall (RunsCall.stop (rest := []) hret (by simp)))
  exact ⟨{ u2 with mem := sR.mem },
    BlockRunsCall.jump hD1' (BlockRunsCall.jump hD2'
      (BlockRunsCall.jump hD3 hbody6))⟩

end Obj.C0
