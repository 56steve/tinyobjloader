import Obj.C0.WorkBind

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Raw validation slice of `tobj_tess_polygon_f`

This is the first control-flow slice of the polygon entry point:

* `desc == NULL`
* `desc->points == NULL`
* `desc->n < 3`

All three return `TOBJ_TESS_INVALID` (2).  The descriptor is the `_f`
specialisation, whose probed layout is `points @ 0`, `n @ 8`.
-/
namespace Obj.C0

open Obj.C0.Gen

def polygonValidate : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .branch 0 1 3
    ],
    #[
      .field 2 0 0,
      .load 3 (.ptr) 2,
      .branch 3 2 3
    ],
    #[
      .field 4 0 8,
      .load 5 (.int IntTy.u32) 4,
      .const 6 (.int IntTy.u32 3),
      .bin 7 .lt (some IntTy.u32) 5 6,
      .branch 7 3 4
    ],
    #[
      .const 8 (.int IntTy.i32 2),
      .ret (some 8)
    ],
    #[
      .ret none
    ]
  ]

theorem invalidRun (s : State) :
    RunsCall prog s [.const 8 (.int IntTy.i32 2), .ret (some 8)]
      (.ret (some (.int IntTy.i32 2)))
      { s with locals := s.locals.upd 8 (.int IntTy.i32 2) } := by
  refine RunsCall.step (StepCall.lift StepF.const) ?_
  apply RunsCall.stop (StepCall.lift (StepF.retSome ?_)) (by simp)
  simp [Locals.upd]

theorem polygon_validate_desc_null_refines
    (s : State) (h0 : s.locals 0 = some .null) :
    BlockRunsCall prog s polygonValidate 0
      (.ret (some (.int IntTy.i32 2)))
      { s with locals := s.locals.upd 8 (.int IntTy.i32 2) } := by
  have hbr : StepCall prog s (.branch 0 1 3) (.jump 3) s := by
    apply StepCall.lift
    apply StepF.branch (v := .null) (b := false)
    · exact h0
    · simp [Memory.truthy]
  have hrun : RunsCall prog s [.branch 0 1 3] (.jump 3) s :=
    RunsCall.stop hbr (by simp)
  exact BlockRunsCall.jump hrun (BlockRunsCall.ret (invalidRun s))

theorem polygon_validate_points_null_refines
    (s : State) (db dbo : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 8 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok .null) :
    ∃ sF, BlockRunsCall prog s polygonValidate 0
      (.ret (some (.int IntTy.i32 2))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 .null }
  have hbr0 : StepCall prog s (.branch 0 1 3) (.jump 1) s := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr db dbo) (b := true)
    · exact h0
    · simp [Memory.truthy]
  have hf : StepCall prog s (.field 2 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db dbo)
    · exact h0
    · simp [Memory.ptrAddN, hD, hlen]
      omega
  have hl : StepCall prog s1 (.load 3 .ptr 2) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db dbo) (v := .null)
    · simp [s1, Locals.upd]
    · simpa [s1] using hpoints
  have hbr1 : StepCall prog s2 (.branch 3 2 3) (.jump 3) s2 := by
    apply StepCall.lift
    apply StepF.branch (v := .null) (b := false)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun : RunsCall prog s [.branch 0 1 3] (.jump 1) s :=
    RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonValidate.blocks[1].toList (.jump 3) s2 := by
    simp only [polygonValidate]
    exact RunsCall.step hf (RunsCall.step hl (RunsCall.stop hbr1 (by simp)))
  refine ⟨_, BlockRunsCall.jump hrun (BlockRunsCall.jump hrun1
    (BlockRunsCall.ret (invalidRun s2)))⟩

theorem polygon_validate_n_lt_refines
    (s : State) (db dbo pb po n : Nat) (D : Block)
    (h0 : s.locals 0 = some (.ptr db dbo))
    (hD : s.mem db = some D) (hlen : dbo + 16 ≤ D.length)
    (hpoints : Memory.load s.mem .ptr (.ptr db dbo) = .ok (.ptr pb po))
    (hnload : Memory.load s.mem (.int IntTy.u32) (.ptr db (dbo + 8)) =
      .ok (.int IntTy.u32 n))
    (hn : n < 3) :
    ∃ sF, BlockRunsCall prog s polygonValidate 0
      (.ret (some (.int IntTy.i32 2))) sF := by
  let s1 : State := { s with locals := s.locals.upd 2 (.ptr db dbo) }
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.ptr pb po) }
  let s3 : State := { s2 with locals := s2.locals.upd 4 (.ptr db (dbo + 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 5 (.int IntTy.u32 n) }
  let s5 : State := { s4 with locals := s4.locals.upd 6 (.int IntTy.u32 3) }
  let s6 : State := { s5 with locals := s5.locals.upd 7 (.int IntTy.i32 1) }
  have hbr0 : StepCall prog s (.branch 0 1 3) (.jump 1) s := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr db dbo) (b := true)
    · exact h0
    · simp [Memory.truthy]
  have hf1 : StepCall prog s (.field 2 0 0) .normal s1 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db dbo)
    · exact h0
    · simp [Memory.ptrAddN, hD, hlen]
      omega
  have hl1 : StepCall prog s1 (.load 3 .ptr 2) .normal s2 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db dbo) (v := .ptr pb po)
    · simp [s1, Locals.upd]
    · simpa [s1] using hpoints
  have hbr1 : StepCall prog s2 (.branch 3 2 3) (.jump 2) s2 := by
    apply StepCall.lift
    apply StepF.branch (v := .ptr pb po) (b := true)
    · simp [s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hf2 : StepCall prog s2 (.field 4 0 8) .normal s3 := by
    apply StepCall.lift
    apply StepF.field (pv := .ptr db dbo) (p' := .ptr db (dbo + 8))
    · simpa [s2, s1, Locals.upd] using h0
    · simp [s2, s1, Memory.ptrAddN, hD, hlen]
      omega
  have hl2 : StepCall prog s3 (.load 5 (.int IntTy.u32) 4) .normal s4 := by
    apply StepCall.lift
    apply StepF.load (pv := .ptr db (dbo + 8)) (v := .int IntTy.u32 n)
    · simp [s3, s2, s1, Locals.upd]
    · simpa [s3, s2, s1] using hnload
  have hc3 : StepCall prog s4 (.const 6 (.int IntTy.u32 3)) .normal s5 :=
    StepCall.lift StepF.const
  have hlt : StepCall prog s5 (.bin 7 .lt (some IntTy.u32) 5 6) .normal s6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3)
      (v := .int IntTy.i32 1)
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32, hn]
      omega
  have hbr2 : StepCall prog s6 (.branch 7 3 4) (.jump 3) s6 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [s6, s5, s4, s3, s2, s1, Locals.upd]
    · simp [Memory.truthy]
  have hrun0 : RunsCall prog s [.branch 0 1 3] (.jump 1) s :=
    RunsCall.stop hbr0 (by simp)
  have hrun1 : RunsCall prog s polygonValidate.blocks[1].toList (.jump 2) s2 := by
    simp only [polygonValidate]
    exact RunsCall.step hf1 (RunsCall.step hl1 (RunsCall.stop hbr1 (by simp)))
  have hrun2 : RunsCall prog s2 polygonValidate.blocks[2].toList (.jump 3) s6 := by
    simp only [polygonValidate]
    exact RunsCall.step hf2 (RunsCall.step hl2 (RunsCall.step hc3
      (RunsCall.step hlt (RunsCall.stop hbr2 (by simp)))))
  refine ⟨_, BlockRunsCall.jump hrun0 (BlockRunsCall.jump hrun1
    (BlockRunsCall.jump hrun2 (BlockRunsCall.ret (invalidRun s6))))⟩

end Obj.C0
