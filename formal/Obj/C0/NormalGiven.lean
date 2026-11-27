import Obj.C0.ProjectPrefixMax

set_option linter.unusedSimpArgs false

/-!
# `NORMAL_GIVEN` branch of the projection normal selection
-/
namespace Obj.C0

open Obj.C0.Gen

def normalGivenFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 2 (.int IntTy.u32 4),
      .bin 3 .band (some IntTy.u32) 1 2,
      .branch 3 1 2
    ],
    #[
      .field 4 0 0,
      .load 5 (.f32) 4,
      .fcast 6 .f64 5,
      .field 7 0 4,
      .load 8 (.f32) 7,
      .fcast 9 .f64 8,
      .field 10 0 8,
      .load 11 (.f32) 10,
      .fcast 12 .f64 11,
      .ret none
    ],
    #[
      .ret none
    ]
  ]

theorem normal_given_refines
    (s : State) (pb po flags : Nat) (P : Block)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h1 : s.locals 1 = some (.int IntTy.u32 flags))
    (hP : s.mem pb = some P)
    (hlen : po + 12 ≤ P.length)
    (hband : flags &&& 4 ≠ 0)
    (hro : s.ro = false) :
    let u1 : State := { s with locals := s.locals.upd 2 (.int IntTy.u32 4) }
    let u2 : State := { u1 with locals := u1.locals.upd 3 (.int IntTy.u32 (flags &&& 4)) }
    ∃ sF : State, RunsCall prog s (normalGivenFunc.block 0) (.jump 1) u2 := by
  dsimp only
  let u1 : State := { s with locals := s.locals.upd 2 (.int IntTy.u32 4) }
  let u2 : State := { u1 with locals := u1.locals.upd 3 (.int IntTy.u32 (flags &&& 4)) }
  have hc : StepCall prog s (.const 2 (.int IntTy.u32 4)) .normal u1 :=
    StepCall.lift StepF.const
  have hbandStep : StepCall prog u1 (.bin 3 .band (some IntTy.u32) 1 2) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 flags) (vb := .int IntTy.u32 4)
      (v := .int IntTy.u32 (flags &&& 4))
    · simpa [u1, Locals.upd] using h1
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, IntTy.u32]
  have hbr : StepCall prog u2 (.branch 3 1 2) (.jump 1) u2 := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.u32 (flags &&& 4)) (b := true)
    · simp [u2, u1, Locals.upd]
    · simp [Memory.truthy, hband]
  exact ⟨u2, by
    simp [normalGivenFunc]
    exact RunsCall.step hc (RunsCall.step hbandStep (RunsCall.stop hbr (by simp)))⟩

end Obj.C0
