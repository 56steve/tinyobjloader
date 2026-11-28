import Obj.C0.NormalGiven

set_option linter.unusedSimpArgs false

/-!
# Newell-normal loop skeleton
-/
namespace Obj.C0

open Obj.C0.Gen

def newellJ (k n : Nat) : Nat :=
  IntTy.wrap IntTy.u32
    ((((max (IntTy.wrap IntTy.u32 ((k : Int) + 1)) 0 : Nat) : Int)) % (n : Int))

def newellFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 3 (.int IntTy.u32 0),
      .const 4 (.f64 0),
      .const 5 (.f64 0),
      .const 6 (.f64 0),
      .jump 1
    ],
    #[
      .bin 7 .lt (some IntTy.u32) 3 1,
      .branch 7 2 3
    ],
    #[
      .const 8 (.int IntTy.u32 1),
      .bin 9 .add (some IntTy.u32) 3 8,
      .bin 10 .mod (some IntTy.u32) 9 1,
      .ret none
    ],
    #[
      .ret none
    ]
  ]

theorem newell_init_refines
    (s : State) :
    let u := { s with locals :=
      ((((s.locals.upd 3 (.int IntTy.u32 0)).upd 4 (.f64 0)).upd 5 (.f64 0)).upd 6 (.f64 0)) }
    RunsCall prog s (newellFunc.block 0) (.jump 1) u := by
  dsimp only
  let s1 : State := { s with locals := s.locals.upd 3 (.int IntTy.u32 0) }
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.f64 0) }
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.f64 0) }
  let s4 : State := { s3 with locals := s3.locals.upd 6 (.f64 0) }
  have h1 : StepCall prog s (.const 3 (.int IntTy.u32 0)) .normal s1 :=
    StepCall.lift StepF.const
  have h2 : StepCall prog s1 (.const 4 (.f64 0)) .normal s2 :=
    StepCall.lift StepF.const
  have h3 : StepCall prog s2 (.const 5 (.f64 0)) .normal s3 :=
    StepCall.lift StepF.const
  have h4 : StepCall prog s3 (.const 6 (.f64 0)) .normal s4 :=
    StepCall.lift StepF.const
  have h5 : StepCall prog s4 (.jump 1) (.jump 1) s4 :=
    StepCall.lift (StepF.jump (target := 1))
  simp [newellFunc]
  exact RunsCall.step h1 (RunsCall.step h2 (RunsCall.step h3
    (RunsCall.step h4 (RunsCall.stop h5 (by simp)))))

theorem newell_test_jump2
    (s : State) (k n : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hk : k < n) :
    let u := { s with locals := s.locals.upd 7 (.int IntTy.i32 1) }
    RunsCall prog s (newellFunc.block 1) (.jump 2) u := by
  dsimp only
  let u := { s with locals := s.locals.upd 7 (.int IntTy.i32 1) }
  have hlt : StepCall prog s (.bin 7 .lt (some IntTy.u32) 3 1) .normal u := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 n)
      (v := .int IntTy.i32 1)
    · simpa [u, Locals.upd] using h3
    · simpa [u, Locals.upd] using h1
    · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
      omega
  have hbr : StepCall prog u (.branch 7 2 3) (.jump 2) u := by
    apply StepCall.lift
    apply StepF.branch (v := .int IntTy.i32 1) (b := true)
    · simp [u, Locals.upd]
    · simp [Memory.truthy]
  simp [newellFunc]
  exact RunsCall.step hlt (RunsCall.stop hbr (by simp))

theorem newell_j_refines
    (s : State) (k n : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn0 : n ≠ 0) :
    let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
    let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
    let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
    RunsCall prog s (newellFunc.block 2) (.ret none) u3 := by
  dsimp only
  let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
  let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
  have hc : StepCall prog s (.const 8 (.int IntTy.u32 1)) .normal u1 := StepCall.lift StepF.const
  have hadd : StepCall prog u1 (.bin 9 .add (some IntTy.u32) 3 8) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [u1, Locals.upd] using h3
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hmod : StepCall prog u2 (.bin 10 .mod (some IntTy.u32) 9 1) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
      (vb := .int IntTy.u32 n) (v := .int IntTy.u32 (newellJ k n))
    · simp [u2, u1, Locals.upd]
    · simpa [u2, u1, Locals.upd] using h1
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellJ, hn0]
  have hret : StepCall prog u3 (.ret none) (.ret none) u3 := StepCall.lift StepF.retNone
  simp [newellFunc]
  exact RunsCall.step hc (RunsCall.step hadd (RunsCall.step hmod
    (RunsCall.stop hret (by simp))))


def newellK3 (k : Nat) : Nat := IntTy.wrap IntTy.u32 ((k : Int) * 3)
def newellJ3 (k n : Nat) : Nat := IntTy.wrap IntTy.u32 ((newellJ k n : Int) * 3)

def newellIndicesFunc : Func where
  params := #[0, 1]
  entry := 0
  blocks := #[
    #[
      .const 3 (.int IntTy.u32 0),
      .const 4 (.f64 0),
      .const 5 (.f64 0),
      .const 6 (.f64 0),
      .jump 1
    ],
    #[
      .bin 7 .lt (some IntTy.u32) 3 1,
      .branch 7 2 3
    ],
    #[
      .const 8 (.int IntTy.u32 1),
      .bin 9 .add (some IntTy.u32) 3 8,
      .bin 10 .mod (some IntTy.u32) 9 1,
      .const 11 (.int IntTy.u32 3),
      .bin 12 .mul (some IntTy.u32) 3 11,
      .bin 13 .mul (some IntTy.u32) 10 11,
      .ret none
    ],
    #[
      .ret none
    ]
  ]

theorem newell_indices_refines
    (s : State) (k n : Nat)
    (h3 : s.locals 3 = some (.int IntTy.u32 k))
    (h1 : s.locals 1 = some (.int IntTy.u32 n))
    (hn0 : n ≠ 0) :
    let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
    let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
    let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
    let u4 := { u3 with locals := u3.locals.upd 11 (.int IntTy.u32 3) }
    let u5 := { u4 with locals := u4.locals.upd 12 (.int IntTy.u32 (newellK3 k)) }
    let u6 := { u5 with locals := u5.locals.upd 13 (.int IntTy.u32 (newellJ3 k n)) }
    RunsCall prog s (newellIndicesFunc.block 2) (.ret none) u6 := by
  dsimp only
  let u1 := { s with locals := s.locals.upd 8 (.int IntTy.u32 1) }
  let u2 := { u1 with locals := u1.locals.upd 9 (.int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1))) }
  let u3 := { u2 with locals := u2.locals.upd 10 (.int IntTy.u32 (newellJ k n)) }
  let u4 := { u3 with locals := u3.locals.upd 11 (.int IntTy.u32 3) }
  let u5 := { u4 with locals := u4.locals.upd 12 (.int IntTy.u32 (newellK3 k)) }
  let u6 := { u5 with locals := u5.locals.upd 13 (.int IntTy.u32 (newellJ3 k n)) }
  have hc : StepCall prog s (.const 8 (.int IntTy.u32 1)) .normal u1 := StepCall.lift StepF.const
  have hadd : StepCall prog u1 (.bin 9 .add (some IntTy.u32) 3 8) .normal u2 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 1)
      (v := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
    · simpa [u1, Locals.upd] using h3
    · simp [u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap, IntTy.modulus]
  have hmod : StepCall prog u2 (.bin 10 .mod (some IntTy.u32) 9 1) .normal u3 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (IntTy.wrap IntTy.u32 ((k : Int) + 1)))
      (vb := .int IntTy.u32 n) (v := .int IntTy.u32 (newellJ k n))
    · simp [u2, u1, Locals.upd]
    · simpa [u2, u1, Locals.upd] using h1
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellJ, hn0]
  have hc3 : StepCall prog u3 (.const 11 (.int IntTy.u32 3)) .normal u4 :=
    StepCall.lift StepF.const
  have hmulK : StepCall prog u4 (.bin 12 .mul (some IntTy.u32) 3 11) .normal u5 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 k) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (newellK3 k))
    · simp [u4, u3, u2, u1, Locals.upd, h3]
    · simp [u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellK3]
  have hmulJ : StepCall prog u5 (.bin 13 .mul (some IntTy.u32) 10 11) .normal u6 := by
    apply StepCall.lift
    apply StepF.bin (va := .int IntTy.u32 (newellJ k n)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 (newellJ3 k n))
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · simp [u5, u4, u3, u2, u1, Locals.upd]
    · simp [Memory.evalBin, Memory.arith, IntTy.toInt, IntTy.u32, IntTy.wrap,
        IntTy.modulus, newellJ3]
  have hret : StepCall prog u6 (.ret none) (.ret none) u6 := StepCall.lift StepF.retNone
  simp [newellIndicesFunc]
  exact RunsCall.step hc (RunsCall.step hadd (RunsCall.step hmod
    (RunsCall.step hc3 (RunsCall.step hmulK (RunsCall.step hmulJ
      (RunsCall.stop hret (by simp)))))))

end Obj.C0
