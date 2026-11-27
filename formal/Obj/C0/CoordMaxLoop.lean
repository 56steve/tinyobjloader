import Obj.C0.CoordMax

set_option linter.unusedSimpArgs false

namespace Obj.C0

open Obj.C0.Gen

abbrev cmA (s : State) : State :=
  { locals := s.locals.upd 6 (.int IntTy.i32 1), mem := s.mem, ro := s.ro }
abbrev cmA0 (s : State) : State :=
  { locals := s.locals.upd 6 (.int IntTy.i32 0), mem := s.mem, ro := s.ro }
abbrev cmBU (s : State) (pb po i : Nat) (P : Block) : State :=
  { locals := ((((((cmA s).locals.upd 7 (.ptr pb (po + i * 4))).upd 8
      (.f32 (pf32 P po (i * 4)))).upd 9 (.f64 (pf64 P po (i * 4)))).upd 10
      (.f64 (dabsM (pf64 P po (i * 4))))).upd 11 (.int IntTy.i32 1))
    mem := s.mem, ro := s.ro }
abbrev cmBS (s : State) (pb po i : Nat) (P : Block) : State :=
  { locals := ((((((cmA s).locals.upd 7 (.ptr pb (po + i * 4))).upd 8
      (.f32 (pf32 P po (i * 4)))).upd 9 (.f64 (pf64 P po (i * 4)))).upd 10
      (.f64 (dabsM (pf64 P po (i * 4))))).upd 11 (.int IntTy.i32 0))
    mem := s.mem, ro := s.ro }
abbrev cmCU (s : State) (pb po i : Nat) (P : Block) : State :=
  { locals := (cmBU s pb po i P).locals.upd 4
      (.f64 (dabsM (pf64 P po (i * 4))))
    mem := s.mem, ro := s.ro }
abbrev cmNext (s : State) (i : Nat) : State :=
  { locals := (s.locals.upd 12 (.int IntTy.u32 1)).upd 5
      (.int IntTy.u32 (cmInc i))
    mem := s.mem, ro := s.ro }

theorem cm_update_cons
    (s : State) (pb po i limit : Nat) (P : Block) (o : Outcome) (sF : State)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (h4 : s.locals 4 = some (.f64 (cmMax P po i)))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 4 ≤ P.length)
    (hi : i < limit)
    (hgt : Float.lt (Memory.f64Of (cmMax P po i))
      (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true)
    (hro : s.ro = false)
    (rest : BlockRunsCall prog (cmNext (cmCU s pb po i P) i) coordMaxFunc 1 o sF) :
    BlockRunsCall prog s coordMaxFunc 1 o sF := by
  have h1 : RunsCall prog s cmB1 (.jump 2) (cmA s) := by
    simpa [cmA] using coordmax_block1_jump2 s i limit h3 h5 hi
  have h2 : RunsCall prog (cmA s) cmB2 (.jump 4) (cmBU s pb po i P) := by
    have := coordmax_block2_jump4 (cmA s) pb po i P (cmMax P po i)
      (by simp [cmA, Locals.upd, h0])
      (by simp [cmA, Locals.upd, h5])
      (by simp [cmA, Locals.upd, h4])
      (by simp [cmA, hP])
      (by omega) hgt (by simp [cmA, hro])
    simpa [cmBU, cmA] using this
  have h4r : RunsCall prog (cmBU s pb po i P) cmB4 (.jump 5)
      (cmCU s pb po i P) := by
    have := coordmax_block4_jump5 (cmBU s pb po i P)
      (dabsM (pf64 P po (i * 4)))
      (by simp [cmBU, Locals.upd])
    simpa [cmCU, cmBU] using this
  have h5r : RunsCall prog (cmCU s pb po i P) cmB5 (.jump 1)
      (cmNext (cmCU s pb po i P) i) := by
    have := coordmax_block5_jump1 (cmCU s pb po i P) i
      (by simp [cmCU, cmBU, Locals.upd, h5])
    simpa [cmNext] using this
  exact BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := cmA s)
    (by simpa [cmB1_eq] using h1)
    (BlockRunsCall.jump (s := cmA s) (l := 2) (l' := 4) (s' := cmBU s pb po i P)
      (by simpa [cmB2_eq] using h2)
      (BlockRunsCall.jump (s := cmBU s pb po i P) (l := 4) (l' := 5)
        (s' := cmCU s pb po i P) (by simpa [cmB4_eq] using h4r)
        (BlockRunsCall.jump (s := cmCU s pb po i P) (l := 5) (l' := 1)
          (s' := cmNext (cmCU s pb po i P) i) (by simpa [cmB5_eq] using h5r)
          rest)))

theorem cm_skip_cons
    (s : State) (pb po i limit : Nat) (P : Block) (o : Outcome) (sF : State)
    (h0 : s.locals 0 = some (.ptr pb po))
    (h3 : s.locals 3 = some (.int IntTy.u32 limit))
    (h5 : s.locals 5 = some (.int IntTy.u32 i))
    (h4 : s.locals 4 = some (.f64 (cmMax P po i)))
    (hP : s.mem pb = some P)
    (hlen : po + i * 4 + 4 ≤ P.length)
    (hi : i < limit)
    (hgt : Float.lt (Memory.f64Of (cmMax P po i))
      (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false)
    (hro : s.ro = false)
    (rest : BlockRunsCall prog (cmNext (cmBS s pb po i P) i) coordMaxFunc 1 o sF) :
    BlockRunsCall prog s coordMaxFunc 1 o sF := by
  have h1 : RunsCall prog s cmB1 (.jump 2) (cmA s) := by
    simpa [cmA] using coordmax_block1_jump2 s i limit h3 h5 hi
  have h2 : RunsCall prog (cmA s) cmB2 (.jump 5) (cmBS s pb po i P) := by
    have := coordmax_block2_jump5 (cmA s) pb po i P (cmMax P po i)
      (by simp [cmA, Locals.upd, h0])
      (by simp [cmA, Locals.upd, h5])
      (by simp [cmA, Locals.upd, h4])
      (by simp [cmA, hP])
      (by omega) hgt (by simp [cmA, hro])
    simpa [cmBS, cmA] using this
  have h5r : RunsCall prog (cmBS s pb po i P) cmB5 (.jump 1)
      (cmNext (cmBS s pb po i P) i) := by
    have := coordmax_block5_jump1 (cmBS s pb po i P) i
      (by simp [cmBS, Locals.upd, h5])
    simpa [cmNext] using this
  exact BlockRunsCall.jump (s := s) (l := 1) (l' := 2) (s' := cmA s)
    (by simpa [cmB1_eq] using h1)
    (BlockRunsCall.jump (s := cmA s) (l := 2) (l' := 5) (s' := cmBS s pb po i P)
      (by simpa [cmB2_eq] using h2)
      (BlockRunsCall.jump (s := cmBS s pb po i P) (l := 5) (l' := 1)
        (s' := cmNext (cmBS s pb po i P) i) (by simpa [cmB5_eq] using h5r)
        rest))


inductive CoordMaxLoop (P : Block) (pb po limit : Nat) : Nat → Nat → State → Prop where
  | done {i acc s}
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h5 : s.locals 5 = some (.int IntTy.u32 i))
      (h4 : s.locals 4 = some (.f64 acc))
      (hk : i = limit) (hinv : acc = cmMax P po i) :
      CoordMaxLoop P pb po limit i acc s
  | update {i acc s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h5 : s.locals 5 = some (.int IntTy.u32 i))
      (h4 : s.locals 4 = some (.f64 acc))
      (hP : s.mem pb = some P)
      (hlen : po + i * 4 + 4 ≤ P.length)
      (hi : i < limit)
      (hgt : Float.lt (Memory.f64Of acc)
        (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true)
      (hro : s.ro = false)
      (hinv : acc = cmMax P po i)
      (next : CoordMaxLoop P pb po limit (i + 1)
        (dabsM (pf64 P po (i * 4))) (cmNext (cmCU s pb po i P) i)) :
      CoordMaxLoop P pb po limit i acc s
  | skip {i acc s}
      (h0 : s.locals 0 = some (.ptr pb po))
      (h3 : s.locals 3 = some (.int IntTy.u32 limit))
      (h5 : s.locals 5 = some (.int IntTy.u32 i))
      (h4 : s.locals 4 = some (.f64 acc))
      (hP : s.mem pb = some P)
      (hlen : po + i * 4 + 4 ≤ P.length)
      (hi : i < limit)
      (hgt : Float.lt (Memory.f64Of acc)
        (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false)
      (hro : s.ro = false)
      (hinv : acc = cmMax P po i)
      (next : CoordMaxLoop P pb po limit (i + 1) acc (cmNext (cmBS s pb po i P) i)) :
      CoordMaxLoop P pb po limit i acc s

theorem coordmax_loop_sound {P : Block} {pb po limit i acc : Nat} {s : State}
    (h : CoordMaxLoop P pb po limit i acc s) :
    ∃ v sFinal, BlockRunsCall prog s coordMaxFunc 1
      (.ret (some (.f64 v))) sFinal := by
  induction h with
  | @done i acc s h3 h5 h4 hk hinv =>
      let u1 : State := { s with locals := s.locals.upd 6 (.int IntTy.i32 0) }
      let u2 : State := u1
      have hlt : StepCall prog s (.bin 6 .lt (some IntTy.u32) 5 3) .normal u1 := by
        apply StepCall.lift
        apply StepF.bin (va := .int IntTy.u32 i) (vb := .int IntTy.u32 limit)
          (v := .int IntTy.i32 0)
        · simpa [u1, Locals.upd] using h5
        · simpa [u1, Locals.upd] using h3
        · simp [Memory.evalBin, Memory.boolVal, IntTy.toInt, IntTy.u32, IntTy.i32]
          omega
      have hbr : StepCall prog u1 (.branch 6 2 3) (.jump 3) u1 := by
        apply StepCall.lift
        apply StepF.branch (v := .int IntTy.i32 0) (b := false)
        · simp [u1, Locals.upd]
        · simp [Memory.truthy]
      have hret : StepCall prog u1 (.ret (some 4)) (.ret (some (.f64 acc))) u1 := by
        apply StepCall.lift
        apply StepF.retSome
        simp [u1, u2, Locals.upd, h4]
      have hrun1 : RunsCall prog s cmB1 (.jump 3) u1 := by
        unfold cmB1
        exact RunsCall.step hlt (RunsCall.stop hbr (by simp))
      have hrun3 : RunsCall prog u1 cmB3 (.ret (some (.f64 acc))) u1 := by
        unfold cmB3
        exact RunsCall.stop hret (by simp)
      exact ⟨acc, u1, BlockRunsCall.jump (s := s) (l := 1) (l' := 3) (s' := u1)
        (by simpa [cmB1_eq] using hrun1)
        (BlockRunsCall.ret (s := u1) (l := 3) (by simpa [cmB3_eq] using hrun3))⟩
  | @update i acc s h0 h3 h5 h4 hP hlen hi hgt hro hinv next ih =>
      obtain ⟨v, sF, hF⟩ := ih
      have h4' : s.locals 4 = some (.f64 (cmMax P po i)) := by simpa [hinv] using h4
      have hgt' : Float.lt (Memory.f64Of (cmMax P po i))
          (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = true := by simpa [hinv] using hgt
      exact ⟨v, sF, cm_update_cons s pb po i limit P _ sF h0 h3 h5 h4' hP hlen hi hgt' hro hF⟩
  | @skip i acc s h0 h3 h5 h4 hP hlen hi hgt hro hinv next ih =>
      obtain ⟨v, sF, hF⟩ := ih
      have h4' : s.locals 4 = some (.f64 (cmMax P po i)) := by simpa [hinv] using h4
      have hgt' : Float.lt (Memory.f64Of (cmMax P po i))
          (Memory.f64Of (dabsM (pf64 P po (i * 4)))) = false := by simpa [hinv] using hgt
      exact ⟨v, sF, cm_skip_cons s pb po i limit P _ sF h0 h3 h5 h4' hP hlen hi hgt' hro hF⟩

end Obj.C0
