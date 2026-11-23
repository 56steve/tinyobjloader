import Obj.C.Proofs.ObjOutCells
import Obj.C.Proofs.ObjTessProject
import Obj.C.Proofs.ObjRun2dLoop3
import Obj.C.Proofs.ObjTessCoreBodyCheck
import Obj.C.Proofs.ObjTessCoreTail
import Obj.C.Proofs.ObjTessCoreBodyCheck
import Obj.C.Proofs.ObjProjCells
namespace Obj.C.Proofs
open Obj.C Obj

/-! #### The `_f` branch bodies (`projGoodF` / `projFallbackF`), used below -/

def projCentroidF : Stmt := (.seq (.set 5 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 4))) (.seq (.set 6 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 4))) (.set 7 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 4)))))
def projInitF : Stmt := (.seq (.set 9 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_f_loop0)
def projGF : Stmt := (.seq (.set 11 (.const (.f64 0))) (.seq (.set 12 (.const (.f64 0))) (.set 13 (.const (.f64 0)))))
def projNormalF : Stmt := (.ite (.bin .band (some ⟨32, false⟩) (.var 3) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4)))) (.seq (.set 11 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 4))) (.seq (.set 12 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 4))) (.set 13 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 4))))) (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_f_loop1))
def projLen2F : Stmt := (.set 22 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 11) (.var 11)) (.bin .mul (some ⟨64, false⟩) (.var 12) (.var 12))) (.bin .mul (some ⟨64, false⟩) (.var 13) (.var 13))))
def projCm2F : Stmt := (.set 23 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 8)))
def projThreshF : Stmt := (.set 24 (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 23) (.var 23)) (.const (.f64 4337655138388951980))))
def projGoodF : Stmt := (.seq (.seq (.set 25 (.var 11)) (.seq (.set 26 (.var 12)) (.set 27 (.var 13)))) (.seq (.seq (.set 28 (.call 41 [(.var 25)])) (.seq (.set 29 (.call 41 [(.var 26)])) (.set 30 (.call 41 [(.var 27)])))) (.seq (.seq (.set 31 (.const (.f64 0))) (.seq (.set 32 (.const (.f64 0))) (.set 33 (.const (.f64 0))))) (.seq (.ite (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30))) (.set 31 (.const (.f64 4607182418800017408))) (.ite (.bin .le none (.var 29) (.var 30)) (.set 32 (.const (.f64 4607182418800017408))) (.set 33 (.const (.f64 4607182418800017408))))) (.seq (.set 34 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 33)) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 32)))) (.seq (.set 35 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 31)) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 33)))) (.seq (.set 36 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 32)) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 31)))) (.seq (.set 37 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 36)) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 35)))) (.seq (.set 38 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 34)) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 36)))) (.seq (.set 39 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 35)) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 34)))) (.seq (.seq (.set 40 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_f_loop2) (.ret (some (.const (.int ⟨32, true⟩ 1)))))))))))))))
def projGuardF : Stmt := .ite (.land (.land (.call 42 [(.var 22)]) (.bin .gt none (.var 22) (.var 24))) (.bin .gt none (.var 22) (.const (.f64 0)))) projGoodF .skip
def projFallbackF : Stmt := (.seq (.seq (.set 44 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 4))) (.set 45 (.var 44))) (.seq (.seq (.set 46 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 4))) (.set 47 (.var 46))) (.seq (.seq (.set 48 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 4))) (.set 49 (.var 48))) (.seq (.seq (.set 50 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_f_loop3) (.seq (.set 54 (.bin .sub (some ⟨64, false⟩) (.var 45) (.var 44))) (.seq (.set 55 (.bin .sub (some ⟨64, false⟩) (.var 47) (.var 46))) (.seq (.set 56 (.bin .sub (some ⟨64, false⟩) (.var 49) (.var 48))) (.seq (.set 57 (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .lt none (.var 55) (.var 54)) (.set 57 (.const (.int ⟨32, true⟩ 1))) .skip) (.seq (.ite (.bin .lt none (.var 56) (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0))) (.var 54) (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 1))) (.var 55) (.var 56)))) (.set 57 (.const (.int ⟨32, true⟩ 2))) .skip) (.seq (.set 58 (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 59 (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 2))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))) (.seq (.seq (.set 60 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_f_loop4) (.ret (some (.const (.int ⟨32, true⟩ 0)))))))))))))))))

/-! ### `_f` (binary32) point loads — the base layer of the `_f` family

`tobj_tess_project_f` reads its input as real 4-byte `float`s, and `c2lean.py`
now emits genuine `.load .f32` for them (the `.f32` load *widens* to a
`double`-carried value via `F32.toF64`, which is faithful because the verified
core does all 2D work in `double`).

This file supplies:
* `load_f32_at` — a 4-byte `float` load at a known cell widens to `F32.toF64 f`;
* `PtsLoadF` — the `_f` analogue of `PtsLoad`;
* `proj1_loadsKF_exs` / `proj1_loadsJF_exs` — the three-load compositions for
  the `_f` Newell body, mirroring `proj1_loadsK_exs` / `proj1_loadsJ_exs`.

These are the prerequisites for the `_f` loop/body refinements (W2.2). -/

/-- A 4-byte `float` load at a known cell widens exactly as `F32.toF64`. -/
theorem load_f32_at (m : Mem) (b o : Nat) (blk : Block) (f : Nat)
    (hm : m b = some blk) (hl : o + 4 ≤ blk.length)
    (hx : (blk.drop o).take 4 = encodeLE 4 f) (hlt : f < 4294967296) :
    load m .f32 (.ptr b o) = .ok (.f64 (F32.toF64 f)) := by
  have hrb : readBytes m b o 4 = .ok (encodeLE 4 f) := by
    simp only [readBytes, hm]
    rw [if_pos hl, hx]
  have hsz : Ty.size .f32 = 4 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  have h4 : (256 : Nat) ^ 4 = 4294967296 := by decide
  rw [decodeLE_encodeLE, h4, Nat.mod_eq_of_lt hlt]
  rfl

/-- `load_f32_at` with the cell given by the *widened* value, which is how the
    `_f` loops state their hypotheses. -/
theorem load_f32_g (m : Mem) (b o : Nat) (blk : Block) (f w : Nat)
    (hm : m b = some blk) (hl : o + 4 ≤ blk.length)
    (hx : (blk.drop o).take 4 = encodeLE 4 f) (hlt : f < 4294967296)
    (hw : F32.toF64 f = w) :
    load m .f32 (.ptr b o) = .ok (.f64 w) := by
  rw [load_f32_at m b o blk f hm hl hx hlt, hw]

/-- `_f` point-array contents: the first `3n` 4-byte floats are `g`.  The
    values are the *exactly widened* binary32 patterns, matching what an
    `.f32` load yields. -/
abbrev PtsLoadF (m : Mem) (pb : Nat) (pblk : Block) (g : Nat → Nat) : Prop :=
  ∀ t, t * 4 + 4 ≤ pblk.length → load m .f32 (.ptr pb (t * 4)) = .ok (.f64 (g t))

/-- Composition of the three `a`-loads, single-precision variant. -/
theorem proj1_loadsKF_exs (s : State) (pb : Nat) (pblk : Block) (k : Nat) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (l14 : s.locals 14 = some (.int ⟨32, false⟩ k))
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k) * 4 + 4 ≤ pblk.length) (hb1' : (3 * k + 1) * 4 + 4 ≤ pblk.length)
    (hb2' : (3 * k + 2) * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj1LoadsKF 4) .normal s' ∧
      s'.locals 16 = some (.f64 (g (3 * k))) ∧
      s'.locals 17 = some (.f64 (g (3 * k + 1))) ∧
      s'.locals 18 = some (.f64 (g (3 * k + 2))) ∧
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → s'.locals j = s.locals j) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hk14 : EvE Gen.prog s (.var 14) (.int ⟨32, false⟩ k) := EvE.var l14
  have hidx0 := pts_idx_mul s pb pblk 4 14 k hv0 hm hk14 hk hb0
  -- set 16
  let s1 : State := { s with locals := s.locals.upd 16 (.f64 (g (3 * k))) }
  have h1 : ExS Gen.prog s (.set 16 (.load .f32 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14)) 4)))
      .normal s1 :=
    ExS.set (EvE.load hidx0 (hload (3 * k) hb0'))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by
    show (s.locals.upd 16 (.f64 (g (3 * k)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0
  have l14s1 : s1.locals 14 = some (.int ⟨32, false⟩ k) := by
    show (s.locals.upd 16 (.f64 (g (3 * k)))) 14 = _
    rw [Locals.upd_ne (h := by omega)]; exact l14
  have hidx1 := pts_idx_add1 s1 pb pblk 4 14 k (EvE.var l0s1) hm (EvE.var l14s1) hk hk1 hb1
  -- set 17
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.f64 (g (3 * k + 1))) }
  have h2 : ExS Gen.prog s1 (.set 17 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 4)))
      .normal s2 :=
    ExS.set (EvE.load hidx1 (hload (3 * k + 1) hb1'))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0s1
  have l14s2 : s2.locals 14 = some (.int ⟨32, false⟩ k) := by
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 14 = _
    rw [Locals.upd_ne (h := by omega)]; exact l14s1
  have hidx2 := pts_idx_add2 s2 pb pblk 4 14 k (EvE.var l0s2) hm (EvE.var l14s2) hk hk2 hb2
  -- set 18
  let s3 : State := { s2 with locals := s2.locals.upd 18 (.f64 (g (3 * k + 2))) }
  have h3 : ExS Gen.prog s2 (.set 18 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) 4)))
      .normal s3 :=
    ExS.set (EvE.load hidx2 (hload (3 * k + 2) hb2'))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold proj1LoadsKF
    exact ExS.seq h1 (ExS.seq h2 h3)
  · show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) 16 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 16 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s.locals.upd 16 (.f64 (g (3 * k)))) 16 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) 17 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 17 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) 18 = _
    rw [Locals.upd_same]
  · intro j hj16 hj17 hj18
    show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) j = s.locals j
    rw [Locals.upd_ne (h := hj18)]
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) j = s.locals j
    rw [Locals.upd_ne (h := hj17)]
    show (s.locals.upd 16 (.f64 (g (3 * k)))) j = s.locals j
    rw [Locals.upd_ne (h := hj16)]

/-- Composition of the three `b`-loads, single-precision variant. -/
theorem proj1_loadsJF_exs (s : State) (pb : Nat) (pblk : Block) (j : Nat) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (l15 : s.locals 15 = some (.int ⟨32, false⟩ j))
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hj : 3 * j < 4294967296) (hj1 : 3 * j + 1 < 4294967296)
    (hj2 : 3 * j + 2 < 4294967296)
    (hb0' : (3 * j) * 4 + 4 ≤ pblk.length) (hb1' : (3 * j + 1) * 4 + 4 ≤ pblk.length)
    (hb2' : (3 * j + 2) * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj1LoadsJF 4) .normal s' ∧
      s'.locals 19 = some (.f64 (g (3 * j))) ∧
      s'.locals 20 = some (.f64 (g (3 * j + 1))) ∧
      s'.locals 21 = some (.f64 (g (3 * j + 2))) ∧
      (∀ t, t ≠ 19 → t ≠ 20 → t ≠ 21 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hj15 : EvE Gen.prog s (.var 15) (.int ⟨32, false⟩ j) := EvE.var l15
  let s1 : State := { s with locals := s.locals.upd 19 (.f64 (g (3 * j))) }
  have h1 : ExS Gen.prog s (.set 19 (.load .f32 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15)) 4)))
      .normal s1 :=
    ExS.set (EvE.load (pts_idx_mul s pb pblk 4 15 j hv0 hm hj15 hj hb0) (hload (3 * j) hb0'))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by
    show (s.locals.upd 19 (.f64 (g (3 * j)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0
  have l15s1 : s1.locals 15 = some (.int ⟨32, false⟩ j) := by
    show (s.locals.upd 19 (.f64 (g (3 * j)))) 15 = _
    rw [Locals.upd_ne (h := by omega)]; exact l15
  let s2 : State := { s1 with locals := s1.locals.upd 20 (.f64 (g (3 * j + 1))) }
  have h2 : ExS Gen.prog s1 (.set 20 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 4)))
      .normal s2 :=
    ExS.set (EvE.load
      (pts_idx_add1 s1 pb pblk 4 15 j (EvE.var l0s1) hm (EvE.var l15s1) hj hj1 hb1)
      (hload (3 * j + 1) hb1'))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0s1
  have l15s2 : s2.locals 15 = some (.int ⟨32, false⟩ j) := by
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 15 = _
    rw [Locals.upd_ne (h := by omega)]; exact l15s1
  let s3 : State := { s2 with locals := s2.locals.upd 21 (.f64 (g (3 * j + 2))) }
  have h3 : ExS Gen.prog s2 (.set 21 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) 4)))
      .normal s3 :=
    ExS.set (EvE.load
      (pts_idx_add2 s2 pb pblk 4 15 j (EvE.var l0s2) hm (EvE.var l15s2) hj hj2 hb2)
      (hload (3 * j + 2) hb2'))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold proj1LoadsJF
    exact ExS.seq h1 (ExS.seq h2 h3)
  · show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) 19 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 19 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s.locals.upd 19 (.f64 (g (3 * j)))) 19 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) 20 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 20 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) 21 = _
    rw [Locals.upd_same]
  · intro t ht19 ht20 ht21
    show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) t = s.locals t
    rw [Locals.upd_ne (h := ht21)]
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) t = s.locals t
    rw [Locals.upd_ne (h := ht20)]
    show (s.locals.upd 19 (.f64 (g (3 * j)))) t = s.locals t
    rw [Locals.upd_ne (h := ht19)]

/-! ### W2.2 — the `_f` Newell loop (mirrors `proj1_body_exs` / `proj1_loop`) -/

theorem proj1_bodyF_exs (s : State) (pb : Nat) (pblk : Block) (n k j : Nat)
    (g : Nat → Nat) (nx ny nz : Nat)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l11 : s.locals 11 = some (.f64 nx)) (l12 : s.locals 12 = some (.f64 ny))
    (l13 : s.locals 13 = some (.f64 nz))
    (l14 : s.locals 14 = some (.int ⟨32, false⟩ k))
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hro : s.ro = false) (hn : n ≠ 0) (hj : j = (k + 1) % n)
    (hk1 : k + 1 < 4294967296)
    (hkk : 3 * k < 4294967296) (hkk1 : 3 * k + 1 < 4294967296)
    (hkk2 : 3 * k + 2 < 4294967296)
    (hjj : 3 * j < 4294967296) (hjj1 : 3 * j + 1 < 4294967296)
    (hjj2 : 3 * j + 2 < 4294967296)
    (hb0 : (3 * k) * 4 + 4 ≤ pblk.length) (hb1 : (3 * k + 1) * 4 + 4 ≤ pblk.length)
    (hb2 : (3 * k + 2) * 4 + 4 ≤ pblk.length)
    (hb3 : (3 * j) * 4 + 4 ≤ pblk.length) (hb4 : (3 * j + 1) * 4 + 4 ≤ pblk.length)
    (hb5 : (3 * j + 2) * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj1BodyF 4) .normal s' ∧
      s'.locals 11 = some (.f64 (newellStep g n k (nx, ny, nz)).1) ∧
      s'.locals 12 = some (.f64 (newellStep g n k (nx, ny, nz)).2.1) ∧
      s'.locals 13 = some (.f64 (newellStep g n k (nx, ny, nz)).2.2) ∧
      s'.locals 0 = some (.ptr pb 0) ∧
      s'.locals 1 = some (.int ⟨32, false⟩ n) ∧
      s'.locals 14 = some (.int ⟨32, false⟩ k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ t, t < 11 ∨ 21 < t → s'.locals t = s.locals t) := by
  -- set 15: j
  have hjv : EvE Gen.prog s (.bin .mod (some ⟨32, false⟩)
      (.bin .add (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 1)))
      (.var 1)) (.int ⟨32, false⟩ j) := by
    have h := proj1_j_eval s n k hn hk1 l14 l1
    rwa [← hj] at h
  let s1 : State := { s with locals := s.locals.upd 15 (.int ⟨32, false⟩ j) }
  have hsetJ : ExS Gen.prog s proj1SetJ .normal s1 := ExS.set hjv
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by simpa [s1, Locals.upd_ne] using l0
  have l14s1 : s1.locals 14 = some (.int ⟨32, false⟩ k) := by simpa [s1, Locals.upd_ne] using l14
  have l15s1 : s1.locals 15 = some (.int ⟨32, false⟩ j) := by simpa [s1, Locals.upd_same]
  have l11s1 : s1.locals 11 = some (.f64 nx) := by simpa [s1, Locals.upd_ne] using l11
  have l12s1 : s1.locals 12 = some (.f64 ny) := by simpa [s1, Locals.upd_ne] using l12
  have l13s1 : s1.locals 13 = some (.f64 nz) := by simpa [s1, Locals.upd_ne] using l13
  -- loads of a
  obtain ⟨s2, hexs2, a16, a17, a18, hunt2, hm2, hro2⟩ :=
    proj1_loadsKF_exs s1 pb pblk k g l0s1 l14s1 hm hload hkk hkk1 hkk2 hb0 hb1 hb2
  have hms2 : s2.mem pb = some pblk := by rw [hm2]; exact hm
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by rw [hunt2 0 (by omega) (by omega) (by omega)]; exact l0s1
  have l15s2 : s2.locals 15 = some (.int ⟨32, false⟩ j) := by
    rw [hunt2 15 (by omega) (by omega) (by omega)]; exact l15s1
  have l11s2 : s2.locals 11 = some (.f64 nx) := by
    rw [hunt2 11 (by omega) (by omega) (by omega)]; exact l11s1
  have l12s2 : s2.locals 12 = some (.f64 ny) := by
    rw [hunt2 12 (by omega) (by omega) (by omega)]; exact l12s1
  have l13s2 : s2.locals 13 = some (.f64 nz) := by
    rw [hunt2 13 (by omega) (by omega) (by omega)]; exact l13s1
  have hload2 : PtsLoadF s2.mem pb pblk g := by rw [hm2]; exact hload
  -- loads of b
  obtain ⟨s3, hexs3, b19, b20, b21, hunt3, hm3, hro3⟩ :=
    proj1_loadsJF_exs s2 pb pblk j g l0s2 l15s2 hms2 hload2 hjj hjj1 hjj2 hb3 hb4 hb5
  · -- acc
    have l11s3 : s3.locals 11 = some (.f64 nx) := by
      rw [hunt3 11 (by omega) (by omega) (by omega)]; exact l11s2
    have l12s3 : s3.locals 12 = some (.f64 ny) := by
      rw [hunt3 12 (by omega) (by omega) (by omega)]; exact l12s2
    have l13s3 : s3.locals 13 = some (.f64 nz) := by
      rw [hunt3 13 (by omega) (by omega) (by omega)]; exact l13s2
    have a16' : s3.locals 16 = some (.f64 (g (3 * k))) := by
      rw [hunt3 16 (by omega) (by omega) (by omega)]; exact a16
    have a17' : s3.locals 17 = some (.f64 (g (3 * k + 1))) := by
      rw [hunt3 17 (by omega) (by omega) (by omega)]; exact a17
    have a18' : s3.locals 18 = some (.f64 (g (3 * k + 2))) := by
      rw [hunt3 18 (by omega) (by omega) (by omega)]; exact a18
    obtain ⟨s4, hexs4, c11, c12, c13, hunt4, hm4, hro4⟩ :=
      proj1_accD_exs s3 g n k j nx ny nz hj l11s3 l12s3 l13s3 a16' a17' a18' b19 b20 b21
    refine ⟨s4, ?_, c11, c12, c13, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold proj1BodyF
      exact ExS.seq hsetJ (ExS.seq hexs2 (ExS.seq hexs3 hexs4))
    · rw [hunt4 0 (by omega) (by omega) (by omega)]
      rw [hunt3 0 (by omega) (by omega) (by omega)]
      rw [hunt2 0 (by omega) (by omega) (by omega)]
      exact l0s1
    · rw [hunt4 1 (by omega) (by omega) (by omega)]
      rw [hunt3 1 (by omega) (by omega) (by omega)]
      rw [hunt2 1 (by omega) (by omega) (by omega)]
      simpa [s1, Locals.upd_ne] using l1
    · rw [hunt4 14 (by omega) (by omega) (by omega)]
      rw [hunt3 14 (by omega) (by omega) (by omega)]
      rw [hunt2 14 (by omega) (by omega) (by omega)]
      exact l14s1
    · rw [hm4, hm3, hm2]
    · rw [hro4, hro3, hro2]
    · intro t ht
      rw [hunt4 t (by omega) (by omega) (by omega)]
      rw [hunt3 t (by omega) (by omega) (by omega)]
      rw [hunt2 t (by omega) (by omega) (by omega)]
      show (s.locals.upd 15 (.int ⟨32, false⟩ j)) t = s.locals t
      rw [Locals.upd_ne (l := s.locals) (i := 15) (j := t) (v := .int ⟨32, false⟩ j)
        (h := by omega)]

theorem proj1_loopF (g : Nat → Nat) (mem : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : mem pb = some pblk)
    (hload : PtsLoadF mem pb pblk g)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h14 : s.locals 14 = some (.int ⟨32, false⟩ 0))
    (h11 : s.locals 11 = some (.f64 0)) (h12 : s.locals 12 = some (.f64 0))
    (h13 : s.locals 13 = some (.f64 0))
    (hmem : s.mem = mem) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (proj1BodyF 4) .brk) proj1Step) .normal sf ∧
      sf.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      sf.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      sf.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧
      sf.mem = mem ∧ sf.ro = false ∧
      (∀ t, t < 11 ∨ 21 < t → sf.locals t = s.locals t) := by
  let P : Nat → State → Prop := fun m st => Proj1Inv mem pb 4 n g s m st
  have hfold0 : newellFold g n (0, 0, 0) (n - n) = (0, 0, 0) := by
    rw [show n - n = 0 from by omega, newellFold_zero]
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, h0, h1, ?_, ?_, ?_, ?_, hmem, hro, ?_⟩
    · rw [show n - n = 0 from by omega]; exact h14
    · rw [hfold0]; exact h11
    · rw [hfold0]; exact h12
    · rw [hfold0]; exact h13
    · intro t _; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (proj1BodyF 4) .brk) .normal sA ∧
      ExS Gen.prog sA proj1Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, l0s, l1s, l14s, l11s, l12s, l13s, hms, hros, frs⟩ := hs
    have hlt : n - (m + 1) < n := by omega
    have hk1 : n - (m + 1) + 1 < 4294967296 := by omega
    have hk3 : 3 * (n - (m + 1)) < 4294967296 := by omega
    have hk31 : 3 * (n - (m + 1)) + 1 < 4294967296 := by omega
    have hk32 : 3 * (n - (m + 1)) + 2 < 4294967296 := by omega
    have hjn : (n - (m + 1) + 1) % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
    have hj3 : 3 * ((n - (m + 1) + 1) % n) < 4294967296 := by omega
    have hj31 : 3 * ((n - (m + 1) + 1) % n) + 1 < 4294967296 := by omega
    have hj32 : 3 * ((n - (m + 1) + 1) % n) + 2 < 4294967296 := by omega
    have hmle' : m + 1 ≤ n := by omega
    have hidx0 : 3 * (n - (m + 1)) ≤ 3 * n := by omega
    have hidx1 : 3 * (n - (m + 1)) + 1 ≤ 3 * n := by omega
    have hidx2 : 3 * (n - (m + 1)) + 2 ≤ 3 * n := by omega
    have hb0 : (3 * (n - (m + 1))) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1))) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * (n - (m + 1)) + 1) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * (n - (m + 1)) + 2) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb3 : (3 * ((n - (m + 1) + 1) % n)) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * ((n - (m + 1) + 1) % n)) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb4 : (3 * ((n - (m + 1) + 1) % n) + 1) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * ((n - (m + 1) + 1) % n) + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb5 : (3 * ((n - (m + 1) + 1) % n) + 2) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * ((n - (m + 1) + 1) % n) + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (boolVal true) := by
      have h := proj1_guard_eval st n (n - (m + 1)) l1s l14s
      rw [decide_eq_true_eq.mpr hlt] at h
      exact h
    have hmemst : st.mem pb = some pblk := by rw [hms]; exact hm
    have hloadst : PtsLoadF st.mem pb pblk g := by rw [hms]; exact hload
    obtain ⟨sA, hbodyA, a11, a12, a13, a0, a1, a14, hmA, hroA, frA⟩ :=
      proj1_bodyF_exs st pb pblk n (n - (m + 1)) ((n - (m + 1) + 1) % n) g
        (newellFold g n (0, 0, 0) (n - (m + 1))).1
        (newellFold g n (0, 0, 0) (n - (m + 1))).2.1
        (newellFold g n (0, 0, 0) (n - (m + 1))).2.2
        l0s l1s l11s l12s l13s l14s hmemst hloadst hros hn rfl hk1
        hk3 hk31 hk32 hj3 hj31 hj32 hb0 hb1 hb2 hb3 hb4 hb5
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (proj1BodyF 4) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbodyA
    obtain ⟨sB, hinc, l14B, huntB, hmB, hroB⟩ :=
      proj1Step_exs sA (n - (m + 1)) hk1 a14
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfold : newellFold g n (0, 0, 0) (n - m)
        = newellStep g n (n - (m + 1)) (newellFold g n (0, 0, 0) (n - (m + 1))) := by
      rw [show n - m = n - (m + 1) + 1 from by omega, newellFold_succ]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; exact a0
    · rw [huntB 1 (by omega), a1]
    · rw [l14B]
      rw [show n - (m + 1) + 1 = n - m from by omega]
    · rw [huntB 11 (by omega), a11, hfold]
    · rw [huntB 12 (by omega), a12, hfold]
    · rw [huntB 13 (by omega), a13, hfold]
    · rw [hmB, hmA]; exact hms
    · rw [hroB, hroA]; exact hros
    · intro t ht
      rw [huntB t (by omega), frA t ht]
      exact frs t ht
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 14) (.var 1)) (proj1BodyF 4) .brk) .brk s1 ∧
      s1.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      s1.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      s1.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧
      s1.mem = mem ∧ s1.ro = false ∧
      (∀ t, t < 11 ∨ 21 < t → s1.locals t = s.locals t) := by
    intro st hs
    obtain ⟨hmle, l0s, l1s, l14s, l11s, l12s, l13s, hms, hros, frs⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (boolVal false) := by
      have h := proj1_guard_eval st n (n - 0) l1s (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, by rw [hms], hros, frs⟩
    · rw [show n - 0 = n from by omega] at l11s; exact l11s
    · rw [show n - 0 = n from by omega] at l12s; exact l12s
    · rw [show n - 0 = n from by omega] at l13s; exact l13s
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      st.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      st.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧ st.mem = mem ∧
      st.ro = false ∧ (∀ t, t < 11 ∨ 21 < t → st.locals t = s.locals t))
    (n := n) (s := s) hinv0 hstep hexit

/-! ### `f64Min`, `pts[3k+0]`, and the bbox (loop 3) step -/

/-- **The generated `_f` loop 1** (`Gen.tobj_tess_project_f_loop1`) refines
    `newellFold`, by `proj1BodyF_ast` + `proj1_loopF`. -/
theorem proj1_loopF_gen (g : Nat → Nat) (mem : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : mem pb = some pblk)
    (hload : PtsLoadF mem pb pblk g)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h14 : s.locals 14 = some (.int ⟨32, false⟩ 0))
    (h11 : s.locals 11 = some (.f64 0)) (h12 : s.locals 12 = some (.f64 0))
    (h13 : s.locals 13 = some (.f64 0))
    (hmem : s.mem = mem) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_project_f_loop1 .normal sf ∧
      sf.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      sf.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      sf.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧
      sf.mem = mem ∧ sf.ro = false ∧
      (∀ t, t < 11 ∨ 21 < t → sf.locals t = s.locals t) := by
  rw [proj1BodyF_ast]
  exact proj1_loopF g mem pb pblk n hn hn32 hm hload hbnd s h0 h1 h14 h11 h12 h13 hmem hro

/-! ### W2.2 — the `_f` bbox loop (loop 3) -/

theorem proj3_bodyF_exs (s : State) (pb : Nat) (pblk : Block) (k : Nat) (g : Nat → Nat)
    (m0 x0 m1 x1 m2 x2 : Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (lk : s.locals 50 = some (.int ⟨32, false⟩ k))
    (hmem : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (l44 : s.locals 44 = some (.f64 m0)) (l45 : s.locals 45 = some (.f64 x0))
    (l46 : s.locals 46 = some (.f64 m1)) (l47 : s.locals 47 = some (.f64 x1))
    (l48 : s.locals 48 = some (.f64 m2)) (l49 : s.locals 49 = some (.f64 x2))
    (h0 : f64IsNaN m0 = false) (h0' : f64IsNaN x0 = false)
    (h1 : f64IsNaN m1 = false) (h1' : f64IsNaN x1 = false)
    (h2 : f64IsNaN m2 = false) (h2' : f64IsNaN x2 = false)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hro : s.ro = false) (hk : 3 * k < 4294967296)
    (hk1 : 3 * k + 1 < 4294967296) (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k + 0) * 4 + 4 ≤ pblk.length) (hb1' : (3 * k + 1) * 4 + 4 ≤ pblk.length)
    (hb2' : (3 * k + 2) * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj3BodyF 4) .normal s' ∧
      s'.locals 44 = some (.f64 (f64Min m0 (g (3 * k)))) ∧
      s'.locals 45 = some (.f64 (f64Max x0 (g (3 * k)))) ∧
      s'.locals 46 = some (.f64 (f64Min m1 (g (3 * k + 1)))) ∧
      s'.locals 47 = some (.f64 (f64Max x1 (g (3 * k + 1)))) ∧
      s'.locals 48 = some (.f64 (f64Min m2 (g (3 * k + 2)))) ∧
      s'.locals 49 = some (.f64 (f64Max x2 (g (3 * k + 2)))) ∧
      s'.locals 0 = some (.ptr pb 0) ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 50 = some (.int ⟨32, false⟩ k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ t, t < 44 ∨ 53 < t → s'.locals t = s.locals t) := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hk50 : EvE Gen.prog s (.var 50) (.int ⟨32, false⟩ k) := EvE.var lk
  have hidx0 := pts_idx_add0 s pb pblk 4 50 k hv0 hmem hk50 hk hb0
  obtain ⟨s1, hset1, l51, u1, hm1, hr1⟩ :=
    set_exs_untouched s 51 _ (.f64 (g (3 * k + 0))) (EvE.load hidx0 (hload _ hb0'))
  have l44s1 : s1.locals 44 = some (.f64 m0) := by rw [u1 44 (by omega)]; exact l44
  obtain ⟨s2, hmin44, l44', u2, hm2, hr2⟩ :=
    minStep_untouched s1 44 51 (g (3 * k + 0)) m0 (hfin _) h0 l44s1 l51
  have l45s2 : s2.locals 45 = some (.f64 x0) := by
    rw [u2 45 (by omega), u1 45 (by omega)]; exact l45
  have l51s2 : s2.locals 51 = some (.f64 (g (3 * k + 0))) := by
    rw [u2 51 (by omega)]; exact l51
  obtain ⟨s3, hmax45, l45', u3, hm3, hr3⟩ :=
    maxStep_untouched s2 45 51 (g (3 * k + 0)) x0 (hfin _) h0' l45s2 l51s2
  have l0s3 : s3.locals 0 = some (.ptr pb 0) := by
    rw [u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]; exact l0
  have lks3 : s3.locals 50 = some (.int ⟨32, false⟩ k) := by
    rw [u3 50 (by omega), u2 50 (by omega), u1 50 (by omega)]; exact lk
  have hmem3 : s3.mem pb = some pblk := by rw [hm3, hm2, hm1]; exact hmem
  have hload3 : PtsLoadF s3.mem pb pblk g := by rw [hm3, hm2, hm1]; exact hload
  have hidx1 := pts_idx_add1 s3 pb pblk 4 50 k (EvE.var l0s3) hmem3 (EvE.var lks3) hk hk1 hb1
  obtain ⟨s4, hset4, l52, u4, hm4, hr4⟩ :=
    set_exs_untouched s3 52 _ (.f64 (g (3 * k + 1))) (EvE.load hidx1 (hload3 _ hb1'))
  have l46s4 : s4.locals 46 = some (.f64 m1) := by
    rw [u4 46 (by omega), u3 46 (by omega), u2 46 (by omega), u1 46 (by omega)]; exact l46
  obtain ⟨s5, hmin46, l46', u5, hm5, hr5⟩ :=
    minStep_untouched s4 46 52 (g (3 * k + 1)) m1 (hfin _) h1 l46s4 l52
  have l47s5 : s5.locals 47 = some (.f64 x1) := by
    rw [u5 47 (by omega), u4 47 (by omega), u3 47 (by omega), u2 47 (by omega), u1 47 (by omega)]
    exact l47
  have l52s5 : s5.locals 52 = some (.f64 (g (3 * k + 1))) := by rw [u5 52 (by omega)]; exact l52
  obtain ⟨s6, hmax47, l47', u6, hm6, hr6⟩ :=
    maxStep_untouched s5 47 52 (g (3 * k + 1)) x1 (hfin _) h1' l47s5 l52s5
  have l0s6 : s6.locals 0 = some (.ptr pb 0) := by
    rw [u6 0 (by omega), u5 0 (by omega), u4 0 (by omega), u3 0 (by omega), u2 0 (by omega),
      u1 0 (by omega)]
    exact l0
  have lks6 : s6.locals 50 = some (.int ⟨32, false⟩ k) := by
    rw [u6 50 (by omega), u5 50 (by omega), u4 50 (by omega), u3 50 (by omega), u2 50 (by omega),
      u1 50 (by omega)]
    exact lk
  have hmem6 : s6.mem pb = some pblk := by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hmem
  have hload6 : PtsLoadF s6.mem pb pblk g := by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hload
  have hidx2 := pts_idx_add2 s6 pb pblk 4 50 k (EvE.var l0s6) hmem6 (EvE.var lks6) hk hk2 hb2
  obtain ⟨s7, hset7, l53, u7, hm7, hr7⟩ :=
    set_exs_untouched s6 53 _ (.f64 (g (3 * k + 2))) (EvE.load hidx2 (hload6 _ hb2'))
  have l48s7 : s7.locals 48 = some (.f64 m2) := by
    rw [u7 48 (by omega), u6 48 (by omega), u5 48 (by omega), u4 48 (by omega), u3 48 (by omega),
      u2 48 (by omega), u1 48 (by omega)]
    exact l48
  obtain ⟨s8, hmin48, l48', u8, hm8, hr8⟩ :=
    minStep_untouched s7 48 53 (g (3 * k + 2)) m2 (hfin _) h2 l48s7 l53
  have l49s8 : s8.locals 49 = some (.f64 x2) := by
    rw [u8 49 (by omega), u7 49 (by omega), u6 49 (by omega), u5 49 (by omega), u4 49 (by omega),
      u3 49 (by omega), u2 49 (by omega), u1 49 (by omega)]
    exact l49
  have l53s8 : s8.locals 53 = some (.f64 (g (3 * k + 2))) := by rw [u8 53 (by omega)]; exact l53
  obtain ⟨s9, hmax49, l49', u9, hm9, hr9⟩ :=
    maxStep_untouched s8 49 53 (g (3 * k + 2)) x2 (hfin _) h2' l49s8 l53s8
  refine ⟨s9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold proj3BodyF
    exact ExS.seq hset1 (ExS.seq hmin44 (ExS.seq hmax45 (ExS.seq hset4
      (ExS.seq hmin46 (ExS.seq hmax47 (ExS.seq hset7 (ExS.seq hmin48 hmax49)))))))
  · rw [u9 44 (by omega), u8 44 (by omega), u7 44 (by omega), u6 44 (by omega), u5 44 (by omega),
      u4 44 (by omega), u3 44 (by omega)]; exact l44'
  · rw [u9 45 (by omega), u8 45 (by omega), u7 45 (by omega), u6 45 (by omega), u5 45 (by omega),
      u4 45 (by omega)]; exact l45'
  · rw [u9 46 (by omega), u8 46 (by omega), u7 46 (by omega), u6 46 (by omega)]
    exact l46'
  · rw [u9 47 (by omega), u8 47 (by omega), u7 47 (by omega)]; exact l47'
  · rw [u9 48 (by omega)]; exact l48'
  · exact l49'
  · rw [u9 0 (by omega), u8 0 (by omega), u7 0 (by omega), u6 0 (by omega), u5 0 (by omega),
      u4 0 (by omega), u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]
    exact l0
  · rw [u9 1 (by omega), u8 1 (by omega), u7 1 (by omega), u6 1 (by omega), u5 1 (by omega),
      u4 1 (by omega), u3 1 (by omega), u2 1 (by omega), u1 1 (by omega)]
  · rw [u9 50 (by omega), u8 50 (by omega), u7 50 (by omega), u6 50 (by omega), u5 50 (by omega),
      u4 50 (by omega), u3 50 (by omega), u2 50 (by omega), u1 50 (by omega)]
    exact lk
  · rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · constructor
    · rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
    · intro t ht
      rw [u9 t (by omega), u8 t (by omega), u7 t (by omega), u6 t (by omega), u5 t (by omega),
        u4 t (by omega), u3 t (by omega), u2 t (by omega), u1 t (by omega)]

/-! ### W2.2 — the `_f` fallback loop (loop 4) -/

theorem proj4_bodyF_exs (s : State) (qb : Nat) (qblk : Block) (pb po wb : Nat)
    (pblk : Block) (k d : Nat)
    (g : Nat → Nat) (cx cy cz : Nat)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 cx)) (l6 : s.locals 6 = some (.f64 cy))
    (l7 : s.locals 7 = some (.f64 cz))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (l60 : s.locals 60 = some (.int ⟨32, false⟩ k))
    (hq : s.mem qb = some qblk)
    (hmpts : s.mem pb = some pblk)
    (hmw : WCell s.mem wb pb po)
    (hload : PtsLoadF s.mem qb qblk g)
    (hne : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hd : d < 2147483648)
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k + 0) * 4 + 4 ≤ qblk.length) (hb1' : (3 * k + 1) * 4 + 4 ≤ qblk.length)
    (hb2' : (3 * k + 2) * 4 + 4 ≤ qblk.length)
    (hk2u : 2 * k < 4294967296) (hk21u : 2 * k + 1 < 4294967296)
    (hp2d : po + (16 * k + 16) ≤ pblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (proj4BodyF 4) .normal s' ∧
      s'.mem pb = some (splice (splice pblk (po + 16 * k) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).1))
        (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).2)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧ s'.locals 7 = s.locals 7 ∧
      s'.locals 57 = s.locals 57 ∧ s'.locals 60 = s.locals 60 ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr qb 0) := EvE.var l0
  have hk60 : EvE Gen.prog s (.var 60) (.int ⟨32, false⟩ k) := EvE.var l60
  -- loads
  obtain ⟨s1, h1, l61, u1, hm1, hr1⟩ :=
    set_exs_untouched s 61 _ (.f64 (g (3 * k + 0)))
      (EvE.load (pts_idx_add0 s qb qblk 4 60 k (EvE.var l0) hq hk60 hk hb0) (hload _ hb0'))
  have hload1 : PtsLoadF s1.mem qb qblk g := by rw [hm1]; exact hload
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by omega)]; exact l0
  have lk60s1 : s1.locals 60 = some (.int ⟨32, false⟩ k) := by rw [u1 60 (by omega)]; exact l60
  obtain ⟨s2, h2, l62, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 62 _ (.f64 (g (3 * k + 1)))
      (EvE.load (pts_idx_add1 s1 qb qblk 4 60 k (EvE.var l0s1)
        (by rw [hm1]; exact hq) (EvE.var lk60s1) hk hk1 hb1)
        (hload1 _ hb1'))
  have hload2 : PtsLoadF s2.mem qb qblk g := by rw [hm2]; exact hload1
  have l0s2 : s2.locals 0 = some (.ptr qb 0) := by rw [u2 0 (by omega), u1 0 (by omega)]; exact l0
  have lk60s2 : s2.locals 60 = some (.int ⟨32, false⟩ k) := by
    rw [u2 60 (by omega), u1 60 (by omega)]; exact l60
  obtain ⟨s3, h3, l63, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 63 _ (.f64 (g (3 * k + 2)))
      (EvE.load (pts_idx_add2 s2 qb qblk 4 60 k (EvE.var l0s2)
        (by rw [hm2]; exact (by rw [hm1]; exact hq)) (EvE.var lk60s2) hk hk2 hb2)
        (hload2 _ hb2'))
  have l57s3 : s3.locals 57 = some (.int ⟨32, true⟩ d) := by
    rw [u3 57 (by omega), u2 57 (by omega), u1 57 (by omega)]; exact l57
  have l61s3 : s3.locals 61 = some (.f64 (g (3 * k + 0))) := by
    rw [u3 61 (by omega), u2 61 (by omega)]; exact l61
  have l62s3 : s3.locals 62 = some (.f64 (g (3 * k + 1))) := by
    rw [u3 62 (by omega)]; exact l62
  -- set 64
  obtain ⟨s4, h4, l64, u4, hm4, hr4⟩ :=
    cond_sel0_exs s3 d (g (3 * k + 0)) (g (3 * k + 1)) 64 l57s3 l61s3 l62s3 hd
  have l57s4 : s4.locals 57 = some (.int ⟨32, true⟩ d) := by rw [u4 57 (by omega)]; exact l57s3
  have l63s4 : s4.locals 63 = some (.f64 (g (3 * k + 2))) := by rw [u4 63 (by omega)]; exact l63
  have l62s4 : s4.locals 62 = some (.f64 (g (3 * k + 1))) := by rw [u4 62 (by omega)]; exact l62s3
  -- set 65
  obtain ⟨s5, h5, l65, u5, hm5, hr5⟩ :=
    cond_sel2_exs s4 d (g (3 * k + 1)) (g (3 * k + 2)) 65 l57s4 l62s4 l63s4 hd
  have l57s5 : s5.locals 57 = some (.int ⟨32, true⟩ d) := by rw [u5 57 (by omega)]; exact l57s4
  have l64s5 : s5.locals 64 = some (.f64 (if d = 0 then g (3 * k + 1) else g (3 * k))) := by
    rw [u5 64 (by omega)]; exact l64
  have l65s5 : s5.locals 65 = some (.f64 (if d = 2 then g (3 * k + 1) else g (3 * k + 2))) := l65
  have l4s5 : s5.locals 4 = some (.ptr wb 0) := by
    rw [u5 4 (by omega), u4 4 (by omega), u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]; exact l4
  have l5s5 : s5.locals 5 = some (.f64 cx) := by
    rw [u5 5 (by omega), u4 5 (by omega), u3 5 (by omega), u2 5 (by omega), u1 5 (by omega)]; exact l5
  have l6s5 : s5.locals 6 = some (.f64 cy) := by
    rw [u5 6 (by omega), u4 6 (by omega), u3 6 (by omega), u2 6 (by omega), u1 6 (by omega)]; exact l6
  have l7s5 : s5.locals 7 = some (.f64 cz) := by
    rw [u5 7 (by omega), u4 7 (by omega), u3 7 (by omega), u2 7 (by omega), u1 7 (by omega)]; exact l7
  have l60s5 : s5.locals 60 = some (.int ⟨32, false⟩ k) := by
    rw [u5 60 (by omega), u4 60 (by omega), u3 60 (by omega), u2 60 (by omega), u1 60 (by omega)]
    exact l60
  have hm5' : s5.mem = s.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  have hr5' : s5.ro = s.ro := by rw [hr5, hr4, hr3, hr2, hr1]
  -- store 0
  have hmw5W : WCell s5.mem wb pb po := by
    rw [hm5']; exact hmw
  obtain ⟨t5, hmw5⟩ := hmw5W
  have hmpts5 : s5.mem pb = some pblk := by rw [hm5']; exact hmpts
  have hidx0 := p2d_index0 s5 wb pb po t5 pblk k 60 l4s5 l60s5 hmw5 hmpts5 hpb hpo hk2u
    (by omega : po + (2 * k) * 8 ≤ pblk.length)
  have hval0 : EvE Gen.prog s5 (.bin .sub (some ⟨64, false⟩) (.var 64)
      (.cond dropIs0 (.var 6) (.var 5)))
      (.f64 (fallbackStep d g k (cx, cy, cz)).1) := by
    rw [fallbackStep_fst]
    exact store0_val_eval s5 d _ cx cy l57s5 l64s5 l5s5 l6s5 hd
  let b1 : Block := splice pblk (po + 16 * k) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).1)
  have hopen : po + 16 * k + 8 ≤ pblk.length := by omega
  let s6 : State := { s5 with mem := s5.mem.upd pb b1 }
  have h6 : ExS Gen.prog s5
      (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx0 60) 8)
        (.bin .sub (some ⟨64, false⟩) (.var 64) (.cond dropIs0 (.var 6) (.var 5))))
      .normal s6 := by
    unfold p2dIdx0
    exact p2d_store_at s5 pb pblk (po + 16 * k) _ _ _ hidx0 hval0
      (by rw [hr5']; exact hro) (by rw [hm5']; exact hmpts) hopen
  -- store 1 (from s6)
  have l4s6 : s6.locals 4 = some (.ptr wb 0) := l4s5
  have l60s6 : s6.locals 60 = some (.int ⟨32, false⟩ k) := l60s5
  have l57s6 : s6.locals 57 = some (.int ⟨32, true⟩ d) := l57s5
  have l65s6 : s6.locals 65 = some (.f64 (if d = 2 then g (3 * k + 1) else g (3 * k + 2))) := l65s5
  have l6s6 : s6.locals 6 = some (.f64 cy) := l6s5
  have l7s6 : s6.locals 7 = some (.f64 cz) := l7s5
  have hpb1 : s6.mem pb = some b1 := by
    show (s5.mem.upd pb b1) pb = _; exact Mem.upd_same s5.mem pb b1
  have hwb1W : WCell s6.mem wb pb po :=
    WCell_step (m := s5.mem) (Y := pblk) (X := b1) ⟨t5, hmw5⟩ hne
      (fun b hb => by show (s5.mem.upd pb b1) b = s5.mem b; rw [Mem.upd_ne _ _ hb])
      hmpts5 hpb1 (fun h8 => splice_prefix8 pblk _ (po + 16 * k) (by omega) (by omega))
  obtain ⟨t6, hwb1⟩ := hwb1W
  have hlen1 : b1.length = pblk.length :=
    splice_length pblk (po + 16 * k) _ (by rw [encodeLE_length]; omega)
  have hidx1 := p2d_index1 s6 wb pb po t6 b1 k 60 l4s6 l60s6 hwb1 hpb1 hpb hpo hk2u hk21u
    (by rw [hlen1]; omega)
  have hval1 : EvE Gen.prog s6 (.bin .sub (some ⟨64, false⟩) (.var 65)
      (.cond dropIs2 (.var 6) (.var 7)))
      (.f64 (fallbackStep d g k (cx, cy, cz)).2) := by
    rw [fallbackStep_snd]
    exact store1_val_eval s6 d _ cy cz l57s6 l65s6 l6s6 l7s6 hd
  let b2 : Block := splice b1 (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).2)
  let s7 : State := { s6 with mem := s6.mem.upd pb b2 }
  have h7 : ExS Gen.prog s6
      (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx1 60) 8)
        (.bin .sub (some ⟨64, false⟩) (.var 65) (.cond dropIs2 (.var 6) (.var 7))))
      .normal s7 := by
    unfold p2dIdx1
    exact p2d_store_at s6 pb b1 (po + 16 * k + 8) _ _ _ hidx1 hval1
      (by show s5.ro = false; rw [hr5']; exact hro) hpb1 (by omega)
  refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold proj4BodyF
    exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5 (ExS.seq h6 h7)))))
  · show (s6.mem.upd pb b2) pb = _
    rw [Mem.upd_same]
  · show s5.locals 0 = s.locals 0
    rw [u5 0 (by omega), u4 0 (by omega), u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]
  · show s5.locals 1 = s.locals 1
    rw [u5 1 (by omega), u4 1 (by omega), u3 1 (by omega), u2 1 (by omega), u1 1 (by omega)]
  · show s5.locals 4 = s.locals 4
    rw [u5 4 (by omega), u4 4 (by omega), u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]
  · show s5.locals 5 = s.locals 5
    rw [u5 5 (by omega), u4 5 (by omega), u3 5 (by omega), u2 5 (by omega), u1 5 (by omega)]
  · show s5.locals 6 = s.locals 6
    rw [u5 6 (by omega), u4 6 (by omega), u3 6 (by omega), u2 6 (by omega), u1 6 (by omega)]
  · show s5.locals 7 = s.locals 7
    rw [u5 7 (by omega), u4 7 (by omega), u3 7 (by omega), u2 7 (by omega), u1 7 (by omega)]
  · show s5.locals 57 = s.locals 57
    rw [u5 57 (by omega), u4 57 (by omega), u3 57 (by omega), u2 57 (by omega), u1 57 (by omega)]
  · show s5.locals 60 = s.locals 60
    rw [u5 60 (by omega), u4 60 (by omega), u3 60 (by omega), u2 60 (by omega), u1 60 (by omega)]
  · intro b hb
    show (s6.mem.upd pb b2) b = s.mem b
    rw [Mem.upd_ne s6.mem b2 hb]
    show (s5.mem.upd pb b1) b = s.mem b
    rw [Mem.upd_ne s5.mem b1 (by omega), hm5']
  · show s5.ro = s.ro
    rw [hr5']

/-! ### W2.2 — the `_f` inner-product loop (loop 2) -/

theorem proj2_bodyF_exs (s : State) (qb : Nat) (qblk : Block) (pb po wb : Nat)
    (pblk : Block) (k n : Nat)
    (g : Nat → Nat) (cx cy cz ux uy uz vx vy vz : Nat)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 cx)) (l6 : s.locals 6 = some (.f64 cy))
    (l7 : s.locals 7 = some (.f64 cz))
    (l34 : s.locals 34 = some (.f64 ux)) (l35 : s.locals 35 = some (.f64 uy))
    (l36 : s.locals 36 = some (.f64 uz))
    (l37 : s.locals 37 = some (.f64 vx)) (l38 : s.locals 38 = some (.f64 vy))
    (l39 : s.locals 39 = some (.f64 vz))
    (l40 : s.locals 40 = some (.int ⟨32, false⟩ k))
    (hq : s.mem qb = some qblk)
    (hmpts : s.mem pb = some pblk)
    (hmw : WCell s.mem wb pb po)
    (hload : PtsLoadF s.mem qb qblk g)
    (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k + 0) * 4 + 4 ≤ qblk.length) (hb1' : (3 * k + 1) * 4 + 4 ≤ qblk.length)
    (hb2' : (3 * k + 2) * 4 + 4 ≤ qblk.length)
    (hk2u : 2 * k < 4294967296) (hk21u : 2 * k + 1 < 4294967296)
    (hp2d : po + (16 * k + 16) ≤ pblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (proj2BodyF 4) .normal s' ∧
      s'.mem pb = some (splice (splice pblk (po + 16 * k)
        (encodeLE 8 (projXY g k cx cy cz ux uy uz vx vy vz).1))
        (po + 16 * k + 8) (encodeLE 8 (projXY g k cx cy cz ux uy uz vx vy vz).2)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧ s'.locals 7 = s.locals 7 ∧
      s'.locals 34 = s.locals 34 ∧ s'.locals 35 = s.locals 35 ∧ s'.locals 36 = s.locals 36 ∧
      s'.locals 37 = s.locals 37 ∧ s'.locals 38 = s.locals 38 ∧ s'.locals 39 = s.locals 39 ∧
      s'.locals 40 = s.locals 40 ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr qb 0) := EvE.var l0
  have hk40 : EvE Gen.prog s (.var 40) (.int ⟨32, false⟩ k) := EvE.var l40
  have hld0 : EvE Gen.prog s (.load .f32 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
      4)) (.f64 (g (3 * k))) :=
    EvE.load (pts_idx_mul s qb qblk 4 40 k hv0 hq hk40 hk hb0) (hload _ hb0')
  have hdx : EvE Gen.prog s (.bin .sub (some ⟨64, false⟩)
      (.load .f32 (.index (.var 0)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        4)) (.var 5)) (.f64 (F64.subBits (g (3 * k)) cx)) :=
    EvE.bin hld0 (EvE.var l5) (evalBin_f64_sub_t _ _)
  obtain ⟨s1, h1, l41, u1, hm1, hr1⟩ := set_exs_untouched s 41 _ _ hdx
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by omega)]; exact l0
  have l40s1 : s1.locals 40 = some (.int ⟨32, false⟩ k) := by rw [u1 40 (by omega)]; exact l40
  have hq1 : s1.mem qb = some qblk := by rw [hm1]; exact hq
  have hload1m : PtsLoadF s1.mem qb qblk g := by rw [hm1]; exact hload
  have hld1 : EvE Gen.prog s1 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      4)) (.f64 (g (3 * k + 1))) :=
    EvE.load (pts_idx_add1 s1 qb qblk 4 40 k (EvE.var l0s1) hq1 (EvE.var l40s1) hk hk1 hb1)
      (hload1m _ hb1')
  have hdy : EvE Gen.prog s1 (.bin .sub (some ⟨64, false⟩)
      (.load .f32 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        4)) (.var 6)) (.f64 (F64.subBits (g (3 * k + 1)) cy)) :=
    EvE.bin hld1 (EvE.var (by rw [u1 6 (by omega)]; exact l6)) (evalBin_f64_sub_t _ _)
  obtain ⟨s2, h2, l42, u2, hm2, hr2⟩ := set_exs_untouched s1 42 _ _ hdy
  have l0s2 : s2.locals 0 = some (.ptr qb 0) := by rw [u2 0 (by omega), u1 0 (by omega)]; exact l0
  have l40s2 : s2.locals 40 = some (.int ⟨32, false⟩ k) := by
    rw [u2 40 (by omega), u1 40 (by omega)]; exact l40
  have hq2 : s2.mem qb = some qblk := by rw [hm2, hm1]; exact hq
  have hload2m : PtsLoadF s2.mem qb qblk g := by rw [hm2]; exact hload1m
  have hld2 : EvE Gen.prog s2 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
      4)) (.f64 (g (3 * k + 2))) :=
    EvE.load (pts_idx_add2 s2 qb qblk 4 40 k (EvE.var l0s2) hq2 (EvE.var l40s2) hk hk2 hb2)
      (hload2m _ hb2')
  have hdz : EvE Gen.prog s2 (.bin .sub (some ⟨64, false⟩)
      (.load .f32 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
        4)) (.var 7)) (.f64 (F64.subBits (g (3 * k + 2)) cz)) :=
    EvE.bin hld2 (EvE.var (by rw [u2 7 (by omega), u1 7 (by omega)]; exact l7))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s3, h3, l43, u3, hm3, hr3⟩ := set_exs_untouched s2 43 _ _ hdz
  have l41s3 : s3.locals 41 = some (.f64 (F64.subBits (g (3 * k)) cx)) := by
    rw [u3 41 (by omega), u2 41 (by omega)]; exact l41
  have l42s3 : s3.locals 42 = some (.f64 (F64.subBits (g (3 * k + 1)) cy)) := by
    rw [u3 42 (by omega)]; exact l42
  have l43s3 : s3.locals 43 = some (.f64 (F64.subBits (g (3 * k + 2)) cz)) := l43
  have l34s3 : s3.locals 34 = some (.f64 ux) := by
    rw [u3 34 (by omega), u2 34 (by omega), u1 34 (by omega)]; exact l34
  have l35s3 : s3.locals 35 = some (.f64 uy) := by
    rw [u3 35 (by omega), u2 35 (by omega), u1 35 (by omega)]; exact l35
  have l36s3 : s3.locals 36 = some (.f64 uz) := by
    rw [u3 36 (by omega), u2 36 (by omega), u1 36 (by omega)]; exact l36
  have l37s3 : s3.locals 37 = some (.f64 vx) := by
    rw [u3 37 (by omega), u2 37 (by omega), u1 37 (by omega)]; exact l37
  have l38s3 : s3.locals 38 = some (.f64 vy) := by
    rw [u3 38 (by omega), u2 38 (by omega), u1 38 (by omega)]; exact l38
  have l39s3 : s3.locals 39 = some (.f64 vz) := by
    rw [u3 39 (by omega), u2 39 (by omega), u1 39 (by omega)]; exact l39
  have l4s3 : s3.locals 4 = some (.ptr wb 0) := by
    rw [u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]; exact l4
  have l40s3 : s3.locals 40 = some (.int ⟨32, false⟩ k) := by
    rw [u3 40 (by omega), u2 40 (by omega), u1 40 (by omega)]; exact l40
  have hm3' : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  have hr3' : s3.ro = s.ro := by rw [hr3, hr2, hr1]
  have hval0 : EvE Gen.prog s3 (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 34))
        (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 35)))
      (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 36)))
      (.f64 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) ux)
        (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) uy))
        (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) uz))) :=
    EvE.bin (EvE.bin
      (EvE.bin (EvE.var l41s3) (EvE.var l34s3) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l42s3) (EvE.var l35s3) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _))
      (EvE.bin (EvE.var l43s3) (EvE.var l36s3) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _)
  have hmw3W : WCell s3.mem wb pb po := by rw [hm3']; exact hmw
  obtain ⟨t3, hmw3⟩ := hmw3W
  have hmpts3 : s3.mem pb = some pblk := by rw [hm3']; exact hmpts
  have hidx0 := p2d_index0 s3 wb pb po t3 pblk k 40 l4s3 l40s3 hmw3 hmpts3 hpb hpo hk2u
    (by omega : po + (2 * k) * 8 ≤ pblk.length)
  let b1 : Block := splice pblk (po + 16 * k)
    (encodeLE 8 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) ux)
      (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) uy))
      (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) uz)))
  let s4 : State := { s3 with mem := s3.mem.upd pb b1 }
  have hst0 : ExS Gen.prog s3
      (.store .f64
        (.index (.load .ptr (.field (.var 4) 0))
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
          8)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 34))
            (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 35)))
          (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 36))))
      .normal s4 :=
    p2d_store_at s3 pb pblk (po + 16 * k) _ _ _ hidx0 hval0
      (by rw [hr3']; exact hro) hmpts3 (by omega)
  have l4s4 : s4.locals 4 = some (.ptr wb 0) := l4s3
  have l40s4 : s4.locals 40 = some (.int ⟨32, false⟩ k) := l40s3
  have l41s4 : s4.locals 41 = some (.f64 (F64.subBits (g (3 * k)) cx)) := l41s3
  have l42s4 : s4.locals 42 = some (.f64 (F64.subBits (g (3 * k + 1)) cy)) := l42s3
  have l43s4 : s4.locals 43 = some (.f64 (F64.subBits (g (3 * k + 2)) cz)) := l43s3
  have l37s4 : s4.locals 37 = some (.f64 vx) := l37s3
  have l38s4 : s4.locals 38 = some (.f64 vy) := l38s3
  have l39s4 : s4.locals 39 = some (.f64 vz) := l39s3
  have hval1 : EvE Gen.prog s4 (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 37))
        (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 38)))
      (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 39)))
      (.f64 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) vx)
        (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) vy))
        (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) vz))) :=
    EvE.bin (EvE.bin
      (EvE.bin (EvE.var l41s4) (EvE.var l37s4) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l42s4) (EvE.var l38s4) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _))
      (EvE.bin (EvE.var l43s4) (EvE.var l39s4) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _)
  have hpb1 : s4.mem pb = some b1 := Mem.upd_same s3.mem pb b1
  have hwb1W : WCell s4.mem wb pb po :=
    WCell_step (m := s3.mem) (Y := pblk) (X := b1) ⟨t3, hmw3⟩ hwbpb
      (fun b hb => by show (s3.mem.upd pb b1) b = s3.mem b; rw [Mem.upd_ne _ _ hb])
      hmpts3 hpb1 (fun h8 => splice_prefix8 pblk _ (po + 16 * k) (by omega) (by omega))
  obtain ⟨t4, hwb1⟩ := hwb1W
  have hlen1 : b1.length = pblk.length := splice_length pblk (po + 16 * k) _ (by rw [encodeLE_length]; omega)
  have hidx1 := p2d_index1 s4 wb pb po t4 b1 k 40 l4s4 l40s4 hwb1 hpb1 hpb hpo hk2u hk21u
    (by rw [hlen1]; omega)
  let b2 : Block := splice b1 (po + 16 * k + 8)
    (encodeLE 8 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) vx)
      (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) vy))
      (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) vz)))
  let s5f : State := { s4 with mem := s4.mem.upd pb b2 }
  have hst1 : ExS Gen.prog s4
      (.store .f64
        (.index (.load .ptr (.field (.var 4) 0))
          (.bin .add (some ⟨32, false⟩)
            (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
          8)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 37))
            (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 38)))
          (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 39))))
      .normal s5f :=
    p2d_store_at s4 pb b1 (po + 16 * k + 8) _ _ _ hidx1 hval1
      (by show s3.ro = false; rw [hr3']; exact hro) hpb1 (by omega)
  refine ⟨s5f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold proj2BodyF
    exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq hst0 hst1)))
  · show (s4.mem.upd pb b2) pb = _
    rw [Mem.upd_same]
    rfl
  · show s3.locals 0 = s.locals 0; rw [u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]
  · show s3.locals 1 = s.locals 1; rw [u3 1 (by omega), u2 1 (by omega), u1 1 (by omega)]
  · show s3.locals 4 = s.locals 4; rw [u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]
  · show s3.locals 5 = s.locals 5; rw [u3 5 (by omega), u2 5 (by omega), u1 5 (by omega)]
  · show s3.locals 6 = s.locals 6; rw [u3 6 (by omega), u2 6 (by omega), u1 6 (by omega)]
  · show s3.locals 7 = s.locals 7; rw [u3 7 (by omega), u2 7 (by omega), u1 7 (by omega)]
  · show s3.locals 34 = s.locals 34; rw [u3 34 (by omega), u2 34 (by omega), u1 34 (by omega)]
  · show s3.locals 35 = s.locals 35; rw [u3 35 (by omega), u2 35 (by omega), u1 35 (by omega)]
  · show s3.locals 36 = s.locals 36; rw [u3 36 (by omega), u2 36 (by omega), u1 36 (by omega)]
  · show s3.locals 37 = s.locals 37; rw [u3 37 (by omega), u2 37 (by omega), u1 37 (by omega)]
  · show s3.locals 38 = s.locals 38; rw [u3 38 (by omega), u2 38 (by omega), u1 38 (by omega)]
  · show s3.locals 39 = s.locals 39; rw [u3 39 (by omega), u2 39 (by omega), u1 39 (by omega)]
  · show s3.locals 40 = s.locals 40; rw [u3 40 (by omega), u2 40 (by omega), u1 40 (by omega)]
  · intro b hb
    show (s4.mem.upd pb b2) b = s.mem b
    rw [Mem.upd_ne s4.mem b2 hb]
    show (s3.mem.upd pb b1) b = s.mem b
    rw [Mem.upd_ne s3.mem b1 hb, hm3']
  · show s3.ro = s.ro; rw [hr3']

/-! ### W2.2 — the `_f` bbox loop (loop 3, wrapper) -/

theorem proj3_loopF  (g : Nat → Nat) (mem : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : mem pb = some pblk)
    (hload : PtsLoadF mem pb pblk g)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (b : Nat × Nat × Nat × Nat × Nat × Nat)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h50 : s.locals 50 = some (.int ⟨32, false⟩ 0))
    (h44 : s.locals 44 = some (.f64 b.1)) (h45 : s.locals 45 = some (.f64 b.2.1))
    (h46 : s.locals 46 = some (.f64 b.2.2.1)) (h47 : s.locals 47 = some (.f64 b.2.2.2.1))
    (h48 : s.locals 48 = some (.f64 b.2.2.2.2.1)) (h49 : s.locals 49 = some (.f64 b.2.2.2.2.2))
    (b1 : f64IsNaN b.1 = false) (b2 : f64IsNaN b.2.1 = false)
    (b3 : f64IsNaN b.2.2.1 = false) (b4 : f64IsNaN b.2.2.2.1 = false)
    (b5 : f64IsNaN b.2.2.2.2.1 = false) (b6 : f64IsNaN b.2.2.2.2.2 = false)
    (hmem : s.mem = mem) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (proj3BodyF 4) .brk) proj3Step) .normal sf ∧
      sf.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      sf.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      sf.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      sf.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      sf.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      sf.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧
      sf.mem = mem ∧ sf.ro = false ∧
      (∀ t, t < 44 ∨ 53 < t → sf.locals t = s.locals t) := by
  let P : Nat → State → Prop := fun m st => Proj3Inv mem pb n g b s m st
  have hfold0 : bboxFold g b (n - n) = b := by
    rw [show n - n = 0 from by omega, bboxFold_zero]
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, h0, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem, hro, ?_⟩
    · rw [show n - n = 0 from by omega]; exact h50
    · rw [hfold0]; exact h44
    · rw [hfold0]; exact h45
    · rw [hfold0]; exact h46
    · rw [hfold0]; exact h47
    · rw [hfold0]; exact h48
    · rw [hfold0]; exact h49
    · intro t _; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (proj3BodyF 4) .brk) .normal sA ∧
      ExS Gen.prog sA proj3Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, l0s, l1s, l50s, l44s, l45s, l46s, l47s, l48s, l49s, hms, hros, frs⟩ := hs
    have hlt : n - (m + 1) < n := by omega
    have hk1 : n - (m + 1) + 1 < 4294967296 := by omega
    have hk3 : 3 * (n - (m + 1)) < 4294967296 := by omega
    have hk31 : 3 * (n - (m + 1)) + 1 < 4294967296 := by omega
    have hk32 : 3 * (n - (m + 1)) + 2 < 4294967296 := by omega
    have hb0 : (3 * (n - (m + 1)) + 0) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 0) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * (n - (m + 1)) + 1) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * (n - (m + 1)) + 2) * 4 + 4 ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (boolVal true) := by
      have h := proj3_guard_eval st n (n - (m + 1)) l1s l50s
      rw [decide_eq_true_eq.mpr hlt] at h
      exact h
    have hmemst : st.mem pb = some pblk := by rw [hms]; exact hm
    have hloadst : PtsLoadF st.mem pb pblk g := by rw [hms]; exact hload
    -- finiteness of the current fold
    have hfinb := bboxFold_finite g b (n - (m + 1)) hfin b1 b2 b3 b4 b5 b6
    obtain ⟨sA, hbody, a44, a45, a46, a47, a48, a49, a0, a1, a50, hmA, hroA, frA⟩ :=
      proj3_bodyF_exs st pb pblk (n - (m + 1)) g
        (bboxFold g b (n - (m + 1))).1 (bboxFold g b (n - (m + 1))).2.1
        (bboxFold g b (n - (m + 1))).2.2.1 (bboxFold g b (n - (m + 1))).2.2.2.1
        (bboxFold g b (n - (m + 1))).2.2.2.2.1 (bboxFold g b (n - (m + 1))).2.2.2.2.2
        l0s l50s hmemst hloadst l44s l45s l46s l47s l48s l49s
        hfinb.1 hfinb.2.1 hfinb.2.2.1 hfinb.2.2.2.1 hfinb.2.2.2.2.1 hfinb.2.2.2.2.2
        hfin hros hk3 hk31 hk32 hb0 hb1 hb2
    -- swap: proj3_bodyF_exs takes (l0, lk) then m0..x2 then finiteness
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (proj3BodyF 4) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    obtain ⟨sB, hinc, l50B, huntB, hmB, hroB⟩ := proj3Step_exs sA (n - (m + 1)) hk1 a50
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfold : bboxFold g b (n - m)
        = bboxStep g (n - (m + 1)) (bboxFold g b (n - (m + 1))) := by
      rw [show n - m = n - (m + 1) + 1 from by omega, bboxFold_succ]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; exact a0
    · rw [huntB 1 (by omega), a1]; exact l1s
    · rw [l50B]; rw [show n - (m + 1) + 1 = n - m from by omega]
    · rw [huntB 44 (by omega), a44, hfold]
      rfl
    · rw [huntB 45 (by omega), a45, hfold]
      rfl
    · rw [huntB 46 (by omega), a46, hfold]
      rfl
    · rw [huntB 47 (by omega), a47, hfold]
      rfl
    · rw [huntB 48 (by omega), a48, hfold]
      rfl
    · rw [huntB 49 (by omega), a49, hfold]
      rfl
    · constructor
      · rw [hmB, hmA]; exact hms
      · constructor
        · rw [hroB, hroA]; exact hros
        · intro t ht
          rw [huntB t (by omega), frA t ht]
          exact frs t ht
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 50) (.var 1)) (proj3BodyF 4) .brk) .brk s1 ∧
      s1.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      s1.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      s1.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      s1.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      s1.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      s1.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧
      s1.mem = mem ∧ s1.ro = false ∧
      (∀ t, t < 44 ∨ 53 < t → s1.locals t = s.locals t) := by
    intro st hs
    obtain ⟨hmle, l0s, l1s, l50s, l44s, l45s, l46s, l47s, l48s, l49s, hms, hros, frs⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (boolVal false) := by
      have h := proj3_guard_eval st n (n - 0) l1s (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, ?_, ?_, ?_, ⟨by rw [hms], hros, frs⟩⟩
    · rw [show n - 0 = n from by omega] at l44s; exact l44s
    · rw [show n - 0 = n from by omega] at l45s; exact l45s
    · rw [show n - 0 = n from by omega] at l46s; exact l46s
    · rw [show n - 0 = n from by omega] at l47s; exact l47s
    · rw [show n - 0 = n from by omega] at l48s; exact l48s
    · rw [show n - 0 = n from by omega] at l49s; exact l49s
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      st.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      st.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      st.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      st.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      st.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧ st.mem = mem ∧
      st.ro = false ∧ (∀ t, t < 44 ∨ 53 < t → st.locals t = s.locals t))
    (n := n) (s := s) hinv0 hstep hexit

/-! ### W2.2 — the `_f` inner-product loop (loop 2, wrapper) -/

theorem proj2_loopF  (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat) (c u v : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoadF mem qb qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l34 : s.locals 34 = some (.f64 u.1)) (l35 : s.locals 35 = some (.f64 u.2.1))
    (l36 : s.locals 36 = some (.f64 u.2.2))
    (l37 : s.locals 37 = some (.f64 v.1)) (l38 : s.locals 38 = some (.f64 v.2.1))
    (l39 : s.locals 39 = some (.f64 v.2.2))
    (l40 : s.locals 40 = some (.int ⟨32, false⟩ 0))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po)
    (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (proj2BodyF 4) .brk) proj2Step) .normal sf ∧
      sf.locals 40 = some (.int ⟨32, false⟩ n) ∧
      sf.mem qb = some qblk ∧
      sf.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell sf.mem wb pb po ∧
      (∀ b, b ≠ pb → sf.mem b = s.mem b) ∧
      sf.ro = false := by
  let P : Nat → State → Prop := Proj2Inv s.mem qb qblk pb po wb pblk n g c u v
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, l0, l1, l4, l5, l6, l7, l34, l35, l36, l37, l38, l39, ?_, mqb, ?_, mwb, ?_, hro⟩
    · rw [show n - n = 0 from by omega]; exact l40
    · rw [show n - n = 0 from by omega]; rw [ipBlock_zero]; exact mpb
    · intro b hb; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (proj2BodyF 4) .brk) .normal sA ∧
      ExS Gen.prog sA proj2Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s34, s35, s36, s37, s38, s39, s40, smq, smp, smw, hunt0, sro⟩ := hs
    let k : Nat := n - (m + 1)
    have hkn : k < n := by omega
    have hk1 : k + 1 < 4294967296 := by omega
    have hk3 : 3 * k < 4294967296 := by omega
    have hk31 : 3 * k + 1 < 4294967296 := by omega
    have hk32 : 3 * k + 2 < 4294967296 := by omega
    have hk2u : 2 * k < 4294967296 := by omega
    have hk21u : 2 * k + 1 < 4294967296 := by omega
    have hb0 : (3 * k + 0) * 4 + 4 ≤ qblk.length := by
      have := hbq ((3 * k + 0) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * k + 1) * 4 + 4 ≤ qblk.length := by
      have := hbq ((3 * k + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * k + 2) * 4 + 4 ≤ qblk.length := by
      have := hbq ((3 * k + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hlenB : (ipBlock pblk po g c u v k).length = pblk.length :=
      ipBlock_length pblk po g c u v n k hpb_len (by omega)
    have hp2d : po + (16 * k + 16) ≤ (ipBlock pblk po g c u v k).length := by
      rw [hlenB]; omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (boolVal true) := by
      have h := proj2_guard_eval st n k s1l (by simpa [k] using s40)
      rw [decide_eq_true_eq.mpr hkn] at h
      exact h
    have hloadst : PtsLoadF st.mem qb qblk g := hload st.mem smq
    obtain ⟨sA, hbody, hmA_pb, a0, a1, a4, a5, a6, a7, a34, a35, a36, a37, a38, a39, a40,
        huntA, hroA⟩ :=
      proj2_bodyF_exs st qb qblk pb po wb (ipBlock pblk po g c u v k)
        k n g c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2
        s0 s1l s4 s5 s6 s7 s34 s35 s36 s37 s38 s39 (by simpa [k] using s40)
        smq smp smw hloadst hwbpb hpb hpo hk3 hk31 hk32 hb0 hb1 hb2 hk2u hk21u hp2d sro
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (proj2BodyF 4) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    obtain ⟨sB, hinc, l40B, huntB, hmB, hroB⟩ :=
      proj2Step_exs sA k hk1 (by rw [a40]; simpa [k] using s40)
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfb : (splice (splice (ipBlock pblk po g c u v k) (po + 16 * k)
        (encodeLE 8 (projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).1))
        (po + 16 * k + 8) (encodeLE 8 (projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).2))
        = ipBlock pblk po g c u v (k + 1) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [huntB 0 (by omega), a0]; exact s0
    · rw [huntB 1 (by omega), a1]; exact s1l
    · rw [huntB 4 (by omega), a4]; exact s4
    · rw [huntB 5 (by omega), a5]; exact s5
    · rw [huntB 6 (by omega), a6]; exact s6
    · rw [huntB 7 (by omega), a7]; exact s7
    · rw [huntB 34 (by omega), a34]; exact s34
    · rw [huntB 35 (by omega), a35]; exact s35
    · rw [huntB 36 (by omega), a36]; exact s36
    · rw [huntB 37 (by omega), a37]; exact s37
    · rw [huntB 38 (by omega), a38]; exact s38
    · rw [huntB 39 (by omega), a39]; exact s39
    · rw [l40B]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]; rw [huntA qb hqbpb]; exact smq
    · rw [hmB, hmA_pb]; rw [hfb]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]
      exact WCell_step smw hwbpb huntA smp hmA_pb (fun h8 => by
        rw [splice2_prefix8 _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [encodeLE_length]; omega)])
    · intro b hb; rw [hmB, huntA b hb]; exact hunt0 b hb
    · rw [hroB, hroA]; exact sro
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 40) (.var 1)) (proj2BodyF 4) .brk) .brk s1 ∧
      s1.locals 40 = some (.int ⟨32, false⟩ n) ∧
      s1.mem qb = some qblk ∧
      s1.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell s1.mem wb pb po ∧
      (∀ b, b ≠ pb → s1.mem b = s.mem b) ∧ s1.ro = false := by
    intro st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s34, s35, s36, s37, s38, s39, s40, smq, smp, smw, hunt0, sro⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (boolVal false) := by
      have h := proj2_guard_eval st n (n - 0) s1l (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, ?_, ?_, sro⟩
    · rw [show n - 0 = n from by omega] at s40; exact s40
    · exact smq
    · rw [show n - 0 = n from by omega] at smp; exact smp
    · exact smw
    · exact hunt0
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 40 = some (.int ⟨32, false⟩ n) ∧
      st.mem qb = some qblk ∧
      st.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell st.mem wb pb po ∧
      (∀ b, b ≠ pb → st.mem b = s.mem b) ∧ st.ro = false)
    (n := n) (s := s) hinv0 hstep hexit

/-! ### W2.2 — the `_f` fallback loop (loop 4, wrapper) -/

theorem proj4_loopF  (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n d : Nat) (c : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (_hn2 : 2 * n + 1 < 4294967296)
    (hd : d < 2147483648)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoadF mem qb qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (l60 : s.locals 60 = some (.int ⟨32, false⟩ 0))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po)
    (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (proj4BodyF 4) .brk) proj4Step) .normal sf ∧
      sf.locals 60 = some (.int ⟨32, false⟩ n) ∧
      sf.mem qb = some qblk ∧
      sf.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell sf.mem wb pb po ∧
      (∀ b, b ≠ pb → sf.mem b = s.mem b) ∧
      sf.ro = false := by
  let P : Nat → State → Prop := Proj4Inv s.mem qb qblk pb po wb pblk n d g c
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, l0, l1, l4, l5, l6, l7, l57, ?_, mqb, ?_, mwb, ?_, hro⟩
    · rw [show n - n = 0 from by omega]; exact l60
    · rw [show n - n = 0 from by omega]; rw [fbBlock_zero]; exact mpb
    · intro b hb; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (proj4BodyF 4) .brk) .normal sA ∧
      ExS Gen.prog sA proj4Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s57, s60, smq, smp, smw, hunt0, sro⟩ := hs
    let k : Nat := n - (m + 1)
    have hkn : k < n := by omega
    have hk1 : k + 1 < 4294967296 := by omega
    have hk3 : 3 * k < 4294967296 := by omega
    have hk31 : 3 * k + 1 < 4294967296 := by omega
    have hk32 : 3 * k + 2 < 4294967296 := by omega
    have hk2u : 2 * k < 4294967296 := by omega
    have hk21u : 2 * k + 1 < 4294967296 := by omega
    have hb0 : (3 * k + 0) * 4 + 4 ≤ qblk.length := by
      have := hbq ((3 * k + 0) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * k + 1) * 4 + 4 ≤ qblk.length := by
      have := hbq ((3 * k + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * k + 2) * 4 + 4 ≤ qblk.length := by
      have := hbq ((3 * k + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hlenB : (fbBlock pblk po d g c k).length = pblk.length :=
      fbBlock_length pblk po d g c n k hpb_len (by omega)
    have hp2d : po + (16 * k + 16) ≤ (fbBlock pblk po d g c k).length := by
      rw [hlenB]; omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (boolVal true) := by
      have h := proj4_guard_eval st n k s1l (by simpa [k] using s60)
      rw [decide_eq_true_eq.mpr hkn] at h
      exact h
    have hloadst : PtsLoadF st.mem qb qblk g := hload st.mem smq
    obtain ⟨sA, hbody, hmA_pb, a0, a1, a4, a5, a6, a7, a57, a60, huntA, hroA⟩ :=
      proj4_bodyF_exs st qb qblk pb po wb (fbBlock pblk po d g c k)
        k d g c.1 c.2.1 c.2.2 s0 s4 s5 s6 s7 s57 (by simpa [k] using s60)
        smq smp smw hloadst hwbpb hpb hpo hd hk3 hk31 hk32 hb0 hb1 hb2 hk2u hk21u hp2d sro
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (proj4BodyF 4) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    obtain ⟨sB, hinc, l60B, huntB, hmB, hroB⟩ :=
      proj4Step_exs sA k hk1 (by rw [a60]; simpa [k] using s60)
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfb : (splice (splice (fbBlock pblk po d g c k) (po + 16 * k)
        (encodeLE 8 (fallbackStep d g k c).1))
        (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k c).2))
        = fbBlock pblk po d g c (k + 1) := rfl
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega), a0]; exact s0
    · rw [huntB 1 (by omega), a1]; exact s1l
    · rw [huntB 4 (by omega), a4]; exact s4
    · rw [huntB 5 (by omega), a5]; exact s5
    · rw [huntB 6 (by omega), a6]; exact s6
    · rw [huntB 7 (by omega), a7]; exact s7
    · rw [huntB 57 (by omega), a57]; exact s57
    · rw [l60B]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]; rw [huntA qb hqbpb]; exact smq
    · rw [hmB, hmA_pb, hfb]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]
      exact WCell_step smw hwbpb huntA smp hmA_pb (fun h8 => by
        rw [splice2_prefix8 _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [encodeLE_length]; omega)])
    · intro b hb; rw [hmB, huntA b hb]; exact hunt0 b hb
    · rw [hroB, hroA]; exact sro
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 60) (.var 1)) (proj4BodyF 4) .brk) .brk s1 ∧
      s1.locals 60 = some (.int ⟨32, false⟩ n) ∧
      s1.mem qb = some qblk ∧
      s1.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell s1.mem wb pb po ∧
      (∀ b, b ≠ pb → s1.mem b = s.mem b) ∧ s1.ro = false := by
    intro st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s57, s60, smq, smp, smw, hunt0, sro⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (boolVal false) := by
      have h := proj4_guard_eval st n (n - 0) s1l (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, ?_, ?_, sro⟩
    · rw [show n - 0 = n from by omega] at s60; exact s60
    · exact smq
    · rw [show n - 0 = n from by omega] at smp; exact smp
    · exact smw
    · exact hunt0
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 60 = some (.int ⟨32, false⟩ n) ∧
      st.mem qb = some qblk ∧
      st.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell st.mem wb pb po ∧
      (∀ b, b ≠ pb → st.mem b = s.mem b) ∧ st.ro = false)
    (n := n) (s := s) hinv0 hstep hexit
/-! ### W2.3 — `_f` projection prefix / branch lemmas -/

theorem proj_prefix_f_exs (g : Nat → Nat) (s : State) (pb : Nat) (pblk : Block) (n : Nat)
    (hn3 : 3 * n < 4294967296) (hlen : 12 * n ≤ pblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 8 (.const (.f64 0)))
        (.seq (.seq (.set 9 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.tobj_tess_project_f_loop0)
          (.seq (.set 11 (.const (.f64 0)))
            (.seq (.set 12 (.const (.f64 0))) (.set 13 (.const (.f64 0))))))) .normal s' ∧
      s'.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      s'.locals 11 = some (.f64 0) ∧ s'.locals 12 = some (.f64 0) ∧
      s'.locals 13 = some (.f64 0) ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → t ≠ 11 → t ≠ 12 → t ≠ 13 →
        s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l8, u1, hm1, hr1⟩ :=
    set_exs_untouched s 8 _ (.f64 0) (EvE.const _)
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l5s1 : s1.locals 5 = some (.f64 (g 0)) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 (g 1)) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 (g 2)) := by rw [u1 7 (by decide)]; exact l7
  have hm1' : s1.mem = s.mem := hm1
  obtain ⟨s2, h2, l9, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 9 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by rw [u2 0 (by decide), u1 0 (by decide)]; exact l0
  have l1s2 : s2.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u2 1 (by decide), u1 1 (by decide)]; exact l1
  have l5s2 : s2.locals 5 = some (.f64 (g 0)) := by
    rw [u2 5 (by decide), u1 5 (by decide)]; exact l5
  have l6s2 : s2.locals 6 = some (.f64 (g 1)) := by
    rw [u2 6 (by decide), u1 6 (by decide)]; exact l6
  have l7s2 : s2.locals 7 = some (.f64 (g 2)) := by
    rw [u2 7 (by decide), u1 7 (by decide)]; exact l7
  have hm2' : s2.mem = s.mem := by rw [hm2, hm1]
  have hro2 : s2.ro = false := by rw [hr2, hr1]; exact hro
  have l8s2 : s2.locals 8 = some (.f64 0) := by rw [u2 8 (by decide)]; exact l8
  have hload' : ∀ i, i < 3 * n → load s.mem .f32 (.ptr pb (i * 4)) = .ok (.f64 (g i)) :=
    fun i hi => hload i (by omega)
  obtain ⟨sf, hloop, l8f, l5f, l6f, l7f, hmf, frf, sfro⟩ :=
    proj0_loopF g s.mem pb pblk n (g 0) (g 1) (g 2) hn3 hm hlen hload' hg
      s2 l0s2 l1s2 l5s2 l6s2 l7s2 l9 l8s2 hm2' hro2
  obtain ⟨sg, h11, l11, u11, hm11, hr11⟩ :=
    set_exs_untouched sf 11 _ (.f64 0) (EvE.const _)
  obtain ⟨sh, h12, l12, u12, hm12, hr12⟩ :=
    set_exs_untouched sg 12 _ (.f64 0) (EvE.const _)
  obtain ⟨s4, h13, l13, u13, hm13, hr13⟩ :=
    set_exs_untouched sh 13 _ (.f64 0) (EvE.const _)
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq (ExS.seq h2 hloop)
      (ExS.seq h11 (ExS.seq h12 h13)))
  · rw [u13 8 (by decide), u12 8 (by decide), u11 8 (by decide)]; exact l8f
  · rw [u13 11 (by decide), u12 11 (by decide)]; exact l11
  · rw [u13 12 (by decide)]; exact l12
  · exact l13
  · intro t h8 h9 h10 h11' h12' h13'
    rw [u13 t h13', u12 t h12', u11 t h11']
    rw [frf t h8 h9 h10]
    rw [u2 t h9, u1 t h8]
  · rw [hm13, hm12, hm11, hmf]
  · rw [hr13, hr12, hr11, sfro, hro]

/-- The normal source: `flags & TOBJ_TESS_FLAG_NORMAL_GIVEN` selects the given
    normal (`gn`) or the Newell loop (`newellFold`). -/

theorem proj_normal_f_exs (g gn : Nat → Nat) (s : State) (pb gb : Nat)
    (pblk gblk : Block) (n f : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l2 : s.locals 2 = some (.ptr gb 0))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ f))
    (l11 : s.locals 11 = some (.f64 0)) (l12 : s.locals 12 = some (.f64 0))
    (l13 : s.locals 13 = some (.f64 0))
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .band (some ⟨32, false⟩) (.var 3)
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        (.seq (.set 11 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 4)))
          (.seq (.set 12 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 4)))
            (.set 13 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 4)))))
        (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          Gen.tobj_tess_project_f_loop1)) .normal s' ∧
      s'.locals 11 = some (.f64 (if (f &&& 4) != 0 then gn 0 else (newellFold g n (0, 0, 0) n).1)) ∧
      s'.locals 12 = some (.f64 (if (f &&& 4) != 0 then gn 1 else (newellFold g n (0, 0, 0) n).2.1)) ∧
      s'.locals 13 = some (.f64 (if (f &&& 4) != 0 then gn 2 else (newellFold g n (0, 0, 0) n).2.2)) ∧
      (∀ t, t < 11 ∨ 21 < t → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hg := flags_guard_eval s f l3
  by_cases hb : ((f &&& 4) != 0) = true
  · -- given normal: three loads from `given_normal`
    have hidx0 : EvE Gen.prog s (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 4)
        (.ptr gb (0 * 4)) := by
      simpa using index_const_at s gb gblk 2 0 0 4 (EvE.var l2) hmg (by decide) (by omega)
    obtain ⟨sA1, hA1, l11a, uA1, hmA1, hrA1⟩ :=
      set_exs_untouched s 11 _ (.f64 (gn 0)) (EvE.load hidx0 (by simpa using hgload 0 (by decide)))
    have l2A1 : sA1.locals 2 = some (.ptr gb 0) := by rw [uA1 2 (by decide)]; exact l2
    have hgload1 : load sA1.mem .f32 (.ptr gb (1 * 4)) = .ok (.f64 (gn 1)) := by
      rw [hmA1]; exact hgload 1 (by decide)
    have hidx1 : EvE Gen.prog sA1 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 4)
        (.ptr gb (1 * 4)) := by
      simpa using index_const_at sA1 gb gblk 2 0 1 4 (EvE.var l2A1)
        (by rw [hmA1]; exact hmg) (by decide) (by omega)
    obtain ⟨sA2, hA2, l12a, uA2, hmA2, hrA2⟩ :=
      set_exs_untouched sA1 12 _ (.f64 (gn 1)) (EvE.load hidx1 (by simpa using hgload1))
    have l2A2 : sA2.locals 2 = some (.ptr gb 0) := by
      rw [uA2 2 (by decide), uA1 2 (by decide)]; exact l2
    have hgload2 : load sA2.mem .f32 (.ptr gb (2 * 4)) = .ok (.f64 (gn 2)) := by
      rw [hmA2, hmA1]; exact hgload 2 (by decide)
    have hidx2 : EvE Gen.prog sA2 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 4)
        (.ptr gb (2 * 4)) := by
      simpa using index_const_at sA2 gb gblk 2 0 2 4 (EvE.var l2A2)
        (by rw [hmA2, hmA1]; exact hmg) (by decide) (by omega)
    obtain ⟨sA3, hA3, l13a, uA3, hmA3, hrA3⟩ :=
      set_exs_untouched sA2 13 _ (.f64 (gn 2)) (EvE.load hidx2 (by simpa using hgload2))
    have hbranch : ExS Gen.prog s
        (if (f &&& 4) != 0 then
          (.seq (.set 11 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 4)))
            (.seq (.set 12 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 4)))
              (.set 13 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 4)))))
        else
          (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.tobj_tess_project_f_loop1)) .normal sA3 := by
      rw [hb]
      exact ExS.seq hA1 (ExS.seq hA2 hA3)
    refine ⟨sA3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hg (truthy_flags f) hbranch
    · rw [uA3 11 (by decide), uA2 11 (by decide)]; simp [hb]; exact l11a
    · rw [uA3 12 (by decide)]; simp [hb]; exact l12a
    · simp [hb]; exact l13a
    · intro t ht
      rw [uA3 t (by omega), uA2 t (by omega), uA1 t (by omega)]
    · rw [hmA3, hmA2, hmA1]
    · rw [hrA3, hrA2, hrA1]
  · -- Newell loop
    have hbf : ((f &&& 4) != 0) = false := Bool.eq_false_iff.mpr hb
    obtain ⟨sB0, hB0, l14, uB0, hmB0, hrB0⟩ :=
      set_exs_untouched s 14 _ (.int ⟨32, false⟩ 0)
        (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
    have l0B : sB0.locals 0 = some (.ptr pb 0) := by rw [uB0 0 (by decide)]; exact l0
    have l1B : sB0.locals 1 = some (.int ⟨32, false⟩ n) := by rw [uB0 1 (by decide)]; exact l1
    have l11B : sB0.locals 11 = some (.f64 0) := by rw [uB0 11 (by decide)]; exact l11
    have l12B : sB0.locals 12 = some (.f64 0) := by rw [uB0 12 (by decide)]; exact l12
    have l13B : sB0.locals 13 = some (.f64 0) := by rw [uB0 13 (by decide)]; exact l13
    have hrB0' : sB0.ro = false := by rw [hrB0, hro]
    obtain ⟨sf, hloop, l11f, l12f, l13f, hmf, hrof, frf⟩ :=
      proj1_loopF g s.mem pb pblk n hn hn32 hm hload hbnd
        sB0 l0B l1B l14 l11B l12B l13B hmB0 hrB0'
    have hbranch : ExS Gen.prog s
        (if (f &&& 4) != 0 then
          (.seq (.set 11 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 4)))
            (.seq (.set 12 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 4)))
              (.set 13 (.load .f32 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 4)))))
        else
          (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.tobj_tess_project_f_loop1)) .normal sf := by
      rw [hbf]
      exact ExS.seq hB0 hloop
    refine ⟨sf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hg (truthy_flags f) hbranch
    · rw [l11f]; simp [hbf]
    · rw [l12f]; simp [hbf]
    · rw [l13f]; simp [hbf]
    · intro t ht
      rw [frf t ht, uB0 t (by omega)]
    · exact hmf
    · rw [hrof, hro]

/-- Fallback bbox initialisation: `mn_i = mx_i = pts[i]` for i = 0,1,2 (locals 44..49). -/

theorem proj_bbox_init_f_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoadF s.mem pb pblk g)
    (hb1' : 1 * 4 + 4 ≤ pblk.length) (hb2' : 2 * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq
        (.seq (.set 44 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 4)))
          (.set 45 (.var 44)))
        (.seq
          (.seq (.set 46 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 4)))
            (.set 47 (.var 46)))
          (.seq (.set 48 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 4)))
            (.set 49 (.var 48))))) .normal s' ∧
      s'.locals 44 = some (.f64 (g 0)) ∧ s'.locals 45 = some (.f64 (g 0)) ∧
      s'.locals 46 = some (.f64 (g 1)) ∧ s'.locals 47 = some (.f64 (g 1)) ∧
      s'.locals 48 = some (.f64 (g 2)) ∧ s'.locals 49 = some (.f64 (g 2)) ∧
      (∀ t, t < 44 ∨ 49 < t → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  obtain ⟨s1, h1, l44, u1, hm1, hr1⟩ :=
    set_exs_untouched s 44 _ (.f64 (g 0))
      (EvE.load (by
        simpa using index_const_at s pb pblk 0 0 0 4 (EvE.var l0) hm (by decide) (by omega))
        (by simpa using hload 0 (by omega)))
  obtain ⟨s2, h2, l45, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 45 _ (.f64 (g 0))
      (EvE.var l44)
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    rw [u2 0 (by decide), u1 0 (by decide)]; exact l0
  have hm2' : s2.mem pb = some pblk := by rw [hm2, hm1]; exact hm
  have hload2' : PtsLoadF s2.mem pb pblk g := by rw [hm2, hm1]; exact hload
  obtain ⟨s3, h3, l46, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 46 _ (.f64 (g 1))
      (EvE.load (by
        simpa using index_const_at s2 pb pblk 0 0 1 4 (EvE.var l0s2) hm2' (by decide) (by omega))
        (by simpa using hload2' 1 hb1'))
  obtain ⟨s4, h4, l47, u4, hm4, hr4⟩ :=
    set_exs_untouched s3 47 _ (.f64 (g 1))
      (EvE.var l46)
  have l0s4 : s4.locals 0 = some (.ptr pb 0) := by
    rw [u4 0 (by decide), u3 0 (by decide), u2 0 (by decide), u1 0 (by decide)]; exact l0
  have hm4' : s4.mem pb = some pblk := by rw [hm4, hm3, hm2, hm1]; exact hm
  have hload4' : PtsLoadF s4.mem pb pblk g := by rw [hm4, hm3, hm2, hm1]; exact hload
  obtain ⟨s5, h5, l48, u5, hm5, hr5⟩ :=
    set_exs_untouched s4 48 _ (.f64 (g 2))
      (EvE.load (by
        simpa using index_const_at s4 pb pblk 0 0 2 4 (EvE.var l0s4) hm4' (by decide) (by omega))
        (by simpa using hload4' 2 hb2'))
  obtain ⟨s6, h6, l49, u6, hm6, hr6⟩ :=
    set_exs_untouched s5 49 _ (.f64 (g 2))
      (EvE.var l48)
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (ExS.seq h1 h2) (ExS.seq (ExS.seq h3 h4) (ExS.seq h5 h6))
  · rw [u6 44 (by decide), u5 44 (by decide), u4 44 (by decide), u3 44 (by decide),
      u2 44 (by decide)]; exact l44
  · rw [u6 45 (by decide), u5 45 (by decide), u4 45 (by decide), u3 45 (by decide)]; exact l45
  · rw [u6 46 (by decide), u5 46 (by decide), u4 46 (by decide)]; exact l46
  · rw [u6 47 (by decide), u5 47 (by decide)]; exact l47
  · rw [u6 48 (by decide)]; exact l48
  · exact l49
  · intro t ht
    rw [u6 t (by omega), u5 t (by omega), u4 t (by omega), u3 t (by omega), u2 t (by omega),
      u1 t (by omega)]
  · rw [hm6, hm5, hm4, hm3, hm2, hm1]
  · rw [hr6, hr5, hr4, hr3, hr2, hr1]

/-! ### Fine-grained project steps (single statements / pairs, matching the AST) -/

/-- `set 22 = nx² + ny² + nz²`. -/

theorem proj_bbox_pair0_f_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoadF s.mem pb pblk g) (hb0' : 0 * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 44 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 4)))
        (.set 45 (.var 44))) .normal s' ∧
      s'.locals 44 = some (.f64 (g 0)) ∧ s'.locals 45 = some (.f64 (g 0)) ∧
      (∀ t, t ≠ 44 → t ≠ 45 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  obtain ⟨s1, h1, l44, u1, hm1, hr1⟩ :=
    set_exs_untouched s 44 _ (.f64 (g 0))
      (EvE.load (by simpa using index_const_at s pb pblk 0 0 0 4 (EvE.var l0) hm (by decide) hb0)
        (by simpa using hload 0 hb0'))
  obtain ⟨s2, h2, l45, u2, hm2, hr2⟩ := set_exs_untouched s1 45 _ (.f64 (g 0)) (EvE.var l44)
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [u2 44 (by decide)]; exact l44
  · exact l45
  · intro t h44 h45; rw [u2 t h45, u1 t h44]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- `set 46 = pts[1]; set 47 = (var 46)`. -/

theorem proj_bbox_pair1_f_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoadF s.mem pb pblk g) (hb1' : 1 * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 46 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 4)))
        (.set 47 (.var 46))) .normal s' ∧
      s'.locals 46 = some (.f64 (g 1)) ∧ s'.locals 47 = some (.f64 (g 1)) ∧
      (∀ t, t ≠ 46 → t ≠ 47 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb1 := Nat.le_of_add_right_le hb1'
  obtain ⟨s1, h1, l46, u1, hm1, hr1⟩ :=
    set_exs_untouched s 46 _ (.f64 (g 1))
      (EvE.load (by simpa using index_const_at s pb pblk 0 0 1 4 (EvE.var l0) hm (by decide) hb1)
        (by simpa using hload 1 hb1'))
  obtain ⟨s2, h2, l47, u2, hm2, hr2⟩ := set_exs_untouched s1 47 _ (.f64 (g 1)) (EvE.var l46)
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [u2 46 (by decide)]; exact l46
  · exact l47
  · intro t h46 h47; rw [u2 t h47, u1 t h46]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- `set 48 = pts[2]; set 49 = (var 48)`. -/

theorem proj_bbox_pair2_f_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoadF s.mem pb pblk g) (hb2' : 2 * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 48 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 4)))
        (.set 49 (.var 48))) .normal s' ∧
      s'.locals 48 = some (.f64 (g 2)) ∧ s'.locals 49 = some (.f64 (g 2)) ∧
      (∀ t, t ≠ 48 → t ≠ 49 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb2 := Nat.le_of_add_right_le hb2'
  obtain ⟨s1, h1, l48, u1, hm1, hr1⟩ :=
    set_exs_untouched s 48 _ (.f64 (g 2))
      (EvE.load (by simpa using index_const_at s pb pblk 0 0 2 4 (EvE.var l0) hm (by decide) hb2)
        (by simpa using hload 2 hb2'))
  obtain ⟨s2, h2, l49, u2, hm2, hr2⟩ := set_exs_untouched s1 49 _ (.f64 (g 2)) (EvE.var l48)
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [u2 48 (by decide)]; exact l48
  · exact l49
  · intro t h48 h49; rw [u2 t h49, u1 t h48]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- `set 9 = 0; loop 0` — the `coordmax` scan. -/

theorem proj_init_f_exs (g : Nat → Nat) (s : State) (pb : Nat) (pblk : Block) (n : Nat)
    (hn3 : 3 * n < 4294967296) (hlen : 12 * n ≤ pblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (l8 : s.locals 8 = some (.f64 0)) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 9 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_f_loop0) .normal s' ∧
      s'.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      s'.locals 5 = some (.f64 (g 0)) ∧ s'.locals 6 = some (.f64 (g 1)) ∧
      s'.locals 7 = some (.f64 (g 2)) ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l9, u1, hm1, hr1⟩ :=
    set_exs_untouched s 9 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l5s1 : s1.locals 5 = some (.f64 (g 0)) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 (g 1)) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 (g 2)) := by rw [u1 7 (by decide)]; exact l7
  have l8s1 : s1.locals 8 = some (.f64 0) := by rw [u1 8 (by decide)]; exact l8
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  have hload' : ∀ i, i < 3 * n → load s.mem .f32 (.ptr pb (i * 4)) = .ok (.f64 (g i)) :=
    fun i hi => hload i (by omega)
  obtain ⟨sf, hloop, l8f, l5f, l6f, l7f, hmf, frf, srof⟩ :=
    proj0_loopF g s.mem pb pblk n (g 0) (g 1) (g 2) hn3 hm hlen hload' hg
      s1 l0s1 l1s1 l5s1 l6s1 l7s1 l9 l8s1 hm1 hro1
  refine ⟨sf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · exact l8f
  · exact l5f
  · exact l6f
  · exact l7f
  · intro t h8 h9 h10; rw [frf t h8 h9 h10, u1 t h9]
  · constructor
    · rw [hmf]
    · rw [srof, hro]

/-- The `is_finite(len2) && len2 > thresh && len2 > 0` guard, taken branch. -/

theorem proj_set50_loop3_f_exs (g : Nat → Nat) (s : State) (pb : Nat)
    (pblk : Block) (n : Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (l0 : s.locals 0 = some (.ptr pb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l44 : s.locals 44 = some (.f64 b.1)) (l45 : s.locals 45 = some (.f64 b.2.1))
    (l46 : s.locals 46 = some (.f64 b.2.2.1)) (l47 : s.locals 47 = some (.f64 b.2.2.2.1))
    (l48 : s.locals 48 = some (.f64 b.2.2.2.2.1)) (l49 : s.locals 49 = some (.f64 b.2.2.2.2.2))
    (b1 : f64IsNaN b.1 = false) (b2 : f64IsNaN b.2.1 = false)
    (b3 : f64IsNaN b.2.2.1 = false) (b4 : f64IsNaN b.2.2.2.1 = false)
    (b5 : f64IsNaN b.2.2.2.2.1 = false) (b6 : f64IsNaN b.2.2.2.2.2 = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 50 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_f_loop3) .normal s' ∧
      s'.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      s'.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      s'.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      s'.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      s'.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      s'.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ t, t < 44 ∨ 53 < t → s'.locals t = s.locals t) := by
  obtain ⟨s1, h1, l50, u1, hm1, hr1⟩ :=
    set_exs_untouched s 50 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l44s1 : s1.locals 44 = some (.f64 b.1) := by rw [u1 44 (by decide)]; exact l44
  have l45s1 : s1.locals 45 = some (.f64 b.2.1) := by rw [u1 45 (by decide)]; exact l45
  have l46s1 : s1.locals 46 = some (.f64 b.2.2.1) := by rw [u1 46 (by decide)]; exact l46
  have l47s1 : s1.locals 47 = some (.f64 b.2.2.2.1) := by rw [u1 47 (by decide)]; exact l47
  have l48s1 : s1.locals 48 = some (.f64 b.2.2.2.2.1) := by rw [u1 48 (by decide)]; exact l48
  have l49s1 : s1.locals 49 = some (.f64 b.2.2.2.2.2) := by rw [u1 49 (by decide)]; exact l49
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  obtain ⟨sf, hloop, q44, q45, q46, q47, q48, q49, hmf, srof, frf⟩ :=
    proj3_loopF g s.mem pb pblk n hn hn32 hm hload hfin hbnd b
      s1 l0s1 l1s1 l50 l44s1 l45s1 l46s1 l47s1 l48s1 l49s1 b1 b2 b3 b4 b5 b6 hm1 hro1
  refine ⟨sf, ?_, q44, q45, q46, q47, q48, q49, hmf, srof, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · intro t ht; rw [frf t ht, u1 t (by omega)]


/-! ### W2.3 — `_f` good/fallback branch bodies -/




theorem proj_w_copy_f_exs (s : State) (n1 n2 n3 : Nat)
    (l11 : s.locals 11 = some (.f64 n1)) (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 25 (.var 11))
        (.seq (.set 26 (.var 12)) (.set 27 (.var 13)))) .normal s' ∧
      s'.locals 25 = some (.f64 n1) ∧ s'.locals 26 = some (.f64 n2) ∧
      s'.locals 27 = some (.f64 n3) ∧
      (∀ t, t ≠ 25 → t ≠ 26 → t ≠ 27 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l25, u1, hm1, hr1⟩ := set_exs_untouched s 25 _ _ (EvE.var l11)
  obtain ⟨s2, h2, l26, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 26 _ _ (EvE.var (by rw [u1 12 (by decide)]; exact l12))
  obtain ⟨s3, h3, l27, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 27 _ _
      (EvE.var (by rw [u2 13 (by decide), u1 13 (by decide)]; exact l13))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 25 (by decide), u2 25 (by decide)]; exact l25
  · rw [u3 26 (by decide)]; exact l26
  · exact l27
  · intro t h25 h26 h27; rw [u3 t h27, u2 t h26, u1 t h25]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `set 28 = dabs 25; set 29 = dabs 26; set 30 = dabs 27`. -/

theorem proj_abs_f_exs (s : State) (n1 n2 n3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l26 : s.locals 26 = some (.f64 n2))
    (l27 : s.locals 27 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 28 (.call Gen.fid_tobj_dabs [(.var 25)]))
        (.seq (.set 29 (.call Gen.fid_tobj_dabs [(.var 26)]))
          (.set 30 (.call Gen.fid_tobj_dabs [(.var 27)])))) .normal s' ∧
      s'.locals 28 = some (.f64 (dabsBits n1)) ∧
      s'.locals 29 = some (.f64 (dabsBits n2)) ∧
      s'.locals 30 = some (.f64 (dabsBits n3)) ∧
      (∀ t, t ≠ 28 → t ≠ 29 → t ≠ 30 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l28, u1, hm1, hr1⟩ :=
    set_exs_untouched s 28 _ _ (dabs_call_f64 s (.var 25) n1 (EvE.var l25))
  obtain ⟨s2, h2, l29, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 29 _ _
      (dabs_call_f64 s1 (.var 26) n2 (EvE.var (by rw [u1 26 (by decide)]; exact l26)))
  obtain ⟨s3, h3, l30, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 30 _ _
      (dabs_call_f64 s2 (.var 27) n3
        (EvE.var (by rw [u2 27 (by decide), u1 27 (by decide)]; exact l27)))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 28 (by decide), u2 28 (by decide)]; exact l28
  · rw [u3 29 (by decide)]; exact l29
  · exact l30
  · intro t h28 h29 h30; rw [u3 t h30, u2 t h29, u1 t h28]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `set 31 = 0; set 32 = 0; set 33 = 0` (unit-vector init). -/

theorem proj_unit_zero_f_exs (s : State) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 31 (.const (.f64 0)))
        (.seq (.set 32 (.const (.f64 0))) (.set 33 (.const (.f64 0))))) .normal s' ∧
      s'.locals 31 = some (.f64 0) ∧ s'.locals 32 = some (.f64 0) ∧
      s'.locals 33 = some (.f64 0) ∧
      (∀ t, t ≠ 31 → t ≠ 32 → t ≠ 33 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l31, u1, hm1, hr1⟩ := set_exs_untouched s 31 _ (.f64 0) (EvE.const _)
  obtain ⟨s2, h2, l32, u2, hm2, hr2⟩ := set_exs_untouched s1 32 _ (.f64 0) (EvE.const _)
  obtain ⟨s3, h3, l33, u3, hm3, hr3⟩ := set_exs_untouched s2 33 _ (.f64 0) (EvE.const _)
  refine ⟨s3, ?_, ?_, ?_, l33, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 31 (by decide), u2 31 (by decide)]; exact l31
  · rw [u3 32 (by decide)]; exact l32
  · intro t h31 h32 h33; rw [u3 t h33, u2 t h32, u1 t h31]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- The axis-selection `ite` alone (locals 31..33 already zeroed). -/

theorem proj_axis_ite_f_exs (s : State) (a1 a2 a3 : Nat)
    (l28 : s.locals 28 = some (.f64 a1)) (l29 : s.locals 29 = some (.f64 a2))
    (l30 : s.locals 30 = some (.f64 a3))
    (l31 : s.locals 31 = some (.f64 0)) (l32 : s.locals 32 = some (.f64 0))
    (l33 : s.locals 33 = some (.f64 0))
    (hna1 : f64IsNaN a1 = false) (hna2 : f64IsNaN a2 = false) (hna3 : f64IsNaN a3 = false) :
    ∃ s', ExS Gen.prog s
      (.ite (.land (.bin .le none (.var 28) (.var 29))
            (.bin .le none (.var 28) (.var 30)))
        (.set 31 (.const (.f64 oneF64)))
        (.ite (.bin .le none (.var 29) (.var 30))
          (.set 32 (.const (.f64 oneF64))) (.set 33 (.const (.f64 oneF64))))) .normal s' ∧
      s'.locals 31 = some (.f64 (basisE a1 a2 a3).1) ∧
      s'.locals 32 = some (.f64 (basisE a1 a2 a3).2.1) ∧
      s'.locals 33 = some (.f64 (basisE a1 a2 a3).2.2) ∧
      (∀ t, t ≠ 31 → t ≠ 32 → t ≠ 33 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hle1 : EvE Gen.prog s (.bin .le none (.var 28) (.var 29))
      (boolVal (decide (f64Key a1 ≤ f64Key a2))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l28) (EvE.var l29) (evalBin_f64_le_none a1 a2)
    simpa [hna1, hna2] using h
  have hle2 : EvE Gen.prog s (.bin .le none (.var 28) (.var 30))
      (boolVal (decide (f64Key a1 ≤ f64Key a3))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l28) (EvE.var l30) (evalBin_f64_le_none a1 a3)
    simpa [hna1, hna3] using h
  have hle3 : EvE Gen.prog s (.bin .le none (.var 29) (.var 30))
      (boolVal (decide (f64Key a2 ≤ f64Key a3))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l29) (EvE.var l30) (evalBin_f64_le_none a2 a3)
    simpa [hna2, hna3] using h
  have hone : EvE Gen.prog s (.const (.f64 oneF64)) (.f64 oneF64) := EvE.const _
  by_cases hbx : decide (f64Key a1 ≤ f64Key a2) = true
  · by_cases hby : decide (f64Key a1 ≤ f64Key a3) = true
    · have hgt : EvE Gen.prog s
          (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30)))
          (boolVal true) := by
        have hl := EvE.land_true (p := Gen.prog) hle1
          (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2))) hle2
          (by simpa [hby] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a3)))
        simpa [hbx, hby] using hl
      have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
          = true := by simp [hbx, hby]
      obtain ⟨s4, h4, l31o, u4, hm4, hr4⟩ := set_exs_untouched s 31 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.ite (p := Gen.prog) hgt (truthy_boolVal true) h4
      · rw [l31o, basisE_fst a1 a2 a3 hbf]
      · rw [u4 32 (by decide), basisE_fst a1 a2 a3 hbf]; exact l32
      · rw [u4 33 (by decide), basisE_fst a1 a2 a3 hbf]; exact l33
      · intro t ht1 _ _; rw [u4 t ht1]
      · exact hm4
      · exact hr4
    · have hgf : EvE Gen.prog s
          (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30)))
          (boolVal false) := by
        have hl := EvE.land_true (p := Gen.prog) hle1
          (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2))) hle2
          (by simpa [hby] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a3)))
        simpa [hbx, hby] using hl
      have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
          = false := by simp [hbx, hby]
      by_cases hb2 : decide (f64Key a2 ≤ f64Key a3) = true
      · have hg2t : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal true) := by
          simpa [hb2] using hle3
        obtain ⟨s4, h4, l32o, u4, hm4, hr4⟩ := set_exs_untouched s 32 _ _ hone
        refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
            (ExS.ite (p := Gen.prog) hg2t (truthy_boolVal true) h4)
        · rw [u4 31 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l31
        · rw [l32o, basisE_snd a1 a2 a3 hbf hb2]
        · rw [u4 33 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l33
        · intro t _ ht2 _; rw [u4 t ht2]
        · exact hm4
        · exact hr4
      · have hb2f : decide (f64Key a2 ≤ f64Key a3) = false := by simpa using hb2
        have hg2f : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal false) := by
          simpa [hb2f] using hle3
        obtain ⟨s4, h4, l33o, u4, hm4, hr4⟩ := set_exs_untouched s 33 _ _ hone
        refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
            (ExS.ite (p := Gen.prog) hg2f (truthy_boolVal false) h4)
        · rw [u4 31 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l31
        · rw [u4 32 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l32
        · rw [l33o, basisE_trd a1 a2 a3 hbf hb2f]
        · intro t _ _ ht3; rw [u4 t ht3]
        · exact hm4
        · exact hr4
  · have hgf : EvE Gen.prog s
        (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30)))
        (boolVal false) := by
      have hl := EvE.land_false (p := Gen.prog) (b := (.bin .le none (.var 28) (.var 30)))
        hle1 (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2)))
      simpa [hbx] using hl
    have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
        = false := by simp [hbx]
    by_cases hb2 : decide (f64Key a2 ≤ f64Key a3) = true
    · have hg2t : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal true) := by
        simpa [hb2] using hle3
      obtain ⟨s4, h4, l32o, u4, hm4, hr4⟩ := set_exs_untouched s 32 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
          (ExS.ite (p := Gen.prog) hg2t (truthy_boolVal true) h4)
      · rw [u4 31 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l31
      · rw [l32o, basisE_snd a1 a2 a3 hbf hb2]
      · rw [u4 33 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l33
      · intro t _ ht2 _; rw [u4 t ht2]
      · exact hm4
      · exact hr4
    · have hb2f : decide (f64Key a2 ≤ f64Key a3) = false := by simpa using hb2
      have hg2f : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal false) := by
        simpa [hb2f] using hle3
      obtain ⟨s4, h4, l33o, u4, hm4, hr4⟩ := set_exs_untouched s 33 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
          (ExS.ite (p := Gen.prog) hg2f (truthy_boolVal false) h4)
      · rw [u4 31 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l31
      · rw [u4 32 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l32
      · rw [l33o, basisE_trd a1 a2 a3 hbf hb2f]
      · intro t _ _ ht3; rw [u4 t ht3]
      · exact hm4
      · exact hr4


/-- `set 34 = ...` (projection `u`/`v` component). -/

theorem proj_uv34_f_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l26 : s.locals 26 = some (.f64 n2)) (l27 : s.locals 27 = some (.f64 n3)) (l32 : s.locals 32 = some (.f64 e2)) (l33 : s.locals 33 = some (.f64 e3)) :
    ∃ s', ExS Gen.prog s
      (.set 34 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 33))
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 32)))) .normal s' ∧
      s'.locals 34 = some (.f64 ((crossF64 (n1, n2, n3) (e1, e2, e3)).1)) ∧
      (∀ t, t ≠ 34 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 34 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l26) (EvE.var l33) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l27) (EvE.var l32) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 35 = ...` (projection `u`/`v` component). -/

theorem proj_uv35_f_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l27 : s.locals 27 = some (.f64 n3)) (l31 : s.locals 31 = some (.f64 e1)) (l25 : s.locals 25 = some (.f64 n1)) (l33 : s.locals 33 = some (.f64 e3)) :
    ∃ s', ExS Gen.prog s
      (.set 35 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 31))
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 33)))) .normal s' ∧
      s'.locals 35 = some (.f64 ((crossF64 (n1, n2, n3) (e1, e2, e3)).2.1)) ∧
      (∀ t, t ≠ 35 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 35 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l27) (EvE.var l31) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l25) (EvE.var l33) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 36 = ...` (projection `u`/`v` component). -/

theorem proj_uv36_f_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l32 : s.locals 32 = some (.f64 e2)) (l26 : s.locals 26 = some (.f64 n2)) (l31 : s.locals 31 = some (.f64 e1)) :
    ∃ s', ExS Gen.prog s
      (.set 36 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 32))
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 31)))) .normal s' ∧
      s'.locals 36 = some (.f64 ((crossF64 (n1, n2, n3) (e1, e2, e3)).2.2)) ∧
      (∀ t, t ≠ 36 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 36 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l25) (EvE.var l32) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l26) (EvE.var l31) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 37 = ...` (projection `u`/`v` component). -/

theorem proj_uv37_f_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l26 : s.locals 26 = some (.f64 n2)) (l27 : s.locals 27 = some (.f64 n3))
    (l36 : s.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.2)) (l35 : s.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.1)) :
    ∃ s', ExS Gen.prog s
      (.set 37 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 36))
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 35)))) .normal s' ∧
      s'.locals 37 = some (.f64 ((crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (e1, e2, e3))).1)) ∧
      (∀ t, t ≠ 37 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 37 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l26) (EvE.var l36) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l27) (EvE.var l35) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 38 = ...` (projection `u`/`v` component). -/

theorem proj_uv38_f_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l27 : s.locals 27 = some (.f64 n3)) (l34 : s.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).1))
    (l25 : s.locals 25 = some (.f64 n1)) (l36 : s.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.2)) :
    ∃ s', ExS Gen.prog s
      (.set 38 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 34))
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 36)))) .normal s' ∧
      s'.locals 38 = some (.f64 ((crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (e1, e2, e3))).2.1)) ∧
      (∀ t, t ≠ 38 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 38 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l27) (EvE.var l34) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l25) (EvE.var l36) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 39 = ...` (projection `u`/`v` component). -/

theorem proj_uv39_f_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l35 : s.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.1)) (l26 : s.locals 26 = some (.f64 n2)) (l34 : s.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).1)) :
    ∃ s', ExS Gen.prog s
      (.set 39 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 35))
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 34)))) .normal s' ∧
      s'.locals 39 = some (.f64 ((crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (e1, e2, e3))).2.2)) ∧
      (∀ t, t ≠ 39 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 39 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l25) (EvE.var l35) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l26) (EvE.var l34) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 40 = 0; loop 2` (in-plane projection). -/

theorem proj_set40_loop2_f_exs (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat) (c u v : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoadF mem qb qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State) (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n)) (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l34 : s.locals 34 = some (.f64 u.1)) (l35 : s.locals 35 = some (.f64 u.2.1))
    (l36 : s.locals 36 = some (.f64 u.2.2))
    (l37 : s.locals 37 = some (.f64 v.1)) (l38 : s.locals 38 = some (.f64 v.2.1))
    (l39 : s.locals 39 = some (.f64 v.2.2))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 40 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_f_loop2) .normal s' ∧
      s'.locals 40 = some (.int ⟨32, false⟩ n) ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l40, u1, hm1, hr1⟩ :=
    set_exs_untouched s 40 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l4s1 : s1.locals 4 = some (.ptr wb 0) := by rw [u1 4 (by decide)]; exact l4
  have l5s1 : s1.locals 5 = some (.f64 c.1) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 c.2.1) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 c.2.2) := by rw [u1 7 (by decide)]; exact l7
  have l34s1 : s1.locals 34 = some (.f64 u.1) := by rw [u1 34 (by decide)]; exact l34
  have l35s1 : s1.locals 35 = some (.f64 u.2.1) := by rw [u1 35 (by decide)]; exact l35
  have l36s1 : s1.locals 36 = some (.f64 u.2.2) := by rw [u1 36 (by decide)]; exact l36
  have l37s1 : s1.locals 37 = some (.f64 v.1) := by rw [u1 37 (by decide)]; exact l37
  have l38s1 : s1.locals 38 = some (.f64 v.2.1) := by rw [u1 38 (by decide)]; exact l38
  have l39s1 : s1.locals 39 = some (.f64 v.2.2) := by rw [u1 39 (by decide)]; exact l39
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  obtain ⟨sf, hloop, l40f, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj2_loopF g qb qblk pb po wb pblk n c u v hn32 hn2 hload hbq hpb_len
      hqbpb hwbpb hpb hpo s1 l0s1 l1s1 l4s1 l5s1 l6s1 l7s1 l34s1 l35s1 l36s1 l37s1 l38s1 l39s1
      l40 (by rw [hm1]; exact mqb) (by rw [hm1]; exact mpb) (by rw [hm1]; exact mwb) hro1
  refine ⟨sf, ?_, l40f, mqbf, mpbf, mwbf, ?_, srof⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · intro b hb; rw [frb b hb, hm1]

/-- `set 50 = 0; loop 3` (bbox). -/

theorem proj_good_f_exs (g : Nat → Nat) (s : State) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat) (n1 n2 n3 : Nat)
    (l0 : s.locals 0 = some (.ptr qb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (l11 : s.locals 11 = some (.f64 n1)) (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3))
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoadF mem qb qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false)
    (hna1 : f64IsNaN (dabsBits n1) = false) (hna2 : f64IsNaN (dabsBits n2) = false)
    (hna3 : f64IsNaN (dabsBits n3) = false) :
    ∃ s', ExS Gen.prog s projGoodF (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (ipBlock pblk po g (g 0, g 1, g 2)
        (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
        (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))) n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l25, l26, l27, u1, hm1, hr1⟩ := proj_w_copy_f_exs s n1 n2 n3 l11 l12 l13
  obtain ⟨s2, h2, l28, l29, l30, u2, hm2, hr2⟩ := proj_abs_f_exs s1 n1 n2 n3 l25 l26 l27
  obtain ⟨s3, h3, l31z, l32z, l33z, u3, hm3, hr3⟩ := proj_unit_zero_f_exs s2
  have l28s3 : s3.locals 28 = some (.f64 (dabsBits n1)) := by
    rw [u3 28 (by decide) (by decide) (by decide)]; exact l28
  have l29s3 : s3.locals 29 = some (.f64 (dabsBits n2)) := by
    rw [u3 29 (by decide) (by decide) (by decide)]; exact l29
  have l30s3 : s3.locals 30 = some (.f64 (dabsBits n3)) := by
    rw [u3 30 (by decide) (by decide) (by decide)]; exact l30
  obtain ⟨s4, h4, l31e, l32e, l33e, u4, hm4, hr4⟩ :=
    proj_axis_ite_f_exs s3 (dabsBits n1) (dabsBits n2) (dabsBits n3)
      l28s3 l29s3 l30s3 l31z l32z l33z hna1 hna2 hna3
  have l26s4 : s4.locals 26 = some (.f64 n2) := by
    rw [u4 26 (by decide) (by decide) (by decide), u3 26 (by decide) (by decide) (by decide),
      u2 26 (by decide) (by decide) (by decide)]; exact l26
  have l27s4 : s4.locals 27 = some (.f64 n3) := by
    rw [u4 27 (by decide) (by decide) (by decide), u3 27 (by decide) (by decide) (by decide),
      u2 27 (by decide) (by decide) (by decide)]; exact l27
  obtain ⟨s5, h5, l34, u5, hm5, hr5⟩ :=
    proj_uv34_f_exs s4 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l26s4 l27s4 l32e l33e
  have l27s5 : s5.locals 27 = some (.f64 n3) := by rw [u5 27 (by decide)]; exact l27s4
  have l31s5 : s5.locals 31 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1) := by
    rw [u5 31 (by decide)]; exact l31e
  have l25s5 : s5.locals 25 = some (.f64 n1) := by
    rw [u5 25 (by decide), u4 25 (by decide) (by decide) (by decide),
      u3 25 (by decide) (by decide) (by decide), u2 25 (by decide) (by decide) (by decide)]
    exact l25
  have l33s5 : s5.locals 33 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2) := by
    rw [u5 33 (by decide)]; exact l33e
  obtain ⟨s6, h6, l35, u6, hm6, hr6⟩ :=
    proj_uv35_f_exs s5 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l27s5 l31s5 l25s5 l33s5
  have l25s6 : s6.locals 25 = some (.f64 n1) := by rw [u6 25 (by decide)]; exact l25s5
  have l32s6 : s6.locals 32 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1) := by
    rw [u6 32 (by decide), u5 32 (by decide)]; exact l32e
  have l26s6 : s6.locals 26 = some (.f64 n2) := by
    rw [u6 26 (by decide), u5 26 (by decide)]; exact l26s4
  have l31s6 : s6.locals 31 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1) := by
    rw [u6 31 (by decide)]; exact l31s5
  obtain ⟨s7, h7, l36, u7, hm7, hr7⟩ :=
    proj_uv36_f_exs s6 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l25s6 l32s6 l26s6 l31s6
  have l26s7 : s7.locals 26 = some (.f64 n2) := by rw [u7 26 (by decide)]; exact l26s6
  have l27s7 : s7.locals 27 = some (.f64 n3) := by
    rw [u7 27 (by decide), u6 27 (by decide)]; exact l27s5
  have l36s7 : s7.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.2) := l36
  have l35s7 : s7.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.1) := by
    rw [u7 35 (by decide)]; exact l35
  obtain ⟨s8, h8, l37, u8, hm8, hr8⟩ :=
    proj_uv37_f_exs s7 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l26s7 l27s7 l36s7 l35s7
  have l27s8 : s8.locals 27 = some (.f64 n3) := by rw [u8 27 (by decide)]; exact l27s7
  have l34s8 : s8.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).1) := by
    rw [u8 34 (by decide), u7 34 (by decide), u6 34 (by decide)]; exact l34
  have l25s8 : s8.locals 25 = some (.f64 n1) := by
    rw [u8 25 (by decide), u7 25 (by decide)]; exact l25s6
  have l36s8 : s8.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.2) := by
    rw [u8 36 (by decide)]; exact l36s7
  obtain ⟨s9, h9, l38, u9, hm9, hr9⟩ :=
    proj_uv38_f_exs s8 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l27s8 l34s8 l25s8 l36s8
  have l25s9 : s9.locals 25 = some (.f64 n1) := by rw [u9 25 (by decide)]; exact l25s8
  have l35s9 : s9.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.1) := by
    rw [u9 35 (by decide), u8 35 (by decide)]; exact l35s7
  have l26s9 : s9.locals 26 = some (.f64 n2) := by
    rw [u9 26 (by decide), u8 26 (by decide)]; exact l26s7
  have l34s9 : s9.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).1) := by
    rw [u9 34 (by decide)]; exact l34s8
  obtain ⟨s10, h10, l39, u10, hm10, hr10⟩ :=
    proj_uv39_f_exs s9 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l25s9 l35s9 l26s9 l34s9
  have l37s9 : s9.locals 37 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).1) := by
    rw [u9 37 (by decide)]; exact l37
  have l34s10 : s10.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).1) := by
    rw [u10 34 (by decide)]; exact l34s9
  have l35s10 : s10.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.1) := by
    rw [u10 35 (by decide)]; exact l35s9
  have l36s10 : s10.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.2) := by
    rw [u10 36 (by decide), u9 36 (by decide), u8 36 (by decide)]; exact l36s7
  have l37s10 : s10.locals 37 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).1) := by
    rw [u10 37 (by decide)]; exact l37s9
  have l38s10 : s10.locals 38 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).2.1) := by
    rw [u10 38 (by decide)]; exact l38
  have l39s10 : s10.locals 39 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).2.2) := l39
  have l0s10 : s10.locals 0 = some (.ptr qb 0) := by
    rw [u10 0 (by decide), u9 0 (by decide), u8 0 (by decide), u7 0 (by decide),
      u6 0 (by decide), u5 0 (by decide), u4 0 (by decide) (by decide) (by decide),
      u3 0 (by decide) (by decide) (by decide), u2 0 (by decide) (by decide) (by decide),
      u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s10 : s10.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u10 1 (by decide), u9 1 (by decide), u8 1 (by decide), u7 1 (by decide),
      u6 1 (by decide), u5 1 (by decide), u4 1 (by decide) (by decide) (by decide),
      u3 1 (by decide) (by decide) (by decide), u2 1 (by decide) (by decide) (by decide),
      u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l4s10 : s10.locals 4 = some (.ptr wb 0) := by
    rw [u10 4 (by decide), u9 4 (by decide), u8 4 (by decide), u7 4 (by decide),
      u6 4 (by decide), u5 4 (by decide), u4 4 (by decide) (by decide) (by decide),
      u3 4 (by decide) (by decide) (by decide), u2 4 (by decide) (by decide) (by decide),
      u1 4 (by decide) (by decide) (by decide)]; exact l4
  have l5s10 : s10.locals 5 = some (.f64 (g 0)) := by
    rw [u10 5 (by decide), u9 5 (by decide), u8 5 (by decide), u7 5 (by decide),
      u6 5 (by decide), u5 5 (by decide), u4 5 (by decide) (by decide) (by decide),
      u3 5 (by decide) (by decide) (by decide), u2 5 (by decide) (by decide) (by decide),
      u1 5 (by decide) (by decide) (by decide)]; exact l5
  have l6s10 : s10.locals 6 = some (.f64 (g 1)) := by
    rw [u10 6 (by decide), u9 6 (by decide), u8 6 (by decide), u7 6 (by decide),
      u6 6 (by decide), u5 6 (by decide), u4 6 (by decide) (by decide) (by decide),
      u3 6 (by decide) (by decide) (by decide), u2 6 (by decide) (by decide) (by decide),
      u1 6 (by decide) (by decide) (by decide)]; exact l6
  have l7s10 : s10.locals 7 = some (.f64 (g 2)) := by
    rw [u10 7 (by decide), u9 7 (by decide), u8 7 (by decide), u7 7 (by decide),
      u6 7 (by decide), u5 7 (by decide), u4 7 (by decide) (by decide) (by decide),
      u3 7 (by decide) (by decide) (by decide), u2 7 (by decide) (by decide) (by decide),
      u1 7 (by decide) (by decide) (by decide)]; exact l7
  have hmem10 : s10.mem = s.mem := by rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hro10 : s10.ro = false := by
    rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hro
  obtain ⟨sf, hsf, l40f, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj_set40_loop2_f_exs g qb qblk pb po wb pblk n (g 0, g 1, g 2)
      (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
      (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))))
      hn32 hn2 hload hbq hpb_len hqbpb hwbpb hpb hpo
      s10 l0s10 l1s10 l4s10 l5s10 l6s10 l7s10 l34s10 l35s10 l36s10 l37s10 l38s10 l39s10
      (by rw [hmem10]; exact mqb) (by rw [hmem10]; exact mpb) (by rw [hmem10]; exact mwb) hro10
  have hbody : ExS Gen.prog s projGoodF (.ret (some (.int ⟨32, true⟩ 1))) sf := by
    unfold projGoodF
    exact ExS.seq (p := Gen.prog) h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4
      (ExS.seq h5 (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 (ExS.seq h9 (ExS.seq h10
        (ExS.seq hsf (ExS.ret (p := Gen.prog) (EvE.const _))))))))))))
  refine ⟨sf, hbody, mqbf, mpbf, mwbf, ?_, srof⟩
  · intro b hb; rw [frb b hb, hmem10]

/-- The fallback (bbox) branch of `tobj_tess_project_d`, verified through to `ret 0`. -/

theorem proj_span0_f_exs (s : State) (mn0 mx0 : Nat)
    (l44 : s.locals 44 = some (.f64 mn0)) (l45 : s.locals 45 = some (.f64 mx0)) :
    ∃ s', ExS Gen.prog s (.set 54 (.bin .sub (some ⟨64, false⟩) (.var 45) (.var 44))) .normal s' ∧
      s'.locals 54 = some (.f64 (F64.subBits mx0 mn0)) ∧
      (∀ t, t ≠ 54 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 54 _ _ (EvE.bin (p := Gen.prog) (EvE.var l45) (EvE.var l44)
    (evalBin_f64_sub_t mx0 mn0))

/-- `set 55 = mx1 - mn1`. -/

theorem proj_span1_f_exs (s : State) (mn1 mx1 : Nat)
    (l46 : s.locals 46 = some (.f64 mn1)) (l47 : s.locals 47 = some (.f64 mx1)) :
    ∃ s', ExS Gen.prog s (.set 55 (.bin .sub (some ⟨64, false⟩) (.var 47) (.var 46))) .normal s' ∧
      s'.locals 55 = some (.f64 (F64.subBits mx1 mn1)) ∧
      (∀ t, t ≠ 55 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 55 _ _ (EvE.bin (p := Gen.prog) (EvE.var l47) (EvE.var l46)
    (evalBin_f64_sub_t mx1 mn1))

/-- `set 56 = mx2 - mn2`. -/

theorem proj_span2_f_exs (s : State) (mn2 mx2 : Nat)
    (l48 : s.locals 48 = some (.f64 mn2)) (l49 : s.locals 49 = some (.f64 mx2)) :
    ∃ s', ExS Gen.prog s (.set 56 (.bin .sub (some ⟨64, false⟩) (.var 49) (.var 48))) .normal s' ∧
      s'.locals 56 = some (.f64 (F64.subBits mx2 mn2)) ∧
      (∀ t, t ≠ 56 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 56 _ _ (EvE.bin (p := Gen.prog) (EvE.var l49) (EvE.var l48)
    (evalBin_f64_sub_t mx2 mn2))

/-- `set 44 = pts[0]; set 45 = (var 44)`. -/

theorem proj_set60_loop4_f_exs (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n d : Nat) (c : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hd : d < 2147483648)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoadF mem qb qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State) (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n)) (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 60 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_f_loop4) .normal s' ∧
      s'.locals 60 = some (.int ⟨32, false⟩ n) ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l60, u1, hm1, hr1⟩ :=
    set_exs_untouched s 60 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l4s1 : s1.locals 4 = some (.ptr wb 0) := by rw [u1 4 (by decide)]; exact l4
  have l5s1 : s1.locals 5 = some (.f64 c.1) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 c.2.1) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 c.2.2) := by rw [u1 7 (by decide)]; exact l7
  have l57s1 : s1.locals 57 = some (.int ⟨32, true⟩ d) := by rw [u1 57 (by decide)]; exact l57
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  obtain ⟨sf, hloop, l60f, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj4_loopF g qb qblk pb po wb pblk n d c hn32 hn2 hd hload hbq hpb_len
      hqbpb hwbpb hpb hpo s1 l0s1 l1s1 l4s1 l5s1 l6s1 l7s1 l57s1 l60
      (by rw [hm1]; exact mqb) (by rw [hm1]; exact mpb) (by rw [hm1]; exact mwb) hro1
  refine ⟨sf, ?_, l60f, mqbf, mpbf, mwbf, ?_, srof⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · intro b hb; rw [frb b hb, hm1]


/-! ### NaN propagation through the modelled double operations -/

/-- The semantics' NaN test is `F64.isNaN`. -/

theorem proj_fallback_f_exs (g : Nat → Nat) (s : State) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0)
    (l0 : s.locals 0 = some (.ptr qb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoadF mem qb qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) = false) (hsp1 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) = false) :
    ∃ s', ExS Gen.prog s projFallbackF (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (fbBlock pblk po (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) g (g 0, g 1, g 2) n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l44, l45, u1, hm1, hr1⟩ :=
    proj_bbox_pair0_f_exs s qb qblk g l0 mqb (hload s.mem mqb) (by have := hbq 1 (by omega); omega)
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by
    rw [u1 0 (by decide) (by decide)]; exact l0
  have hm1' : s1.mem qb = some qblk := by rw [hm1]; exact mqb
  have hload1 : PtsLoadF s1.mem qb qblk g := by rw [hm1]; exact (hload s.mem mqb)
  obtain ⟨s2, h2, l46, l47, u2, hm2, hr2⟩ :=
    proj_bbox_pair1_f_exs s1 qb qblk g l0s1 hm1' hload1
      (by have := hbq 2 (by omega); omega)
  have l0s2 : s2.locals 0 = some (.ptr qb 0) := by
    rw [u2 0 (by decide) (by decide), u1 0 (by decide) (by decide)]; exact l0
  have hm2' : s2.mem qb = some qblk := by rw [hm2, hm1]; exact mqb
  have hload2 : PtsLoadF s2.mem qb qblk g := by rw [hm2, hm1]; exact (hload s.mem mqb)
  obtain ⟨s3, h3, l48, l49, u3, hm3, hr3⟩ :=
    proj_bbox_pair2_f_exs s2 qb qblk g l0s2 hm2' hload2
      (by have := hbq 3 (by omega); omega)
  have l0s3 : s3.locals 0 = some (.ptr qb 0) := by
    rw [u3 0 (by decide) (by decide), u2 0 (by decide) (by decide),
      u1 0 (by decide) (by decide)]; exact l0
  have l1s3 : s3.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u3 1 (by decide) (by decide), u2 1 (by decide) (by decide),
      u1 1 (by decide) (by decide)]; exact l1
  have l44s3 : s3.locals 44 = some (.f64 (g 0)) := by
    rw [u3 44 (by decide) (by decide), u2 44 (by decide) (by decide)]; exact l44
  have l45s3 : s3.locals 45 = some (.f64 (g 0)) := by
    rw [u3 45 (by decide) (by decide), u2 45 (by decide) (by decide)]; exact l45
  have l46s3 : s3.locals 46 = some (.f64 (g 1)) := by
    rw [u3 46 (by decide) (by decide)]; exact l46
  have l47s3 : s3.locals 47 = some (.f64 (g 1)) := by
    rw [u3 47 (by decide) (by decide)]; exact l47
  have hm3' : s3.mem qb = some qblk := by rw [hm3, hm2, hm1]; exact mqb
  have hload3 : PtsLoadF s3.mem qb qblk g := by rw [hm3, hm2, hm1]; exact (hload s.mem mqb)
  have hro3 : s3.ro = false := by rw [hr3, hr2, hr1]; exact hro
  have hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ qblk.length := fun t ht => hbq t (by omega)
  obtain ⟨s4, h4, q44, q45, q46, q47, q48, q49, hm4, sro4, fr4⟩ :=
    proj_set50_loop3_f_exs g s3 qb qblk n (g 0, g 0, g 1, g 1, g 2, g 2)
      hn hn32 hm3' hload3 hfin hbnd l0s3 l1s3 l44s3 l45s3 l46s3 l47s3 l48 l49
      (hfin 0) (hfin 0) (hfin 1) (hfin 1) (hfin 2) (hfin 2) hro3
  obtain ⟨s5, h5, l54, u5, hm5, hr5⟩ :=
    proj_span0_f_exs s4 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1) q44 q45
  have l46s5 : s5.locals 46 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by rw [u5 46 (by decide)]; exact q46
  have l47s5 : s5.locals 47 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1)) := by rw [u5 47 (by decide)]; exact q47
  obtain ⟨s6, h6, l55, u6, hm6, hr6⟩ :=
    proj_span1_f_exs s5 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1) l46s5 l47s5
  have l48s6 : s6.locals 48 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := by
    rw [u6 48 (by decide), u5 48 (by decide)]; exact q48
  have l49s6 : s6.locals 49 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2)) := by
    rw [u6 49 (by decide), u5 49 (by decide)]; exact q49
  obtain ⟨s7, h7, l56, u7, hm7, hr7⟩ :=
    proj_span2_f_exs s6 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2) l48s6 l49s6
  have l54s7 : s7.locals 54 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)) := by
    rw [u7 54 (by decide), u6 54 (by decide)]; exact l54
  have l55s7 : s7.locals 55 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by
    rw [u7 55 (by decide)]; exact l55
  have l56s7 : s7.locals 56 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := l56
  -- set 57 = 0
  obtain ⟨sA, hA, l57a, uA, hmA, hrA⟩ :=
    set_exs_untouched s7 57 _ (.int ⟨32, true⟩ 0) (EvE.const _)
  have l54sA : sA.locals 54 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)) := by rw [uA 54 (by decide)]; exact l54s7
  have l55sA : sA.locals 55 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by rw [uA 55 (by decide)]; exact l55s7
  have l56sA : sA.locals 56 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := by rw [uA 56 (by decide)]; exact l56s7
  -- if (span1 < span0) drop = 1
  obtain ⟨sB, hB, l57b, uB, hmB, hrB⟩ :=
    drop1_if_exs sA (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) 0 l54sA l55sA l57a hsp0 hsp1 (by decide)
  have l57sB : sB.locals 57 = some (.int ⟨32, true⟩ (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) := by
    simpa [drop1] using l57b
  have l54sB : sB.locals 54 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)) := by rw [uB 54 (by decide)]; exact l54sA
  have l55sB : sB.locals 55 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by rw [uB 55 (by decide)]; exact l55sA
  have l56sB : sB.locals 56 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := by rw [uB 56 (by decide)]; exact l56sA
  -- if (span2 < chosen) drop = 2
  obtain ⟨sC, hC, l57c, uC, hmC, hrC⟩ :=
    proj_drop2_exs sB (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))
      l54sB l55sB l56sB l57sB (drop1_lt _ _) hsp0 hsp1 hsp2
  -- a0 / a1
  obtain ⟨sD, hD, l58, uD, hmD, hrD⟩ :=
    axis0_exs sC (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) l57c (drop2_lt _ _ _ _ (drop1_lt _ _))
  have l57sD : sD.locals 57 = some (.int ⟨32, true⟩ (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)))) := by rw [uD 57 (by decide)]; exact l57c
  obtain ⟨sE, hE, l59, uE, hmE, hrE⟩ :=
    axis1_exs sD (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) l57sD (drop2_lt _ _ _ _ (drop1_lt _ _))
  have l57sE : sE.locals 57 = some (.int ⟨32, true⟩ (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)))) := by rw [uE 57 (by decide)]; exact l57sD
  have hmE' : sE.mem = s.mem := by
    rw [hmE, hmD, hmC, hmB, hmA, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hroE : sE.ro = false := by
    rw [hrE, hrD, hrC, hrB, hrA, hr7, hr6, hr5, sro4]
  have l0sE : sE.locals 0 = some (.ptr qb 0) := by
    rw [uE 0 (by decide), uD 0 (by decide), uC 0 (by decide), uB 0 (by decide),
      uA 0 (by decide), u7 0 (by decide), u6 0 (by decide), u5 0 (by decide),
      fr4 0 (by omega), u3 0 (by decide) (by decide), u2 0 (by decide) (by decide),
      u1 0 (by decide) (by decide)]; exact l0
  have l1sE : sE.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [uE 1 (by decide), uD 1 (by decide), uC 1 (by decide), uB 1 (by decide),
      uA 1 (by decide), u7 1 (by decide), u6 1 (by decide), u5 1 (by decide),
      fr4 1 (by omega), u3 1 (by decide) (by decide), u2 1 (by decide) (by decide),
      u1 1 (by decide) (by decide)]; exact l1
  have l4sE : sE.locals 4 = some (.ptr wb 0) := by
    rw [uE 4 (by decide), uD 4 (by decide), uC 4 (by decide), uB 4 (by decide),
      uA 4 (by decide), u7 4 (by decide), u6 4 (by decide), u5 4 (by decide),
      fr4 4 (by omega), u3 4 (by decide) (by decide), u2 4 (by decide) (by decide),
      u1 4 (by decide) (by decide)]; exact l4
  have l5sE : sE.locals 5 = some (.f64 (g 0)) := by
    rw [uE 5 (by decide), uD 5 (by decide), uC 5 (by decide), uB 5 (by decide),
      uA 5 (by decide), u7 5 (by decide), u6 5 (by decide), u5 5 (by decide),
      fr4 5 (by omega), u3 5 (by decide) (by decide), u2 5 (by decide) (by decide),
      u1 5 (by decide) (by decide)]; exact l5
  have l6sE : sE.locals 6 = some (.f64 (g 1)) := by
    rw [uE 6 (by decide), uD 6 (by decide), uC 6 (by decide), uB 6 (by decide),
      uA 6 (by decide), u7 6 (by decide), u6 6 (by decide), u5 6 (by decide),
      fr4 6 (by omega), u3 6 (by decide) (by decide), u2 6 (by decide) (by decide),
      u1 6 (by decide) (by decide)]; exact l6
  have l7sE : sE.locals 7 = some (.f64 (g 2)) := by
    rw [uE 7 (by decide), uD 7 (by decide), uC 7 (by decide), uB 7 (by decide),
      uA 7 (by decide), u7 7 (by decide), u6 7 (by decide), u5 7 (by decide),
      fr4 7 (by omega), u3 7 (by decide) (by decide), u2 7 (by decide) (by decide),
      u1 7 (by decide) (by decide)]; exact l7
  obtain ⟨sf, hsf, l60, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj_set60_loop4_f_exs g qb qblk pb po wb pblk n (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) (g 0, g 1, g 2)
      hn32 hn2 (drop2_lt _ _ _ _ (drop1_lt _ _)) hload hbq hpb_len hqbpb hwbpb hpb hpo
      sE l0sE l1sE l4sE l5sE l6sE l7sE l57sE
      (by rw [hmE']; exact mqb) (by rw [hmE']; exact mpb) (by rw [hmE']; exact mwb) hroE
  have hbody : ExS Gen.prog s projFallbackF (.ret (some (.int ⟨32, true⟩ 0))) sf := by
    unfold projFallbackF
    exact ExS.seq (p := Gen.prog) h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4
      (ExS.seq h5 (ExS.seq h6 (ExS.seq h7 (ExS.seq hA (ExS.seq hB (ExS.seq hC
        (ExS.seq hD (ExS.seq hE (ExS.seq hsf
          (ExS.ret (p := Gen.prog) (EvE.const _))))))))))))))
  refine ⟨sf, hbody, mqbf, mpbf, mwbf, ?_, srof⟩
  · intro b hb; rw [frb b hb, hmE']


/-! ### W2.3 — `_f` prefix arithmetic lemmas -/

theorem proj_cm2_f_exs (s : State) (mx : Nat) (l8 : s.locals 8 = some (.f64 mx)) :
    ∃ s', ExS Gen.prog s (.set 23 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 8))) .normal s' ∧
      s'.locals 23 = some (.f64 (F64.mulBits mx mx)) ∧
      (∀ t, t ≠ 23 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 23 _ _ (EvE.bin (p := Gen.prog) (EvE.var l8) (EvE.var l8)
    (evalBin_f64_mul_t mx mx))

/-- `set 24 = cm2² * REL_N`. -/

theorem proj_g_f_exs (s : State) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 11 (.const (.f64 0)))
        (.seq (.set 12 (.const (.f64 0))) (.set 13 (.const (.f64 0))))) .normal s' ∧
      s'.locals 11 = some (.f64 0) ∧ s'.locals 12 = some (.f64 0) ∧
      s'.locals 13 = some (.f64 0) ∧
      (∀ t, t ≠ 11 → t ≠ 12 → t ≠ 13 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l11, u1, hm1, hr1⟩ := set_exs_untouched s 11 _ (.f64 0) (EvE.const _)
  obtain ⟨s2, h2, l12, u2, hm2, hr2⟩ := set_exs_untouched s1 12 _ (.f64 0) (EvE.const _)
  obtain ⟨s3, h3, l13, u3, hm3, hr3⟩ := set_exs_untouched s2 13 _ (.f64 0) (EvE.const _)
  refine ⟨s3, ?_, ?_, ?_, l13, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 11 (by decide), u2 11 (by decide)]; exact l11
  · rw [u3 12 (by decide)]; exact l12
  · intro t h11 h12 h13; rw [u3 t h13, u2 t h12, u1 t h11]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `set 25 = n1; set 26 = n2; set 27 = n3` (normal copy). -/

theorem proj_guard_false_f_exs (s : State) (len2 thresh : Nat) (good : Stmt)
    (l22 : s.locals 22 = some (.f64 len2)) (l24 : s.locals 24 = some (.f64 thresh))
    (hna : f64IsNaN len2 = false) (hnb : f64IsNaN thresh = false)
    (hb : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)) = false) :
    ExS Gen.prog s
      (.ite (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
            (.bin .gt none (.var 22) (.var 24)))
          (.bin .gt none (.var 22) (.const (.f64 0)))) good .skip) .normal s :=
  ExS.ite (p := Gen.prog) (basis_guard_eval s len2 thresh l22 l24 hna hnb) (truthy_boolVal _)
    (by rw [hb]; exact ExS.skip (p := Gen.prog))

/-- `set 11 = 0; set 12 = 0; set 13 = 0` (normal accumulator init). -/

theorem proj_guard_true_f_exs (s : State) (len2 thresh : Nat) (good : Stmt)
    (o : Outcome) (s' : State)
    (l22 : s.locals 22 = some (.f64 len2)) (l24 : s.locals 24 = some (.f64 thresh))
    (hna : f64IsNaN len2 = false) (hnb : f64IsNaN thresh = false)
    (hb : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)) = true)
    (hgood : ExS Gen.prog s good o s') :
    ExS Gen.prog s
      (.ite (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
            (.bin .gt none (.var 22) (.var 24)))
          (.bin .gt none (.var 22) (.const (.f64 0)))) good .skip) o s' :=
  ExS.ite (p := Gen.prog) (basis_guard_eval s len2 thresh l22 l24 hna hnb) (truthy_boolVal _)
    (by rw [hb]; exact hgood)

/-- The guard, untaken branch (state unchanged). -/

theorem proj_len2_f_exs (s : State) (n1 n2 n3 : Nat)
    (l11 : s.locals 11 = some (.f64 n1)) (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.set 22 (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 11) (.var 11))
          (.bin .mul (some ⟨64, false⟩) (.var 12) (.var 12)))
        (.bin .mul (some ⟨64, false⟩) (.var 13) (.var 13)))) .normal s' ∧
      s'.locals 22 = some (.f64 (F64.addBits
        (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2)) (F64.mulBits n3 n3))) ∧
      (∀ t, t ≠ 22 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have h11 := EvE.bin (p := Gen.prog) (EvE.var l11) (EvE.var l11) (evalBin_f64_mul_t n1 n1)
  have h12 := EvE.bin (p := Gen.prog) (EvE.var l12) (EvE.var l12) (evalBin_f64_mul_t n2 n2)
  have h13 := EvE.bin (p := Gen.prog) (EvE.var l13) (EvE.var l13) (evalBin_f64_mul_t n3 n3)
  have hin := EvE.bin h11 h12 (evalBin_f64_add_t _ _)
  have hall := EvE.bin hin h13 (evalBin_f64_add_t _ _)
  exact set_exs_untouched s 22 _ _ hall

/-- `set 23 = coordmax²`. -/

theorem proj_thresh_f_exs (s : State) (cm2 : Nat) (l23 : s.locals 23 = some (.f64 cm2)) :
    ∃ s', ExS Gen.prog s
      (.set 24 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 23) (.var 23))
        (.const (.f64 relNBits)))) .normal s' ∧
      s'.locals 24 = some (.f64 (F64.mulBits (F64.mulBits cm2 cm2) relNBits)) ∧
      (∀ t, t ≠ 24 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hs := EvE.bin (p := Gen.prog) (EvE.var l23) (EvE.var l23) (evalBin_f64_mul_t cm2 cm2)
  have h := EvE.bin hs (EvE.const _) (evalBin_f64_mul_t _ relNBits)
  exact set_exs_untouched s 24 _ _ h

/-- `PtsLoadF` only depends on the block the pointer maps to (the `_f` twin of
    `PtsLoad_same_block`). -/
theorem PtsLoadF_same_block (m m' : Mem) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (hm : m pb = some pblk) (hm' : m' pb = some pblk) (h : PtsLoadF m pb pblk g) :
    PtsLoadF m' pb pblk g := by
  intro t ht
  have h1 := h t ht
  simpa [load, readBytes, hm, hm'] using h1

/-! ### W2.3 — centroid loads -/

theorem proj_centroid_f_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoadF s.mem pb pblk g)
    (hb1' : 1 * 4 + 4 ≤ pblk.length) (hb2' : 2 * 4 + 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 5 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 4)))
        (.seq (.set 6 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 4)))
          (.set 7 (.load .f32 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 4))))) .normal s' ∧
      s'.locals 5 = some (.f64 (g 0)) ∧ s'.locals 6 = some (.f64 (g 1)) ∧
      s'.locals 7 = some (.f64 (g 2)) ∧
      (∀ t, t ≠ 5 → t ≠ 6 → t ≠ 7 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hidx0 : EvE Gen.prog s (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 4)
      (.ptr pb (0 * 4)) := by
    simpa using index_const_at s pb pblk 0 0 0 4 hv hm (by decide) (by omega)
  obtain ⟨s1, h1, l5, u1, hm1, hr1⟩ :=
    set_exs_untouched s 5 _ (.f64 (g 0)) (EvE.load hidx0 (hload 0 (by omega)))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have hload1 : PtsLoadF s1.mem pb pblk g := by rw [hm1]; exact hload
  have hidx1 : EvE Gen.prog s1 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 4)
      (.ptr pb (1 * 4)) := by
    simpa using index_const_at s1 pb pblk 0 0 1 4 (EvE.var l0s1)
      (by rw [hm1]; exact hm) (by decide) (by omega)
  obtain ⟨s2, h2, l6, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 6 _ (.f64 (g 1))
      (EvE.load hidx1 (by simpa using hload1 1 (by omega)))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by rw [u2 0 (by decide), u1 0 (by decide)]; exact l0
  have hload2 : PtsLoadF s2.mem pb pblk g := by rw [hm2]; exact hload1
  have hidx2 : EvE Gen.prog s2 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 4)
      (.ptr pb (2 * 4)) := by
    simpa using index_const_at s2 pb pblk 0 0 2 4 (EvE.var l0s2)
      (by rw [hm2, hm1]; exact hm) (by decide) (by simpa using hb2)
  obtain ⟨s3, h3, l7, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 7 _ (.f64 (g 2))
      (EvE.load hidx2 (by simpa using hload2 2 hb2'))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 5 (by decide), u2 5 (by decide)]; exact l5
  · rw [u3 6 (by decide)]; exact l6
  · exact l7
  · intro t h5 h6 h7
    rw [u3 t h7, u2 t h6, u1 t h5]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]
/-- The generated `_f` projection body is exactly the five-loop composition. -/
theorem tobj_tess_project_f_body_eq :
    Gen.tobj_tess_project_f.body =
      .seq projCentroidF (.seq (.set 8 (.const (.f64 0)))
        (.seq projInitF (.seq projGF (.seq projNormalF
          (.seq projLen2F (.seq projCm2F (.seq projThreshF
            (.seq projGuardF projFallbackF)))))))) := by
  unfold projCentroidF projInitF projGF projNormalF projLen2F projCm2F
    projThreshF projGuardF projFallbackF
  rfl

/-! ### W2.3 — `tobj_tess_project_f` refinement (the `_f` capstone) -/

theorem tobj_tess_project_f_refines
    (g gn : Nat → Nat) (s : State) (pb gb wb pw po : Nat)
    (pblk gblk p2dblk : Block) (n f : Nat) (n1 n2 n3 len2 thresh : Nat) (B : Bool)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold g n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold g n (0, 0, 0) n).2.1)
    (hn3 : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold g n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hn : n ≠ 0) (hn3b : 3 * n < 4294967296) (hn32 : 3 * n + 2 < 4294967296)
    (hn2b : 2 * n + 1 < 4294967296)
    (hlen : 12 * n ≤ pblk.length) (hlenp : po + 16 * n + 16 ≤ p2dblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
    (mb : WCell s.mem wb pw po)
    (hp : s.mem pw = some p2dblk)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ pblk.length)
    (hne1 : pb ≠ pw) (hne2 : wb ≠ pw ∨ (wb = pw ∧ 8 ≤ po)) (hne3 : gb ≠ pw)
    (hpin : pw < 4294967295) (hpo : po < 4294967296)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l2 : s.locals 2 = some (.ptr gb 0))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ f))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hfinD : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) = false) (hsp1 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_project_f.body
        (.ret (some (.int ⟨32, true⟩ (if B then 1 else 0)))) s' ∧
      s'.mem pb = some pblk ∧ s'.mem gb = some gblk ∧
      WCell s'.mem wb pw po ∧
      s'.mem pw = some (if B then
          ipBlock p2dblk po g (g 0, g 1, g 2)
            (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
            (crossF64 (n1, n2, n3)
              (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))) n
        else fbBlock p2dblk po (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) g (g 0, g 1, g 2) n) ∧
      (∀ b', b' ≠ pw → s'.mem b' = s.mem b') ∧ s'.ro = false := by
  obtain ⟨s1, h1, l5, l6, l7, u1, hm1, hr1⟩ :=
    proj_centroid_f_exs s pb pblk g l0 hm hload (by omega) (by omega)
  obtain ⟨s2, h2, l8, u2, hm2, hr2⟩ := set_exs_untouched s1 8 _ (.f64 0) (EvE.const _)
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    rw [u2 0 (by decide), u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s2 : s2.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u2 1 (by decide), u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l5s2 : s2.locals 5 = some (.f64 (g 0)) := by rw [u2 5 (by decide)]; exact l5
  have l6s2 : s2.locals 6 = some (.f64 (g 1)) := by rw [u2 6 (by decide)]; exact l6
  have l7s2 : s2.locals 7 = some (.f64 (g 2)) := by rw [u2 7 (by decide)]; exact l7
  have hm2' : s2.mem pb = some pblk := by rw [hm2, hm1]; exact hm
  have hload2 : PtsLoadF s2.mem pb pblk g := by rw [hm2, hm1]; exact hload
  have hro2 : s2.ro = false := by rw [hr2, hr1]; exact hro
  obtain ⟨s3, h3, l8f, l5i, l6i, l7i, fr3, hm3, hr3⟩ :=
    proj_init_f_exs g s2 pb pblk n hn3b hlen hm2' hload2 hfinD l0s2 l1s2 l5s2 l6s2 l7s2
      l8 hro2
  obtain ⟨s4, h4, l11z, l12z, l13z, u4, hm4, hr4⟩ := proj_g_f_exs s3
  have l0s4 : s4.locals 0 = some (.ptr pb 0) := by
    rw [u4 0 (by decide) (by decide) (by decide), fr3 0 (by omega) (by omega) (by omega),
      u2 0 (by decide), u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s4 : s4.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u4 1 (by decide) (by decide) (by decide), fr3 1 (by omega) (by omega) (by omega),
      u2 1 (by decide), u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l2s4 : s4.locals 2 = some (.ptr gb 0) := by
    rw [u4 2 (by decide) (by decide) (by decide), fr3 2 (by omega) (by omega) (by omega),
      u2 2 (by decide), u1 2 (by decide) (by decide) (by decide)]; exact l2
  have l3s4 : s4.locals 3 = some (.int ⟨32, false⟩ f) := by
    rw [u4 3 (by decide) (by decide) (by decide), fr3 3 (by omega) (by omega) (by omega),
      u2 3 (by decide), u1 3 (by decide) (by decide) (by decide)]; exact l3
  have hm4' : s4.mem pb = some pblk := by rw [hm4, hm3, hm2, hm1]; exact hm
  have hload4 : PtsLoadF s4.mem pb pblk g := by rw [hm4, hm3, hm2, hm1]; exact hload
  have hmg4 : s4.mem gb = some gblk := by rw [hm4, hm3, hm2, hm1]; exact hmg
  have hro4 : s4.ro = false := by rw [hr4, hr3, hr2, hr1]; exact hro
  have hgload4 : ∀ t, t < 3 → load s4.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)) := by
    intro t ht; rw [hm4, hm3, hm2, hm1]; exact hgload t ht
  obtain ⟨s5, h5, l11n, l12n, l13n, fr5, hm5, hr5⟩ :=
    proj_normal_f_exs g gn s4 pb gb pblk gblk n f hn hn32 hm4' hload4 hbnd hmg4 hglen
      hgload4 l0s4 l1s4 l2s4 l3s4 l11z l12z l13z hro4
  have l11s5 : s5.locals 11 = some (.f64 n1) := by rw [l11n, ← hn1]
  have l12s5 : s5.locals 12 = some (.f64 n2) := by rw [l12n, ← hn2]
  have l13s5 : s5.locals 13 = some (.f64 n3) := by rw [l13n, ← hn3]
  obtain ⟨s6, h6, l22, u6, hm6, hr6⟩ := proj_len2_f_exs s5 n1 n2 n3 l11s5 l12s5 l13s5
  have l8s6 : s6.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) := by
    rw [u6 8 (by decide), fr5 8 (by omega),
      u4 8 (by decide) (by decide) (by decide)]; exact l8f
  obtain ⟨s7, h7, l23, u7, hm7, hr7⟩ := proj_cm2_f_exs s6 _ l8s6
  obtain ⟨s8, h8, l24, u8, hm8, hr8⟩ := proj_thresh_f_exs s7 _ l23
  have hmem8 : s8.mem = s.mem := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hro8 : s8.ro = false := by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hro
  have hload8 : PtsLoadF s8.mem pb pblk g := by rw [hmem8]; exact hload
  have hmq8 : s8.mem pb = some pblk := by rw [hmem8]; exact hm
  have hmg8 : s8.mem gb = some gblk := by rw [hmem8]; exact hmg
  have hmp8 : s8.mem pw = some p2dblk := by rw [hmem8]; exact hp
  have hmw8 : WCell s8.mem wb pw po := by
    rw [hmem8]; exact mb
  have l0s8 : s8.locals 0 = some (.ptr pb 0) := by rw [u8 0 (by decide), u7 0 (by decide), u6 0 (by decide), fr5 0 (by omega), u4 0 (by decide) (by decide) (by decide), fr3 0 (by omega) (by omega) (by omega), u2 0 (by decide), u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s8 : s8.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u8 1 (by decide), u7 1 (by decide), u6 1 (by decide), fr5 1 (by omega), u4 1 (by decide) (by decide) (by decide), fr3 1 (by omega) (by omega) (by omega), u2 1 (by decide), u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l4s8 : s8.locals 4 = some (.ptr wb 0) := by rw [u8 4 (by decide), u7 4 (by decide), u6 4 (by decide), fr5 4 (by omega), u4 4 (by decide) (by decide) (by decide), fr3 4 (by omega) (by omega) (by omega), u2 4 (by decide), u1 4 (by decide) (by decide) (by decide)]; exact l4
  have l5s8 : s8.locals 5 = some (.f64 (g 0)) := by rw [u8 5 (by decide), u7 5 (by decide), u6 5 (by decide), fr5 5 (by omega), u4 5 (by decide) (by decide) (by decide), fr3 5 (by omega) (by omega) (by omega), u2 5 (by decide)]; exact l5
  have l6s8 : s8.locals 6 = some (.f64 (g 1)) := by rw [u8 6 (by decide), u7 6 (by decide), u6 6 (by decide), fr5 6 (by omega), u4 6 (by decide) (by decide) (by decide), fr3 6 (by omega) (by omega) (by omega), u2 6 (by decide)]; exact l6
  have l7s8 : s8.locals 7 = some (.f64 (g 2)) := by rw [u8 7 (by decide), u7 7 (by decide), u6 7 (by decide), fr5 7 (by omega), u4 7 (by decide) (by decide) (by decide), fr3 7 (by omega) (by omega) (by omega), u2 7 (by decide)]; exact l7
  have l11s8 : s8.locals 11 = some (.f64 n1) := by
    rw [u8 11 (by decide), u7 11 (by decide), u6 11 (by decide)]; exact l11s5
  have l12s8 : s8.locals 12 = some (.f64 n2) := by
    rw [u8 12 (by decide), u7 12 (by decide), u6 12 (by decide)]; exact l12s5
  have l13s8 : s8.locals 13 = some (.f64 n3) := by
    rw [u8 13 (by decide), u7 13 (by decide), u6 13 (by decide)]; exact l13s5
  have l22s8 : s8.locals 22 = some (.f64 len2) := by
    rw [u8 22 (by decide), u7 22 (by decide), l22, ← hlen2]
  have l24s8 : s8.locals 24 = some (.f64 thresh) := by rw [l24, ← hthr]
  by_cases hBv : B = true
  · have hg : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
        decide (f64Key len2 > f64Key 0)) = true := by rw [← hB]; exact hBv
    have hnL2 : f64IsNaN len2 = false := by
      have h := hg; simp only [Bool.and_eq_true] at h
      have h2 := h.1.1; simp [isFiniteBits, Bool.and_eq_true] at h2; exact h2.1
    have hnL2' : f64IsNaN (F64.addBits (F64.addBits (F64.mulBits n1 n1)
        (F64.mulBits n2 n2)) (F64.mulBits n3 n3)) = false := by
      rw [← hlen2]; exact hnL2
    have hAa := f64IsNaN_addBits_left _ _ hnL2'
    have hM3 : f64IsNaN (F64.mulBits n3 n3) = false := f64IsNaN_addBits_right _ _ hnL2'
    have hM1 : f64IsNaN (F64.mulBits n1 n1) = false := f64IsNaN_addBits_left _ _ hAa
    have hM2 : f64IsNaN (F64.mulBits n2 n2) = false := f64IsNaN_addBits_right _ _ hAa
    have hna1 : f64IsNaN (dabsBits n1) = false :=
      dabsBits_finite n1 (f64IsNaN_mulBits_left _ _ hM1)
    have hna2 : f64IsNaN (dabsBits n2) = false :=
      dabsBits_finite n2 (f64IsNaN_mulBits_left _ _ hM2)
    have hna3 : f64IsNaN (dabsBits n3) = false :=
      dabsBits_finite n3 (f64IsNaN_mulBits_left _ _ hM3)
    obtain ⟨sf, hsf, mq, mp, mw, frb, srof⟩ :=
      proj_good_f_exs g s8 pb pblk pw po wb p2dblk n n1 n2 n3
        l0s8 l1s8 l4s8 l5s8 l6s8 l7s8 l11s8 l12s8 l13s8 hn32 hn2b
        (fun mem hmem => PtsLoadF_same_block s.mem mem pb pblk g hm hmem hload) hbq hlenp
        hne1 hne2 hpin hpo hmq8 hmp8 hmw8 hro8 hna1 hna2 hna3
    have hguard : ExS Gen.prog s8 projGuardF (.ret (some (.int ⟨32, true⟩ 1))) sf :=
      proj_guard_true_f_exs s8 len2 thresh projGoodF _ sf l22s8 l24s8 hnL hnT hg hsf
    have ht : ExS Gen.prog s8 (.seq projGuardF projFallbackF)
        (.ret (some (.int ⟨32, true⟩ 1))) sf := ExS.seq_ret hguard
    have hbody : ExS Gen.prog s Gen.tobj_tess_project_f.body
        (.ret (some (.int ⟨32, true⟩ 1))) sf := by
      rw [tobj_tess_project_f_body_eq]
      exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5
        (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 ht)))))))
    refine ⟨sf, ?_, mq, ?_, mw, ?_, ?_, srof⟩
    · simpa [hBv] using hbody
    · rw [frb gb hne3, hmem8]; exact hmg
    · simpa [hBv] using mp
    · intro b hb; rw [frb b hb, hmem8]
  · have hg : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
        decide (f64Key len2 > f64Key 0)) = false := by
      rw [← hB]; exact Bool.eq_false_iff.mpr hBv
    obtain ⟨sf, hsf, mq, mp, mw, frb, srof⟩ :=
      proj_fallback_f_exs g s8 pb pblk pw po wb p2dblk n hn
        l0s8 l1s8 l4s8 l5s8 l6s8 l7s8 hn32 hn2b
        (fun mem hmem => PtsLoadF_same_block s.mem mem pb pblk g hm hmem hload) hbq hlenp
        hne1 hne2 hpin hpo hfin hmq8 hmp8 hmw8 hro8
        hsp0 hsp1 hsp2
    have hguard : ExS Gen.prog s8 projGuardF .normal s8 :=
      proj_guard_false_f_exs s8 len2 thresh projGoodF l22s8 l24s8 hnL hnT hg
    have ht : ExS Gen.prog s8 (.seq projGuardF projFallbackF)
        (.ret (some (.int ⟨32, true⟩ 0))) sf := ExS.seq hguard hsf
    have hbody : ExS Gen.prog s Gen.tobj_tess_project_f.body
        (.ret (some (.int ⟨32, true⟩ 0))) sf := by
      rw [tobj_tess_project_f_body_eq]
      exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5
        (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 ht)))))))
    refine ⟨sf, ?_, mq, ?_, mw, ?_, ?_, srof⟩
    · simpa [Bool.eq_false_iff.mpr hBv] using hbody
    · rw [frb gb hne3, hmem8]; exact hmg
    · simpa [Bool.eq_false_iff.mpr hBv] using mp
    · intro b hb; rw [frb b hb, hmem8]


/-! ### W2.3 — the `_f` project call -/

theorem proj_call_f_exs
    (g gn : Nat → Nat) (s : State) (db pb gb wb pw po : Nat)
    (dblk pblk gblk p2dblk : Block) (n f : Nat) (n1 n2 n3 len2 thresh : Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hmd : s.mem db = some dblk) (hdlen : 28 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hpb : pb < 4294967295) (hgb : gb < 4294967295) (hwb : wb < 4294967295)
    (hpo : po < 4294967296) (hflt : f < 4294967296)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold g n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold g n (0, 0, 0) n).2.1)
    (hn3 : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold g n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hn : n ≠ 0) (hn3b : 3 * n < 4294967296) (hn32 : 3 * n + 2 < 4294967296)
    (hn2b : 2 * n + 1 < 4294967296)
    (hlen : 12 * n ≤ pblk.length) (hlenp : po + 16 * n + 16 ≤ p2dblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoadF s.mem pb pblk g)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
    (mb : WCell s.mem wb pw po)
    (hp : s.mem pw = some p2dblk)
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (hbq : ∀ i, i ≤ 3 * n → i * 4 ≤ pblk.length)
    (hne1 : pb ≠ pw) (hne2 : wb ≠ pw ∨ (wb = pw ∧ 8 ≤ po)) (hne3 : gb ≠ pw)
    (hpin : pw < 4294967295) (hpo2 : po < 4294967296)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hfinD : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call (some 11) Gen.fid_tobj_tess_project_f
          [(.load .ptr (.field (.var 0) 0)), (.var 2),
           (.load .ptr (.field (.var 0) 16)),
           (.load (.int ⟨32, false⟩) (.field (.var 0) 24)), (.var 9)]) .normal s' ∧
      s'.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧
      s'.mem pb = some pblk ∧ s'.mem gb = some gblk ∧
      WCell s'.mem wb pw po ∧
      s'.mem pw = some (if B then
          ipBlock p2dblk po g (g 0, g 1, g 2)
            (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
            (crossF64 (n1, n2, n3)
              (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))) n
        else fbBlock p2dblk po
          (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2
              (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)
            (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
              (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)
            (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
              (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)
            (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
                (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)
              (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
                (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)))
          g (g 0, g 1, g 2) n) ∧
      (∀ b', b' ≠ pw → s'.mem b' = s.mem b') ∧ s'.ro = false := by
  -- argument evaluation
  have hf0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr db 0) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 0 hmd (by omega))
  have hf16 : EvE Gen.prog s (.field (.var 0) 16) (.ptr db 16) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 16 hmd (by omega))
  have hf24 : EvE Gen.prog s (.field (.var 0) 24) (.ptr db 24) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 24 hmd (by omega))
  have ha1 : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
    EvE.load hf0 (load_ptr_at_drop s.mem db 0 dblk pb 0 hmd hpb (by omega) (by omega) hpts)
  have ha3 : EvE Gen.prog s (.load .ptr (.field (.var 0) 16)) (.ptr gb 0) :=
    EvE.load hf16 (load_ptr_at_drop s.mem db 16 dblk gb 0 hmd hgb (by omega) (by omega) hnorm)
  have ha4 : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.int ⟨32, false⟩ f) :=
    EvE.load hf24 (load_u32_at s.mem db 24 dblk f hmd (by omega) hflags hflt)
  have hargs : EvArgs Gen.prog s
      [(.load .ptr (.field (.var 0) 0)), (.var 2), (.load .ptr (.field (.var 0) 16)),
       (.load (.int ⟨32, false⟩) (.field (.var 0) 24)), (.var 9)]
      [.ptr pb 0, .int ⟨32, false⟩ n, .ptr gb 0, .int ⟨32, false⟩ f, .ptr wb 0] :=
    EvArgs.cons ha1 (EvArgs.cons (EvE.var l2) (EvArgs.cons ha3 (EvArgs.cons ha4
      (EvArgs.cons (EvE.var l9) EvArgs.nil))))
  -- the callee frame
  let fs : State := ⟨frameLocals Gen.tobj_tess_project_f.params
    [.ptr pb 0, .int ⟨32, false⟩ n, .ptr gb 0, .int ⟨32, false⟩ f, .ptr wb 0], s.mem, s.ro⟩
  have l0f : fs.locals 0 = some (.ptr pb 0) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1f : fs.locals 1 = some (.int ⟨32, false⟩ n) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2f : fs.locals 2 = some (.ptr gb 0) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3f : fs.locals 3 = some (.int ⟨32, false⟩ f) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l4f : fs.locals 4 = some (.ptr wb 0) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hmemf : fs.mem = s.mem := rfl
  have hrof : fs.ro = s.ro := rfl
  have hrof' : fs.ro = false := by rw [hrof]; exact hro
  obtain ⟨sf, hsf, mpb', mgb', mwb', mpw', frb', srof'⟩ :=
    tobj_tess_project_f_refines g gn fs pb gb wb pw po pblk gblk p2dblk n f
      n1 n2 n3 len2 thresh B hn1 hn2 hn3 hlen2 hthr hB
      hn hn3b hn32 hn2b hlen hlenp
      (by rw [hmemf]; exact hm) (by rw [hmemf]; exact hload)
      (by rw [hmemf]; exact hmg) hglen
      (fun t ht => by rw [hmemf]; exact hgload t ht)
      (by rw [hmemf]; exact mb) (by rw [hmemf]; exact hp)
      hbnd hbq hne1 hne2 hne3 hpin hpo2
      l0f l1f l2f l3f l4f hfin hfinD hnL hnT hsp0 hsp1 hsp2 hrof'
  -- assemble the call
  let out : State :=
    { locals := s.locals.upd 11 (.int ⟨32, true⟩ (if B then 1 else 0)), mem := sf.mem,
      ro := s.ro }
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.call_dst (p := Gen.prog) hargs rfl rfl hsf
  · show (s.locals.upd 11 (.int ⟨32, true⟩ (if B then 1 else 0))) 11 = _
    rw [Locals.upd_same]
  · show sf.mem pb = some pblk; exact mpb'
  · show sf.mem gb = some gblk; exact mgb'
  · exact mwb'
  · show sf.mem pw = _; exact mpw'
  · intro b' hb'
    show sf.mem b' = s.mem b'
    exact frb' b' hb'
  · show s.ro = false; exact hro
/-! ### W2.3 — projection call on the shared scratch block (`_f`) -/

/-- `call52Gen`'s single-precision twin: fid 52 is `tobj_tess_project_f`. -/
def call52Gen : Stmt := (.call (some 11) 52 [(.load .ptr (.field (.var 0) 0)), (.var 2), (.load .ptr (.field (.var 0) 16)), (.load (.int ⟨32, false⟩) (.field (.var 0) 24)), (.var 9)])

/-- **The projection call on the shared scratch block** (`w = sb`, p2d at `sb + 32`).
    Discharges the `hP` hypothesis of the end-to-end `n`-point theorems: `call52Gen` runs, returns
    `B`, leaves every other block untouched, and block `sb` then holds the projected points. -/
theorem proj_call_scratch_f
    (s s16 : State) (db rb pb gb sb : Nat) (dblk pblk gblk blk' : Block) (gp gn : Nat → Nat)
    (n f n1 n2 n3 len2 thresh : Nat) (B : Bool)
    (hdb : s.mem db = some dblk) (hdl : 28 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hpbb : pb < 4294967295) (hgbb : gb < 4294967295) (hsb : sb < 4294967295)
    (hflt : f < 4294967296)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold gp n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold gp n (0, 0, 0) n).2.1)
    (hn3 : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold gp n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hn : n ≠ 0) (hn3b : 3 * n < 4294967296) (hn32 : 3 * n + 2 < 4294967296)
    (hn2b : 2 * n + 1 < 4294967296)
    (hpbl : 12 * n ≤ pblk.length) (hblen : 32 + 16 * n + 16 ≤ blk'.length)
    (hpb : s.mem pb = some pblk) (hpts_all : PtsLoadF s.mem pb pblk gp)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
    (hbnd : ∀ t, t ≤ 3 * n → t * 4 ≤ pblk.length)
    (hdbsb : db ≠ sb) (hdbrb : db ≠ rb) (hpbsb : pb ≠ sb) (hpbrb : pb ≠ rb)
    (hgbsb : gb ≠ sb) (hgbrb : gb ≠ rb)
    (hfin : ∀ i, f64IsNaN (gp i) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.2
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.1) = false)
    (hro : s16.ro = false) (hmb' : s16.mem sb = some blk')
    (hcell0 : (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)))
    (l0 : s16.locals 0 = some (.ptr db 0)) (l2 : s16.locals 2 = some (.int ⟨32, false⟩ n))
    (l9 : s16.locals 9 = some (.ptr sb 0))
    (hfr : ∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) :
    ∃ s53, ExS Gen.prog s16 call52Gen .normal s53 ∧
      s53.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧ s53.ro = false ∧
      (∀ b, b ≠ sb → s53.mem b = s16.mem b) ∧
      ∃ blk53, s53.mem sb = some blk53 ∧ blk53.length = blk'.length ∧
        (blk53.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)) ∧
        (∀ i, i < n → (blk53.drop (32 + 16 * i)).take 8 = encodeLE 8 (projPt gp n1 n2 n3 n B i).1 ∧
          (blk53.drop (32 + 16 * i + 8)).take 8 = encodeLE 8 (projPt gp n1 n2 n3 n B i).2) ∧
        blk53 = projBlock blk' 32 gp n1 n2 n3 n B := by
  have hmd : s16.mem db = some dblk := (hfr db hdbsb hdbrb).trans hdb
  have hmp : s16.mem pb = some pblk := (hfr pb hpbsb hpbrb).trans hpb
  have hmgg : s16.mem gb = some gblk := (hfr gb hgbsb hgbrb).trans hmg
  have hload16 : PtsLoadF s16.mem pb pblk gp := PtsLoadF_same_block s.mem s16.mem pb pblk gp hpb hmp hpts_all
  have hgload16 : ∀ t, t < 3 → load s16.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)) := by
    intro t ht
    rw [load_congr s16.mem s.mem gb (by rw [hmgg, hmg]) .f32 (t * 4)]
    exact hgload t ht
  have hWC : WCell s16.mem sb sb 32 := ⟨blk'.drop 8, by
    rw [hmb']
    congr 1
    have := List.take_append_drop 8 blk'
    simp only [List.drop_zero] at hcell0
    rw [← hcell0]; exact this.symm⟩
  obtain ⟨s', hex, l11, mpb, mgb, hW, hmsb, hfrm, hro'⟩ :=
    proj_call_f_exs gp gn s16 db pb gb sb sb 32 dblk pblk gblk blk' n f n1 n2 n3 len2 thresh B
      l0 l2 l9 hmd hdl hpts hnorm hflags hpbb hgbb hsb (by decide) hflt hn1 hn2 hn3 hlen2 hthr hB
      hn hn3b hn32 hn2b (by omega) (by omega) hmp hload16 hmgg hglen hgload16 hWC hmb' hbnd
      (fun i hi => hbnd i hi) hpbsb (Or.inr ⟨rfl, by decide⟩) hgbsb hsb (by decide) hfin
      (fun i => dabsBits_finite _ (hfin i)) hnL hnT hsp0 hsp1 hsp2 hro
  have hex' : ExS Gen.prog s16 call52Gen .normal s' := by
    unfold call52Gen
    exact hex
  refine ⟨s', hex', l11, hro', hfrm, projBlock blk' 32 gp n1 n2 n3 n B, hmsb, ?_, ?_, ?_, rfl⟩
  · exact projBlock_length blk' 32 gp n1 n2 n3 n B hblen
  · obtain ⟨t, ht⟩ := hW
    rw [hmsb] at ht
    have h : projBlock blk' 32 gp n1 n2 n3 n B = encodeLE 8 (ptrPack (.ptr sb 32)) ++ t :=
      Option.some.inj ht
    rw [h, List.drop_zero, List.take_left' (by simp)]
  · intro i hi
    exact projBlock_cell blk' 32 gp n1 n2 n3 n B hblen i hi
/-! ### W2.3 — the `_f` `polygon_core` body literal -/

/-- **The `_f` core body literal.** `corePrefixWith` at the single-precision
    prepass loop, plus the fid-52 projection call and the `_f` n=4 branch, is
    exactly `Gen.tobj_tess_polygon_core_f.body`.  `rfl` alone does not reduce the
    parameterised prefix, so the definitions are unfolded first. -/
theorem core_f_body_literal_eq :
    corePrefixWith Gen.tobj_tess_polygon_core_f_loop0
        (.seq call52Gen (coreTailTopWith n3ThenGen n4ThenF run54Gen)) =
      Gen.tobj_tess_polygon_core_f.body := by
  unfold corePrefixWith coreTailTopWith n4ThenF n4RearStmtF
  rfl


/-! ### W2 — `_f` n=4 branch, precision-free base lemmas -/

theorem n4_status0_f_exs (s : State) :
    ∃ s', ExS Gen.prog s
        (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 12 = some (.int ⟨32, false⟩ 0) ∧
      (∀ t, t ≠ 12 → s'.locals t = s.locals t) := by
  have h : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) := EvE.cast (EvE.const _) (evalCast_i32_to_u32 0 (by decide))
  refine ⟨{ locals := s.locals.upd 12 (.int ⟨32, false⟩ 0), mem := s.mem, ro := s.ro },
    ExS.set (p := Gen.prog) h, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

theorem n4_set28_one_f_exs (s : State) :
    ∃ s', ExS Gen.prog s (.set 28 (.const (.int ⟨32, true⟩ 1))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (.int ⟨32, true⟩ 1) ∧
      (∀ t, t ≠ 28 → s'.locals t = s.locals t) :=
  set1_exs 28 _ _ s (EvE.const _)

theorem n4_set28_zero_f_exs (s : State) :
    ∃ s', ExS Gen.prog s (.set 28 (.const (.int ⟨32, true⟩ 0))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (.int ⟨32, true⟩ 0) ∧
      (∀ t, t ≠ 28 → s'.locals t = s.locals t) :=
  set1_exs 28 _ _ s (EvE.const _)

theorem n4_emit_pair_f_exs (s : State) (ob : Nat) (oblk : Block) (k : Nat) (b28 : Bool)
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l28 : s.locals 28 = some (boolVal b28))
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 2) < 4294967296) (hlen : 12 * (k + 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.ite (.var 28)
          (.seq (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
            (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))]))
          (.seq (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])
            (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])))
        .normal s' ∧
      s'.mem 1013 = some (encodeLE 4 (k + 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1013 → s'.mem b = s.mem b) ∧
      (∀ t, s'.locals t = s.locals t) ∧ s'.ro = s.ro ∧
      ∃ out, s'.mem ob = some out ∧
        OutCells out (12 * k) (if b28 then [(0, 1, 2), (0, 2, 3)] else [(0, 1, 3), (1, 2, 3)]) := by
  have hv28 : EvE Gen.prog s (.var 28) (boolVal b28) := EvE.var l28
  cases b28 with
  | false =>
    obtain ⟨s1, he1, hm1, kl1, hr1⟩ := emit_call_abc_exs s ob oblk k 0 1 3
      l6 hne hob hkb (by omega) (by omega) (by decide) (by decide) (by decide) hro
    let oblk1 := splice (splice (splice oblk (12 * k) (encodeLE 4 0))
        (12 * k + 4) (encodeLE 4 1)) (12 * k + 8) (encodeLE 4 3)
    have hob1 : s1.mem ob = some oblk1 := by
      rw [hm1, Mem.upd_ne _ _ (by exact hne), Mem.upd_same]
    have hkb1 : s1.mem 1013 = some (encodeLE 4 (k + 1)) := by
      rw [hm1, Mem.upd_same]
    have hoblk1_len : oblk1.length = oblk.length := by
      have h1 : 12 * k + 4 ≤ oblk.length := by omega
      have len0 : (splice oblk (12 * k) (encodeLE 4 0)).length = oblk.length :=
        splice_length _ _ _ (by simp [encodeLE_length]; exact h1)
      have h2 : 12 * k + 4 + 4 ≤ (splice oblk (12 * k) (encodeLE 4 0)).length := by
        rw [len0]; omega
      have len01 : (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4)
          (encodeLE 4 1)).length = oblk.length := by
        rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h2), len0]
      have h3 : 12 * k + 8 + 4 ≤
          (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4) (encodeLE 4 1)).length := by
        rw [len01]; omega
      simp only [oblk1]
      rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h3), len01]
    have hlen1' : 12 * (k + 1 + 1) ≤ oblk1.length := by rw [hoblk1_len]; omega
    have hro1 : s1.ro = false := hr1.trans hro
    obtain ⟨s2, he2, hm2, kl2, hr2⟩ := emit_call_abc_exs s1 ob oblk1 (k + 1) 1 2 3
      ((kl1 6).trans l6) hne hob1 hkb1 (by omega) hlen1' (by decide) (by decide) (by decide) hro1
    refine ⟨s2, ExS.ite (p := Gen.prog) hv28 (truthy_boolVal false)
      (ExS.seq (p := Gen.prog) he1 he2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm2, Mem.upd_same]
    · intro b hb1 hb2
      rw [hm2, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1, hm1, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1]
    · intro t; exact (kl2 t).trans (kl1 t)
    · exact hr2.trans hr1
    · have e1 := OutCells_append oblk (12 * k) [] (0, 1, 3) (fun i hi => by simp at hi) (by simp; omega)
      have e1' : OutCells oblk1 (12 * k) [(0, 1, 3)] := by simpa using e1
      have e2 := OutCells_append oblk1 (12 * k) [(0, 1, 3)] (1, 2, 3) e1' (by simp; rw [hoblk1_len]; omega)
      have q : 12 * k + 12 * [(0, 1, 3)].length = 12 * (k + 1) := by simp; omega
      rw [q] at e2
      refine ⟨_, by rw [hm2, Mem.upd_ne _ _ hne, Mem.upd_same], ?_⟩
      simpa using e2
  | true =>
    obtain ⟨s1, he1, hm1, kl1, hr1⟩ := emit_call_abc_exs s ob oblk k 0 1 2
      l6 hne hob hkb (by omega) (by omega) (by decide) (by decide) (by decide) hro
    let oblk1 := splice (splice (splice oblk (12 * k) (encodeLE 4 0))
        (12 * k + 4) (encodeLE 4 1)) (12 * k + 8) (encodeLE 4 2)
    have hob1 : s1.mem ob = some oblk1 := by
      rw [hm1, Mem.upd_ne _ _ (by exact hne), Mem.upd_same]
    have hkb1 : s1.mem 1013 = some (encodeLE 4 (k + 1)) := by
      rw [hm1, Mem.upd_same]
    have hoblk1_len : oblk1.length = oblk.length := by
      have h1 : 12 * k + 4 ≤ oblk.length := by omega
      have len0 : (splice oblk (12 * k) (encodeLE 4 0)).length = oblk.length :=
        splice_length _ _ _ (by simp [encodeLE_length]; exact h1)
      have h2 : 12 * k + 4 + 4 ≤ (splice oblk (12 * k) (encodeLE 4 0)).length := by
        rw [len0]; omega
      have len01 : (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4)
          (encodeLE 4 1)).length = oblk.length := by
        rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h2), len0]
      have h3 : 12 * k + 8 + 4 ≤
          (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4) (encodeLE 4 1)).length := by
        rw [len01]; omega
      simp only [oblk1]
      rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h3), len01]
    have hlen1' : 12 * (k + 1 + 1) ≤ oblk1.length := by rw [hoblk1_len]; omega
    have hro1 : s1.ro = false := hr1.trans hro
    obtain ⟨s2, he2, hm2, kl2, hr2⟩ := emit_call_abc_exs s1 ob oblk1 (k + 1) 0 2 3
      ((kl1 6).trans l6) hne hob1 hkb1 (by omega) hlen1' (by decide) (by decide) (by decide) hro1
    refine ⟨s2, ExS.ite (p := Gen.prog) hv28 (truthy_boolVal true)
      (ExS.seq (p := Gen.prog) he1 he2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm2, Mem.upd_same]
    · intro b hb1 hb2
      rw [hm2, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1, hm1, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1]
    · intro t; exact (kl2 t).trans (kl1 t)
    · exact hr2.trans hr1
    · have e1 := OutCells_append oblk (12 * k) [] (0, 1, 2) (fun i hi => by simp at hi) (by simp; omega)
      have e1' : OutCells oblk1 (12 * k) [(0, 1, 2)] := by simpa using e1
      have e2 := OutCells_append oblk1 (12 * k) [(0, 1, 2)] (0, 2, 3) e1' (by simp; rw [hoblk1_len]; omega)
      have q : 12 * k + 12 * [(0, 1, 2)].length = 12 * (k + 1) := by simp; omega
      rw [q] at e2
      refine ⟨_, by rw [hm2, Mem.upd_ne _ _ hne, Mem.upd_same], ?_⟩
      simpa using e2

theorem n4_pts4_f_exs (s : State) (wb pb po : Nat) (tail pblk : Block)
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hbnd : po + 48 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 18 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8))
          (.seq (.set 19 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8))
            (.seq (.set 20 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8))
              (.set 21 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 6)) 8)))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 18 = some (.ptr pb po) ∧
      s'.locals 19 = some (.ptr pb (po + 16)) ∧
      s'.locals 20 = some (.ptr pb (po + 32)) ∧
      s'.locals 21 = some (.ptr pb (po + 48)) ∧
      (∀ t, t ≠ 18 → t ≠ 19 → t ≠ 20 → t ≠ 21 → s'.locals t = s.locals t) := by
  obtain ⟨s1, h1, hm1, hr1, l18, kp1⟩ := n4_pt1_exs 18 0 (by decide) s wb pb po tail pblk
    l9 hm hmpb hb ho (by omega)
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := (kp1 9 (by omega)).trans l9
  have hm_1 : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm1]; exact hm
  have hmpb_1 : s1.mem pb = some pblk := by rw [hm1]; exact hmpb
  obtain ⟨s2, h2, hm2, hr2, l19, kp2⟩ := n4_pt1_exs 19 2 (by decide) s1 wb pb po tail pblk
    l9_1 hm_1 hmpb_1 hb ho (by omega)
  have l9_2 : s2.locals 9 = some (.ptr wb 0) := (kp2 9 (by omega)).trans l9_1
  have hm_2 : s2.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm2]; exact hm_1
  have hmpb_2 : s2.mem pb = some pblk := by rw [hm2]; exact hmpb_1
  obtain ⟨s3, h3, hm3, hr3, l20, kp3⟩ := n4_pt1_exs 20 4 (by decide) s2 wb pb po tail pblk
    l9_2 hm_2 hmpb_2 hb ho (by omega)
  have l9_3 : s3.locals 9 = some (.ptr wb 0) := (kp3 9 (by omega)).trans l9_2
  have hm_3 : s3.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm3]; exact hm_2
  have hmpb_3 : s3.mem pb = some pblk := by rw [hm3]; exact hmpb_2
  obtain ⟨s4, h4, hm4, hr4, l21, kp4⟩ := n4_pt1_exs 21 6 (by decide) s3 wb pb po tail pblk
    l9_3 hm_3 hmpb_3 hb ho (by omega)
  have l18' : s4.locals 18 = some (.ptr pb po) :=
    (kp4 18 (by omega)).trans ((kp3 18 (by omega)).trans ((kp2 18 (by omega)).trans l18))
  have l19' : s4.locals 19 = some (.ptr pb (po + 16)) :=
    (kp4 19 (by omega)).trans ((kp3 19 (by omega)).trans l19)
  have l20' : s4.locals 20 = some (.ptr pb (po + 32)) := (kp4 20 (by omega)).trans l20
  refine ⟨s4, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2
    (ExS.seq (p := Gen.prog) h3 h4)), ?_, ?_, l18', l19', l20', l21, ?_⟩
  · show s4.mem = s.mem
    rw [hm4, hm3, hm2]; exact hm1
  · show s4.ro = s.ro
    exact hr4.trans (hr3.trans (hr2.trans hr1))
  · intro t ht18 ht19 ht20 ht21
    rw [kp4 t ht21, kp3 t ht20, kp2 t ht19, kp1 t ht18]

/-! ### W2 — `_f` n=4 branch, projected-coordinate lemmas -/

theorem n4_set16_scale_f_exs (s : State) (wb pb po : Nat) (tail pblk : Block)
    (g : Nat → Nat × Nat) (n : Nat) (hn : n < 2147483648)
    (l9 : s.locals 9 = some (.ptr wb 0)) (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlen : po + 16 * n ≤ pblk.length)
    (hloadx : ∀ i, i < n → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < n → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call (some 16) Gen.fid_tobj_tess_scale2d
          [(.load .ptr (.field (.var 9) 0)), (.var 2)]) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 16 = some (.f64 (scaleFold g 0 n)) ∧
      (∀ t, t ≠ 16 → s'.locals t = s.locals t) :=
  scale_call_exs 16 s wb pb po tail pblk g n hn l9 l2 hm hmpb hb ho hlen hloadx hloady hbits
    hx hy hro

theorem n4_set17_eps_f_exs (s : State) (scale : Nat)
    (l16 : s.locals 16 = some (.f64 scale)) :
    ∃ s', ExS Gen.prog s
        (.set 17 (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
          (.const (.f64 4472406533629990549)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 17 = some (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)) ∧
      (∀ t, t ≠ 17 → s'.locals t = s.locals t) := by
  have hsq : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
      (.f64 (F64.mulBits scale scale)) :=
    EvE.bin (EvE.var l16) (EvE.var l16) (evalBin_f64_mul_t scale scale)
  have heps : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
      (.const (.f64 4472406533629990549)))
      (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)) :=
    EvE.bin hsq (EvE.const _) (evalBin_f64_mul_t _ _)
  refine ⟨{ locals := s.locals.upd 17 (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)), mem := s.mem, ro := s.ro },
    ExS.set (p := Gen.prog) heps, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

theorem n4_edge1_f_exs (dst i j : Nat) (hi : i < 2147483648) (hj : j < 2147483648)
    (s : State) (qb : Nat) (qblk : Block) (h : Nat → Nat)
    (l29 : s.locals 29 = some (.ptr qb 0))
    (hmq : s.mem qb = some qblk)
    (hbi' : i * 4 + 4 ≤ qblk.length) (hbj' : j * 4 + 4 ≤ qblk.length)
    (hload : PtsLoadF s.mem qb qblk h) :
    ∃ s', ExS Gen.prog s
        (.set dst (.bin .sub (some ⟨64, false⟩)
          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ i)) 4))
          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ j)) 4)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals dst = some (.f64 (F64.subBits (h i) (h j))) ∧
      (∀ t, t ≠ dst → s'.locals t = s.locals t) := by
  have hbi := Nat.le_of_add_right_le hbi'
  have hbj := Nat.le_of_add_right_le hbj'
  have hv : EvE Gen.prog s (.var 29) (.ptr qb 0) := EvE.var l29
  have hidxi := index_const_at s qb qblk 29 0 i 4 hv hmq hi (by omega)
  rw [Nat.zero_add] at hidxi
  have hidxj := index_const_at s qb qblk 29 0 j 4 hv hmq hj (by omega)
  rw [Nat.zero_add] at hidxj
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨64, false⟩)
        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ i)) 4))
        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ j)) 4)))
      (.f64 (F64.subBits (h i) (h j))) :=
    EvE.bin (EvE.load hidxi (hload i hbi')) (EvE.load hidxj (hload j hbj'))
      (evalBin_f64_sub_t _ _)
  exact set1_exs dst _ _ s hsub

theorem n4_status1_ite_f_exs (s : State) (d02 d13 : Bool) (v0 : Nat)
    (l26 : s.locals 26 = some (boolVal d02)) (l27 : s.locals 27 = some (boolVal d13))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ v0)) :
    ∃ s', ExS Gen.prog s
        (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26)) (.un .lnot ⟨32, true⟩ (.var 27)))
          (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if (!d02 && !d13) then 1 else v0)) ∧
      (∀ t, t ≠ 12 → s'.locals t = s.locals t) := by
  have hv26 : EvE Gen.prog s (.var 26) (boolVal d02) := EvE.var l26
  have hv27 : EvE Gen.prog s (.var 27) (boolVal d13) := EvE.var l27
  have hguard := land_bool_eval s (!d02) (!d13) _ _
    (lnot_bool_eval s d02 (.var 26) hv26) (lnot_bool_eval s d13 (.var 27) hv27)
  by_cases hb : (!d02 && !d13) = true
  · rw [hb] at hguard
    refine ⟨{ s with locals := s.locals.upd 12 (.int ⟨32, false⟩ 1) },
      ExS.ite (p := Gen.prog) hguard (truthy_boolVal true)
      (ExS.set (p := Gen.prog) (EvE.cast (EvE.const _) (evalCast_i32_to_u32 1 (by decide)))),
      rfl, rfl, ?_, ?_⟩
    · show ({ s with locals := s.locals.upd 12 (.int ⟨32, false⟩ 1) }).locals 12 = _
      simp [Locals.upd, hb]
    · intro t ht
      show ({ s with locals := s.locals.upd 12 (.int ⟨32, false⟩ 1) }).locals t = s.locals t
      simp [Locals.upd, ht]
  · have hb' : (!d02 && !d13) = false := by simpa using hb
    rw [hb'] at hguard
    refine ⟨s, ExS.ite (p := Gen.prog) hguard (truthy_boolVal false)
      (ExS.skip (p := Gen.prog)), rfl, rfl, ?_, fun t ht => rfl⟩
    · show s.locals 12 = some (.int ⟨32, false⟩ (if (!d02 && !d13) then 1 else v0))
      rw [hb']
      exact l12

theorem n4_fallback_f_exs (s : State) (db qb : Nat) (dblk qblk : Block) (h : Nat → Nat)
    (d02 d13 : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ 0))
    (l26 : s.locals 26 = some (boolVal d02))
    (l27 : s.locals 27 = some (boolVal d13))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 4 + 4 ≤ qblk.length)
    (hload : PtsLoadF s.mem qb qblk h) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
          (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 4))
              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 4))))
            (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 4))
                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 4))))
              (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                  (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 4))
                  (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 4))))
                (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                    (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 4))
                    (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 4))))
                  (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 4))
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 4))))
                    (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 4))
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 4))))
                      (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                          (.bin .add (some ⟨64, false⟩)
                            (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                            (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                          (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                        (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                            (.bin .add (some ⟨64, false⟩)
                              (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                              (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                            (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                          (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                            (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                (.un .lnot ⟨32, true⟩ (.var 27)))
                              (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                              .skip)))))))))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (boolVal (quadSplit h)) ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if (!d02 && !d13) then 1 else 0)) ∧
      (∀ t, t ≠ 12 → t ≠ 28 → t ≠ 29 → t ≠ 30 → t ≠ 31 → t ≠ 32 → t ≠ 33 → t ≠ 34 →
        t ≠ 35 → t ≠ 36 → t ≠ 37 → s'.locals t = s.locals t) := by
  obtain ⟨s1, h29, hm1, hr1, l29, kp1⟩ := n4_set29_pts_exs s db qb dblk l0 hmd hqb hd8 hcell
  have hmq1 : s1.mem qb = some qblk := by rw [hm1]; exact hmq
  have hload1 : PtsLoadF s1.mem qb qblk h := fun t ht => by rw [hm1]; exact hload t ht
  have l12_1 : s1.locals 12 = some (.int ⟨32, false⟩ 0) := (kp1 12 (by omega)).trans l12
  have l26_1 : s1.locals 26 = some (boolVal d02) := (kp1 26 (by omega)).trans l26
  have l27_1 : s1.locals 27 = some (boolVal d13) := (kp1 27 (by omega)).trans l27
  obtain ⟨s2, h30, hm2, hr2, l30, kp2⟩ := n4_edge1_f_exs 30 6 0 (by decide) (by decide) s1 qb
    qblk h l29 hmq1 (by omega) (by omega) hload1
  have hmq2 : s2.mem qb = some qblk := by rw [hm2]; exact hmq1
  have l29_2 : s2.locals 29 = some (.ptr qb 0) := (kp2 29 (by omega)).trans l29
  have hload2 : PtsLoadF s2.mem qb qblk h := fun t ht => by rw [hm2]; exact hload1 t ht
  have l12_2 : s2.locals 12 = some (.int ⟨32, false⟩ 0) := (kp2 12 (by omega)).trans l12_1
  have l26_2 : s2.locals 26 = some (boolVal d02) := (kp2 26 (by omega)).trans l26_1
  have l27_2 : s2.locals 27 = some (boolVal d13) := (kp2 27 (by omega)).trans l27_1
  obtain ⟨s3, h31, hm3, hr3, l31, kp3⟩ := n4_edge1_f_exs 31 7 1 (by decide) (by decide) s2 qb
    qblk h l29_2 hmq2 (by omega) (by omega) hload2
  have hmq3 : s3.mem qb = some qblk := by rw [hm3]; exact hmq2
  have l29_3 : s3.locals 29 = some (.ptr qb 0) := (kp3 29 (by omega)).trans l29_2
  have hload3 : PtsLoadF s3.mem qb qblk h := fun t ht => by rw [hm3]; exact hload2 t ht
  have l12_3 : s3.locals 12 = some (.int ⟨32, false⟩ 0) := (kp3 12 (by omega)).trans l12_2
  have l26_3 : s3.locals 26 = some (boolVal d02) := (kp3 26 (by omega)).trans l26_2
  have l27_3 : s3.locals 27 = some (boolVal d13) := (kp3 27 (by omega)).trans l27_2
  have l30_3 : s3.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp3 30 (by omega)).trans l30
  obtain ⟨s4, h32, hm4, hr4, l32, kp4⟩ := n4_edge1_f_exs 32 8 2 (by decide) (by decide) s3 qb
    qblk h l29_3 hmq3 (by omega) (by omega) hload3
  have hmq4 : s4.mem qb = some qblk := by rw [hm4]; exact hmq3
  have l29_4 : s4.locals 29 = some (.ptr qb 0) := (kp4 29 (by omega)).trans l29_3
  have hload4 : PtsLoadF s4.mem qb qblk h := fun t ht => by rw [hm4]; exact hload3 t ht
  have l12_4 : s4.locals 12 = some (.int ⟨32, false⟩ 0) := (kp4 12 (by omega)).trans l12_3
  have l26_4 : s4.locals 26 = some (boolVal d02) := (kp4 26 (by omega)).trans l26_3
  have l27_4 : s4.locals 27 = some (boolVal d13) := (kp4 27 (by omega)).trans l27_3
  have l30_4 : s4.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp4 30 (by omega)).trans l30_3
  have l31_4 : s4.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp4 31 (by omega)).trans l31
  obtain ⟨s5, h33, hm5, hr5, l33, kp5⟩ := n4_edge1_f_exs 33 9 3 (by decide) (by decide) s4 qb
    qblk h l29_4 hmq4 (by omega) (by omega) hload4
  have hmq5 : s5.mem qb = some qblk := by rw [hm5]; exact hmq4
  have l29_5 : s5.locals 29 = some (.ptr qb 0) := (kp5 29 (by omega)).trans l29_4
  have hload5 : PtsLoadF s5.mem qb qblk h := fun t ht => by rw [hm5]; exact hload4 t ht
  have l12_5 : s5.locals 12 = some (.int ⟨32, false⟩ 0) := (kp5 12 (by omega)).trans l12_4
  have l26_5 : s5.locals 26 = some (boolVal d02) := (kp5 26 (by omega)).trans l26_4
  have l27_5 : s5.locals 27 = some (boolVal d13) := (kp5 27 (by omega)).trans l27_4
  have l30_5 : s5.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp5 30 (by omega)).trans l30_4
  have l31_5 : s5.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp5 31 (by omega)).trans l31_4
  have l32_5 : s5.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) := (kp5 32 (by omega)).trans l32
  obtain ⟨s6, h34, hm6, hr6, l34, kp6⟩ := n4_edge1_f_exs 34 10 4 (by decide) (by decide) s5 qb
    qblk h l29_5 hmq5 (by omega) (by omega) hload5
  have hmq6 : s6.mem qb = some qblk := by rw [hm6]; exact hmq5
  have l29_6 : s6.locals 29 = some (.ptr qb 0) := (kp6 29 (by omega)).trans l29_5
  have hload6 : PtsLoadF s6.mem qb qblk h := fun t ht => by rw [hm6]; exact hload5 t ht
  have l12_6 : s6.locals 12 = some (.int ⟨32, false⟩ 0) := (kp6 12 (by omega)).trans l12_5
  have l26_6 : s6.locals 26 = some (boolVal d02) := (kp6 26 (by omega)).trans l26_5
  have l27_6 : s6.locals 27 = some (boolVal d13) := (kp6 27 (by omega)).trans l27_5
  have l30_6 : s6.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp6 30 (by omega)).trans l30_5
  have l31_6 : s6.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp6 31 (by omega)).trans l31_5
  have l32_6 : s6.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) := (kp6 32 (by omega)).trans l32_5
  have l33_6 : s6.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) := (kp6 33 (by omega)).trans l33
  obtain ⟨s7, h35, hm7, hr7, l35, kp7⟩ := n4_edge1_f_exs 35 11 5 (by decide) (by decide) s6 qb
    qblk h l29_6 hmq6 (by omega) (by omega) hload6
  have l12_7 : s7.locals 12 = some (.int ⟨32, false⟩ 0) := (kp7 12 (by omega)).trans l12_6
  have l26_7 : s7.locals 26 = some (boolVal d02) := (kp7 26 (by omega)).trans l26_6
  have l27_7 : s7.locals 27 = some (boolVal d13) := (kp7 27 (by omega)).trans l27_6
  have l30_7 : s7.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp7 30 (by omega)).trans l30_6
  have l31_7 : s7.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp7 31 (by omega)).trans l31_6
  have l32_7 : s7.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) := (kp7 32 (by omega)).trans l32_6
  have l33_7 : s7.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) := (kp7 33 (by omega)).trans l33_6
  have l34_7 : s7.locals 34 = some (.f64 (F64.subBits (h 10) (h 4))) := (kp7 34 (by omega)).trans l34
  obtain ⟨s8, h36, hm8, hr8, l36, kp8⟩ := n4_s02_exs s7 _ _ _ l30_7 l31_7 l32_7
  have l12_8 : s8.locals 12 = some (.int ⟨32, false⟩ 0) := (kp8 12 (by omega)).trans l12_7
  have l26_8 : s8.locals 26 = some (boolVal d02) := (kp8 26 (by omega)).trans l26_7
  have l27_8 : s8.locals 27 = some (boolVal d13) := (kp8 27 (by omega)).trans l27_7
  have l33_8 : s8.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) := (kp8 33 (by omega)).trans l33_7
  have l34_8 : s8.locals 34 = some (.f64 (F64.subBits (h 10) (h 4))) := (kp8 34 (by omega)).trans l34_7
  have l35_8 : s8.locals 35 = some (.f64 (F64.subBits (h 11) (h 5))) := (kp8 35 (by omega)).trans l35
  obtain ⟨s9, h37, hm9, hr9, l37, kp9⟩ := n4_s13_exs s8 _ _ _ l33_8 l34_8 l35_8
  have l12_9 : s9.locals 12 = some (.int ⟨32, false⟩ 0) := (kp9 12 (by omega)).trans l12_8
  have l26_9 : s9.locals 26 = some (boolVal d02) := (kp9 26 (by omega)).trans l26_8
  have l27_9 : s9.locals 27 = some (boolVal d13) := (kp9 27 (by omega)).trans l27_8
  have l36_9 : s9.locals 36 = some (.f64 (quadS02 h)) := (kp9 36 (by omega)).trans l36
  obtain ⟨s10, h28, hm10, hr10, l28, kp10⟩ := n4_split_le_exs s9 _ _ l36_9 l37
  have l12_10 : s10.locals 12 = some (.int ⟨32, false⟩ 0) := (kp10 12 (by omega)).trans l12_9
  have l26_10 : s10.locals 26 = some (boolVal d02) := (kp10 26 (by omega)).trans l26_9
  have l27_10 : s10.locals 27 = some (boolVal d13) := (kp10 27 (by omega)).trans l27_9
  obtain ⟨s11, hst, hm11, hr11, l12f, kp11⟩ := n4_status1_ite_f_exs s10 d02 d13 0 l26_10 l27_10 l12_10
  have l28_11 : s11.locals 28 = some (boolVal (quadSplit h)) := (kp11 28 (by omega)).trans l28
  have hseq : ExS Gen.prog s
      (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
        (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 4))
            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 4))))
          (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 4))
              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 4))))
            (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 4))
                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 4))))
              (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                  (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 4))
                  (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 4))))
                (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                    (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 4))
                    (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 4))))
                  (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 4))
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 4))))
                    (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                        (.bin .add (some ⟨64, false⟩)
                          (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                          (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                        (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                      (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                          (.bin .add (some ⟨64, false⟩)
                            (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                            (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                          (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                        (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                          (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                              (.un .lnot ⟨32, true⟩ (.var 27)))
                            (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                            .skip)))))))))))
      .normal s11 :=
    ExS.seq (p := Gen.prog) h29 <| ExS.seq (p := Gen.prog) h30 <|
      ExS.seq (p := Gen.prog) h31 <| ExS.seq (p := Gen.prog) h32 <|
        ExS.seq (p := Gen.prog) h33 <| ExS.seq (p := Gen.prog) h34 <|
          ExS.seq (p := Gen.prog) h35 <| ExS.seq (p := Gen.prog) h36 <|
            ExS.seq (p := Gen.prog) h37 <| ExS.seq (p := Gen.prog) h28 hst
  refine ⟨s11, hseq, ?_, ?_, l28_11, l12f, ?_⟩
  · show s11.mem = s.mem
    rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · show s11.ro = s.ro
    exact hr11.trans (hr10.trans (hr9.trans (hr8.trans (hr7.trans (hr6.trans
      (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))))))))
  · intro t ht12 ht28 ht29 ht30 ht31 ht32 ht33 ht34 ht35 ht36 ht37
    rw [kp11 t ht12, kp10 t ht28, kp9 t ht37, kp8 t ht36,
      kp7 t ht35, kp6 t ht34, kp5 t ht33,
      kp4 t ht32, kp3 t ht31, kp2 t ht30, kp1 t ht29]

/-! ### W2 — `_f` n=4 split/rear -/

theorem n4_split_select_f_exs (s : State) (db qb : Nat) (dblk qblk : Block) (h : Nat → Nat)
    (d02 d13 : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ 0))
    (l26 : s.locals 26 = some (boolVal d02))
    (l27 : s.locals 27 = some (boolVal d13))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 4 + 4 ≤ qblk.length)
    (hload : PtsLoadF s.mem qb qblk h) :
    ∃ s', ExS Gen.prog s
        (.ite (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
          (.set 28 (.const (.int ⟨32, true⟩ 1)))
          (.ite (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
            (.set 28 (.const (.int ⟨32, true⟩ 0)))
            (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
              (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
                  (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 4))
                  (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 4))))
                (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                    (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 4))
                    (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 4))))
                  (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 4))
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 4))))
                    (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 4))
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 4))))
                      (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 4))
                          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 4))))
                        (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 4))
                            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 4))))
                          (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                              (.bin .add (some ⟨64, false⟩)
                                (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                                (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                              (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                            (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                                (.bin .add (some ⟨64, false⟩)
                                  (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                                  (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                                (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                              (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                                (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                    (.un .lnot ⟨32, true⟩ (.var 27)))
                                  (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                                  .skip)))))))))))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (boolVal (if d02 && !d13 then true else if d13 && !d02 then false else quadSplit h)) ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if !d02 && !d13 then 1 else 0)) ∧
      (∀ t, t ≠ 12 → t ≠ 28 → t ≠ 29 → t ≠ 30 → t ≠ 31 → t ≠ 32 → t ≠ 33 → t ≠ 34 →
        t ≠ 35 → t ≠ 36 → t ≠ 37 → s'.locals t = s.locals t) := by
  have hv26 : EvE Gen.prog s (.var 26) (boolVal d02) := EvE.var l26
  have hv27 : EvE Gen.prog s (.var 27) (boolVal d13) := EvE.var l27
  have hcond1 : EvE Gen.prog s (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
      (boolVal (d02 && !d13)) :=
    land_bool_eval s d02 (!d13) (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)) hv26
      (lnot_bool_eval s d13 (.var 27) hv27)
  have hcond2 : EvE Gen.prog s (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
      (boolVal (d13 && !d02)) :=
    land_bool_eval s d13 (!d02) (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)) hv27
      (lnot_bool_eval s d02 (.var 26) hv26)
  by_cases h1 : (d02 && !d13) = true
  · rw [h1] at hcond1
    obtain ⟨s1, hs1, hm1, hr1, l28, kp1⟩ := n4_set28_one_f_exs s
    refine ⟨s1, ExS.ite (p := Gen.prog) hcond1 (truthy_boolVal true) hs1, hm1, hr1, ?_, ?_, ?_⟩
    · simp [h1, l28, boolVal, IntTy.i32]
    · have hne : (!d02 && !d13) = false := by cases d02 <;> cases d13 <;> simp_all
      simp [hne, (kp1 12 (by omega)).trans l12]
    · intro t ht12 ht28 _ _ _ _ _ _ _ _ _
      exact kp1 t ht28
  · have h1f : (d02 && !d13) = false := by cases d02 <;> cases d13 <;> simp_all
    rw [h1f] at hcond1
    by_cases h2 : (d13 && !d02) = true
    · rw [h2] at hcond2
      obtain ⟨s1, hs1, hm1, hr1, l28, kp1⟩ := n4_set28_zero_f_exs s
      refine ⟨s1, ExS.ite (p := Gen.prog) hcond1 (truthy_boolVal false)
        (ExS.ite (p := Gen.prog) hcond2 (truthy_boolVal true) hs1), hm1, hr1, ?_, ?_, ?_⟩
      · simp [h1f, h2, l28, boolVal, IntTy.i32]
      · have hne : (!d02 && !d13) = false := by cases d02 <;> cases d13 <;> simp_all
        simp [hne, (kp1 12 (by omega)).trans l12]
      · intro t ht12 ht28 _ _ _ _ _ _ _ _ _
        exact kp1 t ht28
    · have h2f : (d13 && !d02) = false := by cases d02 <;> cases d13 <;> simp_all
      rw [h2f] at hcond2
      obtain ⟨s1, hs1, hm1, hr1, l28, l12f, kp1⟩ :=
        n4_fallback_f_exs s db qb dblk qblk h d02 d13 l0 l12 l26 l27 hmd hqb hd8 hcell hmq hb12 hload
      refine ⟨s1, ExS.ite (p := Gen.prog) hcond1 (truthy_boolVal false)
        (ExS.ite (p := Gen.prog) hcond2 (truthy_boolVal false) hs1), hm1, hr1, ?_, ?_, ?_⟩
      · simp [h1f, h2f, l28]
      · exact l12f
      · exact kp1

theorem n4_rear_f_exs (s : State) (db qb ob : Nat)
    (dblk qblk oblk : Block) (gpts : Nat → Nat) (k : Nat)
    (d02 d13 : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l26 : s.locals 26 = some (boolVal d02))
    (l27 : s.locals 27 = some (boolVal d13))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 4 + 4 ≤ qblk.length)
    (hload : PtsLoadF s.mem qb qblk gpts)
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 2) < 4294967296) (hlen : 12 * (k + 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.ite (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
              (.set 28 (.const (.int ⟨32, true⟩ 1)))
              (.ite (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
                (.set 28 (.const (.int ⟨32, true⟩ 0)))
                (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
                  (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 4))
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 4))))
                    (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 4))
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 4))))
                      (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 4))
                          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 4))))
                        (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 4))
                            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 4))))
                          (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 4))
                              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 4))))
                            (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 4))
                                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 4))))
                              (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                                  (.bin .add (some ⟨64, false⟩)
                                    (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                                    (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                                  (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                                (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                                    (.bin .add (some ⟨64, false⟩)
                                      (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                                      (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                                    (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                                  (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                                    (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                        (.un .lnot ⟨32, true⟩ (.var 27)))
                                      (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                                      .skip)))))))))))))
            (.ite (.var 28)
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))]))
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])))))
        .normal s' ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if !d02 && !d13 then 1 else 0)) ∧
      s'.locals 26 = some (boolVal d02) ∧
      s'.locals 27 = some (boolVal d13) ∧
      s'.locals 28 = some (boolVal (if d02 && !d13 then true else if d13 && !d02 then false else quadSplit gpts)) ∧
      s'.mem 1013 = some (encodeLE 4 (k + 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1013 → s'.mem b = s.mem b) ∧
      s'.ro = s.ro ∧ ∃ ts out, s'.mem ob = some out ∧ OutCells out (12 * k) ts ∧ TessValid 4 ts := by
  obtain ⟨s1, hs0, hm0, hr0, l12_1, kp0⟩ := n4_status0_f_exs s
  have l0_1 : s1.locals 0 = some (.ptr db 0) := (kp0 0 (by omega)).trans l0
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := (kp0 6 (by omega)).trans l6
  have l26_1 : s1.locals 26 = some (boolVal d02) := (kp0 26 (by omega)).trans l26
  have l27_1 : s1.locals 27 = some (boolVal d13) := (kp0 27 (by omega)).trans l27
  have hmd1 : s1.mem db = some dblk := by rw [hm0]; exact hmd
  have hmq1 : s1.mem qb = some qblk := by rw [hm0]; exact hmq
  have hob1 : s1.mem ob = some oblk := by rw [hm0]; exact hob
  have hkb1 : s1.mem 1013 = some (encodeLE 4 k) := by rw [hm0]; exact hkb
  have hload1 : PtsLoadF s1.mem qb qblk gpts := fun t ht => by rw [hm0]; exact hload t ht
  obtain ⟨s2, hss, hm2, hr2, l28_2, l12_2, kp2⟩ :=
    n4_split_select_f_exs s1 db qb dblk qblk gpts d02 d13 l0_1 l12_1 l26_1 l27_1 hmd1 hqb hd8 hcell hmq1 hb12 hload1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) :=
    (kp2 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans l6_1
  have l26_2 : s2.locals 26 = some (boolVal d02) :=
    (kp2 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans l26_1
  have l27_2 : s2.locals 27 = some (boolVal d13) :=
    (kp2 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans l27_1
  have hob2 : s2.mem ob = some oblk := by rw [hm2]; exact hob1
  have hkb2 : s2.mem 1013 = some (encodeLE 4 k) := by rw [hm2]; exact hkb1
  have hro2 : s2.ro = s.ro := hr2.trans hr0
  have hro2b : s2.ro = false := hro2.trans hro
  obtain ⟨s3, hep, h1013, hmem3, kl3, hr3, out3, hout3, hcells3⟩ := n4_emit_pair_f_exs s2 ob oblk k
    (if d02 && !d13 then true else if d13 && !d02 then false else quadSplit gpts)
    l6_2 l28_2 hne hob2 hkb2 hk hlen hro2b
  refine ⟨s3, ExS.seq (p := Gen.prog) hs0 (ExS.seq (p := Gen.prog) hss hep), ?_, ?_, ?_, ?_, h1013,
    (fun b hb1 hb2 => by rw [hmem3 b hb1 hb2, hm2, hm0]), hr3.trans hro2, _, out3, hout3, hcells3, ?_⟩
  · rw [kl3 12]; exact l12_2
  · rw [kl3 26]; exact l26_2
  · rw [kl3 27]; exact l27_2
  · rw [kl3 28]; exact l28_2
  · exact tv4_choice _

/-! ### W2 — `_f` n=4 then-branch refinement -/

theorem n4_then_f_exs (s : State) (ob wb pb po db qb : Nat) (tail oblk pblk dblk qblk : Block)
    (gpts : Nat → Nat) (g : Nat → Nat × Nat) (k : Nat)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ 4))
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlenp : po + 16 * 4 ≤ pblk.length)
    (hloadx : ∀ i, i < 4 → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < 4 → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
    (hdb : s.mem db = some dblk) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hqb : qb < 4294967295)
    (hmq : s.mem qb = some qblk) (hb12 : 11 * 4 + 4 ≤ qblk.length)
    (hload : PtsLoadF s.mem qb qblk gpts)
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 2) < 4294967296) (hlen : 12 * (k + 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s n4ThenF .normal s' ∧
      s'.locals 12 = some (.int ⟨32, false⟩
        (if !(quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
              (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))
            && !(quadD (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)
              (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2) (n4Eps g))
          then 1 else 0)) ∧
      s'.mem 1013 = some (encodeLE 4 (k + 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1013 → s'.mem b = s.mem b) ∧ s'.ro = s.ro ∧
      ∃ ts out, s'.mem ob = some out ∧ OutCells out (12 * k) ts ∧ TessValid 4 ts := by
  -- (1) scale call into local 16
  obtain ⟨s1, h16, hm1, hr1, l16, kp1⟩ := n4_set16_scale_f_exs s wb pb po tail pblk g 4
    (by omega) l9 l2 hm hmpb hb ho hlenp hloadx hloady hbits hx hy hro
  have l0_1 : s1.locals 0 = some (.ptr db 0) := (kp1 0 (by omega)).trans l0
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := (kp1 6 (by omega)).trans l6
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := (kp1 9 (by omega)).trans l9
  have hm_1 : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm1]; exact hm
  have hmpb_1 : s1.mem pb = some pblk := by rw [hm1]; exact hmpb
  -- (2) eps into local 17
  obtain ⟨s2, h17, hm2, hr2, l17, kp2⟩ := n4_set17_eps_f_exs s1 (scaleFold g 0 4) l16
  have l0_2 : s2.locals 0 = some (.ptr db 0) := (kp2 0 (by omega)).trans l0_1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) := (kp2 6 (by omega)).trans l6_1
  have l9_2 : s2.locals 9 = some (.ptr wb 0) := (kp2 9 (by omega)).trans l9_1
  have hm_2 : s2.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm2]; exact hm_1
  have hmpb_2 : s2.mem pb = some pblk := by rw [hm2]; exact hmpb_1
  -- (3) point pointers into locals 18-21
  obtain ⟨s3, hpts, hm3, hr3, l18, l19, l20, l21, kp3⟩ := n4_pts4_f_exs s2 wb pb po tail pblk
    l9_2 hm_2 hmpb_2 hb ho (by omega)
  have hsm3 : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  have hsr3 : s3.ro = false := by rw [hr3, hr2, hr1]; exact hro
  have hmpb3 : s3.mem pb = some pblk := by rw [hsm3]; exact hmpb
  have l0_3 : s3.locals 0 = some (.ptr db 0) :=
    (kp3 0 (by omega) (by omega) (by omega) (by omega)).trans l0_2
  have l6_3 : s3.locals 6 = some (.ptr ob 0) :=
    (kp3 6 (by omega) (by omega) (by omega) (by omega)).trans l6_2
  have l17_3 : s3.locals 17 = some (.f64 (n4Eps g)) :=
    (kp3 17 (by omega) (by omega) (by omega) (by omega)).trans l17
  have hxa : ∀ i a, i < 4 → a = po + 16 * i → (pblk.drop a).take 8 = encodeLE 8 (g i).1 := by
    intro i a hi ha; subst ha; exact hloadx i hi
  have hya : ∀ i a, i < 4 → a = po + 16 * i + 8 → (pblk.drop a).take 8 = encodeLE 8 (g i).2 := by
    intro i a hi ha; subst ha; exact hloady i hi
  have h0x := hxa 0 po (by omega) (by omega)
  have h0y := hya 0 (po + 8) (by omega) (by omega)
  have h1x := hxa 1 (po + 16) (by omega) (by omega)
  have h1y := hya 1 (po + 24) (by omega) (by omega)
  have h2x := hxa 2 (po + 32) (by omega) (by omega)
  have h2y := hya 2 (po + 40) (by omega) (by omega)
  have h3x := hxa 3 (po + 48) (by omega) (by omega)
  have h3y := hya 3 (po + 56) (by omega) (by omega)
  -- (4) orientation leaves: 22 = o(18,19,20)
  have hor0 : EvE Gen.prog s3 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 19), (.var 20)])
      (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) :=
    orient2d_call_at s3 pb pb pb po (po + 16) (po + 32) (g 0).1 (g 0).2 (g 1).1 (g 1).2
      (g 2).1 (g 2).2 pblk pblk pblk _ _ _ (EvE.var l18) (EvE.var l19) (EvE.var l20)
      hmpb3 hmpb3 hmpb3 h0x h0y h1x h1y h2x h2y
      ⟨(hbits 0).1, (hbits 0).2, (hbits 1).1, (hbits 1).2, (hbits 2).1, (hbits 2).2⟩
  obtain ⟨u1, h22, mu1, ru1, l22, ku1⟩ := set1_exs 22 _ _ s3 hor0
  have l0_u1 : u1.locals 0 = some (.ptr db 0) := (ku1 0 (by omega)).trans l0_3
  have l6_u1 : u1.locals 6 = some (.ptr ob 0) := (ku1 6 (by omega)).trans l6_3
  have l17_u1 : u1.locals 17 = some (.f64 (n4Eps g)) := (ku1 17 (by omega)).trans l17_3
  have l18_u1 : u1.locals 18 = some (.ptr pb po) := (ku1 18 (by omega)).trans l18
  have l19_u1 : u1.locals 19 = some (.ptr pb (po + 16)) := (ku1 19 (by omega)).trans l19
  have l20_u1 : u1.locals 20 = some (.ptr pb (po + 32)) := (ku1 20 (by omega)).trans l20
  have l21_u1 : u1.locals 21 = some (.ptr pb (po + 48)) := (ku1 21 (by omega)).trans l21
  have hmpb_u1 : u1.mem pb = some pblk := by rw [mu1]; exact hmpb3
  -- 23 = o(18,20,21)
  have hor1 : EvE Gen.prog u1 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 20), (.var 21)])
      (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    orient2d_call_at u1 pb pb pb po (po + 32) (po + 48) (g 0).1 (g 0).2 (g 2).1 (g 2).2
      (g 3).1 (g 3).2 pblk pblk pblk _ _ _ (EvE.var l18_u1) (EvE.var l20_u1) (EvE.var l21_u1)
      hmpb_u1 hmpb_u1 hmpb_u1 h0x h0y h2x h2y h3x h3y
      ⟨(hbits 0).1, (hbits 0).2, (hbits 2).1, (hbits 2).2, (hbits 3).1, (hbits 3).2⟩
  obtain ⟨u2, h23, mu2, ru2, l23, ku2⟩ := set1_exs 23 _ _ u1 hor1
  have l0_u2 : u2.locals 0 = some (.ptr db 0) := (ku2 0 (by omega)).trans l0_u1
  have l6_u2 : u2.locals 6 = some (.ptr ob 0) := (ku2 6 (by omega)).trans l6_u1
  have l17_u2 : u2.locals 17 = some (.f64 (n4Eps g)) := (ku2 17 (by omega)).trans l17_u1
  have l18_u2 : u2.locals 18 = some (.ptr pb po) := (ku2 18 (by omega)).trans l18_u1
  have l19_u2 : u2.locals 19 = some (.ptr pb (po + 16)) := (ku2 19 (by omega)).trans l19_u1
  have l20_u2 : u2.locals 20 = some (.ptr pb (po + 32)) := (ku2 20 (by omega)).trans l20_u1
  have l21_u2 : u2.locals 21 = some (.ptr pb (po + 48)) := (ku2 21 (by omega)).trans l21_u1
  have hmpb_u2 : u2.mem pb = some pblk := by rw [mu2]; exact hmpb_u1
  -- 24 = o(19,20,21)
  have hor2 : EvE Gen.prog u2 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 20), (.var 21)])
      (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    orient2d_call_at u2 pb pb pb (po + 16) (po + 32) (po + 48) (g 1).1 (g 1).2 (g 2).1 (g 2).2
      (g 3).1 (g 3).2 pblk pblk pblk _ _ _ (EvE.var l19_u2) (EvE.var l20_u2) (EvE.var l21_u2)
      hmpb_u2 hmpb_u2 hmpb_u2 h1x h1y h2x h2y h3x h3y
      ⟨(hbits 1).1, (hbits 1).2, (hbits 2).1, (hbits 2).2, (hbits 3).1, (hbits 3).2⟩
  obtain ⟨u3, h24, mu3, ru3, l24, ku3⟩ := set1_exs 24 _ _ u2 hor2
  have l0_u3 : u3.locals 0 = some (.ptr db 0) := (ku3 0 (by omega)).trans l0_u2
  have l6_u3 : u3.locals 6 = some (.ptr ob 0) := (ku3 6 (by omega)).trans l6_u2
  have l17_u3 : u3.locals 17 = some (.f64 (n4Eps g)) := (ku3 17 (by omega)).trans l17_u2
  have l18_u3 : u3.locals 18 = some (.ptr pb po) := (ku3 18 (by omega)).trans l18_u2
  have l19_u3 : u3.locals 19 = some (.ptr pb (po + 16)) := (ku3 19 (by omega)).trans l19_u2
  have l21_u3 : u3.locals 21 = some (.ptr pb (po + 48)) := (ku3 21 (by omega)).trans l21_u2
  have hmpb_u3 : u3.mem pb = some pblk := by rw [mu3]; exact hmpb_u2
  -- 25 = o(19,21,18)
  have hor3 : EvE Gen.prog u3 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 21), (.var 18)])
      (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) :=
    orient2d_call_at u3 pb pb pb (po + 16) (po + 48) po (g 1).1 (g 1).2 (g 3).1 (g 3).2
      (g 0).1 (g 0).2 pblk pblk pblk _ _ _ (EvE.var l19_u3) (EvE.var l21_u3) (EvE.var l18_u3)
      hmpb_u3 hmpb_u3 hmpb_u3 h1x h1y h3x h3y h0x h0y
      ⟨(hbits 1).1, (hbits 1).2, (hbits 3).1, (hbits 3).2, (hbits 0).1, (hbits 0).2⟩
  obtain ⟨u4, h25, mu4, ru4, l25, ku4⟩ := set1_exs 25 _ _ u3 hor3
  have l0_u4 : u4.locals 0 = some (.ptr db 0) := (ku4 0 (by omega)).trans l0_u3
  have l6_u4 : u4.locals 6 = some (.ptr ob 0) := (ku4 6 (by omega)).trans l6_u3
  have l17_u4 : u4.locals 17 = some (.f64 (n4Eps g)) := (ku4 17 (by omega)).trans l17_u3
  have l22_u4 : u4.locals 22 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) :=
    (ku4 22 (by omega)).trans ((ku3 22 (by omega)).trans ((ku2 22 (by omega)).trans l22))
  have l23_u4 : u4.locals 23 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (ku4 23 (by omega)).trans ((ku3 23 (by omega)).trans l23)
  have l24_u4 : u4.locals 24 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (ku4 24 (by omega)).trans l24
  have l25_u4 : u4.locals 25 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) := l25
  have hmpb_u4 : u4.mem pb = some pblk := by rw [mu4]; exact hmpb_u3
  -- (5) d02 = quadD(22,23) into local 26
  have gd02 := quadD_eval u4 22 23 _ _ _ l22_u4 l23_u4 l17_u4 hn012 hn023 hneps
  obtain ⟨v1, h26, mv1, rv1, l26, kv1⟩ := set1_exs 26 _ _ u4 gd02
  have l24_v1 : v1.locals 24 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (kv1 24 (by omega)).trans l24_u4
  have l25_v1 : v1.locals 25 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) :=
    (kv1 25 (by omega)).trans l25_u4
  have l17_v1 : v1.locals 17 = some (.f64 (n4Eps g)) := (kv1 17 (by omega)).trans l17_u4
  have l0_v1 : v1.locals 0 = some (.ptr db 0) := (kv1 0 (by omega)).trans l0_u4
  have l6_v1 : v1.locals 6 = some (.ptr ob 0) := (kv1 6 (by omega)).trans l6_u4
  -- (6) d13 = quadD(24,25) into local 27
  have gd13 := quadD_eval v1 24 25 _ _ _ l24_v1 l25_v1 l17_v1 hn123 hn130 hneps
  obtain ⟨v2, h27, mv2, rv2, l27, kv2⟩ := set1_exs 27 _ _ v1 gd13
  have l0_v2 : v2.locals 0 = some (.ptr db 0) := (kv2 0 (by omega)).trans l0_v1
  have l6_v2 : v2.locals 6 = some (.ptr ob 0) := (kv2 6 (by omega)).trans l6_v1
  have l26_v2 : v2.locals 26 = some (boolVal (quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
      (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))) :=
    (kv2 26 (by omega)).trans l26
  have hmem_v2 : v2.mem = s.mem := by rw [mv2, mv1, mu4, mu3, mu2, mu1, hsm3]
  have hro_v2 : v2.ro = false := by rw [rv2, rv1, ru4, ru3, ru2, ru1, hsr3]
  have hmd_v2 : v2.mem db = some dblk := by rw [hmem_v2]; exact hdb
  have hmq_v2 : v2.mem qb = some qblk := by rw [hmem_v2]; exact hmq
  have hload_v2 : PtsLoadF v2.mem qb qblk gpts := by rw [hmem_v2]; exact hload
  have hob_v2 : v2.mem ob = some oblk := by rw [hmem_v2]; exact hob
  have hkb_v2 : v2.mem 1013 = some (encodeLE 4 k) := by rw [hmem_v2]; exact hkb
  -- (7) rear half
  obtain ⟨w, hR, hw12, -, -, -, hwm, hwmem, hwro, hwts⟩ :=
    n4_rear_f_exs v2 db qb ob dblk qblk oblk gpts k
      (quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
        (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))
      (quadD (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)
        (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2) (n4Eps g))
      l0_v2 l6_v2 l26_v2 l27 hmd_v2 hqb hd8 hcell hmq_v2 hb12 hload_v2 hne hob_v2 hkb_v2 hk hlen hro_v2
  refine ⟨w, ExS.seq (p := Gen.prog) h16 (ExS.seq (p := Gen.prog) h17
    (ExS.seq (p := Gen.prog) hpts (ExS.seq (p := Gen.prog) h22
    (ExS.seq (p := Gen.prog) h23 (ExS.seq (p := Gen.prog) h24
    (ExS.seq (p := Gen.prog) h25 (ExS.seq (p := Gen.prog) h26
    (ExS.seq (p := Gen.prog) h27 hR)))))))), hw12, hwm,
    (fun b hb1 hb2 => by rw [hwmem b hb1 hb2, hmem_v2]), hwro.trans (hro_v2.trans hro.symm), hwts⟩

/-! ### W2 — `_f` n=4 tail -/

/-- Opaque name for the `_f` n=4 tail, so statements mentioning it stay small
    (inlining `n4ThenF` blows the elaborator's recursion depth). -/
def coreTailTopF (N3 RUN : Stmt) : Stmt := coreTailTopWith N3 n4ThenF RUN

theorem core_f_tail_n4 (s : State) (N3 RUN : Stmt) (ob wb pb po db qb rb oo k4 kk : Nat)
    (tail oblk pblk dblk qblk rblk : Block) (gpts : Nat → Nat) (g : Nat → Nat × Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ 4)) (l4 : s.locals 4 = some (.int ⟨32, false⟩ k4))
    (l6 : s.locals 6 = some (.ptr ob oo)) (l9 : s.locals 9 = some (.ptr wb 0))
    (l11 : s.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlenp : po + 16 * 4 ≤ pblk.length)
    (hloadx : ∀ i, i < 4 → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < 4 → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
    (hdb : s.mem db = some dblk) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hqb : qb < 4294967295)
    (hmq : s.mem qb = some qblk) (hb12 : 11 * 4 + 4 ≤ qblk.length)
    (hload : PtsLoadF s.mem qb qblk gpts)
    (hob : s.mem ob = some oblk) (hlen : 12 * (0 + 2) ≤ oblk.length)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hqb1013 : qb ≠ 1013) (hpb1013 : pb ≠ 1013)
    (hwb1013 : wb ≠ 1013) (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob)
    (hoo0 : oo = 0) (hk4 : k4 < 4294967296) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (coreTailTopF N3 RUN)
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
      s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → s'.mem b = s.mem b) ∧
      (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
  subst hoo0
  -- *(1013) = 0
  have hv0 : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) cast_u32_i32_zero
  obtain ⟨s1, h1, hm1, hr1, lk1⟩ :=
    store_intK_exs s ⟨32, false⟩ 4 rfl (.const (.ptr 1013 0))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) 1013 0 (encodeLE 4 kk) 0
      (EvE.const _) hv0 hkb (by rw [encodeLE_length]; omega) hro
  have hd1 : (encodeLE 4 kk).drop (0 + 4) = [] :=
    List.drop_eq_nil_of_le (by rw [encodeLE_length]; omega)
  have hmem1013 : s1.mem 1013 = some (encodeLE 4 0) := by
    rw [hm1, Mem.upd_same, hd1]
    simp
  have hmo : ∀ b, b ≠ 1013 → s1.mem b = s.mem b := fun b hb' => by rw [hm1, Mem.upd_ne _ _ hb']
  have hro1 : s1.ro = false := by rw [hr1, hro]
  have l0_1 : s1.locals 0 = some (.ptr db 0) := by rw [lk1]; exact l0
  have l1_1 : s1.locals 1 = some (.ptr rb 0) := by rw [lk1]; exact l1
  have l2_1 : s1.locals 2 = some (.int ⟨32, false⟩ 4) := by rw [lk1]; exact l2
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := by rw [lk1]; exact l6
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := by rw [lk1]; exact l9
  -- the n=4 branch on s1 (k = 0)
  have hm1wb : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hmo wb hwb1013]; exact hm
  have hmpb1 : s1.mem pb = some pblk := by rw [hmo pb hpb1013]; exact hmpb
  have hdb1' : s1.mem db = some dblk := by rw [hmo db hdb1013]; exact hdb
  have hmq1 : s1.mem qb = some qblk := by rw [hmo qb hqb1013]; exact hmq
  have hob1 : s1.mem ob = some oblk := by rw [hmo ob hne]; exact hob
  have hload1 : PtsLoadF s1.mem qb qblk gpts := fun t ht =>
    (load_congr s1.mem s.mem qb (hmo qb hqb1013) .f32 (t * 4)).trans (hload t ht)
  obtain ⟨s2, hn4, hw12, hm2013, hmem2, hro2, ts4, out4, hout4, hc4, htv4⟩ :=
    n4_then_f_exs s1 ob wb pb po db qb tail oblk pblk dblk qblk gpts g 0 l0_1 l2_1 l6_1 l9_1
      hm1wb hmpb1 hb ho hlenp hloadx hloady hbits hx hy hn012 hn023 hn123 hn130 hneps
      hdb1' hd8 hcell hqb hmq1 hb12 hload1 hne hob1 hmem1013 (by omega) hlen hro1
  -- locals and memory after the n=4 branch
  have hF1 : s2.locals 1 = s1.locals 1 := ExS.frame hn4 1 (by decide)
  have hF4 : s2.locals 4 = s1.locals 4 := ExS.frame hn4 4 (by decide)
  have hF6 : s2.locals 6 = s1.locals 6 := ExS.frame hn4 6 (by decide)
  have hF11 : s2.locals 11 = s1.locals 11 := ExS.frame hn4 11 (by decide)
  have l4_1 : s1.locals 4 = some (.int ⟨32, false⟩ k4) := by rw [lk1]; exact l4
  have l11_1 : s1.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) := by rw [lk1]; exact l11
  have l1_2 : s2.locals 1 = some (.ptr rb 0) := hF1.trans l1_1
  have l4_2 : s2.locals 4 = some (.int ⟨32, false⟩ k4) := hF4.trans l4_1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) := hF6.trans l6_1
  have l11_2 : s2.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) := hF11.trans l11_1
  have hrb2 : s2.mem rb = some rblk := by
    rw [hmem2 rb hrbob hrb1013, hmo rb hrb1013]; exact hrb
  have hw12' : s2.locals 12 = some (.int ⟨32, false⟩ (n4Status g)) := hw12
  have hst : n4Status g < 4294967296 := by
    unfold n4Status; split <;> omega
  obtain ⟨sE, hE, hEfr⟩ := core_d_epilogue s2 rb ob 0 k4 (n4Status g) B rblk l1_2 l4_2 l6_2 l11_2
    hw12' hrb2 hrl (hro2.trans hro1) hst hk4
  -- dispatch: n == 3 (not taken), n == 4 (taken)
  have hITE : ExS Gen.prog s1 (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      N3
      (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        n4ThenF RUN)) .normal s2 := by
    have c3 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 2)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (boolVal (decide (4 = 3))) :=
      EvE.bin (EvE.var l2_1) (EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega)))
        (eq_u32 4 3)
    have c4 : EvE Gen.prog s1 (.bin .eq (some ⟨32, false⟩) (.var 2)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        (boolVal (decide (4 = 4))) :=
      EvE.bin (EvE.var l2_1) (EvE.cast (EvE.const _) (cast_u32_i32_const 4 (by omega)))
        (eq_u32 4 4)
    have hf3 : decide (4 = 3) = false := by decide
    have ht4 : decide (4 = 4) = true := by decide
    refine ExS.ite c3 (truthy_boolVal_cdx _) ?_
    rw [hf3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ExS.ite c4 (truthy_boolVal_cdx _) ?_
    rw [ht4]
    simp only [↓reduceIte]
    exact hn4
  refine ⟨sE, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) hITE hE), fun b b1 b2 b3 => ?_,
    ts4, out4, by rw [hEfr ob (Ne.symm hrbob)]; exact hout4, by simpa using hc4, htv4⟩
  rw [hEfr b b3, hmem2 b b2 b1, hmo b b1]



/-! ### W2 — `_f` `is_finite` prepass (loop 0) -/

/-- The single-precision prepass body: the `is_finite` argument is a 4-byte read. -/
def coreLoopBodyF : Stmt :=
  .ite (.bin .lt (some ⟨32, false⟩) (.var 3)
      (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
    (.ite (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f32
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 4))]))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
    .brk

theorem coreLoopF_eq :
    Gen.tobj_tess_polygon_core_f_loop0 = .loop coreLoopBodyF coreLoopStep := rfl

theorem core_f_loop0_ok (s0 : State) (db pb n : Nat) (dblk pblk : Block) (gp : Nat → Nat)
    (l0 : s0.locals 0 = some (.ptr db 0)) (l2 : s0.locals 2 = some (.int ⟨32, false⟩ n))
    (l3 : s0.locals 3 = some (.int ⟨32, false⟩ 0))
    (hdb : s0.mem db = some dblk) (hdl : 8 ≤ dblk.length)
    (hdpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpb : s0.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hpbb : pb < 4294967295)
    (hloadF : PtsLoadF s0.mem pb pblk gp)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hn : 3 * n < 4294967296) (hro : s0.ro = false) :
    ∃ s', ExS Gen.prog s0 Gen.tobj_tess_polygon_core_f_loop0 .normal s' ∧
      s'.locals 3 = some (.int ⟨32, false⟩ (3 * n)) ∧ s'.mem = s0.mem ∧ s'.ro = false ∧
      (∀ t, t ≠ 3 → s'.locals t = s0.locals t) := by
  -- one iteration with 0 <= i < 3n: the body completes normally, state unchanged
  have body_ok : ∀ i s, i < 3 * n → s.locals 3 = some (.int ⟨32, false⟩ i) →
      s.locals 2 = some (.int ⟨32, false⟩ n) → s.locals 0 = some (.ptr db 0) →
      s.mem = s0.mem → ExS Gen.prog s coreLoopBodyF .normal s := by
    intro i s hi l3s l2s l0s hmem
    have hdbs : s.mem db = some dblk := by rw [hmem]; exact hdb
    have hpbs : s.mem pb = some pblk := by rw [hmem]; exact hpb
    have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 3)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
        (boolVal (decide (i < 3 * n))) :=
      EvE.bin (EvE.var l3s)
        (EvE.bin (EvE.const _) (EvE.var l2s) (u32_mul_val 3 n (by omega) (by omega) (by omega)))
        (u32_lt_val i (3 * n) (by omega) (by omega))
    have hd : decide (i < 3 * n) = true := by simpa using hi
    have hpt : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
      EvE.load (fa_at s (.var 0) db 0 dblk (EvE.var l0s) hdbs (by omega))
        (load_ptr_at_drop s.mem db 0 dblk pb 0 hdbs hpbb (by omega) (by omega) hdpts)
    have hidx : EvE Gen.prog s (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 4)
        (.ptr pb (0 + i * 4)) :=
      EvE.index hpt (EvE.var l3s)
        (by simp [ptrAddN, hpbs]; omega)
    have hld : EvE Gen.prog s (.load .f32 (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 4))
        (.f64 (gp i)) :=
      EvE.load hidx (by
        show load s.mem .f32 (.ptr pb (0 + i * 4)) = Res.ok (.f64 (gp i))
        rw [hmem]
        simpa using hloadF i (by omega))
    have hcall := is_finite_call s _ (gp i) hld
    rw [if_pos (hfin i hi)] at hcall
    have hnot : EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f32
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 4))])) (boolVal false) :=
      EvE.un hcall (by simp [evalUn, truthy, boolVal])
    have inner : ExS Gen.prog s (.ite (.un .lnot ⟨32, true⟩ (.call 42 [(.load .f32
        (.index (.load .ptr (.field (.var 0) 0)) (.var 3) 4))]))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip) .normal s :=
      ExS.ite hnot (truthy_boolVal_cdx false) ExS.skip
    unfold coreLoopBodyF
    rw [hd] at hcond
    exact ExS.ite hcond (truthy_boolVal_cdx true) inner
  -- invariant: i = 3n - k, frame, memory and ro preserved, k <= 3n
  let P : Nat → State → Prop := fun k s =>
    s.locals 3 = some (.int ⟨32, false⟩ (3 * n - k)) ∧
    (∀ t, t ≠ 3 → s.locals t = s0.locals t) ∧ s.mem = s0.mem ∧ s.ro = false ∧ k ≤ 3 * n
  have hinv : P (3 * n) s0 := by
    refine ⟨?_, fun _ _ => rfl, rfl, hro, Nat.le_refl _⟩
    rw [Nat.sub_self]; exact l3
  have hstep : ∀ k s, P (k + 1) s → ∃ s1 s2,
      ExS Gen.prog s coreLoopBodyF .normal s1 ∧ ExS Gen.prog s1 coreLoopStep .normal s2 ∧
      P k s2 := by
    intro k s hP
    obtain ⟨hl3, hfr, hmem, hro', hk⟩ := hP
    have hi : 3 * n - (k + 1) < 3 * n := by omega
    have hbody := body_ok (3 * n - (k + 1)) s hi hl3 (by rw [hfr 2 (by omega)]; exact l2) (by rw [hfr 0 (by omega)]; exact l0) hmem
    have hs : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 3)) (.const (.int ⟨32, false⟩ 1))))
        (.int ⟨32, false⟩ (3 * n - (k + 1) + 1)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var hl3) (cast_u32_u32 _ (by omega)))
        (EvE.const _) (u32_add_val _ 1 (by omega))) (cast_u32_u32 _ (by omega))
    obtain ⟨s2, h2, hm2, hr2, l3_2, k2⟩ := set1_exs 3 _ _ s hs
    refine ⟨s, s2, hbody, h2, ?_⟩
    have e : 3 * n - (k + 1) + 1 = 3 * n - k := by omega
    refine ⟨?_, fun t ht => (k2 t ht).trans (hfr t ht), hm2.trans hmem, hr2.trans hro', by omega⟩
    rw [l3_2, e]
  have hexit : ∀ s, P 0 s → ∃ s1, ExS Gen.prog s coreLoopBodyF .brk s1 ∧ (P 0 s1) := by
    intro s hP
    have hl3 : s.locals 3 = some (.int ⟨32, false⟩ (3 * n)) := by
      have h := hP.1
      rw [Nat.sub_zero] at h
      exact h
    have hl2 : s.locals 2 = some (.int ⟨32, false⟩ n) := (hP.2.1 2 (by decide)).trans l2
    have hcond : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 3)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 2)))
        (boolVal (decide (3 * n < 3 * n))) :=
      EvE.bin (EvE.var hl3)
        (EvE.bin (EvE.const _) (EvE.var hl2) (u32_mul_val 3 n (by omega) (by omega) (by omega)))
        (u32_lt_val (3 * n) (3 * n) (by omega) (by omega))
    have hf : decide (3 * n < 3 * n) = false := by simp
    refine ⟨s, ?_, hP⟩
    unfold coreLoopBodyF
    refine ExS.ite hcond (truthy_boolVal_cdx _) ?_
    rw [hf]
    exact ExS.brk
  obtain ⟨s', hloop, hQ⟩ := ExS.loop_decreasing_post (p := Gen.prog) (body := coreLoopBodyF)
    (step := coreLoopStep) (P := P) (Q := P 0) (n := 3 * n) (s := s0) hinv hstep hexit
  refine ⟨s', ?_, ?_, ?_, ?_, ?_⟩
  · rw [coreLoopF_eq]; exact hloop
  · obtain ⟨hl3, _, _, _, _⟩ := hQ; rw [Nat.sub_zero] at hl3; exact hl3
  · exact hQ.2.2.1
  · exact hQ.2.2.2.1
  · exact hQ.2.1

/-! ### W2 — `_f` polygon-core prefix to the work-bind call -/

theorem core_f_prefix_to_bind (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hloadF : PtsLoadF s.mem pb pblk gp) (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (T : Stmt) (o : Outcome) (Q : State → Prop)
    (hT : ∀ s16 : State, s16.ro = false →
      (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) →
      s16.locals 0 = some (.ptr db 0) → s16.locals 1 = some (.ptr rb 0) →
      s16.locals 2 = some (.int ⟨32, false⟩ n) → s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) →
      s16.locals 6 = some (.ptr ob oo) → s16.locals 9 = some (.ptr sb 0) →
      (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) →
      (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length) →
      ∃ s', ExS Gen.prog s16 T o s' ∧ Q s') :
    ∃ s', ExS Gen.prog s (corePrefixWith Gen.tobj_tess_polygon_core_f_loop0 T) o s' ∧ Q s' := by
  -- S1: result->out = NULL (8-byte pointer at 0)
  have ha1 : EvE Gen.prog s (.field (.var 1) 0) (.ptr rb 0) :=
    fa_at s (.var 1) rb 0 rblk (EvE.var l1) hrb (by omega)
  obtain ⟨s1, h1, hm1, hr1, lk1⟩ :=
    store_ptrv_exs s (.field (.var 1) 0) (.const .null) rb 0 .null rblk ha1
      (EvE.const _) hrb (by omega) hro
  have hr1' : s1.mem rb = some (rblk.take 0 ++ encodeLE 8 (ptrPack .null) ++ rblk.drop (0 + 8)) := by
    rw [hm1]; exact Mem.upd_same _ _ _
  have l0_1 : s1.locals 0 = some (.ptr db 0) := by rw [lk1]; exact l0
  have l1_1 : s1.locals 1 = some (.ptr rb 0) := by rw [lk1]; exact l1
  have hdb1 : s1.mem db = some dblk := by rw [hm1, Mem.upd_ne _ _ hne]; exact hdb
  -- S2: result->n_cap-ish (u32 at 8) = 0
  have ha2 : EvE Gen.prog s1 (.field (.var 1) 8) (.ptr rb 8) :=
    fa_at s1 (.var 1) rb 8 _ (EvE.var l1_1) hr1' (by simp)
  have hv2 : EvE Gen.prog s1 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by omega))
  obtain ⟨s2, h2, hm2, hr2, lk2⟩ :=
    store_intK_exs s1 ⟨32, false⟩ 4 rfl (.field (.var 1) 8) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      rb 8 _ 0 ha2 hv2 hr1' (by simp; omega) (by rw [hr1, hro])
  have hr2' : s2.mem rb = some (((rblk.take 0 ++ encodeLE 8 (ptrPack .null) ++ rblk.drop (0 + 8))).take 8
      ++ encodeLE 4 0 ++ (rblk.take 0 ++ encodeLE 8 (ptrPack .null) ++ rblk.drop (0 + 8)).drop (8 + 4)) := by
    rw [hm2]; exact Mem.upd_same _ _ _
  have hro1 : s1.ro = false := by rw [hr1, hro]
  have hro2 : s2.ro = false := by rw [hr2, hro1]
  have lR1 : (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk).length = rblk.length :=
    wk_len rblk _ 0 8 (encodeLE_length 8 _) (by omega)
  have lR2 : (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)).length = rblk.length :=
    (wk_len (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) _ 8 4 (encodeLE_length 4 _) (by rw [lR1]; omega)).trans lR1
  have hR1 : s1.mem rb = some (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) := by rw [hm1]; exact Mem.upd_same _ _ _
  have hR2 : s2.mem rb = some (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) := by rw [hm2]; exact Mem.upd_same _ _ _
  have l1_2 : s2.locals 1 = some (.ptr rb 0) := by rw [lk2, lk1]; exact l1
  -- S3: (i32 at 12) = 0
  have ha3 : EvE Gen.prog s2 (.field (.var 1) 12) (.ptr rb 12) :=
    fa_at s2 (.var 1) rb 12 _ (EvE.var l1_2) hR2 (by rw [lR2]; omega)
  have hv3 : EvE Gen.prog s2 (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) := EvE.const _
  obtain ⟨s3, h3, hm3, hr3, lk3⟩ :=
    store_intK_exs s2 ⟨32, true⟩ 4 rfl (.field (.var 1) 12) (.const (.int ⟨32, true⟩ 0))
      rb 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) 0 ha3 hv3 hR2 (by rw [lR2]; omega) hro2
  have hro3 : s3.ro = false := by rw [hr3, hro2]
  have hR3 : s3.mem rb = some (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) := by rw [hm3]; exact Mem.upd_same _ _ _
  have l1_3 : s3.locals 1 = some (.ptr rb 0) := by rw [lk3]; exact l1_2
  have lR3 : (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))).length = rblk.length :=
    (wk_len (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) _ 12 4 (encodeLE_length 4 _) (by rw [lR2]; omega)).trans lR2
  -- S4: (u32 at 16) = 2
  have ha4 : EvE Gen.prog s3 (.field (.var 1) 16) (.ptr rb 16) :=
    fa_at s3 (.var 1) rb 16 _ (EvE.var l1_3) hR3 (by rw [lR3]; omega)
  have hv4 : EvE Gen.prog s3 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.int ⟨32, false⟩ 2) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 2 (by omega))
  obtain ⟨s4, h4, hm4, hr4, lk4⟩ :=
    store_intK_exs s3 ⟨32, false⟩ 4 rfl (.field (.var 1) 16)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) rb 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) 2 ha4 hv4 hR3
      (by rw [lR3]; omega) hro3
  have hro4 : s4.ro = false := by rw [hr4, hro3]
  have hR4 : s4.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm4]; exact Mem.upd_same _ _ _
  have lR4 : (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))).length = rblk.length :=
    (wk_len (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) _ 16 4 (encodeLE_length 4 _) (by rw [lR3]; omega)).trans lR3
  have hdb4 : s4.mem db = some dblk := by
    rw [hm4, Mem.upd_ne _ _ hne, hm3, Mem.upd_ne _ _ hne, hm2, Mem.upd_ne _ _ hne, hm1,
      Mem.upd_ne _ _ hne]
    exact hdb
  have l0_4 : s4.locals 0 = some (.ptr db 0) := by rw [lk4, lk3, lk2, lk1]; exact l0
  -- the guard `!desc || !desc->points` : true (points is NULL)
  -- I1 (desc->points non-NULL: guard not taken)
  have hld : load s4.mem .ptr (.ptr db 0) = .ok (.ptr pb 0) :=
    load_ptr_at_drop s4.mem db 0 dblk pb 0 hdb4 hpbb (by omega) (by omega) hpts
  have hP : EvE Gen.prog s4 (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
    EvE.load (fa_at s4 (.var 0) db 0 dblk (EvE.var l0_4) hdb4 (by omega)) hld
  have hV0 : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.var 0)) (boolVal false) :=
    EvE.un (EvE.var l0_4) (by simp [evalUn, truthy, boolVal])
  have hN : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0)))
      (boolVal false) :=
    EvE.un hP (by simp [evalUn, truthy, boolVal])
  have hC : EvE Gen.prog s4 (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0)))) (boolVal false) :=
    EvE.lor_false hV0 (by simp [truthy, boolVal]) hN (by simp [truthy, boolVal])
  have hI1 : ExS Gen.prog s4 (.ite (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
      .normal s4 :=
    ExS.ite hC (truthy_boolVal_cdx false) ExS.skip
  -- set 2 := desc->n
  have ha8 : EvE Gen.prog s4 (.field (.var 0) 8) (.ptr db 8) :=
    fa_at s4 (.var 0) db 8 dblk (EvE.var l0_4) hdb4 (by omega)
  have hld2 : load s4.mem (.int ⟨32, false⟩) (.ptr db 8) = .ok (.int ⟨32, false⟩ n) :=
    load_u32_at s4.mem db 8 dblk n hdb4 (by omega) hnb hnlt
  obtain ⟨s5, h5, hm5, hr5, l2_5, k5⟩ :=
    set1_exs 2 (.load (.int ⟨32, false⟩) (.field (.var 0) 8)) (.int ⟨32, false⟩ n) s4
      (EvE.load ha8 hld2)
  have hro5 : s5.ro = false := by rw [hr5, hro4]
  have l0_5 : s5.locals 0 = some (.ptr db 0) := (k5 0 (by omega)).trans l0_4
  have l1_4 : s4.locals 1 = some (.ptr rb 0) := by rw [lk4, lk3, lk2, lk1]; exact l1
  have l1_5 : s5.locals 1 = some (.ptr rb 0) := (k5 1 (by omega)).trans l1_4
  have hdb5 : s5.mem db = some dblk := by rw [hm5]; exact hdb4
  -- I2: n < 3 is false
  have hL : EvE Gen.prog s5 (.bin .lt (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (boolVal (decide (n < 3))) :=
    EvE.bin (EvE.var l2_5) (EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega)))
      (u32_lt_val n 3 hnlt (by omega))
  have hf3 : decide (n < 3) = false := by simpa using hn3
  have hI2 : ExS Gen.prog s5 (.ite (.bin .lt (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
      .normal s5 := by
    refine ExS.ite hL (truthy_boolVal_cdx _) ?_
    rw [hf3]
    exact ExS.skip
  -- set 3 := 0, then the is_finite prepass loop
  have hz : EvE Gen.prog s5 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_zero)
  obtain ⟨s6, h6, hm6, hr6, l3_6, k6⟩ := set1_exs 3 _ _ s5 hz
  have hro6 : s6.ro = false := by rw [hr6, hro5]
  have l0_6 : s6.locals 0 = some (.ptr db 0) := (k6 0 (by omega)).trans l0_5
  have l2_6 : s6.locals 2 = some (.int ⟨32, false⟩ n) := (k6 2 (by omega)).trans l2_5
  have hdb6 : s6.mem db = some dblk := by rw [hm6]; exact hdb5
  have hpb6 : s6.mem pb = some pblk := by
    rw [hm6, hm5, hm4, Mem.upd_ne _ _ hpbrb, hm3, Mem.upd_ne _ _ hpbrb, hm2, Mem.upd_ne _ _ hpbrb,
      hm1, Mem.upd_ne _ _ hpbrb]
    exact hpb
  obtain ⟨sL, hloop, l3L, hmL, hroL, hfrL⟩ :=
    core_f_loop0_ok s6 db pb n dblk pblk gp l0_6 l2_6 l3_6 hdb6 (by omega) hpts hpb6 hpbl hpbb
      (PtsLoadF_same_block s.mem s6.mem pb pblk gp
        hpb (by rw [hm6, hm5, hm4, Mem.upd_ne _ _ hpbrb, hm3, Mem.upd_ne _ _ hpbrb,
          hm2, Mem.upd_ne _ _ hpbrb, hm1, Mem.upd_ne _ _ hpbrb]; exact hpb) hloadF)
      hfin hn3big hro6
  have l0_L : sL.locals 0 = some (.ptr db 0) := (hfrL 0 (by omega)).trans l0_6
  have l2_L : sL.locals 2 = some (.int ⟨32, false⟩ n) := (hfrL 2 (by omega)).trans l2_6
  have hdbL : sL.mem db = some dblk := by rw [hmL]; exact hdb6
  -- set 4 := n - 2 ; set 5 := (n - 2) * 3
  have hs4 : EvE Gen.prog sL (.bin .sub (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 2)))
      (.int ⟨32, false⟩ (n - 2)) :=
    EvE.bin (EvE.var l2_L) (EvE.const _) (u32_sub_val' n 2 (by omega))
  obtain ⟨s7, h7, hm7, hr7, l4_7, k7⟩ := set1_exs 4 _ _ sL hs4
  have l2_7 : s7.locals 2 = some (.int ⟨32, false⟩ n) := (k7 2 (by omega)).trans l2_L
  have hs5 : EvE Gen.prog s7 (.bin .mul (some ⟨32, false⟩) (.var 4) (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨32, false⟩ ((n - 2) * 3)) :=
    EvE.bin (EvE.var l4_7) (EvE.const _) (u32_mul_val (n - 2) 3 (by omega) (by omega) (by omega))
  obtain ⟨s8, h8, hm8, hr8, l5_8, k8⟩ := set1_exs 5 _ _ s7 hs5
  have hro8 : s8.ro = false := by rw [hr8, hr7, hroL]
  have hm8db : s8.mem = s4.mem := by rw [hm8, hm7, hmL, hm6, hm5]
  have hR4_8 : s8.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm8db]; exact hR4
  have hdb8 : s8.mem db = some dblk := by rw [hm8db]; exact hdb4
  have l0_8 : s8.locals 0 = some (.ptr db 0) := (k8 0 (by omega)).trans ((k7 0 (by omega)).trans l0_L)
  have l1_6 : s6.locals 1 = some (.ptr rb 0) := (k6 1 (by omega)).trans l1_5
  have l1_L : sL.locals 1 = some (.ptr rb 0) := (hfrL 1 (by omega)).trans l1_6
  have l1_7 : s7.locals 1 = some (.ptr rb 0) := (k7 1 (by omega)).trans l1_L
  have l1_8 : s8.locals 1 = some (.ptr rb 0) := (k8 1 (by omega)).trans l1_7
  have l5_8' : s8.locals 5 = some (.int ⟨32, false⟩ ((n - 2) * 3)) := l5_8
  have hO : EvE Gen.prog s8 (.load .ptr (.field (.var 0) 32)) (.ptr ob oo) :=
    EvE.load (fa_at s8 (.var 0) db 32 dblk (EvE.var l0_8) hdb8 (by omega))
      (load_ptr_at_drop s8.mem db 32 dblk ob oo hdb8 hob hoo (by omega) hout)
  have hnO : EvE Gen.prog s8 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (boolVal false) :=
    EvE.un hO (by simp [evalUn, truthy, boolVal])
  have hV40 : EvE Gen.prog s8 (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.int ⟨32, false⟩ c) :=
    EvE.load (fa_at s8 (.var 0) db 40 dblk (EvE.var l0_8) hdb8 (by omega))
      (load_u32_at s8.mem db 40 dblk c hdb8 (by omega) hcap hclt)
  have hlt5 : EvE Gen.prog s8 (.bin .lt (some ⟨32, false⟩)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)) (boolVal (decide (c < (n - 2) * 3))) :=
    EvE.bin hV40 (EvE.var l5_8') (u32_lt_val c ((n - 2) * 3) hclt (by omega))
  have hI3c : EvE Gen.prog s8 (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (.bin .lt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)))
      (boolVal (decide (c < (n - 2) * 3))) :=
    EvE.lor_false hnO (by simp [truthy, boolVal]) hlt5 (truthy_boolVal_cdx _)
  -- I3 (not taken): out_tri_cap >= (n-2)*3
  have hf3 : decide (c < (n - 2) * 3) = false := by simp; omega
  have hI3skip : ExS Gen.prog s8 (.ite (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (.bin .lt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16)
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))))
      .skip) .normal s8 := by
    refine ExS.ite hI3c (truthy_boolVal_cdx _) ?_
    rw [hf3]
    exact ExS.skip
  -- set 6 := desc->out_tri (non-NULL)
  obtain ⟨s10, h10, hm10, hr10, l6_10, k10⟩ := set1_exs 6 _ _ s8 hO
  have hro10 : s10.ro = false := by rw [hr10, hro8]
  have hm10db : s10.mem = s4.mem := by rw [hm10, hm8db]
  have hdb10 : s10.mem db = some dblk := by rw [hm10db]; exact hdb4
  have l0_10 : s10.locals 0 = some (.ptr db 0) := (k10 0 (by omega)).trans l0_8
  have l1_10 : s10.locals 1 = some (.ptr rb 0) := (k10 1 (by omega)).trans l1_8
  have l2_10 : s10.locals 2 = some (.int ⟨32, false⟩ n) :=
    (k10 2 (by omega)).trans ((k8 2 (by omega)).trans ((k7 2 (by omega)).trans l2_L))
  -- set 7 := scratch_size(n)
  have hcall13 : EvE Gen.prog s10 (.call Gen.fid_tobj_tess_scratch_size [.var 2])
      (.int u64 (scratchRef n)) :=
    tobj_tess_scratch_size_call s10 (.var 2) n (EvE.var l2_10) hnlt
  obtain ⟨s11, h11, hm11, hr11, l7_11, k11⟩ := set1_exs 7 _ _ s10 hcall13
  have hro11 : s11.ro = false := by rw [hr11, hro10]
  have hm11db : s11.mem = s4.mem := by rw [hm11, hm10db]
  have hR4_11 : s11.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm11db]; exact hR4
  have hdb11 : s11.mem db = some dblk := by rw [hm11db]; exact hdb4
  have l0_11 : s11.locals 0 = some (.ptr db 0) := (k11 0 (by omega)).trans l0_10
  have l1_11 : s11.locals 1 = some (.ptr rb 0) := (k11 1 (by omega)).trans l1_10
  -- I4: scratch pointer NULL -> store 3, return 3
  -- sb block is untouched by the result stores and the loop
  have hs4sb : s4.mem sb = some sblk := by
    rw [hm4, Mem.upd_ne _ _ hsbrb, hm3, Mem.upd_ne _ _ hsbrb, hm2, Mem.upd_ne _ _ hsbrb,
      hm1, Mem.upd_ne _ _ hsbrb]
    exact hs
  have hsm11 : s11.mem sb = some sblk := by rw [hm11db]; exact hs4sb
  have l2_11 : s11.locals 2 = some (.int ⟨32, false⟩ n) := (k11 2 (by omega)).trans l2_10
  -- I4 (not taken): scratch pointer non-NULL and capacity >= need
  have hSp : EvE Gen.prog s11 (.load .ptr (.field (.var 0) 48)) (.ptr sb 0) :=
    EvE.load (fa_at s11 (.var 0) db 48 dblk (EvE.var l0_11) hdb11 (by omega))
      (load_ptr_at_drop s11.mem db 48 dblk sb 0 hdb11 hsb (by omega) (by omega) hsptr)
  have hnS : EvE Gen.prog s11 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (boolVal false) :=
    EvE.un hSp (by simp [evalUn, truthy, boolVal])
  have hV56 : EvE Gen.prog s11 (.load (.int ⟨64, false⟩) (.field (.var 0) 56))
      (.int ⟨64, false⟩ cs) :=
    EvE.load (fa_at s11 (.var 0) db 56 dblk (EvE.var l0_11) hdb11 (by omega))
      (load_u64_at_cdx s11.mem db 56 dblk cs hdb11 (by omega) hscap hcsb)
  have hlt7 : EvE Gen.prog s11 (.bin .lt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7))
      (boolVal (decide (cs < scratchRef n))) :=
    EvE.bin hV56 (EvE.var l7_11) (u64_lt_val cs (scratchRef n))
  have hI4c : EvE Gen.prog s11 (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7)))
      (boolVal (decide (cs < scratchRef n))) :=
    EvE.lor_false hnS (by simp [truthy, boolVal]) hlt7 (truthy_boolVal_cdx _)
  have hF : decide (cs < scratchRef n) = false := by
    rw [decide_eq_false_iff_not]; omega
  have hI4skip : ExS Gen.prog s11 (.ite (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16)
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))))
      .skip) .normal s11 := by
    refine ExS.ite hI4c (truthy_boolVal_cdx _) ?_
    rw [hF]
    exact ExS.skip
  -- set 8 := desc->scratch (= sb, 0)
  obtain ⟨s13, h13, hm13, hr13, l8_13, k13⟩ := set1_exs 8 (.load .ptr (.field (.var 0) 48))
    (.ptr sb 0) s11 hSp
  have hro13 : s13.ro = false := by rw [hr13, hro11]
  have hm13db : s13.mem = s4.mem := by rw [hm13, hm11db]
  have hsm13 : s13.mem sb = some sblk := by rw [hm13db]; exact hs4sb
  have l2_13 : s13.locals 2 = some (.int ⟨32, false⟩ n) := (k13 2 (by omega)).trans l2_11
  have l7_13 : s13.locals 7 = some (.int ⟨64, false⟩ (scratchRef n)) :=
    (k13 7 (by omega)).trans l7_11
  -- set 9 := w (= sb, 0)
  obtain ⟨s14, h14, hm14, hr14, l9_14, k14⟩ := set1_exs 9 (.var 8) (.ptr sb 0) s13
    (EvE.var l8_13)
  have hro14 : s14.ro = false := by rw [hr14, hro13]
  have hsm14 : s14.mem sb = some sblk := by rw [hm14]; exact hsm13
  have l2_14 : s14.locals 2 = some (.int ⟨32, false⟩ n) := (k14 2 (by omega)).trans l2_13
  have l7_14 : s14.locals 7 = some (.int ⟨64, false⟩ (scratchRef n)) :=
    (k14 7 (by omega)).trans l7_13
  have l8_14 : s14.locals 8 = some (.ptr sb 0) := (k14 8 (by omega)).trans l8_13
  -- set 10 := align(32, 16) = 32 + ...
  have hal : EvE Gen.prog s14 (.call Gen.fid_tobj_tess_align
      [(.const (.int ⟨64, false⟩ 32)), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU 32 16)) :=
    tobj_tess_align_call s14 _ _ 32 16 (EvE.const _)
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s15, h15, hm15, hr15, l10_15, k15⟩ := set1_exs 10 _ _ s14 hal
  have hro15 : s15.ro = false := by rw [hr15, hro14]
  have hsm15 : s15.mem sb = some sblk := by rw [hm15]; exact hsm14
  have l2_15 : s15.locals 2 = some (.int ⟨32, false⟩ n) := (k15 2 (by omega)).trans l2_14
  have l7_15 : s15.locals 7 = some (.int ⟨64, false⟩ (scratchRef n)) :=
    (k15 7 (by omega)).trans l7_14
  have l8_15 : s15.locals 8 = some (.ptr sb 0) := (k15 8 (by omega)).trans l8_14
  have l9_15 : s15.locals 9 = some (.ptr sb 0) := (k15 9 (by omega)).trans (by
    simpa using l9_14)
  -- call 51: work_bind(w = (sb,0), scratch = (sb, 0 + align(32,16)), need, n)
  have hbnd : 0 + alignU 32 16 ≤ sblk.length := by
    unfold scratchRef at hsblk; omega
  have hargs : EvArgs Gen.prog s15 [.var 9, .index (.var 8) (.var 10) 1, .var 7, .var 2]
      [.ptr sb 0, .ptr sb (0 + alignU 32 16), .int ⟨64, false⟩ (scratchRef n),
        .int ⟨32, false⟩ n] :=
    EvArgs.cons (EvE.var l9_15)
      (EvArgs.cons (idxU_at s15 (.var 8) (.var 10) sb 0 (alignU 32 16) sblk (EvE.var l8_15)
          (EvE.var l10_15) hsm15 (by omega))
        (EvArgs.cons (EvE.var l7_15) (EvArgs.cons (EvE.var l2_15) EvArgs.nil)))
  have a32 : alignU 32 16 = 32 := by decide
  have hsizeB : scratchRef n < 18446744073709551616 := by
    have b0 := alignU_le 32 16
    have b1 := alignU_le (n * 2 * 8) 16
    have b2 := alignU_le (n * 4) 16
    have b3 := alignU_le ((n + 7) / 8) 16
    unfold scratchRef
    omega
  let sW : State := ⟨frameLocals Gen.tobj_tess_work_bind.params
      [.ptr sb 0, .ptr sb (0 + alignU 32 16), .int ⟨64, false⟩ (scratchRef n),
        .int ⟨32, false⟩ n], s15.mem, s15.ro⟩
  have lw0 : sW.locals 0 = some (.ptr sb 0) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have lw1 : sW.locals 1 = some (.ptr sb (0 + alignU 32 16)) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have lw2 : sW.locals 2 = some (.int ⟨64, false⟩ (scratchRef n)) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have lw3 : sW.locals 3 = some (.int ⟨32, false⟩ n) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hwl : 32 ≤ sblk.length := by
    unfold scratchRef at hsblk; omega
  obtain ⟨sw, hwex, blk', hblk, hbl, c0, c8, c16, c24, _hFrame, hwo⟩ :=
    tobj_tess_work_bind_ok sW sb sb (0 + alignU 32 16) sblk sblk (scratchRef n) n lw0 lw1 lw2 lw3
      hsm15 hwl hsm15 (by unfold scratchRef at hsblk; omega) (by omega)
      (Nat.le_refl _) hsizeB hro15
  have hcallEx : ExS Gen.prog s15 (.call none Gen.fid_tobj_tess_work_bind
      [.var 9, .index (.var 8) (.var 10) 1, .var 7, .var 2]) .normal
      { s15 with mem := sw.mem } :=
    ExS.call_ret_none hargs rfl rfl hwex
  have hro16 : ({ s15 with mem := sw.mem } : State).ro = false := hro15
  have l0_15 : s15.locals 0 = some (.ptr db 0) :=
    (k15 0 (by omega)).trans ((k14 0 (by omega)).trans ((k13 0 (by omega)).trans l0_11))
  have l1_15 : s15.locals 1 = some (.ptr rb 0) :=
    (k15 1 (by omega)).trans ((k14 1 (by omega)).trans ((k13 1 (by omega)).trans l1_11))
  have l4_15 : s15.locals 4 = some (.int ⟨32, false⟩ (n - 2)) :=
    (k15 4 (by omega)).trans ((k14 4 (by omega)).trans ((k13 4 (by omega)).trans
      ((k11 4 (by omega)).trans ((k10 4 (by omega)).trans ((k8 4 (by omega)).trans l4_7)))))
  have l6_15 : s15.locals 6 = some (.ptr ob oo) :=
    (k15 6 (by omega)).trans ((k14 6 (by omega)).trans ((k13 6 (by omega)).trans
      ((k11 6 (by omega)).trans l6_10)))
  have hfr16 : ∀ b, b ≠ sb → b ≠ rb → ({ s15 with mem := sw.mem } : State).mem b = s.mem b := by
    intro b hb1 hb2
    show sw.mem b = s.mem b
    rw [hwo b hb1]
    show s15.mem b = s.mem b
    rw [hm15, hm14, hm13db, hm4, Mem.upd_ne _ _ hb2, hm3, Mem.upd_ne _ _ hb2, hm2,
      Mem.upd_ne _ _ hb2, hm1, Mem.upd_ne _ _ hb2]
  have hrb16 : ∃ rb1, ({ s15 with mem := sw.mem } : State).mem rb = some rb1 ∧ 20 ≤ rb1.length := by
    have hx : ({ s15 with mem := sw.mem } : State).mem rb = s4.mem rb := by
      show sw.mem rb = s4.mem rb
      rw [hwo rb (Ne.symm hsbrb)]
      show s15.mem rb = s4.mem rb
      rw [hm15, hm14, hm13db]
    rw [hx]
    exact ⟨_, hR4, by rw [lR4]; exact hrl⟩
  obtain ⟨sT, hTex, hQ⟩ := hT { s15 with mem := sw.mem } hro16
    ⟨blk', by simpa using hblk, hbl, c0, c8, c16, c24⟩ l0_15 l1_15 l2_15 l4_15 l6_15 l9_15
    hfr16 hrb16
  refine ⟨sT, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2 (ExS.seq (p := Gen.prog) h3
    (ExS.seq (p := Gen.prog) h4 (ExS.seq (p := Gen.prog) hI1 (ExS.seq (p := Gen.prog) h5
    (ExS.seq (p := Gen.prog) hI2 (ExS.seq (p := Gen.prog) (ExS.seq (p := Gen.prog) h6 hloop)
    (ExS.seq (p := Gen.prog) h7 (ExS.seq (p := Gen.prog) h8 (ExS.seq (p := Gen.prog) hI3skip
    (ExS.seq (p := Gen.prog) h10 (ExS.seq (p := Gen.prog) h11 (ExS.seq (p := Gen.prog) hI4skip
    (ExS.seq (p := Gen.prog) h13 (ExS.seq (p := Gen.prog) h14 (ExS.seq (p := Gen.prog) h15
    (ExS.seq (p := Gen.prog) hcallEx hTex))))))))))))))))), hQ⟩






/-! ### W2 — the `_f` n=4 core path (projection as continuation) -/

theorem core_f_n4_path (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn : n = 4) (B : Bool) (g : Nat → Nat × Nat) (kk : Nat) (oblk : Block)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (0 + 2) ≤ oblk.length)
    (hpts_all : PtsLoadF s.mem pb pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hoo0 : oo = 0)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
    (hP : ∀ s16 : State, s16.ro = false →

      (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) →
      s16.locals 0 = some (.ptr db 0) → s16.locals 1 = some (.ptr rb 0) →
      s16.locals 2 = some (.int ⟨32, false⟩ n) → s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) →
      s16.locals 6 = some (.ptr ob oo) → s16.locals 9 = some (.ptr sb 0) →
      (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) →
      (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length) →

      ∃ s53, ExS Gen.prog s16 call52Gen .normal s53 ∧
        s53.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧ s53.ro = false ∧
        (∀ b, b ≠ sb → s53.mem b = s16.mem b) ∧
        ∃ pblk53, s53.mem sb = some pblk53 ∧ pblk53.length = sblk.length ∧
          (pblk53.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ∧
          (∀ i, i < 4 → (pblk53.drop (0 + alignU 32 16 + 16 * i)).take 8 = encodeLE 8 (g i).1) ∧
          (∀ i, i < 4 → (pblk53.drop (0 + alignU 32 16 + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_f.body
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
      s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
  have a32 : alignU 32 16 = 32 := by decide
  have hT : ∀ s16 : State, s16.ro = false →

      (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) →
      s16.locals 0 = some (.ptr db 0) → s16.locals 1 = some (.ptr rb 0) →
      s16.locals 2 = some (.int ⟨32, false⟩ n) → s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) →
      s16.locals 6 = some (.ptr ob oo) → s16.locals 9 = some (.ptr sb 0) →
      (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) →
      (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length) →
 ∃ s', ExS Gen.prog s16 (.seq call52Gen (coreTailTopWith n3ThenGen n4ThenF run54Gen))
        (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
        s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
    intro s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    have hl2_4 := hl2
    have hl4_4 := hl4
    rw [hn] at hl2_4 hl4_4
    obtain ⟨s53, hcall, hl11, hro53, hfr53, pblk53, hpb53, hlen53, hc0, hl53x, hl53y⟩ :=
      hP s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    have f0 : s53.locals 0 = s16.locals 0 := ExS.frame hcall 0 (by decide)
    have f1 : s53.locals 1 = s16.locals 1 := ExS.frame hcall 1 (by decide)
    have f2 : s53.locals 2 = s16.locals 2 := ExS.frame hcall 2 (by decide)
    have f4 : s53.locals 4 = s16.locals 4 := ExS.frame hcall 4 (by decide)
    have f6 : s53.locals 6 = s16.locals 6 := ExS.frame hcall 6 (by decide)
    have f9 : s53.locals 9 = s16.locals 9 := ExS.frame hcall 9 (by decide)
    obtain ⟨rb1, hrb1, hrb1l⟩ := hrb16
    have hmdb : s53.mem db = some dblk :=
      (hfr53 db hdbsb).trans ((hfr db hdbsb hne).trans hdb)
    have hmpb53 : s53.mem pb = some pblk :=
      (hfr53 pb hpbsb).trans ((hfr pb hpbsb hpbrb).trans hpb)
    have hmob : s53.mem ob = some oblk :=
      (hfr53 ob hobsb).trans ((hfr ob hobsb (Ne.symm hrbob)).trans hobb)
    have hm1013 : s53.mem 1013 = some (encodeLE 4 kk) :=
      (hfr53 1013 (Ne.symm hsb1013)).trans ((hfr 1013 (Ne.symm hsb1013) (Ne.symm hrb1013)).trans hkb)
    have hmrb : s53.mem rb = some rb1 := (hfr53 rb (Ne.symm hsbrb)).trans hrb1
    have htake : pblk53.take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) := by
      have h0 := hc0
      rw [List.drop_zero] at h0
      exact h0
    have hsplit : pblk53 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ++ pblk53.drop 8 := by
      have h8 := (List.take_append_drop 8 pblk53).symm
      rw [htake] at h8
      exact h8
    have hsb53 : s53.mem sb = some (encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ++ pblk53.drop 8) := by
      rw [hpb53, ← hsplit]
    have hload53 : PtsLoadF s53.mem pb pblk gp :=
      PtsLoadF_same_block s.mem s53.mem pb pblk gp hpb hmpb53 hpts_all
    have hsblk4 : scratchRef 4 ≤ sblk.length := by rw [← hn]; exact hsblk
    have hsc4 : scratchRef 4 = 144 := by decide
    have hlenp : 0 + alignU 32 16 + 16 * 4 ≤ pblk53.length := by
      rw [hlen53, a32]; omega
    have hl2' : s53.locals 2 = some (.int ⟨32, false⟩ 4) := f2.trans hl2_4
    have hl4' : s53.locals 4 = some (.int ⟨32, false⟩ (4 - 2)) := f4.trans hl4_4
    obtain ⟨sT, hTx, hTfr, hTc⟩ := core_f_tail_n4 s53 n3ThenGen run54Gen ob sb sb (0 + alignU 32 16) db pb rb oo
      (4 - 2) kk (pblk53.drop 8) oblk pblk53 dblk pblk rb1 gp g B
      (f0.trans hl0) (f1.trans hl1) hl2' hl4' (f6.trans hl6) (f9.trans hl9) hl11
      hsb53 hpb53 hsb (by rw [a32]; omega) hlenp hl53x hl53y hbits hx hy hn012 hn023 hn123 hn130
      hneps hmdb (by omega) hpts hpbb hmpb53 (by omega) hload53 hmob hlenob hmrb hrb1l hm1013
      hne1013 hdb1013 hpb1013 hsb1013 hsb1013 hrb1013 hrbob hoo0 (by omega) hro53
    exact ⟨sT, ExS.seq (p := Gen.prog) hcall hTx, fun b b1 b2 b3 b4 => by
      rw [hTfr b b1 b2 b3, hfr53 b b4, hfr b b4 b3], hTc⟩
  obtain ⟨sP, hPex, hPfr⟩ := core_f_prefix_to_bind (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob)
    (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk)
    (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts)
    (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb)
    (hpbl := hpbl) (hloadF := hpts_all)
    (hfin := hfin) (hout := hout) (hob := hob)
    (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb)
    (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs)
    (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro)
    (T := .seq call52Gen (coreTailTopWith n3ThenGen n4ThenF run54Gen))
    (o := .ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
    (Q := fun s' => (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts)) hT
  exact ⟨sP, by rw [← core_f_body_literal_eq]; exact hPex, hPfr⟩

/-! ### W2 — the `_f` n=4 core path, end to end -/

theorem core_f_n4_path_full (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn : n = 4) (B : Bool) (g : Nat → Nat × Nat) (kk : Nat) (oblk : Block)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (0 + 2) ≤ oblk.length)
    (hpts_all : PtsLoadF s.mem pb pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hoo0 : oo = 0)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
        (gb : Nat) (gblk : Block) (gn : Nat → Nat) (f n1 n2 n3 len2 thresh : Nat)
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hgbb : gb < 4294967295) (hflt : f < 4294967296)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold gp n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold gp n (0, 0, 0) n).2.1)
    (hn3' : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold gp n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
    (hgbsb : gb ≠ sb) (hgbrb : gb ≠ rb)
    (hfinAll : ∀ i, f64IsNaN (gp i) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.2
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.1) = false)
    (hg : g = projPt gp n1 n2 n3 n B)
:
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_f.body
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
      s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
  subst hg
  have a32 : alignU 32 16 = 32 := by decide
  have hsc : scratchRef 4 = 144 := by decide
  refine core_f_n4_path s db rb pb ob oo sb cs n c dblk rblk pblk sblk gp l0 l1 hdb hdl hpts hpbb hnb hn3 hnlt hn3big hpb hpbl hfin hout hob hoo hcap hclt hcbig hsptr hsb hscap hcsb hcs hsbrb hsblk hs hrb hrl hne hpbrb hro hn B (projPt gp n1 n2 n3 n B) kk oblk hobb hlenob hpts_all hkb hne1013 hdb1013 hpb1013 hsb1013 hrb1013 hrbob hobsb hdbsb hpbsb hoo0 hbits hx hy hn012 hn023 hn123 hn130 hneps (fun s16 hro16 hblk hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16 => ?_)
  obtain ⟨blk', hmb', hlenb, hc0, hc8, hc16, hc24⟩ := hblk
  have hcell0 : (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)) := by
    have h := hc0
    rw [a32] at h
    simpa using h
  have hblen : 32 + 16 * n + 16 ≤ blk'.length := by
    rw [hlenb]
    have h := hsblk
    rw [hn, hsc] at h
    omega
  obtain ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53, hc53, hcells, hprojBlock⟩ :=
    proj_call_scratch_f s s16 db rb pb gb sb dblk pblk gblk blk' gp gn n f n1 n2 n3 len2 thresh B
      hdb (by omega) hpts hnorm hflags hpbb hgbb hsb hflt hn1 hn2 hn3' hlen2 hthr hB
      (by omega) (by omega) (by omega) (by omega) (by omega) hblen hpb hpts_all hmg hglen hgload
      (fun t ht => by omega) hdbsb hne hpbsb hpbrb hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1 hsp2
      hro16 hmb' hcell0 hl0 hl2 hl9 hfr
  refine ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53.trans hlenb, ?_, ?_, ?_⟩
  · rw [a32]; simpa using hc53
  · intro i hi
    rw [a32]; simpa using (hcells i (by omega)).1
  · intro i hi
    rw [a32]; simpa using (hcells i (by omega)).2

end Obj.C.Proofs
