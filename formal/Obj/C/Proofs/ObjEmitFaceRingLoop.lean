import Obj.C.Proofs.ObjEmitFaceTriLoopAll
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def emitFaceRingBody : Stmt := match Gen.emit_face_f_loop1 with
  | .loop b _ => b
  | _ => .skip

def emitFaceRingStep : Stmt := match Gen.emit_face_f_loop1 with
  | .loop _ s => s
  | _ => .skip

/-! One iteration of the ring-position fill loop: the three `f32` copies from
    the projected scratch buffer into the ring buffer.  Supplied as an explicit
    success hypothesis so the loop-level control flow can be verified separately. -/
def RingFillIterOK (s : State) : Prop :=
  ∃ s1, ExS Gen.prog s emitFaceRingBody .normal s1 ∧
    s1.locals 19 = s.locals 19 ∧ s1.locals 2 = s.locals 2 ∧
    s1.locals 17 = s.locals 17 ∧ s1.locals 18 = s.locals 18 ∧
    s1.locals 13 = s.locals 13 ∧ s1.locals 1 = s.locals 1 ∧ s1.ro = s.ro

theorem emit_face_f_loop1_all_valid
    (s : State) (arity numv : Nat) (cb rp vsrc : Nat)
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ arity))
    (l2 : s.locals 2 = some (.ptr cb 0))
    (l13 : s.locals 13 = some (.int ⟨64, false⟩ numv))
    (l17 : s.locals 17 = some (.ptr rp 0))
    (l18 : s.locals 18 = some (.ptr vsrc 0))
    (l19 : s.locals 19 = some (.int ⟨64, false⟩ 0))
    (harity : arity < 4294967296) (hro : s.ro = false)
    (hOK : ∀ cur t, cur < arity → t.locals 19 = some (.int ⟨64, false⟩ cur) → RingFillIterOK t) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f_loop1 .normal s' ∧
      s'.locals 19 = some (.int ⟨64, false⟩ arity) := by
  let P : Nat → State → Prop := fun j t =>
    j ≤ arity ∧ t.locals 19 = some (.int ⟨64, false⟩ (arity - j)) ∧
      t.locals 1 = some (.int ⟨64, false⟩ arity) ∧
      t.locals 2 = some (.ptr cb 0) ∧ t.locals 13 = some (.int ⟨64, false⟩ numv) ∧
      t.locals 17 = some (.ptr rp 0) ∧ t.locals 18 = some (.ptr vsrc 0) ∧ t.ro = false
  have hP : P arity s := by
    refine ⟨by omega, ?_, l1, l2, l13, l17, l18, hro⟩
    simpa using l19
  have hstep : ∀ j t, P (j + 1) t → ∃ s1 s2,
      ExS Gen.prog t emitFaceRingBody .normal s1 ∧
      ExS Gen.prog s1 emitFaceRingStep .normal s2 ∧ P j s2 := by
    intro j t ht
    rcases ht with ⟨hle, hl19, hl1, hl2, hl13, hl17, hl18, hrot⟩
    let cur := arity - (j + 1)
    have hcur : cur < arity := by omega
    have hlcur : t.locals 19 = some (.int ⟨64, false⟩ cur) := by simpa [cur] using hl19
    obtain ⟨s1, hbody, hp19, hp2, hp17, hp18, hp13, hp1, hpro⟩ := hOK cur t hcur hlcur
    have hv19 : EvE Gen.prog s1 (.var 19) (.int ⟨64, false⟩ cur) :=
      EvE.var (by simpa [hlcur] using hp19)
    have hvcast : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.var 19)) (.int ⟨64, false⟩ cur) := by
      apply EvE.cast hv19
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : cur < 18446744073709551616)]
    have hadd : EvE Gen.prog s1
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
          (.const (.int ⟨64, false⟩ 1))) (.int ⟨64, false⟩ (cur + 1)) :=
      EvE.bin hvcast (EvE.const _) (u64_add_val cur 1 (by omega))
    have haddc : EvE Gen.prog s1 (.cast ⟨64, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 19))
          (.const (.int ⟨64, false⟩ 1)))) (.int ⟨64, false⟩ (cur + 1)) := by
      apply EvE.cast hadd
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : cur + 1 < 18446744073709551616)]
    let s2 : State := { s1 with locals := s1.locals.upd 19 (.int ⟨64, false⟩ (cur + 1)) }
    have hst : ExS Gen.prog s1 emitFaceRingStep .normal s2 := by
      simpa [emitFaceRingStep, Gen.emit_face_f_loop1] using (ExS.set haddc)
    refine ⟨s1, s2, hbody, hst, ?_⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [s2, Locals.upd, cur] using (show cur + 1 = arity - j by omega)
    · simpa [s2, Locals.upd, hp1] using hl1
    · simpa [s2, Locals.upd, hp2] using hl2
    · simpa [s2, Locals.upd, hp13] using hl13
    · simpa [s2, Locals.upd, hp17] using hl17
    · simpa [s2, Locals.upd, hp18] using hl18
    · simpa [s2, Locals.upd, hpro] using hrot
  have hexit : ∀ t, P 0 t → ∃ s1, ExS Gen.prog t emitFaceRingBody .brk s1 ∧
      s1.locals 19 = some (.int ⟨64, false⟩ arity) := by
    intro t ht
    rcases ht with ⟨_, hl19, hl1, _, _, _, _, _⟩
    have hkfalse : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 19) (.var 1)) (boolVal false) := by
      exact EvE.bin (EvE.var (by simpa using hl19)) (EvE.var hl1)
        (by simpa [Obj.C.Proofs.u64] using (u64_lt_val arity arity))
    refine ⟨t, ?_, by simpa using hl19⟩
    apply ExS.ite (vc := boolVal false) (bc := false) hkfalse (by simp [truthy, boolVal])
    exact ExS.brk
  obtain ⟨sf, hloop, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun t => t.locals 19 = some (.int ⟨64, false⟩ arity))
    hP hstep (by intro t ht; exact hexit t ht)
  exact ⟨sf, by simpa [Gen.emit_face_f_loop1, emitFaceRingBody, emitFaceRingStep] using hloop, hq⟩

end Obj.C.Proofs
