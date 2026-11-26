import Obj.C.Proofs.ObjTessFan
import Obj.C.Proofs.ObjEmitFace
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def emitFaceFanBody : Stmt := match Gen.emit_face_f_loop2 with | .loop b _ => b | _ => .skip
def emitFaceFanStep : Stmt := match Gen.emit_face_f_loop2 with | .loop _ s => s | _ => .skip

theorem loop_decreasing_or_brk_post {p : Prog} {body step : Stmt}
    {P : Nat → State → Prop} {Q : State → Prop} {n : Nat} {s : State}
    (hinv : P n s)
    (hstep : ∀ j t, P (j+1) t →
      (∃ s1, ExS p t body .brk s1 ∧ Q s1) ∨
      (∃ s1 s2, ExS p t body .normal s1 ∧ ExS p s1 step .normal s2 ∧ P j s2))
    (hbrk : ∀ t, P 0 t → ∃ s1, ExS p t body .brk s1 ∧ Q s1) :
    ∃ s', ExS p s (.loop body step) .normal s' ∧ Q s' := by
  induction n generalizing s with
  | zero =>
      obtain ⟨s1, hb, hq⟩ := hbrk s hinv
      exact ⟨s1, ExS.loop_brk hb, hq⟩
  | succ n ih =>
      rcases (hstep n s hinv) with hb | ⟨s1, s2, hb, hs, hnext⟩
      · obtain ⟨sf, hf, hq⟩ := hb
        exact ⟨sf, ExS.loop_brk hf, hq⟩
      · obtain ⟨sf, hf, hq⟩ := ih hnext
        exact ⟨sf, ExS.loop_next hb (Or.inl rfl) hs hf, hq⟩

theorem emit_face_f_loop2_refines
    (s : State) (n : Nat) (P : Nat → State → Prop) (Q : State → Prop)
    (hinv : P n s)
    (hstep : ∀ j t, P (j+1) t →
      (∃ s1, ExS Gen.prog t emitFaceFanBody .brk s1 ∧ Q s1) ∨
      (∃ s1 s2, ExS Gen.prog t emitFaceFanBody .normal s1 ∧
        ExS Gen.prog s1 emitFaceFanStep .normal s2 ∧ P j s2))
    (hbrk : ∀ t, P 0 t → ∃ s1, ExS Gen.prog t emitFaceFanBody .brk s1 ∧ Q s1) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f_loop2 .normal s' ∧ Q s' := by
  obtain ⟨s', h, hq⟩ := loop_decreasing_or_brk_post (p := Gen.prog)
    (body := emitFaceFanBody) (step := emitFaceFanStep) (P := P) (Q := Q)
    hinv hstep hbrk
  refine ⟨s', ?_, hq⟩
  simpa [emitFaceFanBody, emitFaceFanStep, Gen.emit_face_f_loop2] using h

def emitFaceMetaBody : Stmt := match Gen.emit_face_f_loop3 with | .loop b _ => b | _ => .skip
def emitFaceMetaStep : Stmt := match Gen.emit_face_f_loop3 with | .loop _ s => s | _ => .skip

theorem emit_face_f_loop3_refines
    (s : State) (n : Nat) (P : Nat → State → Prop) (Q : State → Prop) (v : Val)
    (hinv : P n s)
    (hstep : ∀ j t, P (j+1) t →
      (∃ s1, ExS Gen.prog t emitFaceMetaBody (.ret (some v)) s1 ∧ Q s1) ∨
      (∃ s1 s2, ExS Gen.prog t emitFaceMetaBody .normal s1 ∧
        ExS Gen.prog s1 emitFaceMetaStep .normal s2 ∧ P j s2))
    (hbrk : ∀ t, P 0 t → ∃ s1, ExS Gen.prog t emitFaceMetaBody .brk s1 ∧ Q s1) :
    ∃ s', (ExS Gen.prog s Gen.emit_face_f_loop3 (.ret (some v)) s' ∨
            ExS Gen.prog s Gen.emit_face_f_loop3 .normal s') ∧ Q s' := by
  induction n generalizing s with
  | zero =>
      obtain ⟨s1, hb, hq⟩ := hbrk s hinv
      exact ⟨s1, Or.inr (ExS.loop_brk hb), hq⟩
  | succ n ih =>
      rcases (hstep n s hinv) with hb | ⟨s1, s2, hb, hs, hnext⟩
      · obtain ⟨sf, hf, hq⟩ := hb
        exact ⟨sf, Or.inl (by simpa [emitFaceMetaBody, Gen.emit_face_f_loop3] using (ExS.loop_ret hf)), hq⟩
      · obtain ⟨sf, hf, hq⟩ := ih s2 hnext
        exact ⟨sf,
          hf.imp
            (fun hr => by simpa [emitFaceMetaBody, emitFaceMetaStep, Gen.emit_face_f_loop3]
              using ExS.loop_next hb (Or.inl rfl) hs hr)
            (fun hn => by simpa [emitFaceMetaBody, emitFaceMetaStep, Gen.emit_face_f_loop3]
              using ExS.loop_next hb (Or.inl rfl) hs hn), hq⟩

end Obj.C.Proofs
