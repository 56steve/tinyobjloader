import Obj.C.Gen
import Obj.C.Proofs.ObjEmitFaceFullDispatch
open Obj.C Obj
namespace Obj.C.Proofs
def emitFaceTriStep0 : Stmt := (.set 9 (.call 33 [(.var 0)]))
def emitFaceTriStep1 : Stmt := (.set 10 (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
def emitFaceTriStep2 : Stmt := (.seq (.set 11 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop0)
def emitFaceTriStep3 : Stmt := (.set 13 (.cast ⟨32, false⟩ (.bin .sub (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2))))))
def emitFaceTriStep4 : Stmt := (.store (.int ⟨64, false⟩) (.field (.field (.var 0) 784) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
def emitFaceTriStep5 : Stmt := (.call (some 14) 182 [(.field (.var 0) 784), (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))), (.load .ptr (.field (.var 0) 0))])
def emitFaceTriStep6 : Stmt := (.ite (.un .lnot ⟨32, true⟩ (.var 14)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip)
def emitFaceTriStep7 : Stmt := (.set 15 (.load .ptr (.field (.field (.var 0) 784) 0)))
def emitFaceTriStep8 : Stmt := (.ite (.var 10) (.seq (.store (.int ⟨64, false⟩) (.field (.field (.var 0) 752) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.call (some 16) 182 [(.field (.var 0) 752), (.bin .mul (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 16)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.set 17 (.load .ptr (.field (.field (.var 0) 752) 0))) (.seq (.set 18 (.load .ptr (.field (.field (.var 0) 120) 0))) (.seq (.seq (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop1) (.seq (.set 21 (.call 13 [(.cast ⟨32, false⟩ (.var 1))])) (.seq (.call (some 22) 182 [(.field (.var 0) 816), (.var 21), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 22)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call none 18 [(.const (.ptr 1023 0)), (.const (.int ⟨32, true⟩ 0)), (.const (.int ⟨64, false⟩ 8))]) (.seq (.store .ptr (.field (.const (.ptr 1023 0)) 0) (.var 17)) (.seq (.store (.int ⟨32, false⟩) (.field (.const (.ptr 1023 0)) 8) (.cast ⟨32, false⟩ (.var 1))) (.seq (.store .ptr (.field (.const (.ptr 1023 0)) 32) (.var 15)) (.seq (.store (.int ⟨32, false⟩) (.field (.const (.ptr 1023 0)) 40) (.bin .mul (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))) (.seq (.store .ptr (.field (.const (.ptr 1023 0)) 48) (.load .ptr (.field (.field (.var 0) 816) 0))) (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1023 0)) 56) (.var 21)) (.seq (.call none 177 [(.const (.ptr 1023 0)), (.const (.ptr 1024 0))]) (.seq (.set 13 (.load (.int ⟨32, false⟩) (.field (.const (.ptr 1024 0)) 8))) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.const (.ptr 1024 0)) 16))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (.call none 183 [(.var 0), (.const (.ptr 4096 58))]) .skip))))))))))))))))))) (.seq (.call none 183 [(.var 0), (.const (.ptr 4096 113))]) (.seq (.set 25 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop2)))
def emitFaceTriStep9 : Stmt := (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8))) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip)
def emitFaceTriStep10 : Stmt := (.ite (.bin .gt (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.call (some 27) 182 [(.field (.var 0) 496), (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 27)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call (some 26) 57 [(.var 2), (.var 15), (.var 13), (.load .ptr (.field (.field (.var 0) 496) 0)), (.field (.field (.var 0) 496) 8), (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 16))]) (.ite (.un .lnot ⟨32, true⟩ (.var 26)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip)))) .skip)
def emitFaceTriStep11 : Stmt := (.seq (.set 28 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop3)
def emitFaceTriStep12 : Stmt := (.store (.int ⟨8, false⟩) (.field (.var 0) 488) (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
def emitFaceTriStep13 : Stmt := (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))))

theorem emit_face_f_tri_branch_refines
    (s : State) (b : Nat) (l0 : s.locals 0 = some (.ptr b 0)) (hro : s.ro = false)
    (h0 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep0 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h1 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep1 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h2 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep2 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h3 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep3 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h4 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep4 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h5 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep5 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h6 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep6 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h7 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep7 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h8 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep8 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h9 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep9 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h10 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep10 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h11 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep11 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h12 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep12 .normal st' ∧
        st'.locals 0 = st.locals 0 ∧ st'.mem b = st.mem b ∧ st'.ro = st.ro)
    (h13 : ∀ st : State, st.locals 0 = some (.ptr b 0) → st.ro = false →
      ∃ st', ExS Gen.prog st emitFaceTriStep13 (.ret (some (.int (⟨8, false⟩ : IntTy) 1))) st') :
    ∃ sF, ExS Gen.prog s emitFaceTriBranchFull
      (.ret (some (.int (⟨8, false⟩ : IntTy) 1))) sF := by
  obtain ⟨st1, hEx0, hl0_1, hmem1, hro1⟩ := h0 s l0 hro
  have hrof1 : st1.ro = false := hro1.trans hro
  have hl01 : st1.locals 0 = some (.ptr b 0) := hl0_1.trans l0
  obtain ⟨st2, hEx1, hl0_2, hmem2, hro2⟩ := h1 st1 hl01 hrof1
  have hrof2 : st2.ro = false := hro2.trans hrof1
  have hl02 : st2.locals 0 = some (.ptr b 0) := hl0_2.trans hl01
  obtain ⟨st3, hEx2, hl0_3, hmem3, hro3⟩ := h2 st2 hl02 hrof2
  have hrof3 : st3.ro = false := hro3.trans hrof2
  have hl03 : st3.locals 0 = some (.ptr b 0) := hl0_3.trans hl02
  obtain ⟨st4, hEx3, hl0_4, hmem4, hro4⟩ := h3 st3 hl03 hrof3
  have hrof4 : st4.ro = false := hro4.trans hrof3
  have hl04 : st4.locals 0 = some (.ptr b 0) := hl0_4.trans hl03
  obtain ⟨st5, hEx4, hl0_5, hmem5, hro5⟩ := h4 st4 hl04 hrof4
  have hrof5 : st5.ro = false := hro5.trans hrof4
  have hl05 : st5.locals 0 = some (.ptr b 0) := hl0_5.trans hl04
  obtain ⟨st6, hEx5, hl0_6, hmem6, hro6⟩ := h5 st5 hl05 hrof5
  have hrof6 : st6.ro = false := hro6.trans hrof5
  have hl06 : st6.locals 0 = some (.ptr b 0) := hl0_6.trans hl05
  obtain ⟨st7, hEx6, hl0_7, hmem7, hro7⟩ := h6 st6 hl06 hrof6
  have hrof7 : st7.ro = false := hro7.trans hrof6
  have hl07 : st7.locals 0 = some (.ptr b 0) := hl0_7.trans hl06
  obtain ⟨st8, hEx7, hl0_8, hmem8, hro8⟩ := h7 st7 hl07 hrof7
  have hrof8 : st8.ro = false := hro8.trans hrof7
  have hl08 : st8.locals 0 = some (.ptr b 0) := hl0_8.trans hl07
  obtain ⟨st9, hEx8, hl0_9, hmem9, hro9⟩ := h8 st8 hl08 hrof8
  have hrof9 : st9.ro = false := hro9.trans hrof8
  have hl09 : st9.locals 0 = some (.ptr b 0) := hl0_9.trans hl08
  obtain ⟨st10, hEx9, hl0_10, hmem10, hro10⟩ := h9 st9 hl09 hrof9
  have hrof10 : st10.ro = false := hro10.trans hrof9
  have hl010 : st10.locals 0 = some (.ptr b 0) := hl0_10.trans hl09
  obtain ⟨st11, hEx10, hl0_11, hmem11, hro11⟩ := h10 st10 hl010 hrof10
  have hrof11 : st11.ro = false := hro11.trans hrof10
  have hl011 : st11.locals 0 = some (.ptr b 0) := hl0_11.trans hl010
  obtain ⟨st12, hEx11, hl0_12, hmem12, hro12⟩ := h11 st11 hl011 hrof11
  have hrof12 : st12.ro = false := hro12.trans hrof11
  have hl012 : st12.locals 0 = some (.ptr b 0) := hl0_12.trans hl011
  obtain ⟨st13, hEx12, hl0_13, hmem13, hro13⟩ := h12 st12 hl012 hrof12
  have hrof13 : st13.ro = false := hro13.trans hrof12
  have hl013 : st13.locals 0 = some (.ptr b 0) := hl0_13.trans hl012
  obtain ⟨st14, hEx13⟩ := h13 st13 hl013 hrof13
  refine ⟨st14, ?_⟩
  simpa [emitFaceTriBranchFull, emitFaceTriStep0, emitFaceTriStep1, emitFaceTriStep2, emitFaceTriStep3, emitFaceTriStep4, emitFaceTriStep5, emitFaceTriStep6, emitFaceTriStep7, emitFaceTriStep8, emitFaceTriStep9, emitFaceTriStep10, emitFaceTriStep11, emitFaceTriStep12, emitFaceTriStep13] using ExS.seq hEx0 (ExS.seq hEx1 (ExS.seq hEx2 (ExS.seq hEx3 (ExS.seq hEx4 (ExS.seq hEx5 (ExS.seq hEx6 (ExS.seq hEx7 (ExS.seq hEx8 (ExS.seq hEx9 (ExS.seq hEx10 (ExS.seq hEx11 (ExS.seq hEx12 (hEx13)))))))))))))

end Obj.C.Proofs
