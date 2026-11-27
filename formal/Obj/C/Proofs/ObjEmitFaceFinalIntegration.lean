import Obj.C.Proofs.ObjEmitFaceFullDispatch
import Obj.C.Proofs.ObjEmitFaceTriBranchFull
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_full_refines
    (s : State) (b cb arity : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 1280 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (harity : 3 < arity) (haritylt : arity < 4294967296) (hcb : cb < 4294967295)
    (hro : s.ro = false)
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
    ∃ sF, ExS Gen.prog s Gen.emit_face_f.body
      (.ret (some (.int (⟨8, false⟩ : IntTy) 1))) sF := by
  exact emit_face_f_full_dispatch_refines s b cb arity bblk l0 l1 hm hblen
    htri hcorners harity haritylt hcb hro
    (fun s3 hl0 sr hl2 hl3 => emit_face_f_tri_branch_refines s3 b hl0 sr h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)

end Obj.C.Proofs
