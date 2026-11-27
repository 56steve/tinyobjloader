import Obj.C.Proofs.ObjEmitFacePrefix5
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_tri_prefix6_refines
    (s : State) (b cb vi a arity count cap : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 1280 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hdata : (bblk.drop 496).take 8 = encodeLE 8 (ptrPack (.ptr vi 0)))
    (hcountCell : (bblk.drop 504).take 8 = encodeLE 8 count)
    (hcapCell : (bblk.drop 40).take 8 = encodeLE 8 cap)
    (hlim : count + arity ≤ cap)
    (h1005 : s.mem 1005 = some (encodeLE 8 0 ++ List.replicate 8 0))
    (harity : 3 < arity) (haritylt : arity < 4294967296) (harity31 : arity ≤ 2147483647)
    (hcountlt : count < 18446744073709551616) (hcaplt : cap < 18446744073709551616)
    (hcb : cb < 4294967295) (hb : b < 4294967295) (hb1005 : b ≠ 1005)
    (ha : a < 4294967295) (hvi : vi < 4294967295) (hro : s.ro = false)
    (happend : ∀ (st : State), st.mem b = some bblk → st.ro = false →
      ∃ sf, ExS Gen.prog
        ⟨frameLocals Gen.tobj_vec_append.params
          [.ptr b 496, .ptr cb 0, .int ⟨64, false⟩ arity, .ptr a 0], st.mem, st.ro⟩
        Gen.tobj_vec_append.body (.ret (some (.int IntTy.u8 1))) sf)
    (hfvappend : ∀ (st : State), st.locals 0 = some (.ptr b 0) →
      st.locals 1 = some (.int ⟨64, false⟩ arity) → st.ro = false →
      ∃ st', ExS Gen.prog st
        (.call (some 6) Gen.fid_tobj_vec_append
          [.field (.var 0) 528, .const (.ptr 1005 0),
           .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
        .normal st' ∧ st'.locals 6 = some (.int IntTy.u8 1) ∧
        st'.locals = st.locals.upd 6 (.int IntTy.u8 1) ∧ st'.ro = st.ro)
    (hmidappend : ∀ (st : State), st.locals 0 = some (.ptr b 0) →
      st.locals 1 = some (.int ⟨64, false⟩ arity) → st.ro = false →
      ∃ st', ExS Gen.prog st
        (.call (some 7) Gen.fid_tobj_vec_append
          [.field (.var 0) 560, .field (.var 0) 1256,
           .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
        .normal st' ∧ st'.locals 7 = some (.int IntTy.u8 1) ∧
        st'.locals = st.locals.upd 7 (.int IntTy.u8 1) ∧ st'.ro = st.ro)
    (hsgappend : ∀ (st : State), st.locals 0 = some (.ptr b 0) →
      st.locals 1 = some (.int ⟨64, false⟩ arity) → st.ro = false →
      ∃ st', ExS Gen.prog st
        (.call (some 8) Gen.fid_tobj_vec_append
          [.field (.var 0) 592, .field (.var 0) 1260,
           .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
        .normal st' ∧ st'.locals 8 = some (.int IntTy.u8 1) ∧
        st'.locals = st.locals.upd 8 (.int IntTy.u8 1) ∧ st'.ro = st.ro) :
    ∃ sF, ExS Gen.prog s
      (.seq (.seq (.seq (.seq (.seq
        (.seq (.set 2 (.load .ptr (.field (.field (.var 0) 720) 0)))
          (.set 3 (.cond (.land (.cast (⟨32, true⟩ : IntTy)
              (.load (Ty.int (⟨8, false⟩ : IntTy)) (.field (.var 0) 112)))
            (.bin .gt (some (⟨64, false⟩ : IntTy)) (.var 1)
              (.cast (⟨64, false⟩ : IntTy) (.const (.int (⟨32, false⟩ : IntTy) 3)))))
            (.const (.int (⟨8, false⟩ : IntTy) 1)) (.const (.int (⟨8, false⟩ : IntTy) 0)))))
        (.seq
          (.ite (.bin .gt (some ⟨64, false⟩)
            (.bin .add (some ⟨64, false⟩)
              (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.var 1))
            (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8)))
            (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip)
          (.store (Ty.int ⟨32, false⟩) (.const (.ptr 1005 0))
            (.cast ⟨32, false⟩ (.callW Gen.fid_tobj_size_to_int [.var 1])))))
        (.call (some 4) Gen.fid_tobj_vec_append
          [.field (.var 0) 496, .var 2, .var 1, .load .ptr (.field (.var 0) 0)]))
        (.ite (.un .lnot ⟨32, true⟩ (.var 4))
          (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip))
        (.seq
          (.call (some 6) Gen.fid_tobj_vec_append
            [.field (.var 0) 528, .const (.ptr 1005 0),
             .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
          (.ite (.un .lnot ⟨32, true⟩ (.var 6))
            (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip)))
        (.seq (.seq
          (.call (some 7) Gen.fid_tobj_vec_append
            [.field (.var 0) 560, .field (.var 0) 1256,
             .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
          (.ite (.un .lnot ⟨32, true⟩ (.var 7))
            (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip)) (.seq
          (.call (some 8) Gen.fid_tobj_vec_append
            [.field (.var 0) 592, .field (.var 0) 1260,
             .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
          (.ite (.un .lnot ⟨32, true⟩ (.var 8))
            (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip))))
      .normal sF ∧ sF.locals 0 = some (.ptr b 0) ∧
      sF.locals 1 = some (.int ⟨64, false⟩ arity) ∧ sF.ro = s.ro := by
  let p5res := emit_face_f_tri_prefix5_refines
    s b cb vi a arity count cap bblk l0 l1 hm hblen htri hcorners halloc hdata
    hcountCell hcapCell hlim h1005 harity haritylt harity31 hcountlt hcaplt
    hcb hb hb1005 ha hvi hro happend hfvappend
  let s5 := Classical.choose p5res
  have hp5 := Classical.choose_spec p5res
  have hl0_5 : s5.locals 0 = some (.ptr b 0) := hp5.2.1
  have hl1_5 : s5.locals 1 = some (.int ⟨64, false⟩ arity) := hp5.2.2.1
  have hro5 : s5.ro = s.ro := hp5.2.2.2
  let hm7 := hmidappend s5 hl0_5 hl1_5 (hro5.trans hro)
  let s7 := Classical.choose hm7
  have hp7 := Classical.choose_spec hm7
  have hcall7 : ExS Gen.prog s5
      (.call (some 7) Gen.fid_tobj_vec_append
        [.field (.var 0) 560, .field (.var 0) 1256,
         .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
      .normal s7 := hp7.1
  have hl7 : s7.locals 7 = some (.int IntTy.u8 1) := hp7.2.1
  have hloc7eq : s7.locals = s5.locals.upd 7 (.int IntTy.u8 1) := hp7.2.2.1
  have hro7 : s7.ro = s5.ro := hp7.2.2.2
  have hl0_7 : s7.locals 0 = some (.ptr b 0) := by simpa [hloc7eq] using hl0_5
  have hl1_7 : s7.locals 1 = some (.int ⟨64, false⟩ arity) := by simpa [hloc7eq] using hl1_5
  have hnot7 : EvE Gen.prog s7 (.un .lnot ⟨32, true⟩ (.var 7)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s7) (i := 7) (v := .int IntTy.u8 1) hl7)
      (by simp [evalUn, truthy])
  let hs8 := hsgappend s7 hl0_7 hl1_7 (hro7.trans (hro5.trans hro))
  let s8 := Classical.choose hs8
  have hp8 := Classical.choose_spec hs8
  have hcall8 : ExS Gen.prog s7
      (.call (some 8) Gen.fid_tobj_vec_append
        [.field (.var 0) 592, .field (.var 0) 1260,
         .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
      .normal s8 := hp8.1
  have hl8 : s8.locals 8 = some (.int IntTy.u8 1) := hp8.2.1
  have hnot8 : EvE Gen.prog s8 (.un .lnot ⟨32, true⟩ (.var 8)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s8) (i := 8) (v := .int IntTy.u8 1) hl8)
      (by simp [evalUn, truthy])
  have hmidEx : ExS Gen.prog s5
      (.seq
        (.call (some 7) Gen.fid_tobj_vec_append
          [.field (.var 0) 560, .field (.var 0) 1256,
           .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
        (.ite (.un .lnot ⟨32, true⟩ (.var 7))
          (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip))
      .normal s7 := ExS.seq hcall7 (ExS.ite hnot7 (bc := false) (by simp [truthy, boolVal]) ExS.skip)
  have hsgEx : ExS Gen.prog s7
      (.seq
        (.call (some 8) Gen.fid_tobj_vec_append
          [.field (.var 0) 592, .field (.var 0) 1260,
           .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
        (.ite (.un .lnot ⟨32, true⟩ (.var 8))
          (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip))
      .normal s8 := ExS.seq hcall8 (ExS.ite hnot8 (bc := false) (by simp [truthy, boolVal]) ExS.skip)
  refine ⟨s8, ExS.seq hp5.1 (ExS.seq hmidEx hsgEx), ?_, ?_, ?_⟩
  · rw [hp8.2.2.1, hp7.2.2.1]
    simpa using hl0_5
  · rw [hp8.2.2.1, hp7.2.2.1]
    simpa using hl1_5
  · rw [hp8.2.2.2, hp7.2.2.2]
    exact hro5

end Obj.C.Proofs
