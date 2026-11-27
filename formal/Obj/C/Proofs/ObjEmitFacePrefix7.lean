import Obj.C.Proofs.ObjEmitFacePrefix6
import Obj.C.Proofs.ObjEmitFacePolygonCall
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_tri_prefix7_refines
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
        st'.locals = st.locals.upd 8 (.int IntTy.u8 1) ∧ st'.ro = st.ro)
    (hpoly : ∀ (st : State), st.ro = false → ∃ stf, ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_polygon_f.params [.ptr 1023 0, .ptr 1024 0], st.mem, st.ro⟩
      Gen.tobj_tess_polygon_f.body (.ret (some (.int IntTy.u32 0))) stf) :
    ∃ sF, ExS Gen.prog s
      (.seq (.seq (.seq (.seq (.seq (.seq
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
        (.call none Gen.fid_tobj_tess_polygon_f [.const (.ptr 1023 0), .const (.ptr 1024 0)]))
      .normal sF := by
  let p6res := emit_face_f_tri_prefix6_refines
    s b cb vi a arity count cap bblk l0 l1 hm hblen htri hcorners halloc hdata
    hcountCell hcapCell hlim h1005 harity haritylt harity31 hcountlt hcaplt
    hcb hb hb1005 ha hvi hro happend hfvappend hmidappend hsgappend
  let s6 := Classical.choose p6res
  have hp6 := Classical.choose_spec p6res
  have hro6 : s6.ro = s.ro := hp6.2.2.2
  obtain ⟨sF, hcall⟩ := emit_face_f_polygon_call_refines s6 0 (hpoly s6 (hro6.trans hro))
  exact ⟨sF, ExS.seq hp6.1 hcall⟩

end Obj.C.Proofs
