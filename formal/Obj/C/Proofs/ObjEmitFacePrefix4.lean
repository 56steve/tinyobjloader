import Obj.C.Proofs.ObjEmitFacePrefix3
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_tri_prefix4_refines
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
        Gen.tobj_vec_append.body (.ret (some (.int IntTy.u8 1))) sf) :
    ∃ sF, ExS Gen.prog s
      (.seq (.seq (.seq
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
      .normal sF ∧ sF.locals 0 = some (.ptr b 0) ∧
      sF.locals 1 = some (.int ⟨64, false⟩ arity) ∧ sF.ro = s.ro := by
  let p3res := emit_face_f_tri_prefix3_refines
    s b cb vi a arity count cap bblk l0 l1 hm hblen htri hcorners halloc hdata
    hcountCell hcapCell hlim h1005 harity haritylt harity31 hcountlt hcaplt
    hcb hb hb1005 ha hvi hro happend
  let s3 := Classical.choose p3res
  have hp3 := Classical.choose_spec p3res
  have hl4 : s3.locals 4 = some (.int IntTy.u8 1) := hp3.2.1
  have hnot4 : EvE Gen.prog s3 (.un .lnot ⟨32, true⟩ (.var 4)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s3) (i := 4) (v := .int IntTy.u8 1) hl4)
      (by simp [evalUn, truthy])
  refine ⟨s3, ExS.seq hp3.1 (ExS.ite hnot4 (bc := false) (by simp [truthy, boolVal]) ExS.skip),
    hp3.2.2.2.1, hp3.2.2.2.2, hp3.2.2.1⟩

end Obj.C.Proofs
