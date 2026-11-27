import Obj.C.Proofs.ObjEmitFacePrefix2
import Obj.C.Proofs.ObjEmitFaceIndexAppend
open Obj.C Obj
namespace Obj.C.Proofs

/-! Extends the composed triangulated prefix with the index-vector append. -/
theorem emit_face_f_tri_prefix3_refines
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
    (hcb : cb < 4294967295) (hb : b < 4294967295) (hb1005 : b ≠ 1005) (ha : a < 4294967295) (hvi : vi < 4294967295)
    (hro : s.ro = false)
    (happend : ∀ (st : State), st.mem b = some bblk → st.ro = false →
      ∃ sf, ExS Gen.prog
        ⟨frameLocals Gen.tobj_vec_append.params
          [.ptr b 496, .ptr cb 0, .int ⟨64, false⟩ arity, .ptr a 0], st.mem, st.ro⟩
        Gen.tobj_vec_append.body (.ret (some (.int IntTy.u8 1))) sf) :
    ∃ sF, ExS Gen.prog s
      (.seq (.seq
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
      .normal sF ∧ sF.locals 4 = some (.int IntTy.u8 1) ∧ sF.ro = s.ro ∧
      sF.locals 0 = some (.ptr b 0) ∧ sF.locals 1 = some (.int ⟨64, false⟩ arity) := by
  obtain ⟨s2, hpre2, hloc2, hro2, hmem2⟩ := emit_face_f_tri_prefix2_refines
    s b cb arity count cap bblk l0 l1 hm hblen htri hcorners hcountCell hcapCell hlim h1005
    harity haritylt harity31 hcountlt hcaplt hcb hro
  have hl0_2 : s2.locals 0 = some (.ptr b 0) := by simpa [hloc2] using l0
  have hl1_2 : s2.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity) := by simpa [hloc2] using l1
  have hl2_2 : s2.locals 2 = some (.ptr cb 0) := by simpa [hloc2]
  have hm2b : s2.mem b = some bblk := by simpa [hmem2, Mem.upd, hb1005] using hm
  have happend2 : ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.tobj_vec_append.params
        [.ptr b 496, .ptr cb 0, .int ⟨64, false⟩ arity, .ptr a 0], s2.mem, s2.ro⟩
      Gen.tobj_vec_append.body (.ret (some (.int IntTy.u8 1))) sf :=
    happend s2 hm2b (by simpa [hro2] using hro)
  obtain ⟨s3, hcall, hloc4, hro4, hloc3eq⟩ := emit_face_f_index_append_call_refines
    s2 b cb vi a arity (VecModel.mk (.ptr vi 0) 0 0 0) bblk hl0_2 hl1_2 hl2_2
    halloc hdata (by simpa using hm2b) (by omega : 528 ≤ bblk.length) hb ha hvi happend2
  refine ⟨s3, ExS.seq hpre2 hcall, hloc4, by simpa [hro2] using hro4, ?_, ?_⟩
  · simpa [hloc3eq, hloc2] using l0
  · simpa [hloc3eq, hloc2] using l1

end Obj.C.Proofs
