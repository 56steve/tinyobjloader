import Obj.C.Proofs.ObjEmitFacePrefix4
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_tri_prefix5_refines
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
        st'.locals = st.locals.upd 6 (.int IntTy.u8 1) ∧ st'.ro = st.ro) :
    ∃ sF, ExS Gen.prog s
      (.seq (.seq (.seq (.seq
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
      .normal sF ∧ sF.locals 0 = some (.ptr b 0) ∧
      sF.locals 1 = some (.int ⟨64, false⟩ arity) ∧ sF.ro = s.ro := by
  let p4res := emit_face_f_tri_prefix4_refines
    s b cb vi a arity count cap bblk l0 l1 hm hblen htri hcorners halloc hdata
    hcountCell hcapCell hlim h1005 harity haritylt harity31 hcountlt hcaplt
    hcb hb hb1005 ha hvi hro happend
  let s4 := Classical.choose p4res
  have hp4 := Classical.choose_spec p4res
  have hl0_4 : s4.locals 0 = some (.ptr b 0) := hp4.2.1
  have hl1_4 : s4.locals 1 = some (.int ⟨64, false⟩ arity) := hp4.2.2.1
  let ha5 := hfvappend s4 hl0_4 hl1_4 (hp4.2.2.2.trans hro)
  let s5 := Classical.choose ha5
  have hp5 := Classical.choose_spec ha5
  have happ5 : ExS Gen.prog s4
      (.call (some 6) Gen.fid_tobj_vec_append
        [.field (.var 0) 528, .const (.ptr 1005 0),
         .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)), .load .ptr (.field (.var 0) 0)])
      .normal s5 := hp5.1
  have hl6 : s5.locals 6 = some (.int IntTy.u8 1) := hp5.2.1
  have hloc5eq : s5.locals = s4.locals.upd 6 (.int IntTy.u8 1) := hp5.2.2.1
  have hro5eq : s5.ro = s4.ro := hp5.2.2.2
  have hnot6 : EvE Gen.prog s5 (.un .lnot ⟨32, true⟩ (.var 6)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s5) (i := 6) (v := .int IntTy.u8 1) hl6)
      (by simp [evalUn, truthy])
  refine ⟨s5, ExS.seq hp4.1 (ExS.seq happ5
    (ExS.ite hnot6 (bc := false) (by simp [truthy, boolVal]) ExS.skip)), ?_, ?_, ?_⟩
  · simpa [hloc5eq] using hl0_4
  · simpa [hloc5eq] using hl1_4
  · rw [hro5eq, hp4.2.2.2, hro]

end Obj.C.Proofs
