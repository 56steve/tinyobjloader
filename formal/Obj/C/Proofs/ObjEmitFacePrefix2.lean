import Obj.C.Proofs.ObjEmitFacePrefix
import Obj.C.Proofs.ObjEmitFaceCapGuard
import Obj.C.Proofs.ObjEmitFaceScratchStore
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_tri_prefix2_refines
    (s : State) (b cb arity count cap : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 1280 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (hcountCell : (bblk.drop 504).take 8 = encodeLE 8 count)
    (hcapCell : (bblk.drop 40).take 8 = encodeLE 8 cap)
    (hlim : count + arity ≤ cap)
    (h1005 : s.mem 1005 = some (encodeLE 8 0 ++ List.replicate 8 0))
    (harity : 3 < arity) (haritylt : arity < 4294967296)
    (harity31 : arity ≤ 2147483647)
    (hcountlt : count < 18446744073709551616) (hcaplt : cap < 18446744073709551616)
    (hcb : cb < 4294967295) (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s
      (.seq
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
      .normal sF ∧
    sF.locals = (s.locals.upd 2 (.ptr cb 0)).upd 3 (.int (⟨8, false⟩ : IntTy) 1) ∧
    sF.ro = s.ro ∧
    sF.mem = s.mem.upd 1005 (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 4 arity)) := by
  let hpreRes := emit_face_f_prefix_refines
    s b cb arity bblk l0 l1 hm hblen htri hcorners harity haritylt hcb
  let s4 := Classical.choose hpreRes
  have hp := Classical.choose_spec hpreRes
  have hpre : ExS Gen.prog s
      (.seq (.set 2 (.load .ptr (.field (.field (.var 0) 720) 0)))
        (.set 3 (.cond (.land (.cast (⟨32, true⟩ : IntTy)
            (.load (Ty.int (⟨8, false⟩ : IntTy)) (.field (.var 0) 112)))
          (.bin .gt (some (⟨64, false⟩ : IntTy)) (.var 1)
            (.cast (⟨64, false⟩ : IntTy) (.const (.int (⟨32, false⟩ : IntTy) 3)))))
          (.const (.int (⟨8, false⟩ : IntTy) 1)) (.const (.int (⟨8, false⟩ : IntTy) 0)))))
      .normal s4 := hp.1
  have hl2 : s4.locals 2 = some (.ptr cb 0) := hp.2.1
  have hl3 : s4.locals 3 = some (.int (⟨8, false⟩ : IntTy) 1) := hp.2.2.1
  have hloc4 : s4.locals = (s.locals.upd 2 (.ptr cb 0)).upd 3 (.int (⟨8, false⟩ : IntTy) 1) := hp.2.2.2.1
  have hmem4 : s4.mem = s.mem := hp.2.2.2.2.1
  have hro4 : s4.ro = s.ro := hp.2.2.2.2.2
  have hcap : EvE Gen.prog s4
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.var 1))
        (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8)))
      (boolVal false) := by
    rcases emit_face_f_tri_cap_guard s4 b arity count cap bblk
      (by simpa [hloc4] using l0) (by simpa [hloc4] using l1)
      (by simpa [hmem4] using hm) (by omega : 544 ≤ bblk.length) hcountCell hcapCell
      hlim hcountlt hcaplt (by simpa [hro4] using hro) with ⟨sc, hcEx, hcEv⟩
    exact hcEv
  have hskip : ExS Gen.prog s4
      (.ite (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.var 1))
        (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8)))
        (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip)
      .normal s4 := ExS.ite hcap (bc := false) (by simp [truthy, boolVal]) ExS.skip
  obtain ⟨sF, hscratch, _, hlocF, hroF, hmemF⟩ := emit_face_f_scratch_arity_store
    s4 arity (by simpa [hloc4] using l1) (by simpa [hmem4] using h1005)
    (by simpa [hro4] using hro) haritylt harity31
  exact ⟨sF, ExS.seq hpre (ExS.seq hskip hscratch), by simpa [hloc4] using hlocF, by simpa [hro4] using hroF, by simpa [hmem4] using hmemF⟩

end Obj.C.Proofs
