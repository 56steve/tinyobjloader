import Obj.C.Proofs.ObjEmitMetaAppend
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `m_fv` append in `emit_face_f`: source is the scratch cell 1005, which
    holds the arity written by `emit_face_f_scratch_arity_store`. -/
theorem emit_face_f_fv_append_refines
    (st : State) (b a fv : Nat) (vo : Nat) (vm : VecModel)
    (bblk vblk blk1005 blk1204 blk1207 : Block)
    (ha : a < 4294967295) (hvd : fv < 4294967295)
    (l0 : st.locals 0 = some (.ptr b 0))
    (hstb : st.mem b = some bblk)
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hdataPtr : vm.data = .ptr fv 0)
    (hdataCell : (bblk.drop vo).take 8 = encodeLE 8 (ptrPack vm.data))
    (hcountCell : (bblk.drop (vo + 8)).take 8 = encodeLE 8 vm.count)
    (hcapCell : (bblk.drop (vo + 16)).take 8 = encodeLE 8 vm.cap)
    (helemCell : (bblk.drop (vo + 24)).take 8 = encodeLE 8 vm.elem)
    (hvvlen : vo + 32 ≤ bblk.length)
    (hvmem : st.mem fv = some vblk)
    (hsrcmem : st.mem 1005 = some blk1005)
    (hcnt32 : vm.count < 4294967296) (hcap32 : vm.cap < 4294967296)
    (hfit : vm.count + 1 ≤ vm.cap)
    (helem64 : vm.elem < 18446744073709551616)
    (hvblen : vblk.length < 4294967296)
    (hcaplen : vm.cap * vm.elem ≤ vblk.length)
    (hsrclen : vm.elem ≤ blk1005.length)
    (hfv1005 : fv ≠ 1005) (hb1204 : b ≠ 1204) (hfv1204 : fv ≠ 1204)
    (hb1207 : b ≠ 1207) (hfv1207 : fv ≠ 1207) (hb_fv : b ≠ fv)
    (h1204 : st.mem 1204 = some blk1204) (hl1204 : 8 ≤ blk1204.length)
    (h1207 : st.mem 1207 = some blk1207) (hl1207 : 8 ≤ blk1207.length)
    (hro : st.ro = false) :
    ∃ st', ExS Gen.prog st
      (.call (some 6) Gen.fid_tobj_vec_append
        [.field (.var 0) vo, .const (.ptr 1005 0),
         .cast IntTy.u64 (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
      .normal st' ∧ st'.locals 6 = some (.int IntTy.u8 1) ∧
      st'.locals = st.locals.upd 6 (.int IntTy.u8 1) ∧ st'.ro = st.ro := by
  obtain ⟨st', hcall, _, _, _, hro', hlocFull, _, hloc, _⟩ := emit_meta_append
    st b a fv vo vm bblk vblk blk1005 blk1204 blk1207
    (.const (.ptr 1005 0)) (.ptr 1005 0) 1005 0 6 (by omega)
    ha hvd l0 hstb halloc hdataPtr hdataCell hcountCell hcapCell helemCell hvvlen hvmem
    (EvE.const (.ptr 1005 0)) rfl hsrcmem hcnt32 hcap32 hfit helem64 hvblen hcaplen
    (by omega) (by simpa using hsrclen) hb1204 hfv1204 (by omega) hb1207 hfv1207 (by omega) hfv1005 hb_fv
    h1204 hl1204 h1207 hl1207 hro
  refine ⟨st', hcall, hloc, ?_, ?_⟩
  · exact hlocFull
  · exact hro' 

end Obj.C.Proofs
