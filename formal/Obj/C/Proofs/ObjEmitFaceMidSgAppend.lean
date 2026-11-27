import Obj.C.Proofs.ObjEmitMetaAppend
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `m_mid` and `m_sg` appends in `emit_face_f`: sources are the static
    scratch cells 1256 and 1260. -/
theorem emit_face_f_mid_append_refines
    (st : State) (b a mi : Nat) (vo : Nat) (vm : VecModel)
    (bblk vblk blk1256 blk1204 blk1207 : Block)
    (ha : a < 4294967295) (hvd : mi < 4294967295)
    (l0 : st.locals 0 = some (.ptr b 0))
    (hstb : st.mem b = some bblk) (hblen : 1260 ≤ bblk.length)
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hdataPtr : vm.data = .ptr mi 0)
    (hdataCell : (bblk.drop vo).take 8 = encodeLE 8 (ptrPack vm.data))
    (hcountCell : (bblk.drop (vo + 8)).take 8 = encodeLE 8 vm.count)
    (hcapCell : (bblk.drop (vo + 16)).take 8 = encodeLE 8 vm.cap)
    (helemCell : (bblk.drop (vo + 24)).take 8 = encodeLE 8 vm.elem)
    (hvvlen : vo + 32 ≤ bblk.length)
    (hvmem : st.mem mi = some vblk)
    (hsrclenB : 1256 + vm.elem ≤ bblk.length)
    (hcnt32 : vm.count < 4294967296) (hcap32 : vm.cap < 4294967296)
    (hfit : vm.count + 1 ≤ vm.cap)
    (helem64 : vm.elem < 18446744073709551616)
    (hvblen : vblk.length < 4294967296)
    (hcaplen : vm.cap * vm.elem ≤ vblk.length)
    (hsrclen : vm.elem ≤ blk1256.length)
    (hb1204 : b ≠ 1204) (hmi1204 : mi ≠ 1204)
    (hb1207 : b ≠ 1207) (hmi1207 : mi ≠ 1207) (hb_mi : b ≠ mi)
    (h1204 : st.mem 1204 = some blk1204) (hl1204 : 8 ≤ blk1204.length)
    (h1207 : st.mem 1207 = some blk1207) (hl1207 : 8 ≤ blk1207.length)
    (hro : st.ro = false) :
    ∃ st', ExS Gen.prog st
      (.call (some 7) Gen.fid_tobj_vec_append
        [.field (.var 0) vo, .field (.var 0) 1256,
         .cast IntTy.u64 (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
      .normal st' ∧ st'.locals 7 = some (.int IntTy.u8 1) ∧
      st'.locals = st.locals.upd 7 (.int IntTy.u8 1) ∧ st'.ro = st.ro := by
  have hsrcE : EvE Gen.prog st (.field (.var 0) 1256) (.ptr b 1256) := by
    apply EvE.field (p := Gen.prog) (s := st) (off := 1256) (r := .ptr b 1256) (EvE.var l0)
    simp [ptrAddN, hstb]
    omega
  obtain ⟨st', hcall, _, _, _, hro', hlocFull, _, hloc, _⟩ := emit_meta_append
    st b a mi vo vm bblk vblk bblk blk1204 blk1207
    (.field (.var 0) 1256) (.ptr b 1256) b 1256 7 (by omega)
    ha hvd l0 hstb halloc hdataPtr hdataCell hcountCell hcapCell helemCell hvvlen hvmem
    hsrcE rfl hstb hcnt32 hcap32 hfit helem64 hvblen hcaplen
    (by omega) hsrclenB hb1204 hmi1204 hb1204 hb1207 hmi1207 hb1207
    (Ne.symm hb_mi) hb_mi h1204 hl1204 h1207 hl1207 hro
  refine ⟨st', hcall, hloc, hlocFull, hro'⟩

theorem emit_face_f_sg_append_refines
    (st : State) (b a sg : Nat) (vo : Nat) (vm : VecModel)
    (bblk vblk blk1260 blk1204 blk1207 : Block)
    (ha : a < 4294967295) (hvd : sg < 4294967295)
    (l0 : st.locals 0 = some (.ptr b 0))
    (hstb : st.mem b = some bblk) (hblen : 1264 ≤ bblk.length)
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hdataPtr : vm.data = .ptr sg 0)
    (hdataCell : (bblk.drop vo).take 8 = encodeLE 8 (ptrPack vm.data))
    (hcountCell : (bblk.drop (vo + 8)).take 8 = encodeLE 8 vm.count)
    (hcapCell : (bblk.drop (vo + 16)).take 8 = encodeLE 8 vm.cap)
    (helemCell : (bblk.drop (vo + 24)).take 8 = encodeLE 8 vm.elem)
    (hvvlen : vo + 32 ≤ bblk.length)
    (hvmem : st.mem sg = some vblk)
    (hsrclenB : 1260 + vm.elem ≤ bblk.length)
    (hcnt32 : vm.count < 4294967296) (hcap32 : vm.cap < 4294967296)
    (hfit : vm.count + 1 ≤ vm.cap)
    (helem64 : vm.elem < 18446744073709551616)
    (hvblen : vblk.length < 4294967296)
    (hcaplen : vm.cap * vm.elem ≤ vblk.length)
    (hsrclen : vm.elem ≤ blk1260.length)
    (hb1204 : b ≠ 1204) (hsg1204 : sg ≠ 1204)
    (hb1207 : b ≠ 1207) (hsg1207 : sg ≠ 1207) (hb_sg : b ≠ sg)
    (h1204 : st.mem 1204 = some blk1204) (hl1204 : 8 ≤ blk1204.length)
    (h1207 : st.mem 1207 = some blk1207) (hl1207 : 8 ≤ blk1207.length)
    (hro : st.ro = false) :
    ∃ st', ExS Gen.prog st
      (.call (some 8) Gen.fid_tobj_vec_append
        [.field (.var 0) vo, .field (.var 0) 1260,
         .cast IntTy.u64 (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
      .normal st' ∧ st'.locals 8 = some (.int IntTy.u8 1) ∧
      st'.locals = st.locals.upd 8 (.int IntTy.u8 1) ∧ st'.ro = st.ro := by
  have hsrcE : EvE Gen.prog st (.field (.var 0) 1260) (.ptr b 1260) := by
    apply EvE.field (p := Gen.prog) (s := st) (off := 1260) (r := .ptr b 1260) (EvE.var l0)
    simp [ptrAddN, hstb]
    omega
  obtain ⟨st', hcall, _, _, _, hro', hlocFull, _, hloc, _⟩ := emit_meta_append
    st b a sg vo vm bblk vblk bblk blk1204 blk1207
    (.field (.var 0) 1260) (.ptr b 1260) b 1260 8 (by omega)
    ha hvd l0 hstb halloc hdataPtr hdataCell hcountCell hcapCell helemCell hvvlen hvmem
    hsrcE rfl hstb hcnt32 hcap32 hfit helem64 hvblen hcaplen
    (by omega) hsrclenB hb1204 hsg1204 hb1204 hb1207 hsg1207 hb1207
    (Ne.symm hb_sg) hb_sg h1204 hl1204 h1207 hl1207 hro
  refine ⟨st', hcall, hloc, hlocFull, hro'⟩

end Obj.C.Proofs
