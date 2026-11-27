import Obj.C.Proofs.ObjVecAppendNoGrowNonnullAt
import Obj.C.Proofs.ObjSmallHelpers
import Obj.Core.Mem
/-!
# A one-element append through a builder-block field

Specialisation of `tobj_vec_append_nogrow_nonnull_at` used by the metadata
appends in `emit_face_f`.
-/
namespace Obj.C.Proofs
open Obj.C Obj

theorem emit_meta_append
    (st : State) (b a vd : Nat) (vo : Nat) (vm : VecModel) (bblk vblk sblk blk1204 blk1207 : Block)
    (srcE : Expr) (srcV : Val) (sb soff : Nat) (dlocal : Nat) (hdlocal : dlocal ≠ 0)
    (ha : a < 4294967295) (hvd : vd < 4294967295)
    (l0 : st.locals 0 = some (.ptr b 0))
    (hstb : st.mem b = some bblk)
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hdataPtr : vm.data = .ptr vd 0)
    (hdataCell : (bblk.drop vo).take 8 = encodeLE 8 (ptrPack vm.data))
    (hcountCell : (bblk.drop (vo + 8)).take 8 = encodeLE 8 vm.count)
    (hcapCell : (bblk.drop (vo + 16)).take 8 = encodeLE 8 vm.cap)
    (helemCell : (bblk.drop (vo + 24)).take 8 = encodeLE 8 vm.elem)
    (hvvlen : vo + 32 ≤ bblk.length)
    (hvmem : st.mem vd = some vblk)
    (hsrcE : EvE Gen.prog st srcE srcV)
    (hsrcV : srcV = .ptr sb soff)
    (hsrcmem : st.mem sb = some sblk)
    (hcnt32 : vm.count < 4294967296) (hcap32 : vm.cap < 4294967296)
    (hfit : vm.count + 1 ≤ vm.cap)
    (helem64 : vm.elem < 18446744073709551616)
    (hvblen : vblk.length < 4294967296)
    (hcaplen : vm.cap * vm.elem ≤ vblk.length)
    (hsoff : soff < 4294967296)
    (hsrclen : soff + vm.elem ≤ sblk.length)
    (hb1204 : b ≠ 1204) (hvd1204 : vd ≠ 1204) (hsb1204 : sb ≠ 1204)
    (hb1207 : b ≠ 1207) (hvd1207 : vd ≠ 1207) (hsb1207 : sb ≠ 1207)
    (hvd_sb : vd ≠ sb) (hb_vd : b ≠ vd)
    (h1204 : st.mem 1204 = some blk1204) (hl1204 : 8 ≤ blk1204.length)
    (h1207 : st.mem 1207 = some blk1207) (hl1207 : 8 ≤ blk1207.length)
    (hro : st.ro = false) :
    ∃ st', ExS Gen.prog st
      (.call (some dlocal) Gen.fid_tobj_vec_append
        [.field (.var 0) vo, srcE, .cast IntTy.u64 (.const (.int IntTy.i32 1)),
         .load .ptr (.field (.var 0) 0)]) .normal st' ∧
      st'.mem b = some (Obj.C.splice bblk (vo + 8) (encodeLE 8 (vm.count + 1))) ∧
      st'.mem 1204 = some (Obj.C.splice blk1204 0 (encodeLE 8 (vm.count + 1))) ∧
      st'.mem 1207 = some (Obj.C.splice blk1207 0 (encodeLE 8 vm.elem)) ∧
      st'.ro = st.ro ∧ st'.locals = st.locals.upd dlocal (.int IntTy.u8 1) ∧
      st'.locals 0 = st.locals 0 ∧
      st'.locals dlocal = some (.int IntTy.u8 1) ∧
      ∀ x, x ≠ b → x ≠ 1204 → x ≠ 1207 → x ≠ vd → x ≠ sb → st'.mem x = st.mem x := by
  have hfvo : EvE Gen.prog st (.field (.var 0) vo) (.ptr b vo) :=
    EvE.field (p := Gen.prog) (s := st) (off := vo) (r := .ptr b vo)
      (EvE.var l0) (by simp [ptrAddN, hstb]; omega)
  have hallocE : EvE Gen.prog st (.load .ptr (.field (.var 0) 0)) (.ptr a 0) := by
    apply EvE.load (EvE.field (p := Gen.prog) (s := st) (off := 0) (r := .ptr b 0)
      (EvE.var l0) (by simp [ptrAddN, hstb]))
    have hc : Obj.Core.Cell bblk 0 8 (ptrPack (.ptr a 0)) :=
      ⟨by omega, halloc, by simp [ptrPack]; omega⟩
    simpa [ptrUnpack_pack a 0 (by omega)] using
      (Obj.Core.load_ptr_cell (m := st.mem) (b := b) (o := 0) (pv := .ptr a 0) (blk := bblk) hstb hc)
  have hsumM : vm.count + 1 ≤ SIZE_MAX := by
    rw [SIZE_MAX]; omega
  have helem_le : vm.elem ≤ SIZE_MAX := by
    rw [SIZE_MAX]; omega
  have hmulM : 1 * vm.elem ≤ SIZE_MAX := by simpa using helem_le
  obtain ⟨st', hBody, hHeader, h1204post, h1207post, hFrame⟩ := tobj_vec_append_nogrow_nonnull_at
    (s := ⟨frameLocals Gen.tobj_vec_append.params
      [.ptr b vo, srcV, .int IntTy.u64 1, .ptr a 0], st.mem, st.ro⟩)
    (sb := sb) (soff := soff) (sblk := sblk)
    (blk1207 := blk1207)
    b vo a vd 0 1 vm bblk vblk blk1204
    (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go, hsrcV])
    (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go])
    (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go])
    hstb hcapCell hcountCell helemCell hdataCell hvvlen hdataPtr
    hvd (by omega) hvmem hsrcmem hsoff
    h1204 hl1204
    hsumM hfit (by omega) hcnt32 hcap32
    h1207 hl1207
    hmulM helem64 hvblen (by simpa using hcaplen) (by simpa using hsrclen)
    hb1204 hvd1204 hb1207 hvd1207 hsb1204 hsb1207 (Ne.symm hvd_sb) hb_vd hro
  let stF : State := { st with mem := st'.mem, locals := st.locals.upd dlocal (.int IntTy.u8 1) }
  refine ⟨stF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExS Gen.prog st
      (.call (some dlocal) Gen.fid_tobj_vec_append
        [.field (.var 0) vo, srcE, .cast IntTy.u64 (.const (.int IntTy.i32 1)),
         .load .ptr (.field (.var 0) 0)]) .normal
      { st with mem := st'.mem, locals := st.locals.upd dlocal (.int IntTy.u8 1) }
    apply ExS.call_dst (p := Gen.prog) (s := st) (f := Gen.fid_tobj_vec_append)
      (args := [.field (.var 0) vo, srcE, .cast IntTy.u64 (.const (.int IntTy.i32 1)),
        .load .ptr (.field (.var 0) 0)])
      (vs := [.ptr b vo, srcV, .int IntTy.u64 1, .ptr a 0])
      (fn := Gen.tobj_vec_append) (v := .int IntTy.u8 1) (d := dlocal) (s' := st')
    · apply EvArgs.cons hfvo
      apply EvArgs.cons hsrcE
      apply EvArgs.cons
        (EvE.cast (p := Gen.prog) (s := st) (t := IntTy.u64) (v := .int IntTy.u64 1)
          (EvE.const (.int IntTy.i32 1)) (by simp [evalCast, IntTy.u64, IntTy.i32,
            IntTy.wrap, IntTy.toInt, IntTy.modulus]))
      exact EvArgs.cons hallocE EvArgs.nil
    · rfl
    · simp [Gen.tobj_vec_append]
    · simpa [hro, IntTy.u64] using hBody
  · simpa [stF] using hHeader
  · simpa [stF] using h1204post
  · simpa [stF] using h1207post
  · rfl
  · rfl
  · change (st.locals.upd dlocal (.int IntTy.u8 1)) 0 = st.locals 0
    simp [Ne.symm hdlocal]
  · constructor
    · change (st.locals.upd dlocal (.int IntTy.u8 1)) dlocal = some (.int IntTy.u8 1)
      simp
    · intro x hxb hx1204 hx1207 hxvd hxsb
      simpa [stF] using hFrame x hxb hx1204 hx1207 hxvd hxsb

end Obj.C.Proofs
