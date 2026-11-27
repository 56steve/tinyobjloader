import Obj.C.Proofs.ObjEmitMetaAppend
import Obj.C.Proofs.ObjSmallHelpers
import Obj.C.Proofs.ObjAccessors
import Obj.Core.Mem
open Obj.C Obj
set_option maxHeartbeats 4000000
namespace Obj.C.Proofs

theorem emit_face_f_refines
    (s : State) (b cb vi fv mi sg a : Nat) (arity : Nat)
    (bblk cblk viblk fvblk miblk sgblk : Block)
    (vmidx vfv vmiv vsg : VecModel) (capidx : Nat)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64,false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 1280 ≤ bblk.length) (hro : s.ro = false)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 0)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hidxdata_v : vmidx.data = .ptr vi 0)
    (hidxdata : (bblk.drop 496).take 8 = encodeLE 8 (ptrPack (.ptr vi 0)))
    (hidxcount : (bblk.drop 504).take 8 = encodeLE 8 vmidx.count)
    (hidxcap : (bblk.drop 512).take 8 = encodeLE 8 vmidx.cap)
    (hidxelem : (bblk.drop 520).take 8 = encodeLE 8 vmidx.elem)
    (hcapidx : (bblk.drop 40).take 8 = encodeLE 8 capidx)
    (hfvdata_v : vfv.data = .ptr fv 0)
    (hfvdata : (bblk.drop 528).take 8 = encodeLE 8 (ptrPack (.ptr fv 0)))
    (hfvcount : (bblk.drop 536).take 8 = encodeLE 8 vfv.count)
    (hfvcap : (bblk.drop 544).take 8 = encodeLE 8 vfv.cap)
    (hfvelem : (bblk.drop 552).take 8 = encodeLE 8 vfv.elem)
    (hmiddata_v : vmiv.data = .ptr mi 0)
    (hmiddata : (bblk.drop 560).take 8 = encodeLE 8 (ptrPack (.ptr mi 0)))
    (hmidcount : (bblk.drop 568).take 8 = encodeLE 8 vmiv.count)
    (hmidcap : (bblk.drop 576).take 8 = encodeLE 8 vmiv.cap)
    (hmidelem : (bblk.drop 584).take 8 = encodeLE 8 vmiv.elem)
    (hsgdata_v : vsg.data = .ptr sg 0)
    (hsgdata : (bblk.drop 592).take 8 = encodeLE 8 (ptrPack (.ptr sg 0)))
    (hsgcount : (bblk.drop 600).take 8 = encodeLE 8 vsg.count)
    (hsgcap : (bblk.drop 608).take 8 = encodeLE 8 vsg.cap)
    (hsgelem : (bblk.drop 616).take 8 = encodeLE 8 vsg.elem)
    (hmvi : s.mem vi = some viblk) (hmfv : s.mem fv = some fvblk)
    (hmmi : s.mem mi = some miblk) (hmsg : s.mem sg = some sgblk)
    (hcblk : s.mem cb = some cblk)
    (haritylt : arity < 4294967296) (haritygt3 : 3 < arity) (harity32 : arity ≤ 2147483647)
    (hcntlt : vmidx.count < 4294967296) (hcaplt : vmidx.cap < 4294967296)
    (hcapidxlt : capidx < 18446744073709551616)
    (hlim : vmidx.count + arity ≤ capidx)
    (hsum : vmidx.count + arity ≤ SIZE_MAX) (hfit : vmidx.count + arity ≤ vmidx.cap)
    (hmul : arity * vmidx.elem ≤ SIZE_MAX)
    (helem64 : vmidx.elem < 18446744073709551616)
    (hcblen : arity * vmidx.elem ≤ cblk.length) (hcblkd : cblk.length < 4294967296)
    (hcb : cb < 4294967295) (ha : a < 4294967295) (hvi : vi < 4294967295)
    (hfvlt : fv < 4294967295) (hmilt : mi < 4294967295) (hsglt : sg < 4294967295)
    (hvidbl : viblk.length < 4294967296)
    (hcaplen : vmidx.cap * vmidx.elem ≤ viblk.length)
    (hdisj1 : b ≠ 1204) (hdisj2 : vi ≠ 1204) (hdisj3 : cb ≠ 1204)
    (hdisj4 : vi ≠ 1207) (hdisj5 : cb ≠ 1207) (hdisj6 : cb ≠ vi) (hdisj7 : b ≠ 1207)
    (hdisj8 : b ≠ vi) (hbmi : b ≠ mi) (hbsg : b ≠ sg)
    (hbfv : b ≠ fv) (hfvi : fv ≠ vi) (hfvc : fv ≠ cb) (hfv1005 : fv ≠ 1005)
    (hfmi : fv ≠ mi) (hmivi : mi ≠ vi) (hmicb : mi ≠ cb)
    (hsgvi : sg ≠ vi) (hsgmi : sg ≠ mi) (hsgcb : sg ≠ cb) (hsgfv : sg ≠ fv)
    (hmi1005 : mi ≠ 1005) (hsg1005 : sg ≠ 1005)
    (hb1005 : b ≠ 1005) (hvi1005 : vi ≠ 1005) (hcb1005 : cb ≠ 1005)
    (h1005 : s.mem 1005 = some (encodeLE 8 0 ++ List.replicate 8 0))
    (h1204 : s.mem 1204 = some (encodeLE 8 0 ++ List.replicate 8 0))
    (h1207 : s.mem 1207 = some (encodeLE 8 0 ++ List.replicate 8 0))
    (hfvcntlt : vfv.count < 4294967296) (hfvcaplt : vfv.cap < 4294967296)
    (hfelem64 : vfv.elem < 18446744073709551616) (hfvfit : vfv.count + 1 ≤ vfv.cap)
    (hfvcaplen : vfv.cap * vfv.elem ≤ fvblk.length) (hfvblen : fvblk.length < 4294967296)
    (hmcntlt : vmiv.count < 4294967296) (hmcaplt : vmiv.cap < 4294967296)
    (hmelem64 : vmiv.elem < 18446744073709551616) (hmfit : vmiv.count + 1 ≤ vmiv.cap)
    (hmcaplen : vmiv.cap * vmiv.elem ≤ miblk.length) (hmblen : miblk.length < 4294967296)
    (hscntlt : vsg.count < 4294967296) (hscaplt : vsg.cap < 4294967296)
    (hselem64 : vsg.elem < 18446744073709551616) (hsfit : vsg.count + 1 ≤ vsg.cap)
    (hscaplen : vsg.cap * vsg.elem ≤ sgblk.length) (hsblen : sgblk.length < 4294967296)
    (hdisj_fv1204 : fv ≠ 1204) (hdisj_mi1204 : mi ≠ 1204) (hdisj_sg1204 : sg ≠ 1204)
    (hdisj_fv1207 : fv ≠ 1207) (hdisj_mi1207 : mi ≠ 1207) (hdisj_sg1207 : sg ≠ 1207)
    (hfvelem12 : vfv.elem ≤ 12) (hmielem4 : vmiv.elem ≤ 4) (hsgelem4 : vsg.elem ≤ 4) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f.body (.ret (some (.int (⟨8,false⟩ : IntTy) 1))) s' := by
  let want : Nat := vmidx.count + arity
  have h720 : 720 ≤ bblk.length := by omega
  have h112 : 112 ≤ bblk.length := by omega
  have h504 : 504 ≤ bblk.length := by omega
  have h40 : 40 ≤ bblk.length := by omega
  have h496 : 496 ≤ bblk.length := by omega
  have h32 : 32 ≤ bblk.length := by omega
  have hbIdx : 504 + 8 ≤ bblk.length := by omega
  have hf720 : EvE Gen.prog s (.field (.field (.var 0) 720) 0) (.ptr b 720) := by
    exact EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 720)
      (EvE.field (p := Gen.prog) (s := s) (off := 720) (r := .ptr b 720) (EvE.var l0) (by simp [ptrAddN, hm, h720]))
      (by simp [ptrAddN, hm, h720])
  have hcornersE : EvE Gen.prog s (.load .ptr (.field (.field (.var 0) 720) 0)) (.ptr cb 0) := by
    apply EvE.load hf720
    have hc : Obj.Core.Cell bblk 720 8 (ptrPack (.ptr cb 0)) := ⟨by omega, hcorners, by simp [ptrPack]; omega⟩
    simpa [ptrUnpack_pack cb 0 (by omega)] using (Obj.Core.load_ptr_cell (m := s.mem) (b := b) (o := 720) (pv := .ptr cb 0) (blk := bblk) hm hc)
  let s2 : State := { s with locals := s.locals.upd 2 (.ptr cb 0) }
  have hset2 : ExS Gen.prog s (.set 2 (.load .ptr (.field (.field (.var 0) 720) 0))) .normal s2 := ExS.set hcornersE
  have htriE : EvE Gen.prog s2 (.cast (⟨32,true⟩ : IntTy) (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112))) (.int (⟨32,true⟩ : IntTy) 0) := by
    apply EvE.cast
    · apply EvE.load
      · exact EvE.field (p := Gen.prog) (s := s2) (off := 112) (r := .ptr b 112)
          (EvE.var (p := Gen.prog) (s := s2) (i := 0) (v := .ptr b 0) (by simp [s2, l0])) (by simp [s2, ptrAddN, hm, h112])
      · have hc : Obj.Core.Cell bblk 112 1 0 := ⟨by omega, htri, by simp⟩
        simpa [s2] using (Obj.Core.load_int_cell s2.mem b 112 0 (⟨8,false⟩ : IntTy) bblk hm hc)
    · simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  have hgt3 : EvE Gen.prog s2 (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1) (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3)))) (boolVal true) := by
    exact EvE.bin (EvE.var (p := Gen.prog) (s := s2) (i := 1) (v := .int (⟨64,false⟩ : IntTy) arity) (by simp [s2, l1]))
      (EvE.cast (p := Gen.prog) (s := s2) (t := (⟨64,false⟩ : IntTy)) (v := .int (⟨64,false⟩ : IntTy) 3)
        (EvE.const (.int (⟨32,false⟩ : IntTy) 3)) (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]))
      (by simpa [evalBin, haritygt3, u64, IntTy.u64] using (u64_gt_val arity 3))
  have hland : EvE Gen.prog s2
      (.land (.cast (⟨32,true⟩ : IntTy) (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112)))
        (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1) (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3))))) (boolVal false) :=
    EvE.land_false htriE (by simp [truthy, boolVal])
  have hcond3 : EvE Gen.prog s2
      (.cond (.land (.cast (⟨32,true⟩ : IntTy) (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112)))
          (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1) (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3)))))
        (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0))) (.int (⟨8,false⟩ : IntTy) 0) :=
    EvE.cond hland (bc := false) (by simp [truthy, boolVal]) (EvE.const (.int (⟨8,false⟩ : IntTy) 0))
  let s3 : State := { s2 with locals := s2.locals.upd 3 (.int (⟨8,false⟩ : IntTy) 0) }
  have hset3 : ExS Gen.prog s2
      (.set 3 (.cond (.land (.cast (⟨32,true⟩ : IntTy) (.load (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 112)))
          (.bin .gt (some (⟨64,false⟩ : IntTy)) (.var 1) (.cast (⟨64,false⟩ : IntTy) (.const (.int (⟨32,false⟩ : IntTy) 3)))))
        (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0)))) .normal s3 := ExS.set hcond3
  have hnot3 : EvE Gen.prog s3 (.un .lnot (⟨32,true⟩ : IntTy) (.var 3)) (boolVal true) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s3) (i := 3) (v := .int (⟨8,false⟩ : IntTy) 0) (by simp [s3, Locals.upd])) (by simp [evalUn, truthy])
  have hcntE : EvE Gen.prog s3 (.load (Ty.int (⟨64,false⟩ : IntTy)) (.field (.field (.var 0) 496) 8)) (.int (⟨64,false⟩ : IntTy) vmidx.count) := by
    apply EvE.load
    · exact EvE.field (p := Gen.prog) (s := s3) (off := 8) (r := .ptr b 504)
        (EvE.field (p := Gen.prog) (s := s3) (off := 496) (r := .ptr b 496)
          (EvE.var (p := Gen.prog) (s := s3) (i := 0) (v := .ptr b 0) (by simp [s3, s2, l0]))
          (by simp [s3, s2, ptrAddN, hm, h496, u64, IntTy.u64])) (by simp [s3, s2, ptrAddN, hm, h504, u64, IntTy.u64])
    · have hc : Obj.Core.Cell bblk 504 8 vmidx.count := ⟨by omega, hidxcount, by omega⟩
      simpa [s3, s2] using (Obj.Core.load_int_cell s3.mem b 504 vmidx.count (⟨64,false⟩ : IntTy) bblk hm hc)
  have hcapE : EvE Gen.prog s3 (.load (Ty.int (⟨64,false⟩ : IntTy)) (.field (.field (.var 0) 32) 8)) (.int (⟨64,false⟩ : IntTy) capidx) := by
    apply EvE.load
    · exact EvE.field (p := Gen.prog) (s := s3) (off := 8) (r := .ptr b 40)
        (EvE.field (p := Gen.prog) (s := s3) (off := 32) (r := .ptr b 32)
          (EvE.var (p := Gen.prog) (s := s3) (i := 0) (v := .ptr b 0) (by simp [s3, s2, l0]))
          (by simp [s3, s2, ptrAddN, hm, h32, h40, u64, IntTy.u64])) (by simp [s3, s2, ptrAddN, hm, h40, u64, IntTy.u64])
    · have hc : Obj.Core.Cell bblk 40 8 capidx := ⟨by omega, hcapidx, by omega⟩
      simpa [s3, s2] using (Obj.Core.load_int_cell s3.mem b 40 capidx (⟨64,false⟩ : IntTy) bblk hm hc)
  have hsumE : EvE Gen.prog s3 (.bin .add (some (⟨64,false⟩ : IntTy)) (.load (Ty.int (⟨64,false⟩ : IntTy)) (.field (.field (.var 0) 496) 8)) (.var 1)) (.int (⟨64,false⟩ : IntTy) want) :=
    EvE.bin hcntE (EvE.var (p := Gen.prog) (s := s3) (i := 1) (v := .int (⟨64,false⟩ : IntTy) arity) (by simp [s3, s2, l1])) (u64_add_val vmidx.count arity (by omega))
  have hlimE : EvE Gen.prog s3
      (.bin .gt (some (⟨64,false⟩ : IntTy)) (.bin .add (some (⟨64,false⟩ : IntTy)) (.load (Ty.int (⟨64,false⟩ : IntTy)) (.field (.field (.var 0) 496) 8)) (.var 1))
        (.load (Ty.int (⟨64,false⟩ : IntTy)) (.field (.field (.var 0) 32) 8))) (boolVal false) := by
    have hnotgt : ¬ want > capidx := by omega
    exact EvE.bin hsumE hcapE (by simpa [evalBin, hnotgt, u64, IntTy.u64] using (u64_gt_val want capidx))
  have hallocE : EvE Gen.prog s3 (.load .ptr (.field (.var 0) 0)) (.ptr a 0) := by
    apply EvE.load (EvE.field (p := Gen.prog) (s := s3) (off := 0) (r := .ptr b 0)
      (EvE.var (p := Gen.prog) (s := s3) (i := 0) (v := .ptr b 0) (by simp [s3, s2, l0])) (by simp [s3, s2, ptrAddN, hm]))
    have hc : Obj.Core.Cell bblk 0 8 (ptrPack (.ptr a 0)) := ⟨by omega, halloc, by simp [ptrPack]; omega⟩
    simpa [s3, s2, ptrUnpack_pack a 0 (by omega)] using (Obj.Core.load_ptr_cell (m := s3.mem) (b := b) (o := 0) (pv := .ptr a 0) (blk := bblk) hm hc)
  have hf496 : EvE Gen.prog s3 (.field (.var 0) 496) (.ptr b 496) :=
    EvE.field (p := Gen.prog) (s := s3) (off := 496) (r := .ptr b 496)
      (EvE.var (p := Gen.prog) (s := s3) (i := 0) (v := .ptr b 0) (by simp [s3, s2, l0])) (by simp [s3, s2, ptrAddN, hm, h496])
  obtain ⟨sApp1, hApp1, hHeader1, h1204A, h1207A, hFrame1⟩ := tobj_vec_append_nogrow_nonnull_at
      (s := ⟨frameLocals Gen.tobj_vec_append.params [.ptr b 496, .ptr cb 0, .int (⟨64,false⟩ : IntTy) arity, .ptr a 0], s3.mem, s3.ro⟩)
      (sb := cb) (soff := 0) (sblk := cblk) (blk1207 := encodeLE 8 0 ++ List.replicate 8 0)
      b 496 a vi 0 arity vmidx bblk viblk (encodeLE 8 0 ++ List.replicate 8 0)
      (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go, IntTy.u64, u64])
      (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go, IntTy.u64, u64])
      (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go, IntTy.u64, u64])
      (by simp [frameLocals, Gen.tobj_vec_append, List.idxOf?, List.findIdx?, List.findIdx?.go, IntTy.u64, u64])
      hm hidxcap hidxcount hidxelem (by simpa [hidxdata_v] using hidxdata) (by omega) hidxdata_v hvi (by omega)
      (by simpa [s3, s2] using hmvi) (by simpa [s3, s2] using hcblk) (by omega)
      (by simpa [s3, s2] using h1204) (by simp [h1204]) hsum hfit haritylt hcntlt hcaplt
      (by simpa [s3, s2] using h1207) (by simp [h1207]) hmul helem64 hvidbl (by simpa using hcaplen) (by simpa using hcblen)
      hdisj1 hdisj2 hdisj7 hdisj4 hdisj3 hdisj5 hdisj6 hdisj8 hro
  have hcall1 : ExS Gen.prog s3
      (.call (some 4) Gen.fid_tobj_vec_append [.field (.var 0) 496, .var 2, .var 1, .load .ptr (.field (.var 0) 0)])
      .normal ⟨s3.locals.upd 4 (.int (⟨8,false⟩ : IntTy) 1), sApp1.mem, s3.ro⟩ := by
    apply ExS.call_dst (p := Gen.prog) (s := s3) (f := Gen.fid_tobj_vec_append)
      (args := [.field (.var 0) 496, .var 2, .var 1, .load .ptr (.field (.var 0) 0)])
      (vs := [.ptr b 496, .ptr cb 0, .int (⟨64,false⟩ : IntTy) arity, .ptr a 0])
      (fn := Gen.tobj_vec_append) (v := .int (⟨8,false⟩ : IntTy) 1) (d := 4) (s' := sApp1)
    · exact EvArgs.cons hf496 (EvArgs.cons (EvE.var (p := Gen.prog) (s := s3) (i := 2) (v := .ptr cb 0) (by simp [s3, s2, Locals.upd]))
        (EvArgs.cons (EvE.var (p := Gen.prog) (s := s3) (i := 1) (v := .int (⟨64,false⟩ : IntTy) arity) (by simp [s3, s2, l1])) (EvArgs.cons hallocE EvArgs.nil)))
    · rfl
    · simp [Gen.tobj_vec_append]
    · simpa [s3, hro, IntTy.u64, IntTy.u8, u64] using hApp1
  let s4 : State := ⟨s3.locals.upd 4 (.int (⟨8,false⟩ : IntTy) 1), sApp1.mem, s3.ro⟩
  have hnot4 : EvE Gen.prog s4 (.un .lnot (⟨32,true⟩ : IntTy) (.var 4)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s4) (i := 4) (v := .int (⟨8,false⟩ : IntTy) 1) (by simp [s4, Locals.upd])) (by simp [evalUn, truthy])
  have hs3ro : s3.ro = false := by simp [s3, s2, hro]
  have hs4ro : s4.ro = false := by simp [s4, s3, s2, hro]
  have hs2i : EvE Gen.prog s4 (.callW Gen.fid_tobj_size_to_int [.var 1]) (.int (⟨32,true⟩ : IntTy) arity) := by
    have hI : ExS Gen.prog ⟨frameLocals Gen.tobj_size_to_int.params [.int (⟨64,false⟩ : IntTy) arity], s4.mem, false⟩
        Gen.tobj_size_to_int.body (.ret (some (.int (⟨32,true⟩ : IntTy) (if arity > 2147483647 then 2147483647 else arity))))
        ⟨frameLocals Gen.tobj_size_to_int.params [.int (⟨64,false⟩ : IntTy) arity], s4.mem, false⟩ := by
      simpa [show ¬ 2147483647 < arity by omega] using (tobj_size_to_int_refines s4.mem arity (by omega))
    exact EvE.callW (p := Gen.prog) (s := s4)
      (hargs := EvArgs.cons (EvE.var (p := Gen.prog) (s := s4) (i := 1) (v := .int (⟨64,false⟩ : IntTy) arity) (by simp [s4, s3, s2, l1])) EvArgs.nil)
      (hf := rfl) (hlen := by simp [Gen.tobj_size_to_int])
      (by simpa [s4, hro, hs3ro, hs4ro, show ¬ 2147483647 < arity by omega] using hI)
  have hcastI : EvE Gen.prog s4 (.cast (⟨32,false⟩ : IntTy) (.callW Gen.fid_tobj_size_to_int [.var 1])) (.int (⟨32,false⟩ : IntTy) arity) :=
    EvE.cast hs2i (by
      have hnot : ¬ 2147483648 ≤ arity := by omega
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, hnot, Nat.mod_eq_of_lt haritylt])
  have h1005s : s4.mem 1005 = some (encodeLE 8 0 ++ List.replicate 8 0) := by
    have hs3mem1005 : s3.mem 1005 = some (encodeLE 8 0 ++ List.replicate 8 0) := by simpa [s3, s2] using h1005
    rw [show s4.mem 1005 = sApp1.mem 1005 by simp [s4], hFrame1 1005 (Ne.symm hb1005) (by omega) (by omega) (Ne.symm hvi1005) (Ne.symm hcb1005)]
    exact hs3mem1005
  let s5 : State := ⟨s4.locals, s4.mem.upd 1005 (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 4 arity)), s4.ro⟩
  have hstore1005 : ExS Gen.prog s4 (.store (Ty.int (⟨32,false⟩ : IntTy)) (.const (.ptr 1005 0)) (.cast (⟨32,false⟩ : IntTy) (.callW Gen.fid_tobj_size_to_int [.var 1]))) .normal s5 := by
    apply ExS.store (EvE.const (.ptr 1005 0)) hcastI hro
    rw [Obj.Core.store_int_cell _ 1005 0 arity (⟨32,false⟩ : IntTy) _ h1005s (by simp [IntTy.bytes])]
    simp [s5, splice, IntTy.bytes]
  let B1 : Block := splice bblk 504 (encodeLE 8 want)
  have hB1len : B1.length = bblk.length := by
    change (splice bblk 504 (encodeLE 8 want)).length = bblk.length
    exact Obj.C.splice_length bblk 504 (encodeLE 8 want) hbIdx
  have hb5 : s5.mem b = some B1 := by
    rw [show s5.mem b = s4.mem b by simp [s5, hb1005], show s4.mem b = sApp1.mem b by simp [s4]]
    simpa [B1] using hHeader1
  have halloc5 : (B1.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)) := by
    simpa [B1] using (Obj.C.read_prefix bblk 504 (encodeLE 8 want) hbIdx 0 8 (by omega)).trans halloc
  have hcell5 (j : Nat) (v : Nat) (hj : 512 ≤ j) (hcell : (bblk.drop j).take 8 = encodeLE 8 v) : (B1.drop j).take 8 = encodeLE 8 v := by
    simpa [B1] using (Obj.C.read_suffix bblk 504 (encodeLE 8 want) hbIdx j 8 (by simpa using hj)).trans hcell
  have hfvdata5 : (B1.drop 528).take 8 = encodeLE 8 (ptrPack vfv.data) := by simpa [hfvdata_v] using hcell5 528 _ (by omega) hfvdata
  have hfvcount5 : (B1.drop 536).take 8 = encodeLE 8 vfv.count := hcell5 536 _ (by omega) hfvcount
  have hfvcap5 : (B1.drop 544).take 8 = encodeLE 8 vfv.cap := hcell5 544 _ (by omega) hfvcap
  have hfvelem5 : (B1.drop 552).take 8 = encodeLE 8 vfv.elem := hcell5 552 _ (by omega) hfvelem
  have h1204_5 : s5.mem 1204 = some (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 want)) := by simpa [s5, s4, Ne.symm hdisj1] using h1204A
  have h1207_5 : s5.mem 1207 = some (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 (arity * vmidx.elem))) := by simpa [s5, s4, Ne.symm hdisj7] using h1207A
  have hl0_5 : s5.locals 0 = some (.ptr b 0) := by simp [s5, s4, s3, s2, l0]
  obtain ⟨s6, hCallFv, hPostFv, h1204Fv, h1207Fv, hRoFv, hLocalsFullFv, hLocalsFv, hLoc6Fv, hFrameFv⟩ := emit_meta_append
    (st := s5) (b := b) (a := a) (vd := fv) (vo := 528) (vm := vfv) (bblk := B1) (vblk := fvblk)
    (sblk := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 4 arity))
    (blk1204 := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 want))
    (blk1207 := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 (arity * vmidx.elem)))
    (srcE := (.const (.ptr 1005 0) : Expr)) (srcV := (.ptr 1005 0 : Val)) (sb := 1005) (soff := 0) (dlocal := 6) (hdlocal := by omega)
    ha hfvlt hl0_5 hb5 halloc5 hfvdata_v hfvdata5 hfvcount5 hfvcap5 hfvelem5 (by rw [hB1len]; omega)
    (by rw [show s5.mem fv = s4.mem fv by simp [s5, hfv1005], show s4.mem fv = sApp1.mem fv by simp [s4], hFrame1 fv (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa [s3, s2] using hmfv)
    (EvE.const (.ptr 1005 0)) rfl (by simp [s5]) hfvcntlt hfvcaplt hfvfit hfelem64 hfvblen (by simpa using hfvcaplen)
    (by omega) (by simpa [splice] using (show vfv.elem ≤ 16 by omega)) hdisj1 hdisj_fv1204 (by omega)
    (by omega) hdisj_fv1207 (by omega) hfv1005 hbfv
    h1204_5 (by simp [splice]) h1207_5 (by simp [splice]) (by simp [s5, s4, s3, s2, hro])
  let B2 : Block := splice B1 536 (encodeLE 8 (vfv.count + 1))
  have hB2len : B2.length = B1.length := by
    change (splice B1 536 (encodeLE 8 (vfv.count + 1))).length = B1.length
    exact Obj.C.splice_length B1 536 (encodeLE 8 (vfv.count + 1)) (by rw [hB1len]; simp [encodeLE_length]; omega)
  have hb6 : s6.mem b = some B2 := by simpa using hPostFv
  have hcell6 (j : Nat) (v : Nat) (hj : 544 ≤ j) (hcell : (B1.drop j).take 8 = encodeLE 8 v) : (B2.drop j).take 8 = encodeLE 8 v := by
    simpa [B2] using (Obj.C.read_suffix B1 536 (encodeLE 8 (vfv.count + 1)) (by rw [hB1len]; simp [encodeLE_length]; omega) j 8 (by simpa using hj)).trans hcell
  have hmiddata6 : (B2.drop 560).take 8 = encodeLE 8 (ptrPack vmiv.data) := by simpa [hmiddata_v] using hcell6 560 _ (by omega) (hcell5 560 _ (by omega) hmiddata)
  have hmidcount6 : (B2.drop 568).take 8 = encodeLE 8 vmiv.count := hcell6 568 _ (by omega) (hcell5 568 _ (by omega) hmidcount)
  have hmidcap6 : (B2.drop 576).take 8 = encodeLE 8 vmiv.cap := hcell6 576 _ (by omega) (hcell5 576 _ (by omega) hmidcap)
  have hmidelem6 : (B2.drop 584).take 8 = encodeLE 8 vmiv.elem := hcell6 584 _ (by omega) (hcell5 584 _ (by omega) hmidelem)
  have halloc6 : (B2.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)) := by
    simpa [B2] using (Obj.C.read_prefix B1 536 (encodeLE 8 (vfv.count + 1)) (by rw [hB1len]; simp [encodeLE_length]; omega) 0 8 (by omega)).trans halloc5
  have hl0_6 : s6.locals 0 = some (.ptr b 0) := by rw [hLocalsFv]; exact hl0_5
  obtain ⟨s7, hCallMid, hPostMid, h1204Mid, h1207Mid, hRoMid, hLocalsFullMid, hLocalsMid, hLoc7Mid, hFrameMid⟩ := emit_meta_append
    (st := s6) (b := b) (a := a) (vd := mi) (vo := 560) (vm := vmiv) (bblk := B2) (vblk := miblk) (sblk := B2)
    (blk1204 := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 (vfv.count + 1)))
    (blk1207 := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 vfv.elem))
    (srcE := (.field (.var 0) 1256 : Expr)) (srcV := (.ptr b 1256 : Val)) (sb := b) (soff := 1256) (dlocal := 7) (hdlocal := by omega)
    ha hmilt hl0_6 hb6 halloc6 hmiddata_v hmiddata6 hmidcount6 hmidcap6 hmidelem6 (by rw [hB2len, hB1len]; omega)
    (by rw [hFrameFv mi (Ne.symm hbmi) hdisj_mi1204 hdisj_mi1207 (Ne.symm hfmi) hmi1005]; rw [show s5.mem mi = s4.mem mi by simp [s5, hmi1005]]; rw [show s4.mem mi = sApp1.mem mi by simp [s4]]; rw [hFrame1 mi (Ne.symm hbmi) hdisj_mi1204 hdisj_mi1207 hmivi hmicb]; simpa [s3, s2] using hmmi)
    (EvE.field (p := Gen.prog) (s := s6) (off := 1256) (r := .ptr b 1256) (EvE.var (p := Gen.prog) (s := s6) (i := 0) (v := .ptr b 0) hl0_6) (by simp [ptrAddN, hb6]; rw [hB2len, hB1len]; omega))
    rfl hb6 hmcntlt hmcaplt hmfit hmelem64 hmblen (by simpa using hmcaplen)
    (by omega : 1256 < 4294967296) (by rw [hB2len, hB1len]; omega) hdisj1 hdisj_mi1204 (by omega)
    (by omega) hdisj_mi1207 (by omega) (Ne.symm hbmi) hbmi
    h1204Fv (by simp [splice, encodeLE_length]) h1207Fv (by simp [splice, encodeLE_length]) (by rw [hRoFv]; exact hs4ro)
  let B3 : Block := splice B2 568 (encodeLE 8 (vmiv.count + 1))
  have hB3len : B3.length = B2.length := by
    change (splice B2 568 (encodeLE 8 (vmiv.count + 1))).length = B2.length
    exact Obj.C.splice_length B2 568 (encodeLE 8 (vmiv.count + 1)) (by rw [hB2len, hB1len]; simp [encodeLE_length]; omega)
  have hb7 : s7.mem b = some B3 := by simpa using hPostMid
  have hcell7 (j : Nat) (v : Nat) (hj : 576 ≤ j) (hcell : (B2.drop j).take 8 = encodeLE 8 v) : (B3.drop j).take 8 = encodeLE 8 v := by
    simpa [B3] using (Obj.C.read_suffix B2 568 (encodeLE 8 (vmiv.count + 1)) (by rw [hB2len, hB1len]; simp [encodeLE_length]; omega) j 8 (by simpa using hj)).trans hcell
  have hsgdata7 : (B3.drop 592).take 8 = encodeLE 8 (ptrPack vsg.data) := by simpa [hsgdata_v] using hcell7 592 _ (by omega) (hcell6 592 _ (by omega) (hcell5 592 _ (by omega) hsgdata))
  have hsgcount7 : (B3.drop 600).take 8 = encodeLE 8 vsg.count := hcell7 600 _ (by omega) (hcell6 600 _ (by omega) (hcell5 600 _ (by omega) hsgcount))
  have hsgcap7 : (B3.drop 608).take 8 = encodeLE 8 vsg.cap := hcell7 608 _ (by omega) (hcell6 608 _ (by omega) (hcell5 608 _ (by omega) hsgcap))
  have hsgelem7 : (B3.drop 616).take 8 = encodeLE 8 vsg.elem := hcell7 616 _ (by omega) (hcell6 616 _ (by omega) (hcell5 616 _ (by omega) hsgelem))
  have halloc7 : (B3.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)) := by
    simpa [B3] using (Obj.C.read_prefix B2 568 (encodeLE 8 (vmiv.count + 1)) (by rw [hB2len, hB1len]; simp [encodeLE_length]; omega) 0 8 (by omega)).trans halloc6
  have hl0_7 : s7.locals 0 = some (.ptr b 0) := by rw [hLocalsMid]; exact hl0_6
  obtain ⟨s8, hCallSg, hPostSg, h1204Sg, h1207Sg, hRoSg, hLocalsFullSg, hLocalsSg, hLoc8Sg, hFrameSg⟩ := emit_meta_append
    (st := s7) (b := b) (a := a) (vd := sg) (vo := 592) (vm := vsg) (bblk := B3) (vblk := sgblk) (sblk := B3)
    (blk1204 := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 (vmiv.count + 1)))
    (blk1207 := splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 8 vmiv.elem))
    (srcE := (.field (.var 0) 1260 : Expr)) (srcV := (.ptr b 1260 : Val)) (sb := b) (soff := 1260) (dlocal := 8) (hdlocal := by omega)
    ha hsglt hl0_7 hb7 halloc7 hsgdata_v hsgdata7 hsgcount7 hsgcap7 hsgelem7 (by rw [hB3len, hB2len, hB1len]; omega)
    (by rw [hFrameMid sg (Ne.symm hbsg) hdisj_sg1204 hdisj_sg1207 hsgmi (Ne.symm hbsg)]; rw [hFrameFv sg (Ne.symm hbsg) hdisj_sg1204 hdisj_sg1207 hsgfv hsg1005]; rw [show s5.mem sg = s4.mem sg by simp [s5, hsg1005]]; rw [show s4.mem sg = sApp1.mem sg by simp [s4]]; rw [hFrame1 sg (Ne.symm hbsg) hdisj_sg1204 hdisj_sg1207 hsgvi hsgcb]; simpa [s3, s2] using hmsg)
    (EvE.field (p := Gen.prog) (s := s7) (off := 1260) (r := .ptr b 1260) (EvE.var (p := Gen.prog) (s := s7) (i := 0) (v := .ptr b 0) hl0_7) (by simp [ptrAddN, hb7]; rw [hB3len, hB2len, hB1len]; omega))
    rfl hb7 hscntlt hscaplt hsfit hselem64 hsblen (by simpa using hscaplen)
    (by omega : 1260 < 4294967296) (by rw [hB3len, hB2len, hB1len]; omega) hdisj1 hdisj_sg1204 (by omega)
    (by omega) hdisj_sg1207 (by omega) (Ne.symm hbsg) hbsg
    h1204Mid (by simp [splice, encodeLE_length]) h1207Mid (by simp [splice, encodeLE_length]) (by rw [hRoMid, hRoFv]; exact hs4ro)
  have hB3bb : B3.length = bblk.length := by rw [hB3len, hB2len, hB1len]
  let B4 : Block := splice B3 600 (encodeLE 8 (vsg.count + 1))
  have hB4len : B4.length = bblk.length := by
    change (splice B3 600 (encodeLE 8 (vsg.count + 1))).length = bblk.length
    exact (Obj.C.splice_length B3 600 (encodeLE 8 (vsg.count + 1)) (by rw [hB3bb]; simp [encodeLE_length]; omega)).trans hB3bb
  let sF : State := ⟨s8.locals, s8.mem.upd b (splice B4 488 (encodeLE 1 1)), s8.ro⟩
  have hl0_8 : s8.locals 0 = some (.ptr b 0) := by rw [hLocalsSg]; exact hl0_7
  have hb8 : s8.mem b = some B4 := by simpa [B4] using hPostSg
  have hro8 : s8.ro = false := by rw [hRoSg, hRoMid, hRoFv]; exact hs4ro
  have hnot6 : EvE Gen.prog s6 (.un .lnot (⟨32,true⟩ : IntTy) (.var 6)) (boolVal false) := EvE.un (EvE.var (p := Gen.prog) (s := s6) (i := 6) (v := .int (⟨8,false⟩ : IntTy) 1) hLoc6Fv) (by simp [evalUn, truthy])
  have hnot7 : EvE Gen.prog s7 (.un .lnot (⟨32,true⟩ : IntTy) (.var 7)) (boolVal false) := EvE.un (EvE.var (p := Gen.prog) (s := s7) (i := 7) (v := .int (⟨8,false⟩ : IntTy) 1) hLoc7Mid) (by simp [evalUn, truthy])
  have hnot8 : EvE Gen.prog s8 (.un .lnot (⟨32,true⟩ : IntTy) (.var 8)) (boolVal false) := EvE.un (EvE.var (p := Gen.prog) (s := s8) (i := 8) (v := .int (⟨8,false⟩ : IntTy) 1) hLoc8Sg) (by simp [evalUn, truthy])
  have hstore488 : ExS Gen.prog s8 (.store (Ty.int (⟨8,false⟩ : IntTy)) (.field (.var 0) 488) (.cond (.const (.int (⟨32,true⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0)))) .normal sF := by
    apply ExS.store
      (EvE.field (p := Gen.prog) (s := s8) (off := 488) (r := .ptr b 488) (EvE.var (p := Gen.prog) (s := s8) (i := 0) (v := .ptr b 0) hl0_8)
        (by simp [ptrAddN, hb8]; rw [hB4len]; omega))
      (EvE.cond (EvE.const (.int (⟨32,true⟩ : IntTy) 1)) (bc := true) (by simp [truthy]) (EvE.const (.int (⟨8,false⟩ : IntTy) 1))) hro8
    rw [Obj.Core.store_int_cell _ b 488 1 (⟨8,false⟩ : IntTy) _ hb8 (by simp [IntTy.bytes]; rw [hB4len]; omega)]
    rfl
  have hret : ExS Gen.prog sF (.ret (some (.cond (.const (.int (⟨32,true⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 1)) (.const (.int (⟨8,false⟩ : IntTy) 0))))) (.ret (some (.int (⟨8,false⟩ : IntTy) 1))) sF := by
    apply ExS.ret
    exact EvE.cond (EvE.const (.int (⟨32,true⟩ : IntTy) 1)) (bc := true) (by simp [truthy]) (EvE.const (.int (⟨8,false⟩ : IntTy) 1))
  let branch : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.var 1)) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8))) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip) (.seq (.call (some 4) 181 [(.field (.var 0) 496), (.var 2), (.var 1), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 4)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.store (.int ⟨32, false⟩) (.const (.ptr 1005 0)) (.cast ⟨32, false⟩ (.callW 2 [(.var 1)]))) (.seq (.call (some 6) 181 [(.field (.var 0) 528), (.const (.ptr 1005 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call (some 7) 181 [(.field (.var 0) 560), (.field (.var 0) 1256), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 7)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call (some 8) 181 [(.field (.var 0) 592), (.field (.var 0) 1260), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 8)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.store (.int ⟨8, false⟩) (.field (.var 0) 488) (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))) (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))))))))))))))
  have hBranch : ExS Gen.prog s3 branch (.ret (some (.int (⟨8,false⟩ : IntTy) 1))) sF := by
    dsimp [branch]
    apply ExS.seq
    · exact ExS.ite (vc := boolVal false) (bc := false) hlimE (by simp [truthy, boolVal]) ExS.skip
    · apply ExS.seq hcall1
      apply ExS.seq
      · exact ExS.ite (vc := boolVal false) (bc := false) hnot4 (by simp [truthy, boolVal]) ExS.skip
      · apply ExS.seq hstore1005
        apply ExS.seq hCallFv
        apply ExS.seq
        · exact ExS.ite (vc := boolVal false) (bc := false) hnot6 (by simp [truthy, boolVal]) ExS.skip
        · apply ExS.seq hCallMid
          apply ExS.seq
          · exact ExS.ite (vc := boolVal false) (bc := false) hnot7 (by simp [truthy, boolVal]) ExS.skip
          · apply ExS.seq hCallSg
            apply ExS.seq
            · exact ExS.ite (vc := boolVal false) (bc := false) hnot8 (by simp [truthy, boolVal]) ExS.skip
            · exact ExS.seq hstore488 hret
  refine ⟨sF, ?_⟩
  unfold Gen.emit_face_f
  dsimp only
  apply ExS.seq hset2
  apply ExS.seq hset3
  exact ExS.seq_ret (ExS.ite (p := Gen.prog) (s := s3)
    (c := .un .lnot (⟨32,true⟩ : IntTy) (.var 3)) (a := branch) (b := .skip)
    (vc := boolVal true) (bc := true) hnot3 (by rfl) hBranch)
end Obj.C.Proofs
