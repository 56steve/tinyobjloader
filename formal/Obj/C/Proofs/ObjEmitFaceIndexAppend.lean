import Obj.C.Proofs.ObjVecAppendNoGrowNonnullAt
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `tobj_vec_append` call at the head of the triangulated branch, which
    appends the face's corners to the index vector. -/
theorem emit_face_f_index_append_call_refines
    (s : State) (b cb vi a arity : Nat) (vm : VecModel) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ arity))
    (l2 : s.locals 2 = some (.ptr cb 0))
    (halloc : (bblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr a 0)))
    (hdata : (bblk.drop 496).take 8 = encodeLE 8 (ptrPack (.ptr vi 0)))
    (hm : s.mem b = some bblk) (hblen : 528 ≤ bblk.length)
    (hb : b < 4294967295) (ha : a < 4294967295) (hvi : vi < 4294967295)
    (hbody : ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.tobj_vec_append.params
        [.ptr b 496, .ptr cb 0, .int ⟨64, false⟩ arity, .ptr a 0], s.mem, s.ro⟩
      Gen.tobj_vec_append.body (.ret (some (.int IntTy.u8 1))) sf) :
    ∃ sf, ExS Gen.prog s
      (.call (some 4) Gen.fid_tobj_vec_append
        [.field (.var 0) 496, .var 2, .var 1, .load .ptr (.field (.var 0) 0)])
      .normal sf ∧ sf.locals 4 = some (.int IntTy.u8 1) ∧ sf.ro = s.ro ∧
      sf.locals = s.locals.upd 4 (.int IntTy.u8 1) := by
  have hf496 : EvE Gen.prog s (.field (.var 0) 496) (.ptr b 496) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 496) (r := .ptr b 496) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hf0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr b 0) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 0) (EvE.var l0)
    simp [ptrAddN, hm]
  have hloadA : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr a 0) := by
    apply EvE.load hf0
    have hc : Obj.Core.Cell bblk 0 8 (ptrPack (.ptr a 0)) := ⟨by omega, halloc, by simp [ptrPack]; omega⟩
    simpa [Obj.Core.ptrUnpack_pack a 0 (by omega)] using
      (Obj.Core.load_ptr_cell s.mem b 0 (.ptr a 0) bblk hm hc)
  obtain ⟨sf, hsf⟩ := hbody
  let s' : State := ⟨s.locals.upd 4 (.int IntTy.u8 1), sf.mem, s.ro⟩
  have hcall : ExS Gen.prog s
      (.call (some 4) Gen.fid_tobj_vec_append
        [.field (.var 0) 496, .var 2, .var 1, .load .ptr (.field (.var 0) 0)])
      .normal s' := by
    apply ExS.call_dst (p := Gen.prog) (s := s) (f := Gen.fid_tobj_vec_append)
      (args := [.field (.var 0) 496, .var 2, .var 1, .load .ptr (.field (.var 0) 0)])
      (vs := [.ptr b 496, .ptr cb 0, .int ⟨64, false⟩ arity, .ptr a 0])
      (fn := Gen.tobj_vec_append) (v := .int IntTy.u8 1) (d := 4) (s' := sf)
    · exact EvArgs.cons hf496 (EvArgs.cons (EvE.var l2)
        (EvArgs.cons (EvE.var l1) (EvArgs.cons hloadA EvArgs.nil)))
    · rfl
    · simp [Gen.tobj_vec_append]
    · change ExS Gen.prog
        ⟨frameLocals Gen.tobj_vec_append.params
          [.ptr b 496, .ptr cb 0, .int ⟨64, false⟩ arity, .ptr a 0], s.mem, s.ro⟩
        Gen.tobj_vec_append.body (.ret (some (.int IntTy.u8 1))) sf
      simpa [s'] using hsf
  exact ⟨s', hcall, by simp [s'], rfl, rfl⟩

end Obj.C.Proofs
