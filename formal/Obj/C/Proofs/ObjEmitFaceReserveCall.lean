import Obj.C.Proofs.ObjEmitFaceCoreCapGuard
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `tobj_vec_reserve` call before the core copy in `emit_face_f`. -/
theorem emit_face_f_reserve_call_refines
    (s : State) (b a : Nat) (want : Nat) (v : Val) (blk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some blk) (hblen : 504 ≤ blk.length)
    (hallocE : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr a 0))
    (hbody : ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.tobj_vec_reserve.params [.ptr b 496, .int ⟨64, false⟩ want, .ptr a 0],
        s.mem, s.ro⟩
      Gen.tobj_vec_reserve.body (.ret (some v)) sf) :
    ∃ sf, ExS Gen.prog s
      (.call (some 27) Gen.fid_tobj_vec_reserve
        [.field (.var 0) 496, .const (.int ⟨64, false⟩ want), .load .ptr (.field (.var 0) 0)])
      .normal sf ∧ sf.locals 27 = some v := by
  obtain ⟨sf0, hb⟩ := hbody
  let sf : State := ⟨s.locals.upd 27 v, sf0.mem, s.ro⟩
  have hf496 : EvE Gen.prog s (.field (.var 0) 496) (.ptr b 496) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 496) (r := .ptr b 496) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hcall : ExS Gen.prog s
      (.call (some 27) Gen.fid_tobj_vec_reserve
        [.field (.var 0) 496, .const (.int ⟨64, false⟩ want), .load .ptr (.field (.var 0) 0)])
      .normal sf := by
    apply ExS.call_dst (p := Gen.prog) (s := s) (f := Gen.fid_tobj_vec_reserve)
      (args := [.field (.var 0) 496, .const (.int ⟨64, false⟩ want), .load .ptr (.field (.var 0) 0)])
      (vs := [.ptr b 496, .int ⟨64, false⟩ want, .ptr a 0])
      (fn := Gen.tobj_vec_reserve) (v := v) (d := 27) (s' := sf0)
    · exact EvArgs.cons hf496 (EvArgs.cons (EvE.const (.int ⟨64, false⟩ want))
        (EvArgs.cons hallocE EvArgs.nil))
    · rfl
    · simp [Gen.tobj_vec_reserve]
    · simpa [sf] using hb
  exact ⟨sf, hcall, by simp [sf]⟩

end Obj.C.Proofs
