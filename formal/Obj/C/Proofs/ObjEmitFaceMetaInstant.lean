import Obj.C.Proofs.ObjEmitFaceFanLoop
import Obj.C.Proofs.ObjEmitFaceMetaIter
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def emitFaceMetaThen : Stmt := match Gen.emit_face_f_loop3 with
  | .loop (.ite _ a _) _ => a
  | _ => .skip

theorem emit_face_f_meta_iter_refines
    (s : State) (blk1029 : Block) (k ntri : Nat)
    (hm1029 : s.mem 1029 = some blk1029) (hl1029 : 4 ≤ blk1029.length)
    (hro : s.ro = false)
    (l28 : s.locals 28 = some (.int u32 k)) (l13 : s.locals 13 = some (.int u32 ntri))
    (hk : k < ntri) (hk32 : k < 4294967296) (hntri32 : ntri < 4294967296)
    (happ1 : ∃ s1, ExS Gen.prog s
      (.store (Ty.int ⟨32, false⟩) (.const (.ptr 1029 0)) (.cast ⟨32, false⟩ (.const (.int IntTy.i32 3))))
      .normal s1 ∧
      ExS Gen.prog s1 (.call (some 30) Gen.fid_tobj_vec_append
        [.field (.var 0) 528, .const (.ptr 1029 0),
         .cast ⟨64, false⟩ (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
      .normal s1 ∧ s1.locals 30 = some (.int ⟨8, false⟩ 1) ∧ s1.locals 28 = s.locals 28 ∧ s1.locals 13 = s.locals 13)
    (happ2 : ∀ st : State, ∃ s2, ExS Gen.prog st (.call (some 31) Gen.fid_tobj_vec_append
        [.field (.var 0) 560, .field (.var 0) 1256,
         .cast ⟨64, false⟩ (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
      .normal s2 ∧ s2.locals 31 = some (.int ⟨8, false⟩ 1) ∧ s2.locals 28 = st.locals 28 ∧ s2.locals 13 = st.locals 13)
    (happ3 : ∀ st : State, ∃ s3, ExS Gen.prog st (.call (some 32) Gen.fid_tobj_vec_append
        [.field (.var 0) 592, .field (.var 0) 1260,
         .cast ⟨64, false⟩ (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
      .normal s3 ∧ s3.locals 32 = some (.int ⟨8, false⟩ 1) ∧ s3.locals 28 = st.locals 28 ∧ s3.locals 13 = st.locals 13) :
    ∃ s', ExS Gen.prog s emitFaceMetaBody .normal s' ∧ s'.locals 28 = s.locals 28 ∧ s'.locals 13 = s.locals 13 := by
  obtain ⟨s1, hstore, happ30, hl30, hp28a, hp13a⟩ := happ1
  have hnot30 : EvE Gen.prog s1 (.un .lnot IntTy.i32 (.var 30)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s1) (i := 30)
      (v := .int ⟨8, false⟩ 1) hl30) (by simp [evalUn, truthy])
  have hite30 : ExS Gen.prog s1
      (.ite (.un .lnot IntTy.i32 (.var 30))
        (.ret (some (.callW 21 [.var 0, .cast ⟨32, false⟩ (.const (.int IntTy.i32 2))]))) .skip)
      .normal s1 := ExS.ite hnot30 (bc := false) (by simp [truthy, boolVal]) ExS.skip
  obtain ⟨s2, happ31, hl31, hp28b, hp13b⟩ := happ2 s1
  have hnot31 : EvE Gen.prog s2 (.un .lnot IntTy.i32 (.var 31)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s2) (i := 31)
      (v := .int ⟨8, false⟩ 1) hl31) (by simp [evalUn, truthy])
  have hite31 : ExS Gen.prog s2
      (.ite (.un .lnot IntTy.i32 (.var 31))
        (.ret (some (.callW 21 [.var 0, .cast ⟨32, false⟩ (.const (.int IntTy.i32 2))]))) .skip)
      .normal s2 := ExS.ite hnot31 (bc := false) (by simp [truthy, boolVal]) ExS.skip
  obtain ⟨s3, happ32, hl32, hp28c, hp13c⟩ := happ3 s2
  have hnot32 : EvE Gen.prog s3 (.un .lnot IntTy.i32 (.var 32)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s3) (i := 32)
      (v := .int ⟨8, false⟩ 1) hl32) (by simp [evalUn, truthy])
  have hite32 : ExS Gen.prog s3
      (.ite (.un .lnot IntTy.i32 (.var 32))
        (.ret (some (.callW 21 [.var 0, .cast ⟨32, false⟩ (.const (.int IntTy.i32 2))]))) .skip)
      .normal s3 := ExS.ite hnot32 (bc := false) (by simp [truthy, boolVal]) ExS.skip
  have hthen : ExS Gen.prog s emitFaceMetaThen .normal s3 := by
    unfold emitFaceMetaThen
    exact ExS.seq hstore (ExS.seq happ30 (ExS.seq hite30
      (ExS.seq happ31 (ExS.seq hite31 (ExS.seq happ32 hite32)))))
  have hguard : EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 28) (.var 13)) (boolVal true) := by
    have hv := u32_lt_val k ntri hk32 hntri32
    exact EvE.bin (EvE.var l28) (EvE.var l13) (by simpa [hk] using hv)
  refine ⟨s3, ?_, ?_⟩
  · simpa [emitFaceMetaBody, Gen.emit_face_f_loop3, emitFaceMetaThen, Obj.C.Proofs.u32] using
      (ExS.ite hguard (bc := true) (by rfl) hthen)
  · constructor
    · simpa [hp28a, hp28b, hp28c]
    · simpa [hp13a, hp13b, hp13c]

end Obj.C.Proofs
