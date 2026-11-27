import Obj.C.Proofs.ObjEmitFaceMetaInstant
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def emitFaceMetaStepOf : Stmt := match Gen.emit_face_f_loop3 with
  | .loop _ st => st
  | _ => .skip

/-! Per-iteration success condition for the triangulated metadata loop. -/
def MetaIterOK (s : State) : Prop :=
  ∃ blk1029, s.mem 1029 = some blk1029 ∧ 4 ≤ blk1029.length ∧ s.ro = false ∧
    (∃ s1, ExS Gen.prog s
      (.store (Ty.int ⟨32, false⟩) (.const (.ptr 1029 0))
        (.cast ⟨32, false⟩ (.const (.int IntTy.i32 3)))) .normal s1 ∧
      ExS Gen.prog s1 (.call (some 30) Gen.fid_tobj_vec_append
        [.field (.var 0) 528, .const (.ptr 1029 0),
         .cast ⟨64, false⟩ (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
        .normal s1 ∧ s1.locals 30 = some (.int ⟨8, false⟩ 1) ∧ s1.locals 28 = s.locals 28 ∧ s1.locals 13 = s.locals 13) ∧
    (∀ st : State, ∃ s2, ExS Gen.prog st (.call (some 31) Gen.fid_tobj_vec_append
        [.field (.var 0) 560, .field (.var 0) 1256,
         .cast ⟨64, false⟩ (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
        .normal s2 ∧ s2.locals 31 = some (.int ⟨8, false⟩ 1) ∧ s2.locals 28 = st.locals 28 ∧ s2.locals 13 = st.locals 13) ∧
    (∀ st : State, ∃ s3, ExS Gen.prog st (.call (some 32) Gen.fid_tobj_vec_append
        [.field (.var 0) 592, .field (.var 0) 1260,
         .cast ⟨64, false⟩ (.const (.int IntTy.i32 1)), .load .ptr (.field (.var 0) 0)])
        .normal s3 ∧ s3.locals 32 = some (.int ⟨8, false⟩ 1) ∧ s3.locals 28 = st.locals 28 ∧ s3.locals 13 = st.locals 13)

theorem emit_face_f_loop3_all_appends
    (s : State) (ntri k : Nat)
    (l28 : s.locals 28 = some (.int u32 k))
    (l13 : s.locals 13 = some (.int u32 ntri))
    (hk : k ≤ ntri) (hntri32 : ntri < 4294967296)
    (hOK : ∀ cur t, cur < ntri → t.locals 28 = some (.int u32 cur) → MetaIterOK t) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f_loop3 .normal s' ∧
      s'.locals 28 = some (.int u32 ntri) := by
  let P : Nat → State → Prop := fun j t =>
    j ≤ ntri - k ∧ t.locals 28 = some (.int u32 (ntri - j)) ∧
      t.locals 13 = some (.int u32 ntri)
  have hP : P (ntri - k) s := by
    refine ⟨by omega, ?_, l13⟩
    have hsub : ntri - (ntri - k) = k := Nat.sub_sub_self hk
    simpa [hsub] using l28
  have hstep : ∀ j t, P (j + 1) t → ∃ s1 s2,
      ExS Gen.prog t emitFaceMetaBody .normal s1 ∧
      ExS Gen.prog s1 emitFaceMetaStepOf .normal s2 ∧ P j s2 := by
    intro j t ht
    rcases ht with ⟨hle, hl28, hl13⟩
    let cur := ntri - (j + 1)
    have hcur : cur < ntri := by omega
    have hcur32 : cur < 4294967296 := by omega
    have hlcur : t.locals 28 = some (.int u32 cur) := by simpa [cur] using hl28
    obtain ⟨blk1029, hm1029, hl1029, hro, happ1, happ2, happ3⟩ := hOK cur t hcur hlcur
    obtain ⟨s1, hbody, hpres, hpres13⟩ := emit_face_f_meta_iter_refines t blk1029 cur ntri
      hm1029 hl1029 hro hlcur hl13 hcur hcur32 hntri32 happ1 happ2 happ3
    have hl28s1 : s1.locals 28 = some (.int u32 cur) := by simpa [hlcur] using hpres
    have hv28 : EvE Gen.prog s1 (.var 28) (.int u32 cur) := EvE.var hl28s1
    have hvcast : EvE Gen.prog s1 (.cast ⟨32, false⟩ (.var 28)) (.int ⟨32, false⟩ cur) := by
      apply EvE.cast hv28
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, Obj.C.Proofs.u32,
        Nat.mod_eq_of_lt (by omega : cur < 4294967296)]
    have hadd : EvE Gen.prog s1
        (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ (cur + 1)) :=
      EvE.bin hvcast (EvE.const _) (by simpa [Obj.C.Proofs.u32] using (u32_add_val cur 1 (by omega)))
    have haddc : EvE Gen.prog s1 (.cast ⟨32, false⟩
        (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 28))
          (.const (.int ⟨32, false⟩ 1)))) (.int u32 (cur + 1)) := by
      apply EvE.cast hadd
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, Obj.C.Proofs.u32,
        Nat.mod_eq_of_lt (by omega : cur + 1 < 4294967296)]
    let s2 : State := { s1 with locals := s1.locals.upd 28 (.int u32 (cur + 1)) }
    have hst : ExS Gen.prog s1 emitFaceMetaStepOf .normal s2 := by
      simpa [emitFaceMetaStepOf, Gen.emit_face_f_loop3] using (ExS.set haddc)
    refine ⟨s1, s2, hbody, hst, ?_⟩
    refine ⟨by omega, ?_, by simpa [s2, Locals.upd, hpres13] using hl13⟩
    simpa [s2, Locals.upd, cur] using (show cur + 1 = ntri - j by omega)
  have hexit : ∀ t, P 0 t → ∃ s1, ExS Gen.prog t emitFaceMetaBody .brk s1 ∧
      s1.locals 28 = some (.int u32 ntri) := by
    intro t ht
    rcases ht with ⟨_, hl28, hl13t⟩
    have hkfalse : EvE Gen.prog t (.bin .lt (some ⟨32, false⟩) (.var 28) (.var 13)) (boolVal false) := by
      have hv28e : EvE Gen.prog t (.var 28) (.int u32 ntri) := EvE.var (by simpa using hl28)
      have hv13e : EvE Gen.prog t (.var 13) (.int u32 ntri) := EvE.var hl13t
      exact EvE.bin hv28e hv13e
        (by simpa using (u32_lt_val ntri ntri hntri32 hntri32))
    refine ⟨t, ?_, by simpa using hl28⟩
    apply ExS.ite (vc := boolVal false) (bc := false) hkfalse (by simp [truthy, boolVal])
    exact ExS.brk
  obtain ⟨sf, hloop, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun t => t.locals 28 = some (.int u32 ntri))
    hP hstep (by intro t ht; exact hexit t ht)
  exact ⟨sf, by simpa [Gen.emit_face_f_loop3, emitFaceMetaBody, emitFaceMetaStepOf] using hloop, hq⟩

end Obj.C.Proofs
