import Obj.C.Proofs.ObjSmallHelpers
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The scratch `arity` store shared by both `emit_face_f` branches: the
    writing call to `tobj_size_to_int` followed by a `u32` store into scratch
    cell 1005. -/
theorem emit_face_f_scratch_arity_store
    (s : State) (arity : Nat)
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ arity))
    (h1005 : s.mem 1005 = some (encodeLE 8 0 ++ List.replicate 8 0))
    (hro : s.ro = false) (haritylt : arity < 4294967296)
    (harity31 : arity ≤ 2147483647) :
    ∃ s', ExS Gen.prog s
      (.store (Ty.int ⟨32, false⟩) (.const (.ptr 1005 0))
        (.cast ⟨32, false⟩ (.callW Gen.fid_tobj_size_to_int [.var 1])))
      .normal s' ∧
      s'.mem 1005 = some (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 4 arity)) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro ∧
      s'.mem = s.mem.upd 1005 (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 4 arity)) := by
  have hs2i : EvE Gen.prog s (.callW Gen.fid_tobj_size_to_int [.var 1])
      (.int ⟨32, true⟩ arity) := by
    have hI : ExS Gen.prog
        ⟨frameLocals Gen.tobj_size_to_int.params [.int ⟨64, false⟩ arity], s.mem, false⟩
        Gen.tobj_size_to_int.body
        (.ret (some (.int ⟨32, true⟩ (if arity > 2147483647 then 2147483647 else arity))))
        ⟨frameLocals Gen.tobj_size_to_int.params [.int ⟨64, false⟩ arity], s.mem, false⟩ := by
      simpa [show ¬ 2147483647 < arity by omega] using
        (tobj_size_to_int_refines s.mem arity (by omega))
    exact EvE.callW (p := Gen.prog) (s := s)
      (hargs := EvArgs.cons (EvE.var (p := Gen.prog) (s := s) (i := 1)
        (v := .int ⟨64, false⟩ arity) l1) EvArgs.nil)
      (hf := rfl) (hlen := by simp [Gen.tobj_size_to_int])
      (by simpa [hro, show ¬ 2147483647 < arity by omega] using hI)
  have hcastI : EvE Gen.prog s
      (.cast ⟨32, false⟩ (.callW Gen.fid_tobj_size_to_int [.var 1]))
      (.int ⟨32, false⟩ arity) :=
    EvE.cast hs2i (by
      have hnot : ¬ 2147483648 ≤ arity := by omega
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, hnot,
        Nat.mod_eq_of_lt haritylt])
  let s' : State := ⟨s.locals, s.mem.upd 1005
    (splice (encodeLE 8 0 ++ List.replicate 8 0) 0 (encodeLE 4 arity)), s.ro⟩
  have hstore : ExS Gen.prog s
      (.store (Ty.int ⟨32, false⟩) (.const (.ptr 1005 0))
        (.cast ⟨32, false⟩ (.callW Gen.fid_tobj_size_to_int [.var 1]))) .normal s' := by
    apply ExS.store (EvE.const (.ptr 1005 0)) hcastI hro
    rw [Obj.Core.store_int_cell _ 1005 0 arity (⟨32, false⟩ : IntTy) _ h1005 (by simp [IntTy.bytes])]
    rfl
  exact ⟨s', hstore, by simp [s'], rfl, rfl, rfl⟩

end Obj.C.Proofs
