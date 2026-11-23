import Obj.C.Proofs.ObjAccessors
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_material_get_param_{f,d}` — the null short-circuit

`if (!m || !key) return NULL;` runs before any memory access, so the two null
cases are memory-free.  The binary-search body is still open. -/

def matNullGuard : Expr :=
  .lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.var 1))

theorem mat_lnot_ptr (s : State) (b o : Nat) (h : s.locals 0 = some (.ptr b o)) :
    EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.var 0)) (boolVal false) :=
  EvE.un (EvE.var h) (by simp [evalUn, truthy, boolVal])

theorem mat_lnot_null_var1 (s : State) (h : s.locals 1 = some .null) :
    EvE Gen.prog s (.un .lnot ⟨32, true⟩ (.var 1)) (boolVal true) :=
  EvE.un (EvE.var h) (by simp [evalUn, truthy, boolVal])

theorem mat_guard_m_null (s : State) (h : s.locals 0 = some .null) :
    EvE Gen.prog s matNullGuard (boolVal true) :=
  EvE.lor_true (va := boolVal true)
    (EvE.un (EvE.var h) (by simp [evalUn, truthy, boolVal])) (by rfl)

theorem mat_guard_key_null (s : State) (b o : Nat) (h0 : s.locals 0 = some (.ptr b o))
    (h1 : s.locals 1 = some .null) :
    EvE Gen.prog s matNullGuard (boolVal true) :=
  EvE.lor_false (va := boolVal false) (vb := boolVal true)
    (EvE.un (EvE.var h0) (by simp [evalUn, truthy, boolVal])) (by rfl)
    (EvE.un (EvE.var h1) (by simp [evalUn, truthy, boolVal])) (by rfl)

theorem mat_prefix_ret (s : State) (hg : EvE Gen.prog s matNullGuard (boolVal true)) :
    ExS Gen.prog s (.ite matNullGuard (.ret (some (.const .null))) .skip)
      (.ret (some .null)) s :=
  ExS.ite (p := Gen.prog) (s := s) hg (bc := true) (by rfl)
    (ExS.ret (EvE.const .null))

/-- **`tobj_material_get_param_f` with a null material** returns `NULL`. -/
theorem tobj_material_get_param_f_null_m (s : State) (h : s.locals 0 = some .null) :
    ExS Gen.prog s Gen.tobj_material_get_param_f.body (.ret (some .null)) s := by
  have hbody : Gen.tobj_material_get_param_f.body =
      .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
        (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
            (.set 3 (.load (.int ⟨64, false⟩) (.field (.var 0) 1160))))
          (.seq Gen.tobj_material_get_param_f_loop0 (.ret (some (.const .null))))) := rfl
  rw [hbody]
  exact ExS.seq_ret (mat_prefix_ret s (mat_guard_m_null s h))

/-- **`tobj_material_get_param_f` with a null key** returns `NULL`. -/
theorem tobj_material_get_param_f_null_key (s : State) (b o : Nat)
    (h0 : s.locals 0 = some (.ptr b o)) (h1 : s.locals 1 = some .null) :
    ExS Gen.prog s Gen.tobj_material_get_param_f.body (.ret (some .null)) s := by
  have hbody : Gen.tobj_material_get_param_f.body =
      .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
        (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
            (.set 3 (.load (.int ⟨64, false⟩) (.field (.var 0) 1160))))
          (.seq Gen.tobj_material_get_param_f_loop0 (.ret (some (.const .null))))) := rfl
  rw [hbody]
  exact ExS.seq_ret (mat_prefix_ret s (mat_guard_key_null s b o h0 h1))

/-- **`tobj_material_get_param_d` with a null material** returns `NULL`. -/
theorem tobj_material_get_param_d_null_m (s : State) (h : s.locals 0 = some .null) :
    ExS Gen.prog s Gen.tobj_material_get_param_d.body (.ret (some .null)) s := by
  have hbody : Gen.tobj_material_get_param_d.body =
      .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
        (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
            (.set 3 (.load (.int ⟨64, false⟩) (.field (.var 0) 1992))))
          (.seq Gen.tobj_material_get_param_d_loop0 (.ret (some (.const .null))))) := rfl
  rw [hbody]
  exact ExS.seq_ret (mat_prefix_ret s (mat_guard_m_null s h))

/-- **`tobj_material_get_param_d` with a null key** returns `NULL`. -/
theorem tobj_material_get_param_d_null_key (s : State) (b o : Nat)
    (h0 : s.locals 0 = some (.ptr b o)) (h1 : s.locals 1 = some .null) :
    ExS Gen.prog s Gen.tobj_material_get_param_d.body (.ret (some .null)) s := by
  have hbody : Gen.tobj_material_get_param_d.body =
      .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
        (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
            (.set 3 (.load (.int ⟨64, false⟩) (.field (.var 0) 1992))))
          (.seq Gen.tobj_material_get_param_d_loop0 (.ret (some (.const .null))))) := rfl
  rw [hbody]
  exact ExS.seq_ret (mat_prefix_ret s (mat_guard_key_null s b o h0 h1))

end Obj.C.Proofs
