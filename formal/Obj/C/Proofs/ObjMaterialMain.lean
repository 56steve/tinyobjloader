import Obj.C.Proofs.ObjMaterialLoop
import Obj.C.Proofs.ObjMaterialNull
namespace Obj.C.Proofs
open Obj.C Obj

theorem mget_refines (m : Mem) (sb kb ko ab ao cnt : Nat) (sblk ar : Block)
    (cmp : Nat → Int) (vb vo : Nat → Nat) (recKey recVal : Expr)
    (body loopStmt : Stmt) (offPtr offCnt : Nat)
    (hbody : body = .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
      (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
                  (.set 3 (.load (.int u64) (.field (.var 0) offCnt))))
            (.seq loopStmt (.ret (some (.const .null))))))
    (hloop : loopStmt = .loop (msLoopBody recKey recVal) .skip)
    (hm : m sb = some sblk)
    (hptr : (sblk.drop offPtr).take 8 = encodeLE 8 (ptrPack (.ptr ab ao)))
    (hptrLen : offPtr + 8 ≤ sblk.length)
    (hcntCell : (sblk.drop offCnt).take 8 = encodeLE 8 cnt)
    (hcntLen : offCnt + 8 ≤ sblk.length)
    (hab32 : ab < 4294967295) (hao32 : ao < 4294967296)
    (hlen : ao + 16 * cnt ≤ ar.length) (hab : m ab = some ar)
    (hcnt64 : cnt < 18446744073709551616)
    (hcmprange : ∀ mid, -2147483648 ≤ cmp mid ∧ cmp mid ≤ 2147483647)
    (hkey : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 1 = some (.ptr kb ko) → s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s (.call 11 [recKey, (.var 1)])
          (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp mid))))
    (hval : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s recVal (.ptr (vb mid) (vo mid)))
    (t : State) (hmem : t.mem = m) (hro : t.ro = false)
    (l0 : t.locals 0 = some (.ptr sb 0)) (l1 : t.locals 1 = some (.ptr kb ko)) :
    (∃ mid t', ExS Gen.prog t body (.ret (some (.ptr (vb mid) (vo mid)))) t' ∧
        t'.mem = m ∧ matSearch cmp vb vo 0 cnt = some (vb mid, vo mid))
    ∨ (∃ t', ExS Gen.prog t body (.ret (some .null)) t' ∧ t'.mem = m ∧
        matSearch cmp vb vo 0 cnt = none) := by
  have hl : EvE Gen.prog t (.un .lnot ⟨32, true⟩ (.var 0)) (boolVal false) :=
    EvE.un (EvE.var l0) (by simp [evalUn, truthy, boolVal])
  have hr : EvE Gen.prog t (.un .lnot ⟨32, true⟩ (.var 1)) (boolVal false) :=
    EvE.un (EvE.var l1) (by simp [evalUn, truthy, boolVal])
  have hg : EvE Gen.prog t matNullGuard (boolVal false) :=
    EvE.lor_false (p := Gen.prog) (va := boolVal false) (vb := boolVal false)
      hl (by rfl) hr (by rfl)
  have hguard : ExS Gen.prog t (.ite matNullGuard (.ret (some (.const .null))) .skip)
      .normal t :=
    ExS.ite (p := Gen.prog) (s := t) hg (bc := false) (by rfl)
      (ExS.skip (p := Gen.prog) (s := t))
  have hset2 : ExS Gen.prog t
      (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal
      { t with locals := t.locals.upd 2 (.int u64 0) } :=
    ExS.set (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))
  let t2 : State := { t with locals := t.locals.upd 2 (.int u64 0) }
  have t2mem : t2.mem = m := hmem
  have t2ro : t2.ro = false := hro
  have t20 : t2.locals 0 = some (.ptr sb 0) := by simp [t2, Locals.upd, l0]
  have t21 : t2.locals 1 = some (.ptr kb ko) := by simp [t2, Locals.upd, l1]
  have hfld : EvE Gen.prog t2 (.field (.var 0) offCnt) (.ptr sb offCnt) :=
    EvE.field (EvE.var t20)
      (by simpa using ptrAddN_ok_at t2 sb 0 sblk offCnt (by simpa [t2, hmem] using hm) (by omega))
  have hcntEv : EvE Gen.prog t2 (.load (.int u64) (.field (.var 0) offCnt)) (.int u64 cnt) :=
    EvE.load hfld (load_u64_at t2.mem sb offCnt sblk cnt (by simpa [t2, hmem] using hm)
      hcntLen hcntCell hcnt64)
  have hset3 : ExS Gen.prog t2
      (.set 3 (.load (.int u64) (.field (.var 0) offCnt))) .normal
      { t2 with locals := t2.locals.upd 3 (.int u64 cnt) } :=
    ExS.set hcntEv
  let t3 : State := { t2 with locals := t2.locals.upd 3 (.int u64 cnt) }
  have t3mem : t3.mem = m := hmem
  have t3ro : t3.ro = false := hro
  have t30 : t3.locals 0 = some (.ptr sb 0) := by simp [t3, Locals.upd, t20]
  have t31 : t3.locals 1 = some (.ptr kb ko) := by simp [t3, Locals.upd, t21]
  have t32 : t3.locals 2 = some (.int u64 0) := by simp [t3, Locals.upd, t2]
  have t33 : t3.locals 3 = some (.int u64 cnt) := by simp [t3, Locals.upd]
  have hloopRes :=
    ms_loop m sb kb ko cnt cmp vb vo recKey recVal hcmprange hkey hval hcnt64 0 cnt
      (cnt - 0) 0 cnt t3 t3mem t3ro t30 t31 t32 t33 (by omega) (by omega) rfl rfl
  rcases hloopRes with
    ⟨loE, hiE, tE, hloopN, hmemE, hroE, hl2, hl3, hneE, hnone⟩
    | ⟨midE, tE, hloopR, hmemE, hsome⟩
  · have hret : ExS Gen.prog tE (.ret (some (.const .null))) (.ret (some .null)) tE :=
      ExS.ret (EvE.const .null)
    have htail : ExS Gen.prog t3 (.seq loopStmt (.ret (some (.const .null))))
        (.ret (some .null)) tE := by
      rw [hloop]; exact ExS.seq hloopN hret
    have hpro : ExS Gen.prog t
        (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
                    (.set 3 (.load (.int u64) (.field (.var 0) offCnt))))
              (.seq loopStmt (.ret (some (.const .null)))))
        (.ret (some .null)) tE := by
      simpa [t2, t3] using ExS.seq (ExS.seq hset2 hset3) htail
    refine Or.inr ⟨tE, ?_, hmemE, hnone⟩
    rw [hbody]
    exact ExS.seq hguard hpro
  · have htail : ExS Gen.prog t3 (.seq loopStmt (.ret (some (.const .null))))
        (.ret (some (.ptr (vb midE) (vo midE)))) tE := by
      rw [hloop]; exact ExS.seq_ret hloopR
    have hpro : ExS Gen.prog t
        (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
                    (.set 3 (.load (.int u64) (.field (.var 0) offCnt))))
              (.seq loopStmt (.ret (some (.const .null)))))
        (.ret (some (.ptr (vb midE) (vo midE)))) tE := by
      simpa [t2, t3] using ExS.seq (ExS.seq hset2 hset3) htail
    refine Or.inl ⟨midE, tE, ?_, hmemE, hsome⟩
    rw [hbody]
    exact ExS.seq hguard hpro

theorem ms_body_eqF : Gen.tobj_material_get_param_f.body =
    .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
    (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
                (.set 3 (.load (.int u64) (.field (.var 0) 1160))))
          (.seq Gen.tobj_material_get_param_f_loop0 (.ret (some (.const .null))))) := rfl

theorem ms_body_eqD : Gen.tobj_material_get_param_d.body =
    .seq (.ite matNullGuard (.ret (some (.const .null))) .skip)
    (.seq (.seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
                (.set 3 (.load (.int u64) (.field (.var 0) 1992))))
          (.seq Gen.tobj_material_get_param_d_loop0 (.ret (some (.const .null))))) := rfl

theorem tobj_material_get_param_f_refines (m : Mem) (sb kb ko ab ao cnt : Nat)
    (sblk ar : Block) (cmp : Nat → Int) (vb vo : Nat → Nat)
    (hm : m sb = some sblk)
    (hptr : (sblk.drop 1152).take 8 = encodeLE 8 (ptrPack (.ptr ab ao)))
    (hptrLen : 1152 + 8 ≤ sblk.length)
    (hcntCell : (sblk.drop 1160).take 8 = encodeLE 8 cnt)
    (hcntLen : 1160 + 8 ≤ sblk.length)
    (hab32 : ab < 4294967295) (hao32 : ao < 4294967296)
    (hlen : ao + 16 * cnt ≤ ar.length) (hab : m ab = some ar)
    (hcnt64 : cnt < 18446744073709551616)
    (hcmprange : ∀ mid, -2147483648 ≤ cmp mid ∧ cmp mid ≤ 2147483647)
    (hkey : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 1 = some (.ptr kb ko) → s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s (.call 11 [msKeyF, (.var 1)])
          (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp mid))))
    (hval : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s msValF (.ptr (vb mid) (vo mid))) :
    (∃ mid t', ExS Gen.prog
        ⟨frameLocals Gen.tobj_material_get_param_f.params [.ptr sb 0, .ptr kb ko], m, false⟩
        Gen.tobj_material_get_param_f.body
        (.ret (some (.ptr (vb mid) (vo mid)))) t' ∧
        t'.mem = m ∧ matSearch cmp vb vo 0 cnt = some (vb mid, vo mid))
    ∨ (∃ t', ExS Gen.prog
        ⟨frameLocals Gen.tobj_material_get_param_f.params [.ptr sb 0, .ptr kb ko], m, false⟩
        Gen.tobj_material_get_param_f.body
        (.ret (some .null)) t' ∧ t'.mem = m ∧ matSearch cmp vb vo 0 cnt = none) := by
  let s0 : State := ⟨frameLocals Gen.tobj_material_get_param_f.params
    [.ptr sb 0, .ptr kb ko], m, false⟩
  have l0 : s0.locals 0 = some (.ptr sb 0) := by
    simp [s0, frameLocals, Gen.tobj_material_get_param_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr kb ko) := by
    simp [s0, frameLocals, Gen.tobj_material_get_param_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have := mget_refines m sb kb ko ab ao cnt sblk ar cmp vb vo msKeyF msValF
    Gen.tobj_material_get_param_f.body Gen.tobj_material_get_param_f_loop0 1152 1160
    ms_body_eqF ms_loopF_ast hm hptr hptrLen hcntCell hcntLen hab32 hao32 hlen hab hcnt64
    hcmprange hkey hval s0 rfl rfl l0 l1
  simpa [s0] using this

theorem tobj_material_get_param_d_refines (m : Mem) (sb kb ko ab ao cnt : Nat)
    (sblk ar : Block) (cmp : Nat → Int) (vb vo : Nat → Nat)
    (hm : m sb = some sblk)
    (hptr : (sblk.drop 1984).take 8 = encodeLE 8 (ptrPack (.ptr ab ao)))
    (hptrLen : 1984 + 8 ≤ sblk.length)
    (hcntCell : (sblk.drop 1992).take 8 = encodeLE 8 cnt)
    (hcntLen : 1992 + 8 ≤ sblk.length)
    (hab32 : ab < 4294967295) (hao32 : ao < 4294967296)
    (hlen : ao + 16 * cnt ≤ ar.length) (hab : m ab = some ar)
    (hcnt64 : cnt < 18446744073709551616)
    (hcmprange : ∀ mid, -2147483648 ≤ cmp mid ∧ cmp mid ≤ 2147483647)
    (hkey : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 1 = some (.ptr kb ko) → s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s (.call 11 [msKeyD, (.var 1)])
          (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (cmp mid))))
    (hval : ∀ mid (s : State), s.mem = m → s.locals 0 = some (.ptr sb 0) →
        s.locals 4 = some (.int u64 mid) →
        EvE Gen.prog s msValD (.ptr (vb mid) (vo mid))) :
    (∃ mid t', ExS Gen.prog
        ⟨frameLocals Gen.tobj_material_get_param_d.params [.ptr sb 0, .ptr kb ko], m, false⟩
        Gen.tobj_material_get_param_d.body
        (.ret (some (.ptr (vb mid) (vo mid)))) t' ∧
        t'.mem = m ∧ matSearch cmp vb vo 0 cnt = some (vb mid, vo mid))
    ∨ (∃ t', ExS Gen.prog
        ⟨frameLocals Gen.tobj_material_get_param_d.params [.ptr sb 0, .ptr kb ko], m, false⟩
        Gen.tobj_material_get_param_d.body
        (.ret (some .null)) t' ∧ t'.mem = m ∧ matSearch cmp vb vo 0 cnt = none) := by
  let s0 : State := ⟨frameLocals Gen.tobj_material_get_param_d.params
    [.ptr sb 0, .ptr kb ko], m, false⟩
  have l0 : s0.locals 0 = some (.ptr sb 0) := by
    simp [s0, frameLocals, Gen.tobj_material_get_param_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr kb ko) := by
    simp [s0, frameLocals, Gen.tobj_material_get_param_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have := mget_refines m sb kb ko ab ao cnt sblk ar cmp vb vo msKeyD msValD
    Gen.tobj_material_get_param_d.body Gen.tobj_material_get_param_d_loop0 1984 1992
    ms_body_eqD ms_loopD_ast hm hptr hptrLen hcntCell hcntLen hab32 hao32 hlen hab hcnt64
    hcmprange hkey hval s0 rfl rfl l0 l1
  simpa [s0] using this

end Obj.C.Proofs
