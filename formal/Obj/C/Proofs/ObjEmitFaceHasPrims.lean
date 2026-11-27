import Obj.C.Proofs.ObjEmitFaceCapGuard
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `cur_has_prims = true` byte store at the end of both `emit_face_f`
    success branches. -/
theorem emit_face_f_cur_has_prims_store
    (s : State) (b : Nat) (blk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some blk) (hblen : 496 ≤ blk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.store (Ty.int ⟨8, false⟩) (.field (.var 0) 488)
        (.cond (.const (.int ⟨32, true⟩ 1))
          (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
      .normal s' ∧ s'.mem b = some (splice blk 488 (encodeLE 1 1)) := by
  have hf : EvE Gen.prog s (.field (.var 0) 488) (.ptr b 488) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 488) (r := .ptr b 488) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hcond : EvE Gen.prog s
      (.cond (.const (.int ⟨32, true⟩ 1))
        (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))
      (.int ⟨8, false⟩ 1) :=
    EvE.cond (EvE.const (.int ⟨32, true⟩ 1)) (bc := true) (by simp [truthy])
      (EvE.const (.int ⟨8, false⟩ 1))
  let s' : State := ⟨s.locals, s.mem.upd b (splice blk 488 (encodeLE 1 1)), s.ro⟩
  have hstore : ExS Gen.prog s
      (.store (Ty.int ⟨8, false⟩) (.field (.var 0) 488)
        (.cond (.const (.int ⟨32, true⟩ 1))
          (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))
      .normal s' := by
    apply ExS.store hf hcond hro
    rw [Obj.Core.store_int_cell _ b 488 1 (⟨8, false⟩ : IntTy) _ hm
      (by simp [IntTy.bytes]; omega)]
    rfl
  exact ⟨s', hstore, by simp [s']⟩

end Obj.C.Proofs
