import Obj.C.Proofs.ObjTessCoreErr
namespace Obj.C.Proofs
open Obj.C Obj

/-- **`tobj_tess_pt` refines the pointer model.**  `return w->p2d + 2*i` (a `double *`),
    i.e. `(w->p2d)[2*i]`, with `w` in local 0 holding the cell `(pb, po)`. -/
theorem tobj_tess_pt_refines (m : Mem) (wb pb po i : Nat) (wblk pblk : Block) (ro : Bool)
    (hw : m wb = some wblk) (hcell : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296) (hi : i < 2147483648)
    (hm : m pb = some pblk) (hlen : po + 2 * i * 8 ≤ pblk.length) (hwl : 8 ≤ wblk.length) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_pt.params [.ptr wb 0, .int ⟨32, false⟩ i], m, ro⟩
      Gen.tobj_tess_pt.body (.ret (some (.ptr pb (po + 2 * i * 8))))
      ⟨frameLocals Gen.tobj_tess_pt.params [.ptr wb 0, .int ⟨32, false⟩ i], m, ro⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_pt.params [.ptr wb 0, .int ⟨32, false⟩ i], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_tess_pt, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, false⟩ i) := by
    simp [s0, frameLocals, Gen.tobj_tess_pt, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- w->p2d : the cell (pb, po)
  have hld : load m .ptr (.ptr wb 0) = .ok (.ptr pb po) :=
    load_ptr_at_drop m wb 0 wblk pb po hw hpb hpo hwl hcell
  have hp2d : EvE Gen.prog s0 (.load .ptr (.field (.var 0) 0)) (.ptr pb po) :=
    EvE.load (fa_at s0 (.var 0) wb 0 wblk (EvE.var l0) hw (by omega)) hld
  -- 2 * i (u32)
  have h2i : EvE Gen.prog s0 (.bin .mul (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 1)) (.int ⟨32, false⟩ (2 * i)) :=
    EvE.bin (EvE.cast (EvE.const _) (cast_u32_i32_const 2 (by omega)))
      (EvE.var l1) (u32_mul_val 2 i (by omega) (by omega) (by omega))
  -- p2d[2i]: index with element size 8
  have hidx : EvE Gen.prog s0 (.index (.load .ptr (.field (.var 0) 0))
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 1)) 8)
      (.ptr pb (po + 2 * i * 8)) :=
    EvE.index hp2d h2i (by simp [s0, ptrAddN, hm]; omega)
  have hbody : Gen.tobj_tess_pt.body = .ret (some (.index (.load .ptr (.field (.var 0) 0))
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 1)) 8)) := rfl
  rw [hbody]
  exact ExS.ret hidx

end Obj.C.Proofs
