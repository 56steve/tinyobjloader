import Obj.C.Proofs.ObjEmitFaceCornersLoad
import Obj.C.Proofs.ObjEmitFaceSetDoTri
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_prefix_refines
    (s : State) (b cb arity : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 1280 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (harity : 3 < arity) (haritylt : arity < 4294967296)
    (hcb : cb < 4294967295) :
    ∃ s4, ExS Gen.prog s
      (.seq (.set 2 (.load .ptr (.field (.field (.var 0) 720) 0)))
        (.set 3 (.cond (.land (.cast (⟨32, true⟩ : IntTy)
            (.load (Ty.int (⟨8, false⟩ : IntTy)) (.field (.var 0) 112)))
          (.bin .gt (some (⟨64, false⟩ : IntTy)) (.var 1)
            (.cast (⟨64, false⟩ : IntTy) (.const (.int (⟨32, false⟩ : IntTy) 3)))))
          (.const (.int (⟨8, false⟩ : IntTy) 1)) (.const (.int (⟨8, false⟩ : IntTy) 0)))))
      .normal s4 ∧ s4.locals 2 = some (.ptr cb 0) ∧
      s4.locals 3 = some (.int (⟨8, false⟩ : IntTy) 1) ∧
      s4.locals = (s.locals.upd 2 (.ptr cb 0)).upd 3 (.int (⟨8, false⟩ : IntTy) 1) ∧
      s4.mem = s.mem ∧ s4.ro = s.ro := by
  obtain ⟨s2, hset2, hl2, hloc2, hmem2, hro2⟩ := emit_face_f_corners_load_refines
    s b cb bblk l0 hm (by omega : 728 ≤ bblk.length) hcorners hcb
  obtain ⟨s4, hset3, hl3, hloc3, hmem3, hro3⟩ := emit_face_f_set_do_tri_refines
    s2 b arity bblk (by simpa [hloc2] using l0) (by simpa [hloc2] using l1)
    (by simpa [hmem2] using hm) (by omega : 128 ≤ bblk.length)
    htri harity haritylt
  refine ⟨s4, ExS.seq hset2 (by simpa using hset3), ?_, hl3, ?_, ?_, ?_⟩
  · simpa [hloc3, hloc2] using hl2
  · simpa [hloc3, hloc2]
  · simpa [hmem3]
  · simpa [hro3]

end Obj.C.Proofs
