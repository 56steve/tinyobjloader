import Obj.C.Proofs.ObjEmitFaceResultSet
import Obj.C.Proofs.ObjEmitFaceTriPtrLoad
import Obj.C.Proofs.ObjEmitFaceSet25
import Obj.C.Proofs.ObjEmitFaceFanFull
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_fan_phase_refines
    (s : State) (b tri ntri : Nat) (bblk resblk triblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (hm : s.mem b = some bblk) (hblen : 792 ≤ bblk.length)
    (hres : s.mem 1024 = some resblk) (hreslen : 12 ≤ resblk.length)
    (hresCell : (resblk.drop 8).take 4 = encodeLE 4 ntri)
    (htriPtr : (bblk.drop 784).take 8 = encodeLE 8 (ptrPack (.ptr tri 0)))
    (htri : tri < 4294967295) (hntri : ntri < 4294967296)
    (hntri2 : ntri + 3 < 4294967296) (h3ntri : 3 * ntri < 4294967296)
    (hmtri : s.mem tri = some triblk) (hlen : 12 * ntri ≤ triblk.length)
    (hro : s.ro = false) :
    ∃ sF, ExS Gen.prog s
      (.seq
        (.set 13 (.load (Ty.int IntTy.u32) (.field (.const (.ptr 1024 0)) 8)))
        (.seq
          (.set 15 (.load .ptr (.field (.field (.var 0) 784) 0)))
          (.seq (.set 25 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.emit_face_f_loop2)))
      .normal sF := by
  have hloadNtri := emit_face_f_result_ntri_set_refines s resblk ntri hres hreslen hresCell hntri
  let s13 := Classical.choose hloadNtri
  have hp13 := Classical.choose_spec hloadNtri
  have hset13 : ExS Gen.prog s
      (.set 13 (.load (Ty.int IntTy.u32) (.field (.const (.ptr 1024 0)) 8))) .normal s13 := hp13.1
  have hl13 : s13.locals 13 = some (.int IntTy.u32 ntri) := hp13.2.1
  have hloc13eq : s13.locals = s.locals.upd 13 (.int IntTy.u32 ntri) := hp13.2.2.1
  have hmem13 : s13.mem = s.mem := hp13.2.2.2.1
  have hro13 : s13.ro = s.ro := hp13.2.2.2.2
  have hl0_13 : s13.locals 0 = some (.ptr b 0) := by simpa [hloc13eq] using l0
  have htriE := emit_face_f_tri_ptr_load s13 b tri bblk hl0_13 (by simpa [hmem13] using hm) hblen htriPtr htri
  let s15 := { s13 with locals := s13.locals.upd 15 (.ptr tri 0) }
  have hset15 : ExS Gen.prog s13
      (.set 15 (.load .ptr (.field (.field (.var 0) 784) 0))) .normal s15 := ExS.set htriE
  have hl15 : s15.locals 15 = some (.ptr tri 0) := by simp [s15, Locals.upd]
  have hl13_15 : s15.locals 13 = some (.int IntTy.u32 ntri) := by simp [s15, Locals.upd, hl13]
  let r25 := emit_face_f_set25_refines s15
  let s25 := Classical.choose r25
  have hset25 : ExS Gen.prog s15
      (.set 25 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s25 :=
    (Classical.choose_spec r25).1
  have hp25 := Classical.choose_spec r25
  have hloc25eq : s25.locals = s15.locals.upd 25 (.int ⟨32, false⟩ 0) := hp25.2.2.2.2
  have hmem25 : s25.mem = s15.mem := hp25.2.2.1
  have hro25 : s25.ro = s15.ro := hp25.2.2.2.1
  have hl13_25 : s25.locals 13 = some (.int IntTy.u32 ntri) := by simpa [hloc25eq] using hl13_15
  have hl15_25 : s25.locals 15 = some (.ptr tri 0) := by simpa [hloc25eq] using hl15
  have hfan := emit_face_f_loop2_fan s25 tri ntri triblk hl13_25 hl15_25
    (by rw [hloc25eq]; simp [IntTy.u32])
    (by simpa [hmem25] using (show s15.mem tri = some triblk by simpa [s15, hmem13] using hmtri)) hlen hntri hntri2 h3ntri
    (by rw [hro25]; exact hro13.trans hro)
  rcases hfan with ⟨sf, hf, _⟩
  refine ⟨sf, ?_⟩
  exact ExS.seq hset13 (ExS.seq hset15 (ExS.seq hset25 hf))

end Obj.C.Proofs
