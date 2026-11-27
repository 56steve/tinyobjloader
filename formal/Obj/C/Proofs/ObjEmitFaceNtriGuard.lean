import Obj.C.Proofs.ObjEmitFaceMetadataSuffix
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_ntri_zero_guard (s : State) (ntri : Nat)
    (l13 : s.locals 13 = some (.int IntTy.u32 ntri)) (hntri0 : ntri = 0) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .gt (some ⟨32, false⟩) (.var 13)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.seq (.set 5 (.const (.int ⟨64, false⟩ 0))) .skip) .skip)
      .normal s' := by
  have hv13 : EvE Gen.prog s (.var 13) (.int IntTy.u32 ntri) := EvE.var l13
  have hvconst : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) := by
    apply EvE.cast (EvE.const (.int ⟨32, true⟩ 0))
    simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32]
  have hgt : EvE Gen.prog s (.bin .gt (some ⟨32, false⟩) (.var 13)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (boolVal false) := by
    subst ntri
    exact EvE.bin hv13 hvconst
      (by simp [evalBin, evalBinInt, binInt, intOf, isPtr, u32, IntTy.u32, IntTy.i32])
  exact ⟨s, ExS.ite hgt (bc := false) (by simp [truthy, boolVal]) ExS.skip⟩

end Obj.C.Proofs
