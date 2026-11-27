import Obj.C.Proofs.ObjEmitFaceReserveCall
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_core_call_checked_refines
    (s : State) (callStmt : Stmt)
    (hcore : ∃ sf, ExS Gen.prog s callStmt .normal sf ∧ sf.locals 26 = some (.int IntTy.u8 1)) :
    ∃ sf, ExS Gen.prog s
      (.seq callStmt
        (.ite (.un .lnot ⟨32, true⟩ (.var 26))
          (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip))
      .normal sf := by
  obtain ⟨sf, hc, hl26⟩ := hcore
  have hnot : EvE Gen.prog sf (.un .lnot ⟨32, true⟩ (.var 26)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := sf) (i := 26) (v := .int IntTy.u8 1) hl26)
      (by simp [evalUn, truthy])
  exact ⟨sf, ExS.seq hc (ExS.ite hnot (bc := false) (by simp [truthy, boolVal]) ExS.skip)⟩

end Obj.C.Proofs
