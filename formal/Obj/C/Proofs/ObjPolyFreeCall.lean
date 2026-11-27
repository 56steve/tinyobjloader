import Obj.C.Proofs.ObjPolyAllocCall
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Indirect `free` calls in `tobj_tess_polygon_f` under an explicit `FreeOK`
    hypothesis, in both statement and result-assignment forms. -/
theorem poly_free_call_refines
    (s : State) (fid : Nat) (fexpr : Expr) (aexpr1 aexpr2 : Expr)
    (a1 a2 v : Val)
    (hf : EvE Gen.prog s fexpr (.int ⟨64, false⟩ fid))
    (harg1 : EvE Gen.prog s aexpr1 a1) (harg2 : EvE Gen.prog s aexpr2 a2)
    (hfree : FreeOK Gen.prog s fid [a1, a2]) :
    ∃ sf : State, ExS Gen.prog s (.callInd none fexpr [aexpr1, aexpr2]) .normal sf := by
  obtain ⟨fn, hfn, hlen, sf0, hbody⟩ := hfree
  let sf : State := ⟨s.locals, sf0.mem, s.ro⟩
  have hcall : ExS Gen.prog s (.callInd none fexpr [aexpr1, aexpr2]) .normal sf := by
    apply ExS.callInd (p := Gen.prog) (s := s) (f := fexpr)
      (args := [aexpr1, aexpr2]) (vf := .int ⟨64, false⟩ fid) (vs := [a1, a2])
      (t := ⟨64, false⟩) (fid := fid) (fn := fn) (o := .normal) (s' := sf0)
    · exact hf
    · exact EvArgs.cons harg1 (EvArgs.cons harg2 EvArgs.nil)
    · rfl
    · exact hfn
    · exact hlen
    · simpa [sf, hfn] using hbody
    · exact Or.inl rfl
  exact ⟨sf, hcall⟩

theorem poly_free_call_dst_refines
    (s : State) (fid d : Nat) (fexpr : Expr) (aexpr1 aexpr2 : Expr)
    (a1 a2 v : Val)
    (hf : EvE Gen.prog s fexpr (.int ⟨64, false⟩ fid))
    (harg1 : EvE Gen.prog s aexpr1 a1) (harg2 : EvE Gen.prog s aexpr2 a2)
    (hfree : ∃ fn, Gen.prog fid = some fn ∧ fn.params.length = 2 ∧
      ∃ sf, ExS Gen.prog ⟨frameLocals fn.params [a1, a2], s.mem, s.ro⟩
        fn.body (.ret (some v)) sf) :
    ∃ sf : State, ExS Gen.prog s (.callInd (some d) fexpr [aexpr1, aexpr2]) .normal sf ∧
      sf.locals d = some v := by
  obtain ⟨fn, hfn, hlen, sf0, hbody⟩ := hfree
  let sf : State := ⟨s.locals.upd d v, sf0.mem, s.ro⟩
  have hcall : ExS Gen.prog s (.callInd (some d) fexpr [aexpr1, aexpr2]) .normal sf := by
    apply ExS.callInd_dst (p := Gen.prog) (s := s) (d := d) (f := fexpr)
      (args := [aexpr1, aexpr2]) (vf := .int ⟨64, false⟩ fid) (vs := [a1, a2])
      (t := ⟨64, false⟩) (fid := fid) (fn := fn) (v := v) (s' := sf0)
    · exact hf
    · exact EvArgs.cons harg1 (EvArgs.cons harg2 EvArgs.nil)
    · rfl
    · exact hfn
    · simpa [hlen]
    · simpa [sf, hfn] using hbody
  exact ⟨sf, hcall, by simp [sf]⟩

end Obj.C.Proofs
