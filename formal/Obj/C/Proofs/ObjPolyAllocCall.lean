import Obj.C.Proofs.ObjTessCoreF5
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! Explicit hypothesis describing a successful allocator invocation.  Used by
    the allocator/OOM branches of `tobj_tess_polygon_f`. -/
def AllocOK (p : Prog) (s : State) (fid : Nat) (args : List Val) (v : Val) : Prop :=
  ∃ fn, p fid = some fn ∧ fn.params.length = args.length ∧
    ∃ sf, ExS p ⟨frameLocals fn.params args, s.mem, s.ro⟩ fn.body (.ret (some v)) sf

def FreeOK (p : Prog) (s : State) (fid : Nat) (args : List Val) : Prop :=
  ∃ fn, p fid = some fn ∧ fn.params.length = args.length ∧
    ∃ sf, ExS p ⟨frameLocals fn.params args, s.mem, s.ro⟩ fn.body .normal sf

theorem poly_alloc_call_refines
    (s : State) (fid : Nat) (fexpr : Expr) (aexpr1 aexpr2 : Expr)
    (a1 a2 v : Val)
    (hf : EvE Gen.prog s fexpr (.int ⟨64, false⟩ fid))
    (harg1 : EvE Gen.prog s aexpr1 a1) (harg2 : EvE Gen.prog s aexpr2 a2)
    (halloc : AllocOK Gen.prog s fid [a1, a2] v) :
    ∃ sf : State, ExS Gen.prog s (.set 8 (.callInd fexpr [aexpr1, aexpr2])) .normal sf ∧
      sf.locals 8 = some v ∧ sf.locals = s.locals.upd 8 v ∧ sf.mem = s.mem ∧ sf.ro = s.ro := by
  obtain ⟨fn, hfn, hlen, sf0, hbody⟩ := halloc
  let sf : State := ⟨s.locals.upd 8 v, s.mem, s.ro⟩
  have hcall : EvE Gen.prog s (.callInd fexpr [aexpr1, aexpr2]) v := by
    apply EvE.callInd (p := Gen.prog) (s := s) (f := fexpr)
      (args := [aexpr1, aexpr2]) (vf := .int ⟨64, false⟩ fid) (vs := [a1, a2])
      (t := ⟨64, false⟩) (fid := fid) (fn := fn) (v := v) (s' := sf0)
    · exact hf
    · exact EvArgs.cons harg1 (EvArgs.cons harg2 EvArgs.nil)
    · rfl
    · exact hfn
    · exact hlen
    · simpa [sf, hfn] using hbody
  refine ⟨sf, ExS.set hcall, by simp [sf], by simp [sf], by simp [sf], by simp [sf]⟩

end Obj.C.Proofs
