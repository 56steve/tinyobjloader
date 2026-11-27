import Obj.CFull

/-!
# Leaf-call layer for C0

This module adds direct and indirect calls whose callee body is a basic-block
execution without nested calls. It is a separate layer so the core `StepF`
relation stays small. Nested calls and recursive frames remain future work.
-/
namespace Obj.C0

/-- Read a register argument list. -/
def readArgs (l : Locals) (rs : Array Reg) : Option (Array Val) :=
  match rs.toList.mapM l with
  | some vs => some vs.toArray
  | none => none

/-- Fresh call frame: parameters bound positionally to arguments. -/
def frameLocals (params : Array Reg) (args : Array Val) : Locals :=
  fun i =>
    match params.toList.idxOf? i with
    | some k => args.toList[k]?
    | none => none

/-- Calls where the callee body contains no nested calls. -/
inductive StepCall : Prog → State → Instr → Outcome → State → Prop where
  | lift {p s ins o s'} (h : StepF p s ins o s') : StepCall p s ins o s'
  | callNone {p s f args vs fn v s'}
      (hargs : readArgs s.locals args = some vs)
      (hf : p.getFunc f = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRuns p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn fn.entry (.ret v) s') :
      StepCall p s (.call none f args) .normal { s with mem := s'.mem }
  | callSome {p s dst f args vs fn v s'}
      (hargs : readArgs s.locals args = some vs)
      (hf : p.getFunc f = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRuns p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn fn.entry (.ret (some v)) s') :
      StepCall p s (.call (some dst) f args) .normal
        { s with mem := s'.mem, locals := s.locals.upd dst v }
  | callIndNone {p : Prog} {s : State} {f : Reg} {args : Array Reg} {t : IntTy} {fid : Nat} {vs : Array Val} {fn : Func} {v : Option Val} {s' : State}
      (hf : s.locals f = some (.int t fid))
      (hargs : readArgs s.locals args = some vs)
      (hfn : p.getFunc fid = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRuns p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn fn.entry (.ret v) s') :
      StepCall p s (.callInd none f args) .normal { s with mem := s'.mem }
  | callIndSome {p : Prog} {s : State} {dst : Reg} {f : Reg} {args : Array Reg} {t : IntTy} {fid : Nat} {vs : Array Val} {fn : Func} {v : Val} {s' : State}
      (hf : s.locals f = some (.int t fid))
      (hargs : readArgs s.locals args = some vs)
      (hfn : p.getFunc fid = some fn) (hlen : fn.params.size = vs.size)
      (hbody : BlockRuns p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn fn.entry (.ret (some v)) s') :
      StepCall p s (.callInd (some dst) f args) .normal
        { s with mem := s'.mem, locals := s.locals.upd dst v }

inductive RunsCall : Prog → State → List Instr → Outcome → State → Prop where
  | nil {p s} : RunsCall p s [] .normal s
  | step {p s s' s'' ins rest o}
      (h : StepCall p s ins .normal s')
      (t : RunsCall p s' rest o s'') :
      RunsCall p s (ins :: rest) o s''
  | stop {p s s' ins rest o}
      (h : StepCall p s ins o s') (ho : o ≠ .normal) :
      RunsCall p s (ins :: rest) o s'

namespace RunsCall
@[simp] theorem nil_normal {p : Prog} {s : State} : RunsCall p s [] .normal s := RunsCall.nil
end RunsCall

end Obj.C0
