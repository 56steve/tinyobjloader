import Obj.Core.HC
/-!
# Walking `if / else if` chains without unfolding dead branches

`simp` would simplify both arms of every `ite` (and every bind continuation)
before the condition is known, unfolding the bodies of callees in dead
branches.  These rules evaluate the condition first; the chain's tail is an
opaque constant (`iteE^k body`) until it is reached.
-/
namespace Obj.Core
open Obj.C

def iteC : Stmt → Expr
  | .ite c _ _ => c
  | _ => .const .null
def iteT : Stmt → Stmt
  | .ite _ a _ => a
  | s => s
def iteE : Stmt → Stmt
  | .ite _ _ b => b
  | s => s

/-- The `k`-th `else` of a chain. -/
def chainAt (s : Stmt) : Nat → Stmt
  | 0 => s
  | k + 1 => iteE (chainAt s k)

theorem exec_ite_true {p : Prog} {f : Nat} {s : State} {c : Expr} {a b : Stmt}
    (hc : (evalExpr p f s c).bind truthy = .ok true) : execStmt p (f + 1) s (.ite c a b) = execStmt p f s a := by
  simp only [execStmt, Res.bind_eq]
  cases h : evalExpr p f s c with
  | ok v => rw [h] at hc; simp only [Res.bind] at hc ⊢; rw [hc]; rfl
  | ub => rw [h] at hc; cases hc
  | timeout => rw [h] at hc; cases hc

theorem exec_ite_false {p : Prog} {f : Nat} {s : State} {c : Expr} {a b : Stmt}
    (hc : (evalExpr p f s c).bind truthy = .ok false) : execStmt p (f + 1) s (.ite c a b) = execStmt p f s b := by
  simp only [execStmt, Res.bind_eq]
  cases h : evalExpr p f s c with
  | ok v => rw [h] at hc; simp only [Res.bind] at hc ⊢; rw [hc]; rfl
  | ub => rw [h] at hc; cases hc
  | timeout => rw [h] at hc; cases hc

/-- Chain step: if `chainAt s k` is an `ite`, it unfolds to its parts and the next level. -/
theorem chainAt_ite (s : Stmt) (k : Nat) (c : Expr) (a b : Stmt) (h : chainAt s k = .ite c a b) :
    chainAt s (k + 1) = b := by simp [chainAt, h, iteE]

theorem exec_ite_true' {p : Prog} {f : Nat} {s : State} {c : Expr} {a b : Stmt} (hf : 0 < f)
    (hc : (evalExpr p (f - 1) s c).bind truthy = .ok true) : execStmt p f s (.ite c a b) = execStmt p (f - 1) s a := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact exec_ite_true hc
theorem exec_ite_false' {p : Prog} {f : Nat} {s : State} {c : Expr} {a b : Stmt} (hf : 0 < f)
    (hc : (evalExpr p (f - 1) s c).bind truthy = .ok false) : execStmt p f s (.ite c a b) = execStmt p (f - 1) s b := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  exact exec_ite_false hc

end Obj.Core
