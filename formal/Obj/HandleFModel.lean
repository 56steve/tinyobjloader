import Obj.Mesh
namespace Obj

/-- Pure model of the allocation-free face-arity core: parse every token as a
    corner against the current counts. -/
def handleFArity (tokens : List RawBytes) (numv numvt numvn : Nat) : List Idx :=
  tokens.map fun tok => (parseCornerN tok numv numvt numvn).1

theorem handleFArity_length (tokens : List RawBytes) (numv numvt numvn : Nat) :
    (handleFArity tokens numv numvt numvn).length = tokens.length := by
  simp [handleFArity]

/-- Every parsed corner is well-formed. -/
theorem handleFArity_ok (tokens : List RawBytes) (numv numvt numvn : Nat) :
    ∀ i ∈ handleFArity tokens numv numvt numvn, i.Ok := by
  intro i hi
  simp [handleFArity] at hi
  obtain ⟨tok, -, rfl⟩ := hi
  exact parseCornerN_ok tok numv numvt numvn

/-- With an arity cap at least the token count, the core never overflows. -/
theorem handleFArity_cap (tokens : List RawBytes) (numv numvt numvn cap : Nat)
    (h : tokens.length ≤ cap) :
    (handleFArity tokens numv numvt numvn).length ≤ cap := by
  rw [handleFArity_length]; exact h

end Obj
