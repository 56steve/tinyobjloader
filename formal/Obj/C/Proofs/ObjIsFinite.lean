import Obj.C.Proofs.ObjDabs
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Refinement of `tobj_is_finite` -/

def limit1e308 : Nat := 9214871658872686752

/-- Bit-level model of `x == x && tobj_dabs(x) < 1e308`. -/
def isFiniteBits (a : Nat) : Bool :=
  (!f64IsNaN a) &&
    (!f64IsNaN (dabsBits a) && !f64IsNaN limit1e308 &&
      decide (f64Key (dabsBits a) < f64Key limit1e308))

theorem evalBin_f64_eq_self (a : Nat) :
    evalBin .eq none (.f64 a) (.f64 a) =
      .ok (boolVal (!f64IsNaN a)) := by
  simp [evalBin, isPtr, evalBinInt, binF64, decide_eq_true rfl]

theorem evalBin_f64_lt_limit (a : Nat) :
    evalBin .lt none (.f64 a) (.f64 limit1e308) =
      .ok (boolVal (!f64IsNaN a && !f64IsNaN limit1e308 &&
        decide (f64Key a < f64Key limit1e308))) := by
  simp [evalBin, isPtr, evalBinInt, binF64, limit1e308]

/-- **`tobj_is_finite` refines `isFiniteBits`.** -/
theorem tobj_is_finite_refines (m : Mem) (a : Nat) (ro : Bool) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_is_finite.params [.f64 a], m, ro⟩
      Gen.tobj_is_finite.body
      (.ret (some (.int IntTy.i32 (if isFiniteBits a then 1 else 0))))
      ⟨frameLocals Gen.tobj_is_finite.params [.f64 a], m, ro⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_is_finite.params [.f64 a], m, ro⟩
  have l0 : s0.locals 0 = some (.f64 a) := by
    simp [s0, frameLocals, Gen.tobj_is_finite, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hv0 : EvE Gen.prog s0 (.var 0) (.f64 a) := EvE.var l0
  have hbody : Gen.tobj_is_finite.body =
      .ret (some (.land (.bin .eq none (.var 0) (.var 0))
        (.bin .lt none (.call 41 [(.var 0)]) (.const (.f64 9214871658872686752))))) := rfl
  rw [hbody]
  by_cases hnan : f64IsNaN a = true
  · have heq : EvE Gen.prog s0 (.bin .eq none (.var 0) (.var 0)) (boolVal false) := by
      have h := EvE.bin hv0 hv0 (evalBin_f64_eq_self a)
      simpa [hnan] using h
    have hland : EvE Gen.prog s0 (.land (.bin .eq none (.var 0) (.var 0))
        (.bin .lt none (.call 41 [(.var 0)]) (.const (.f64 9214871658872686752))))
        (boolVal false) := EvE.land_false heq (truthy_boolVal false)
    have hfin : isFiniteBits a = false := by simp [isFiniteBits, hnan]
    have hbv : boolVal false = .int IntTy.i32 (if isFiniteBits a then 1 else 0) := by
      simp [boolVal, hfin, IntTy.i32]
    simpa [hbv] using ExS.ret hland
  · have hnan' : f64IsNaN a = false := by simpa using hnan
    have heq : EvE Gen.prog s0 (.bin .eq none (.var 0) (.var 0)) (boolVal true) := by
      have h := EvE.bin hv0 hv0 (evalBin_f64_eq_self a)
      simpa [hnan'] using h
    have hdabsBody := tobj_dabs_refines m a true
    have hcall : EvE Gen.prog s0 (.call 41 [(.var 0)]) (.f64 (dabsBits a)) :=
      EvE.call (p := Gen.prog) (EvArgs.cons hv0 EvArgs.nil)
        rfl (by simp [Gen.tobj_dabs]) hdabsBody
    have hlim : EvE Gen.prog s0 (.const (.f64 9214871658872686752)) (.f64 limit1e308) :=
      EvE.const _
    let b2 : Bool := (!f64IsNaN (dabsBits a) && !f64IsNaN limit1e308 &&
      decide (f64Key (dabsBits a) < f64Key limit1e308))
    have hlt : EvE Gen.prog s0 (.bin .lt none (.call 41 [(.var 0)])
        (.const (.f64 9214871658872686752))) (boolVal b2) := by
      have h := EvE.bin hcall hlim (evalBin_f64_lt_limit (dabsBits a))
      simpa [b2, limit1e308] using h
    have hfinEq : isFiniteBits a = b2 := by
      simp [isFiniteBits, hnan', b2]
    have hland : EvE Gen.prog s0 (.land (.bin .eq none (.var 0) (.var 0))
        (.bin .lt none (.call 41 [(.var 0)]) (.const (.f64 9214871658872686752))))
        (boolVal b2) :=
      EvE.land_true heq (truthy_boolVal true) hlt (truthy_boolVal b2)
    have hbv : boolVal b2 = .int IntTy.i32 (if isFiniteBits a then 1 else 0) := by
      rw [hfinEq]; cases b2 <;> rfl
    simpa [hbv] using ExS.ret hland

end Obj.C.Proofs
