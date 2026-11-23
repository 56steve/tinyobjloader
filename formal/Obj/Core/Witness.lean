import Obj.Core.TessFinalD
/-!
# Satisfiability witness for the polygon core's numeric preconditions

Twice, earlier versions of the polygon theorems had unsatisfiable hypotheses
(so they were vacuously true). `PolyNum` is the remaining bundle of numeric
side conditions; here it is shown to hold for a concrete convex pentagon, by
kernel evaluation of the IEEE-754 models (no `native_decide`).
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-- A convex pentagon in the z = 0 plane, as f64 bit patterns:
(0,0,0) (2,0,0) (3,1,0) (1,3,0) (-1,1,0). -/
def pentagon : Nat → Nat := fun i =>
  match i with
  | 3 => 0x4000000000000000   -- 2.0
  | 6 => 0x4008000000000000   -- 3.0
  | 7 => 0x3FF0000000000000   -- 1.0
  | 9 => 0x3FF0000000000000   -- 1.0
  | 10 => 0x4008000000000000  -- 3.0
  | 12 => 0xBFF0000000000000  -- -1.0
  | 13 => 0x3FF0000000000000  -- 1.0
  | _ => 0

set_option maxRecDepth 100000 in
/-- **`PolyNum` is satisfiable**: the pentagon meets every numeric precondition. -/
theorem polyNum_pentagon : PolyNum pentagon 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun _ => by decide +kernel, fun _ => by decide +kernel, fun _ => by decide +kernel,
    fun _ => by decide +kernel⟩

end Obj.Core
