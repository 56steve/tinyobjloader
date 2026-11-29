import Obj.C0.EarDecision
import Obj.C0.Orient2d

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Obj.C0
open Obj.C0.Gen

/-! Callable geometry preparation for an ear decision: load the six f64
coordinates of `prev`, `cur`, `next` from the p2d block and call `orient2d`,
producing the raw value used by `earDecisionPure`. -/

def fid_earGeomPrep : Nat := prog.size
def fid_earGeomOrient : Nat := prog.size + 1

def earGeomPrepFunc : Func where
  params := #[0, 1, 2, 3, 4, 5]
  entry := 0
  blocks := #[
    [.index 6 0 1 8,
     .load 7 (.f64) 6,
     .field 8 6 4,
     .load 9 (.f64) 8,
     .index 10 0 2 8,
     .load 11 (.f64) 10,
     .field 12 10 4,
     .load 13 (.f64) 12,
     .index 14 0 3 8,
     .load 15 (.f64) 14,
     .field 16 14 4,
     .load 17 (.f64) 16,
     .call (some 18) fid_earGeomOrient #[7, 9, 11, 13, 15, 17],
     .ret (some 18)].toArray
  ]

def earGeomProg : Prog := prog ++ #[earGeomPrepFunc, orient2dFunc]

theorem fid_earGeomPrep_correct :
    earGeomProg.getFunc fid_earGeomPrep = some earGeomPrepFunc := by
  simp [earGeomProg, fid_earGeomPrep, Prog.getFunc]

theorem fid_earGeomOrient_correct :
    earGeomProg.getFunc fid_earGeomOrient = some orient2dFunc := by
  simp [earGeomProg, fid_earGeomOrient, Prog.getFunc]

end Obj.C0
