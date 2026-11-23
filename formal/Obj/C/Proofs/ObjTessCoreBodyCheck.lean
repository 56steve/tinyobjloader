import Obj.C.Proofs.ObjTessCoreMain
import Obj.C.Proofs.ObjTessCoreTail
namespace Obj.C.Proofs
open Obj.C Obj

/-- The generated `n == 3` then-branch (copied verbatim from `Gen.lean`). -/
def n3ThenGen : Stmt := (.seq (.call none 27 [(.var 6), (.const (.ptr 1013 0)), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]) (.seq (.call (some 14) 41 [(.call 45 [(.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8), (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8), (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8)])]) (.seq (.call (some 15) 50 [(.load .ptr (.field (.var 9) 0)), (.var 2)]) (.set 12 (.cast ⟨32, false⟩ (.cond (.bin .le none (.var 14) (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549)))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))))))

/-- The generated projection call (copied verbatim from `Gen.lean`). -/
def call53Gen : Stmt := (.call (some 11) 53 [(.load .ptr (.field (.var 0) 0)), (.var 2), (.load .ptr (.field (.var 0) 16)), (.load (.int ⟨32, false⟩) (.field (.var 0) 24)), (.var 9)])

/-- The generated run2d call (copied verbatim from `Gen.lean`). -/
def run54Gen : Stmt := (.call (some 12) 54 [(.var 9), (.var 2), (.var 6), (.load (.int ⟨32, false⟩) (.field (.var 0) 24))])

/-- Validation: the hand-written literal `corePrefix` (with the n=3/n=4 tail) is exactly
    the generated body of `tobj_tess_polygon_core_d`. -/
theorem core_d_body_literal_eq :
    corePrefix (.seq call53Gen (coreTailTop n3ThenGen run54Gen)) =
      Gen.tobj_tess_polygon_core_d.body := rfl

end Obj.C.Proofs
