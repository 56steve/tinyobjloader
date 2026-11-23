import Obj.C.Proofs.ObjLineIndexStore
namespace Obj.C.Proofs
open Obj.C Obj

def liBodyStmt : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 4) (.var 1))
    (.seq (.set 5 (.call 15 [(.var 0), (.var 4), (.var 1)]))
      (.seq (.store (.int ⟨64, false⟩) (.field (.index (.var 2) (.var 3) 16) 0) (.var 4))
        (.seq (.store (.int ⟨64, false⟩) (.field (.index (.var 2) (.var 3) 16) 8)
            (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4)))
          (.seq (.set 3 (.bin .add (some ⟨64, false⟩)
              (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
            (.seq (.ite (.bin .ge (some ⟨64, false⟩) (.var 5) (.var 1)) .brk .skip)
              (.set 4 (.bin .add (some ⟨64, false⟩)
                (.call 83 [(.var 0), (.var 5), (.var 1)])
                (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))))))) 
    .brk

theorem liLoop_ast : Gen.tobj_build_line_index_core_loop0 = .loop liBodyStmt .skip := rfl

end Obj.C.Proofs
