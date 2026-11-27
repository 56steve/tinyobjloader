import Obj.C.Proofs.ObjPolyAllocOOMBranch
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def tessPolyAllocBranch : Stmt :=
  (.ite (.land (.load .ptr (.field (.var 0) 64))
          (.load (.int ⟨64, false⟩) (.field (.load .ptr (.field (.var 0) 64)) 0)))
    (.seq
      (.set 8 (.callInd
        (.load (.int ⟨64, false⟩) (.field (.load .ptr (.field (.var 0) 64)) 0))
        [(.load .ptr (.field (.load .ptr (.field (.var 0) 64)) 16)),
         (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 4))
           (.const (.int ⟨64, false⟩ 4)))]))
      (.seq
        (.ite (.un .lnot ⟨32, true⟩ (.var 8))
          (.seq (.store (Ty.int IntTy.u32) (.field (.var 1) 16)
                  (.cast IntTy.u32 (.const (.int IntTy.i32 3))))
            (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 3)))))) .skip)
        (.set 9 (.const (.int ⟨32, true⟩ 1)))))
    (.seq
      (.store (Ty.int IntTy.u32) (.field (.var 1) 16)
        (.cast IntTy.u32 (.const (.int IntTy.i32 3))))
      (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 3)))))))

/-! The allocator branch of `tobj_tess_polygon_f` when the descriptor has an
    allocator callback and that callback returns null: status 3, return 3. -/
theorem tess_polygon_alloc_oom_branch_refines
    (s : State) (rb : Nat) (rblk : Block)
    (fid : Nat) (a1 a2 : Val)
    (l1 : s.locals 1 = some (.ptr rb 0))
    (hrb : s.mem rb = some rblk) (hrlen : 20 ≤ rblk.length)
    (hguard : EvE Gen.prog s
      (.land (.load .ptr (.field (.var 0) 64))
        (.load (.int ⟨64, false⟩) (.field (.load .ptr (.field (.var 0) 64)) 0)))
      (boolVal true))
    (hf : EvE Gen.prog s
      (.load (.int ⟨64, false⟩) (.field (.load .ptr (.field (.var 0) 64)) 0))
      (.int ⟨64, false⟩ fid))
    (harg1 : EvE Gen.prog s
      (.load .ptr (.field (.load .ptr (.field (.var 0) 64)) 16)) a1)
    (harg2 : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 4))
        (.const (.int ⟨64, false⟩ 4))) a2)
    (halloc : AllocOK Gen.prog s fid [a1, a2] (.null : Val))
    (hpres : ∀ st : State, st.locals 8 = some (.null : Val) →
      st.locals 1 = some (.ptr rb 0) ∧ st.mem rb = some rblk ∧ st.ro = false)
    (hro : s.ro = false) :
    ∃ stF sf, ExS Gen.prog s tessPolyAllocBranch
      (.ret (some (.int IntTy.u32 stF))) sf ∧ stF = 3 := by
  obtain ⟨sf1, hcall, hl8, _, _, _⟩ := poly_alloc_call_refines s fid
    (.load (.int ⟨64, false⟩) (.field (.load .ptr (.field (.var 0) 64)) 0))
    (.load .ptr (.field (.load .ptr (.field (.var 0) 64)) 16))
    (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 4))
      (.const (.int ⟨64, false⟩ 4)))
    a1 a2 (.null : Val) hf harg1 harg2 halloc
  have hl8null : sf1.locals 8 = some (.null : Val) := hl8
  have hnot : EvE Gen.prog sf1 (.un .lnot ⟨32, true⟩ (.var 8)) (boolVal true) :=
    EvE.un (EvE.var (p := Gen.prog) (s := sf1) (i := 8) (v := (.null : Val)) hl8null)
      (by simp [evalUn, truthy])
  obtain ⟨hl1sf, hrbsf, hrosf⟩ := hpres sf1 hl8null
  obtain ⟨stF, sf, htail, hstF, _⟩ := poly_alloc_fail_tail_refines
    sf1 rb rblk hl1sf hrbsf hrlen hrosf
  have hite : ExS Gen.prog sf1
      (.ite (.un .lnot ⟨32, true⟩ (.var 8)) polyAllocFailTail .skip)
      (.ret (some (.int IntTy.u32 stF))) sf :=
    ExS.ite hnot (bc := true) (by rfl) htail
  refine ⟨stF, sf, ?_, hstF⟩
  unfold tessPolyAllocBranch
  apply ExS.ite (vc := boolVal true) (bc := true) hguard (by rfl)
  exact ExS.seq hcall (ExS.seq_ret hite)

end Obj.C.Proofs
