import Obj.C.Proofs.ObjPolyAllocCall
import Obj.C.Proofs.ObjPolyAllocFail
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The OOM branch of `tobj_tess_polygon_f`: after the allocator call returns
    null, the builder status is set to 3 and `3` is returned. -/
theorem poly_alloc_oom_branch_refines
    (s : State) (fid : Nat) (fexpr : Expr) (aexpr1 aexpr2 : Expr)
    (a1 a2 : Val) (rb : Nat) (rblk : Block)
    (hf : EvE Gen.prog s fexpr (.int ⟨64, false⟩ fid))
    (harg1 : EvE Gen.prog s aexpr1 a1) (harg2 : EvE Gen.prog s aexpr2 a2)
    (halloc : AllocOK Gen.prog s fid [a1, a2] (.null : Val))
    (hl1 : s.locals 1 = some (.ptr rb 0))
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length) (hro : s.ro = false) :
    ∃ stF sf', ExS Gen.prog s
      (.seq (.set 8 (.callInd fexpr [aexpr1, aexpr2]))
        (.ite (.un .lnot IntTy.i32 (.var 8)) polyAllocFailTail .skip))
      (.ret (some (.int IntTy.u32 stF))) sf' ∧ stF = 3 := by
  let hall := poly_alloc_call_refines
    s fid fexpr aexpr1 aexpr2 a1 a2 (.null : Val) hf harg1 harg2 halloc
  let sf := Classical.choose hall
  have hres := Classical.choose_spec hall
  have hcall : ExS Gen.prog s (.set 8 (.callInd fexpr [aexpr1, aexpr2])) .normal sf := hres.1
  have hl8 : sf.locals 8 = some (.null : Val) := hres.2.1
  have hsfLocals : sf.locals = s.locals.upd 8 (.null : Val) := hres.2.2.1
  have hsfMem : sf.mem = s.mem := hres.2.2.2.1
  have hsfRo : sf.ro = s.ro := hres.2.2.2.2
  have hl8null : sf.locals 8 = some (.null : Val) := hl8
  have hnot : EvE Gen.prog sf (.un .lnot IntTy.i32 (.var 8)) (boolVal true) :=
    EvE.un (EvE.var (p := Gen.prog) (s := sf) (i := 8) (v := (.null : Val)) hl8null)
      (by simp [evalUn, truthy])
  obtain ⟨stF, sfin, htail, hstF, _⟩ :=
    poly_alloc_fail_tail_refines sf rb rblk (by simpa [hsfLocals] using hl1)
      (by simpa [hsfMem] using hrb) hrl (by simpa [hsfRo] using hro)
  have hite : ExS Gen.prog sf
      (.ite (.un .lnot IntTy.i32 (.var 8)) polyAllocFailTail .skip)
      (.ret (some (.int IntTy.u32 stF))) sfin :=
    ExS.ite hnot (bc := true) (by rfl) htail
  exact ⟨stF, sfin, ExS.seq hcall hite, hstF⟩

end Obj.C.Proofs
