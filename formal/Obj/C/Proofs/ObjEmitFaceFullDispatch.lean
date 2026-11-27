import Obj.C.Gen
import Obj.C.Proofs.ObjEmitFacePrefix
open Obj.C Obj
namespace Obj.C.Proofs

def emitFaceNonTriBranch : Stmt := (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.var 1)) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8))) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip) (.seq (.call (some 4) 181 [(.field (.var 0) 496), (.var 2), (.var 1), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 4)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.store (.int ⟨32, false⟩) (.const (.ptr 1005 0)) (.cast ⟨32, false⟩ (.callW 2 [(.var 1)]))) (.seq (.call (some 6) 181 [(.field (.var 0) 528), (.const (.ptr 1005 0)), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 6)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call (some 7) 181 [(.field (.var 0) 560), (.field (.var 0) 1256), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 7)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call (some 8) 181 [(.field (.var 0) 592), (.field (.var 0) 1260), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 8)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.store (.int ⟨8, false⟩) (.field (.var 0) 488) (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))) (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))))))))))))))

def emitFaceTriBranchFull : Stmt := (.seq (.set 9 (.call 33 [(.var 0)])) (.seq (.set 10 (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))) (.seq (.seq (.set 11 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop0) (.seq (.set 13 (.cast ⟨32, false⟩ (.bin .sub (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2)))))) (.seq (.store (.int ⟨64, false⟩) (.field (.field (.var 0) 784) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.call (some 14) 182 [(.field (.var 0) 784), (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 14)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.set 15 (.load .ptr (.field (.field (.var 0) 784) 0))) (.seq (.ite (.var 10) (.seq (.store (.int ⟨64, false⟩) (.field (.field (.var 0) 752) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.call (some 16) 182 [(.field (.var 0) 752), (.bin .mul (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 16)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.set 17 (.load .ptr (.field (.field (.var 0) 752) 0))) (.seq (.set 18 (.load .ptr (.field (.field (.var 0) 120) 0))) (.seq (.seq (.set 19 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop1) (.seq (.set 21 (.call 13 [(.cast ⟨32, false⟩ (.var 1))])) (.seq (.call (some 22) 182 [(.field (.var 0) 816), (.var 21), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 22)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call none 18 [(.const (.ptr 1023 0)), (.const (.int ⟨32, true⟩ 0)), (.const (.int ⟨64, false⟩ 8))]) (.seq (.store .ptr (.field (.const (.ptr 1023 0)) 0) (.var 17)) (.seq (.store (.int ⟨32, false⟩) (.field (.const (.ptr 1023 0)) 8) (.cast ⟨32, false⟩ (.var 1))) (.seq (.store .ptr (.field (.const (.ptr 1023 0)) 32) (.var 15)) (.seq (.store (.int ⟨32, false⟩) (.field (.const (.ptr 1023 0)) 40) (.bin .mul (some ⟨32, false⟩) (.var 13) (.const (.int ⟨32, false⟩ 3)))) (.seq (.store .ptr (.field (.const (.ptr 1023 0)) 48) (.load .ptr (.field (.field (.var 0) 816) 0))) (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1023 0)) 56) (.var 21)) (.seq (.call none 177 [(.const (.ptr 1023 0)), (.const (.ptr 1024 0))]) (.seq (.set 13 (.load (.int ⟨32, false⟩) (.field (.const (.ptr 1024 0)) 8))) (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨32, false⟩) (.field (.const (.ptr 1024 0)) 16))) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) (.call none 183 [(.var 0), (.const (.ptr 4096 58))]) .skip))))))))))))))))))) (.seq (.call none 183 [(.var 0), (.const (.ptr 4096 113))]) (.seq (.set 25 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop2))) (.seq (.ite (.bin .gt (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8))) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip) (.seq (.ite (.bin .gt (some ⟨32, false⟩) (.var 13) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.call (some 27) 182 [(.field (.var 0) 496), (.bin .add (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8)) (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))), (.load .ptr (.field (.var 0) 0))]) (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 27)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip) (.seq (.call (some 26) 57 [(.var 2), (.var 15), (.var 13), (.load .ptr (.field (.field (.var 0) 496) 0)), (.field (.field (.var 0) 496) 8), (.load (.int ⟨64, false⟩) (.field (.field (.var 0) 496) 16))]) (.ite (.un .lnot ⟨32, true⟩ (.var 26)) (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]))) .skip)))) .skip) (.seq (.seq (.set 28 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.emit_face_f_loop3) (.seq (.store (.int ⟨8, false⟩) (.field (.var 0) 488) (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))) (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))))))))))))))))

/-! Full-body dispatch of `emit_face_f`: after the `set 2` / `set 3` prefix,
    `do_tri = false` selects the non-triangulated branch and returns; otherwise
    the generated triangulated suffix executes.  Branch refinements are
    supplied as hypotheses. -/
theorem emit_face_f_full_dispatch_refines
    (s : State) (b cb arity : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity))
    (hm : s.mem b = some bblk) (hblen : 1280 ≤ bblk.length)
    (htri : (bblk.drop 112).take 1 = encodeLE 1 1)
    (hcorners : (bblk.drop 720).take 8 = encodeLE 8 (ptrPack (.ptr cb 0)))
    (harity : 3 < arity) (haritylt : arity < 4294967296) (hcb : cb < 4294967295)
    (hro : s.ro = false)
    (hTri : ∀ s3 : State, s3.locals 0 = some (.ptr b 0) → s3.ro = false →
      s3.locals 2 = some (.ptr cb 0) →
      s3.locals 3 = some (.int (⟨8, false⟩ : IntTy) 1) →
      ∃ sF, ExS Gen.prog s3 emitFaceTriBranchFull
        (.ret (some (.int (⟨8, false⟩ : IntTy) 1))) sF) :
    ∃ sF, ExS Gen.prog s Gen.emit_face_f.body
      (.ret (some (.int (⟨8, false⟩ : IntTy) 1))) sF := by
  obtain ⟨s2, hset2, hl2, hloc2, hmem2, hro2⟩ := emit_face_f_corners_load_refines
    s b cb bblk l0 hm (by omega : 728 ≤ bblk.length) hcorners hcb
  have hl0_2 : s2.locals 0 = some (.ptr b 0) := by simpa [hloc2] using l0
  have hl1_2 : s2.locals 1 = some (.int (⟨64, false⟩ : IntTy) arity) := by simpa [hloc2] using l1
  obtain ⟨s3, hset3, hl3, hloc3, hmem3, hro3⟩ := emit_face_f_set_do_tri_refines
    s2 b arity bblk hl0_2 hl1_2 (by simpa [hmem2] using hm)
    (by omega : 128 ≤ bblk.length) htri harity haritylt
  have hnot3 : EvE Gen.prog s3 (.un .lnot ⟨32, true⟩ (.var 3)) (boolVal false) :=
    EvE.un (EvE.var (p := Gen.prog) (s := s3) (i := 3)
      (v := .int (⟨8, false⟩ : IntTy) 1) hl3) (by simp [evalUn, truthy])
  have hl0_3 : s3.locals 0 = some (.ptr b 0) := by
    simpa [hloc3, hloc2] using l0
  obtain ⟨sF, ht⟩ := hTri s3 hl0_3 (hro3.trans (hro2.trans hro)) (by simpa [hloc3] using hl2) hl3
  refine ⟨sF, ?_⟩
  unfold Gen.emit_face_f
  exact ExS.seq hset2 (ExS.seq hset3 (ExS.seq
    (ExS.ite hnot3 (bc := false) (by simp [truthy, boolVal]) ExS.skip)
    (by simpa [emitFaceTriBranchFull] using ht)))

end Obj.C.Proofs
