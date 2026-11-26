import Obj.Core.TessInitRefine
/-!
# Full `tobj_tess_polygon_f` refinement — invalid-descriptor branch

Composes the verified result-initialisation helper with the generated null
`points` guard.  The branch returns `TOBJ_TESS_INVALID` (`2`) and leaves every
block except the result block untouched.
-/
namespace Obj.Core
open Obj.C

theorem tobj_tess_polygon_f_invalid_refines
    (m : Mem) (db rb : Nat) (dblk rblk : Block)
    (hdb : m db = some dblk) (hrb : m rb = some rblk)
    (hdl : dblk.length = 64) (hrl : rblk.length = 64)
    (hnull : dblk.take 8 = encodeLE 8 0)
    (hne : db ≠ rb) (hdb32 : db < 4294967295) (hrb32 : rb < 4294967295) :
    let L := frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0]
    let s : State := ⟨L, m, false⟩
    let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_f.body
      (.ret (some (.int IntTy.u32 2))) s' ∧
      s'.locals = L ∧ s'.mem rb = some (splice rblk 0 bytes) ∧
      (∀ b, b ≠ rb → s'.mem b = m b) := by
  dsimp only
  let L := frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0]
  let s : State := ⟨L, m, false⟩
  let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
  have hparams : Gen.tobj_tess_polygon_f.params = [0, 1] := rfl
  have hparamsI : Gen.tobj_tess_result_init_f.params = [0] := rfl
  have l0 : L 0 = some (.ptr db 0) := by
    simp [L, hparams, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfid : Gen.prog Gen.fid_tobj_tess_result_init_f =
      some Gen.tobj_tess_result_init_f := by
    rfl
  obtain ⟨s1, hs1, hs1loc, hs1mem, hs1ro⟩ :=
    tobj_tess_result_init_f_refines m rb rblk hrb hrl hrb32
  rcases s1 with ⟨l1, m1, ro1⟩
  simp only at hs1loc hs1mem hs1ro
  subst l1
  subst m1
  subst ro1
  have hs1' : ExS Gen.prog
      (⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0], m, false⟩ : State)
      Gen.tobj_tess_result_init_f.body .normal
      ⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0],
        m.upd rb (splice rblk 0 bytes), false⟩ := by
    simpa [bytes] using hs1
  have hcall : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_result_init_f [.var 1]) .normal
      (⟨L, m.upd rb (splice rblk 0 bytes), false⟩ : State) := by
    apply ExS.call (p := Gen.prog) (s := s) (f := Gen.fid_tobj_tess_result_init_f)
      (args := [.var 1]) (vs := [.ptr rb 0]) (fn := Gen.tobj_tess_result_init_f)
      (o := .normal) (s' := ⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0], m.upd rb (splice rblk 0 bytes), false⟩)
    · apply EvArgs.cons (EvE.var (by simp [s, L, hparams, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
      exact EvArgs.nil
    · exact hfid
    · simp [Gen.tobj_tess_result_init_f]
    · simpa [s, bytes] using hs1'
    · exact Or.inl rfl
  have hloadnull (mm : Mem) (hmm : mm db = some dblk) :
      load mm Ty.ptr (.ptr db 0) = .ok Val.null := by
    simp [load, hmm, readBytes, hnull, Ty.size, decodeLE_encodeLE, ptrUnpack, hdl]
  have ha : EvE Gen.prog (⟨L, m.upd rb (splice rblk 0 bytes), false⟩ : State)
      (Expr.un .lnot IntTy.i32 (.var 0)) (boolVal false) := by
    apply EvE.un (EvE.var l0)
    simp [evalUn, truthy]
  have hb : EvE Gen.prog (⟨L, m.upd rb (splice rblk 0 bytes), false⟩ : State)
      (Expr.un .lnot IntTy.i32 (Expr.load Ty.ptr (Expr.field (.var 0) 0))) (boolVal true) := by
    have hfield : EvE Gen.prog (⟨L, m.upd rb (splice rblk 0 bytes), false⟩ : State)
        (.field (.var 0) 0) (.ptr db 0) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb]
    apply EvE.un (EvE.load hfield (hloadnull _ (by simp [hne, hdb])))
    simp [evalUn, truthy]
  let s2 : State := ⟨L, m.upd rb (splice rblk 0 bytes), false⟩
  have hret : ExS Gen.prog s2 (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2)))))
      (.ret (some (.int IntTy.u32 2))) s2 := by
    apply ExS.ret
    apply EvE.cast (EvE.const (.int IntTy.i32 2))
    simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  have hguard : ExS Gen.prog s2
      (.ite ((Expr.un .lnot IntTy.i32 (.var 0)).lor
              (Expr.un .lnot IntTy.i32 (Expr.load Ty.ptr (Expr.field (.var 0) 0))))
        (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2))))) .skip)
      (.ret (some (.int IntTy.u32 2))) s2 := by
    exact ExS.ite (bc := true)
      (EvE.lor_false (bb := true) ha (by simp [truthy, boolVal]) hb (by simp [truthy, boolVal]))
      (by simp [truthy, boolVal]) hret
  refine ⟨⟨L, m.upd rb (splice rblk 0 bytes), false⟩, ?_, rfl, ?_, ?_⟩
  · unfold Gen.tobj_tess_polygon_f
    dsimp only
    exact ExS.seq hcall (ExS.seq_ret hguard)
  · simp [bytes, Mem.upd]
  · intro b hb
    simp [Mem.upd, hb]

end Obj.Core
