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

/-- Invalid descriptor: non-null `points` but `desc->n < 3`. -/
theorem tobj_tess_polygon_f_invalid_n_refines
    (m : Mem) (db rb pb : Nat) (dblk rblk : Block) (n : Nat)
    (hdb : m db = some dblk) (hrb : m rb = some rblk)
    (hdl : dblk.length = 64) (hrl : rblk.length = 64)
    (hpoints : dblk.take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpb32 : pb < 4294967295)
    (hnbytes : (dblk.drop 8).take 4 = encodeLE 4 n) (hnlt : n < 3)
    (hn32 : n < 4294967296)
    (hne : db ≠ rb) (hdb32 : db < 4294967295) (hrb32 : rb < 4294967295) :
    let L := frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0]
    let s : State := ⟨L, m, false⟩
    let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_f.body
      (.ret (some (.int IntTy.u32 2))) s' ∧
      s'.locals 2 = some (.int IntTy.u32 n) ∧ s'.mem rb = some (splice rblk 0 bytes) ∧
      (∀ b, b ≠ rb → s'.mem b = m b) := by
  dsimp only
  let L := frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0]
  let s : State := ⟨L, m, false⟩
  let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
  let s2 : State := ⟨L, m.upd rb (splice rblk 0 bytes), false⟩
  have hparams : Gen.tobj_tess_polygon_f.params = [0, 1] := rfl
  have hparamsI : Gen.tobj_tess_result_init_f.params = [0] := rfl
  have l0 : L 0 = some (.ptr db 0) := by
    simp [L, hparams, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfid : Gen.prog Gen.fid_tobj_tess_result_init_f =
      some Gen.tobj_tess_result_init_f := by rfl
  obtain ⟨s1, hs1, hs1loc, hs1mem, hs1ro⟩ :=
    tobj_tess_result_init_f_refines m rb rblk hrb hrl hrb32
  rcases s1 with ⟨l1, m1, ro1⟩
  simp only at hs1loc hs1mem hs1ro
  subst l1; subst m1; subst ro1
  have hs1' : ExS Gen.prog
      (⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0], m, false⟩ : State)
      Gen.tobj_tess_result_init_f.body .normal
      ⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0],
        m.upd rb (splice rblk 0 bytes), false⟩ := by
    simpa [bytes] using hs1
  have hcall : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_result_init_f [.var 1]) .normal s2 := by
    apply ExS.call (p := Gen.prog) (s := s) (f := Gen.fid_tobj_tess_result_init_f)
      (args := [.var 1]) (vs := [.ptr rb 0]) (fn := Gen.tobj_tess_result_init_f)
      (o := .normal)
      (s' := ⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0],
        m.upd rb (splice rblk 0 bytes), false⟩)
    · apply EvArgs.cons (EvE.var (by simp [s, L, hparams, frameLocals,
          List.idxOf?, List.findIdx?, List.findIdx?.go]))
      exact EvArgs.nil
    · exact hfid
    · simpa [hparamsI]
    · simpa [s, bytes] using hs1'
    · exact Or.inl rfl
  have hpp : ptrPack (.ptr pb 0) < 2 ^ 64 := by
    simp [ptrPack]
    omega
  have hpp' : ptrPack (.ptr pb 0) < 18446744073709551616 := by simpa using hpp
  have hloadpoint (mm : Mem) (hmm : mm db = some dblk) :
      load mm Ty.ptr (.ptr db 0) = .ok (.ptr pb 0) := by
    simp [load, hmm, readBytes, hpoints, Ty.size, decodeLE_encodeLE, ptrUnpack, hdl]
    rw [Nat.mod_eq_of_lt hpp']
    exact ptrUnpack_pack pb 0 (by omega)
  have ha : EvE Gen.prog s2 (Expr.un .lnot IntTy.i32 (.var 0)) (boolVal false) := by
    apply EvE.un (EvE.var l0)
    simp [evalUn, truthy]
  have hb : EvE Gen.prog s2
      (Expr.un .lnot IntTy.i32 (Expr.load Ty.ptr (Expr.field (.var 0) 0))) (boolVal false) := by
    have hfield : EvE Gen.prog s2 (.field (.var 0) 0) (.ptr db 0) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, Mem.upd]
    apply EvE.un (EvE.load hfield (hloadpoint _ (by simp [hne, hdb, s2, Mem.upd])))
    simp [evalUn, truthy]
  have hguide : ExS Gen.prog s2
      (.ite ((Expr.un .lnot IntTy.i32 (.var 0)).lor
              (Expr.un .lnot IntTy.i32 (Expr.load Ty.ptr (Expr.field (.var 0) 0))))
        (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2))))) .skip)
      .normal s2 := by
    apply ExS.ite (bc := false) (EvE.lor_false (bb := false) ha (by simp [truthy, boolVal]) hb
      (by simp [truthy, boolVal])) (by simp [truthy, boolVal])
    exact ExS.skip
  have hloadn : load (m.upd rb (splice rblk 0 bytes)) (Ty.int IntTy.u32) (.ptr db 8) =
      .ok (.int IntTy.u32 n) := by
    simp [load, readBytes, hnbytes, Ty.size, IntTy.bytes, IntTy.u32, decodeLE_encodeLE, hdl,
      hne, hdb, hn32, Nat.mod_eq_of_lt hn32]
  have hset : ExS Gen.prog s2 (.set 2 (Expr.load (Ty.int IntTy.u32) (Expr.field (.var 0) 8)))
      .normal ⟨s2.locals.upd 2 (.int IntTy.u32 n), s2.mem, false⟩ := by
    have hfield : EvE Gen.prog s2 (.field (.var 0) 8) (.ptr db 8) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, Mem.upd, hdl]
    exact ExS.set (EvE.load hfield hloadn)
  let s3 : State := ⟨s2.locals.upd 2 (.int IntTy.u32 n), s2.mem, false⟩
  have hnlt_ev : EvE Gen.prog s3
      (Expr.bin .lt (some IntTy.u32) (.var 2) (Expr.cast IntTy.u32 (.const (.int IntTy.i32 3))))
      (boolVal true) := by
    apply EvE.bin (p := Gen.prog) (s := s3) (op := .lt) (t := some IntTy.u32)
      (a := Expr.var 2) (b := Expr.cast IntTy.u32 (Expr.const (.int IntTy.i32 3)))
      (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := boolVal true)
    · exact EvE.var (p := Gen.prog) (s := s3) (i := 2) (v := .int IntTy.u32 n)
        (by simp [s3, Locals.upd])
    · exact EvE.cast (EvE.const (.int IntTy.i32 3))
        (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus])
    · simp [evalBin, evalBinInt, binInt, isPtr, intOf, hnlt, hn32, IntTy.u32]
  have hret : ExS Gen.prog s3
      (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2)))))
      (.ret (some (.int IntTy.u32 2))) s3 := by
    apply ExS.ret
    apply EvE.cast (EvE.const (.int IntTy.i32 2))
    simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  have hguardn : ExS Gen.prog s3
      (.ite (Expr.bin .lt (some IntTy.u32) (.var 2) (Expr.cast IntTy.u32 (.const (.int IntTy.i32 3))))
        (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2))))) .skip)
      (.ret (some (.int IntTy.u32 2))) s3 := by
    exact ExS.ite (bc := true) hnlt_ev (by simp [truthy, boolVal]) hret
  refine ⟨s3, ?_, ?_, ?_, ?_⟩
  · unfold Gen.tobj_tess_polygon_f
    dsimp only
    exact ExS.seq hcall (ExS.seq hguide (ExS.seq hset (ExS.seq_ret hguardn)))
  · simp [s3, Locals.upd]
  · simp [s3, s2, bytes, Mem.upd]
  · intro b hb
    simp [s3, s2, Mem.upd, hb]

end Obj.Core
