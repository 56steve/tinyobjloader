import Obj.C.Gen
import Obj.C.Logic
import Obj.Core.Exec
import Obj.C.Proofs.ObjTessAlign
import Obj.Core.PolygonFullRefine
/-!
# Full `tobj_tess_polygon_f` refinement — caller-provided buffers

Composes the generated prefix (result-init helper, descriptor guards, field
loads, scratch-size call, caller-buffer guard) with an execution proof of the
already-verified core function.  `core_f_polygon_refines` supplies `hcore`.
-/
namespace Obj.Core
open Obj.C Obj

theorem tobj_tess_polygon_f_caller_refines
    (m : Mem) (db rb pb ob oo sb : Nat)
    (dblk rblk pblk sblk oblk : Block) (n c cs st : Nat)
    (hdb : m db = some dblk) (hrb : m rb = some rblk)
    (hdl : dblk.length = 64) (hrl : rblk.length = 64)
    (hpts : dblk.take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c)
    (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0)))
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs)
    (hn3 : 3 ≤ n) (hnlt : n < 4294967296) (hclt : c < 4294967296) (hneed : (n - 2) * 3 < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hcs : Obj.C.Proofs.scratchRef n ≤ cs) (hcs64 : cs < 18446744073709551616)
    (hpbb : pb < 4294967295) (hob : ob < 4294967295)
    (hoo : oo < 4294967296) (hsb : sb < 4294967295)
    (hdb32 : db < 4294967295) (hrb32 : rb < 4294967295)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hsbrb : sb ≠ rb)
    (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hcore : ∃ sc', ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_polygon_core_f.params [.ptr db 0, .ptr rb 0],
        m.upd rb (splice rblk 0
          (encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2)), false⟩
      Gen.tobj_tess_polygon_core_f.body (.ret (some (.int IntTy.u32 st))) sc') :
    let L := frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0]
    let s : State := ⟨L, m, false⟩
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_f.body
      (.ret (some (.int IntTy.u32 st))) s' := by
  dsimp only
  have hnnot : ¬ n < 3 := by omega
  have hn2 : 2 ≤ n := by omega
  let L := frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0]
  let sfull : State := ⟨L, m, false⟩
  let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
  let s2 : State := ⟨L, m.upd rb (splice rblk 0 bytes), false⟩
  have hparams : Gen.tobj_tess_polygon_f.params = [0, 1] := rfl
  have hparamsI : Gen.tobj_tess_result_init_f.params = [0] := rfl
  have l0 : L 0 = some (.ptr db 0) := by
    simp [L, hparams, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : L 1 = some (.ptr rb 0) := by
    simp [L, hparams, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfid : Gen.prog Gen.fid_tobj_tess_result_init_f =
      some Gen.tobj_tess_result_init_f := by rfl
  obtain ⟨sA, hsA, hsAloc, hsAmem, hsAro⟩ :=
    tobj_tess_result_init_f_refines m rb rblk hrb hrl hrb32
  rcases sA with ⟨lA, mA, roA⟩
  simp only at hsAloc hsAmem hsAro
  subst lA; subst mA; subst roA
  have hsA' : ExS Gen.prog
      (⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0], m, false⟩ : State)
      Gen.tobj_tess_result_init_f.body .normal
      ⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0],
        m.upd rb (splice rblk 0 bytes), false⟩ := by
    simpa [bytes] using hsA
  have hinit : ExS Gen.prog sfull
      (.call none Gen.fid_tobj_tess_result_init_f [.var 1]) .normal s2 := by
    apply ExS.call (p := Gen.prog) (s := sfull)
      (f := Gen.fid_tobj_tess_result_init_f) (args := [.var 1])
      (vs := [.ptr rb 0]) (fn := Gen.tobj_tess_result_init_f) (o := .normal)
      (s' := ⟨frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0],
        m.upd rb (splice rblk 0 bytes), false⟩)
    · apply EvArgs.cons (EvE.var (by simp [sfull, L, hparams, frameLocals,
          List.idxOf?, List.findIdx?, List.findIdx?.go]))
      exact EvArgs.nil
    · exact hfid
    · simpa [hparamsI]
    · simpa [sfull, s2, bytes] using hsA'
    · exact Or.inl rfl
  have hpp : ptrPack (.ptr pb 0) < 2 ^ 64 := by
    simp [ptrPack]
    omega
  have hpp' : ptrPack (.ptr pb 0) < 18446744073709551616 := by simpa using hpp
  have hloadpoint (mm : Mem) (hmm : mm db = some dblk) :
      load mm Ty.ptr (.ptr db 0) = .ok (.ptr pb 0) := by
    simp [load, hmm, readBytes, hpts, Ty.size, decodeLE_encodeLE, ptrUnpack, hdl]
    rw [Nat.mod_eq_of_lt hpp']
    exact ptrUnpack_pack pb 0 (by omega)
  have ha : EvE Gen.prog s2 (Expr.un .lnot IntTy.i32 (.var 0)) (boolVal false) := by
    apply EvE.un (EvE.var l0)
    simp [evalUn, truthy]
  have hb : EvE Gen.prog s2
      (Expr.un .lnot IntTy.i32 (Expr.load Ty.ptr (Expr.field (.var 0) 0))) (boolVal false) := by
    have hfield : EvE Gen.prog s2 (.field (.var 0) 0) (.ptr db 0) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, Mem.upd, hdl]
    apply EvE.un (EvE.load hfield (hloadpoint _ (by simp [hne, hdb, s2, Mem.upd])))
    simp [evalUn, truthy]
  have hguard0 : ExS Gen.prog s2
      (.ite ((Expr.un .lnot IntTy.i32 (.var 0)).lor
              (Expr.un .lnot IntTy.i32 (Expr.load Ty.ptr (Expr.field (.var 0) 0))))
        (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2))))) .skip)
      .normal s2 := by
    exact ExS.ite (bc := false)
      (EvE.lor_false (bb := false) ha (by simp [truthy, boolVal]) hb (by simp [truthy, boolVal]))
      (by simp [truthy, boolVal]) ExS.skip
  have hloadn : load (m.upd rb (splice rblk 0 bytes)) (Ty.int IntTy.u32) (.ptr db 8) =
      .ok (.int IntTy.u32 n) := by
    simp [load, readBytes, hnb, Ty.size, IntTy.bytes, IntTy.u32, decodeLE_encodeLE, hdl,
      hne, hdb, hnlt, Nat.mod_eq_of_lt hnlt]
  let s3 : State := ⟨L.upd 2 (.int IntTy.u32 n), (m.upd rb (splice rblk 0 bytes)), false⟩
  have hset2 : ExS Gen.prog s2 (.set 2 (Expr.load (Ty.int IntTy.u32) (Expr.field (.var 0) 8)))
      .normal s3 := by
    have hfield : EvE Gen.prog s2 (.field (.var 0) 8) (.ptr db 8) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, Mem.upd, hdl]
    simpa [s3] using ExS.set (EvE.load hfield hloadn)
  have hnfalse : EvE Gen.prog s3
      (Expr.bin .lt (some IntTy.u32) (.var 2) (Expr.cast IntTy.u32 (Expr.const (.int IntTy.i32 3))))
      (boolVal false) := by
    apply EvE.bin (p := Gen.prog) (s := s3) (op := .lt) (t := some IntTy.u32)
      (a := Expr.var 2) (b := Expr.cast IntTy.u32 (Expr.const (.int IntTy.i32 3)))
      (va := .int IntTy.u32 n) (vb := .int IntTy.u32 3) (v := boolVal false)
    · exact EvE.var (p := Gen.prog) (s := s3) (i := 2) (v := .int IntTy.u32 n)
        (by simp [s3, Locals.upd])
    · exact EvE.cast (EvE.const (.int IntTy.i32 3))
        (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus])
    unfold evalBin evalBinInt binInt
    · simp (disch := omega) [evalBin, evalBinInt, binInt, isPtr, intOf, hn3, hn2, hnnot, IntTy.u32]
    try omega
  have hguard1 : ExS Gen.prog s3
      (.ite (Expr.bin .lt (some IntTy.u32) (.var 2) (Expr.cast IntTy.u32 (Expr.const (.int IntTy.i32 3))))
        (.ret (some (.cast IntTy.u32 (.const (.int IntTy.i32 2))))) .skip)
      .normal s3 := by
    exact ExS.ite (bc := false) hnfalse (by simp [truthy, boolVal]) ExS.skip
  have l2 : s3.locals 2 = some (.int IntTy.u32 n) := by simp [s3, Locals.upd]
  have hsub : EvE Gen.prog s3
      (.bin .sub (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 2)))
      (.int IntTy.u32 (n - 2)) := by
    apply EvE.bin (p := Gen.prog) (s := s3) (op := .sub) (t := some IntTy.u32)
      (a := Expr.var 2) (b := Expr.const (.int IntTy.u32 2))
      (va := .int IntTy.u32 n) (vb := .int IntTy.u32 2) (v := .int IntTy.u32 (n - 2))
    · exact EvE.var l2
    · exact EvE.const (.int IntTy.u32 2)
    · unfold evalBin evalBinInt binInt
      simp (disch := omega) [isPtr, intOf, hn3, hn2, hnlt, IntTy.u32]
  let s4 : State := ⟨s3.locals.upd 3 (.int IntTy.u32 (n - 2)), s3.mem, false⟩
  have hset3 : ExS Gen.prog s3
      (.set 3 (.bin .sub (some IntTy.u32) (.var 2) (.const (.int IntTy.u32 2))))
      .normal s4 := by
    simpa [s4] using ExS.set hsub
  have l3s : s4.locals 3 = some (.int IntTy.u32 (n - 2)) := by simp [s4, Locals.upd]
  have hmul : EvE Gen.prog s4
      (.bin .mul (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 3)))
      (.int IntTy.u32 ((n - 2) * 3)) := by
    apply EvE.bin (p := Gen.prog) (s := s4) (op := .mul) (t := some IntTy.u32)
      (a := Expr.var 3) (b := Expr.const (.int IntTy.u32 3))
      (va := .int IntTy.u32 (n - 2)) (vb := .int IntTy.u32 3)
      (v := .int IntTy.u32 ((n - 2) * 3))
    · exact EvE.var l3s
    · exact EvE.const (.int IntTy.u32 3)
    · unfold evalBin evalBinInt binInt
      simp (disch := omega) [isPtr, intOf, hn3, hn2, IntTy.u32]
      exact Nat.mod_eq_of_lt (by simpa [IntTy.u32, IntTy.modulus] using hneed)
  let s5 : State := ⟨s4.locals.upd 4 (.int IntTy.u32 ((n - 2) * 3)), s4.mem, false⟩
  have hset4 : ExS Gen.prog s4
      (.set 4 (.bin .mul (some IntTy.u32) (.var 3) (.const (.int IntTy.u32 3))))
      .normal s5 := by
    simpa [s5] using ExS.set hmul
  have l2s5 : s5.locals 2 = some (.int IntTy.u32 n) := by simp [s5, s4, s3, Locals.upd]
  have hscrEv : EvE Gen.prog s5 (.call Gen.fid_tobj_tess_scratch_size [.var 2])
      (.int IntTy.u64 (Obj.C.Proofs.scratchRef n)) :=
    Obj.C.Proofs.tobj_tess_scratch_size_call s5 (.var 2) n (EvE.var l2s5) hnlt
  let s6 : State := ⟨s5.locals.upd 5 (.int IntTy.u64 (Obj.C.Proofs.scratchRef n)), s5.mem, false⟩
  have hscr : ExS Gen.prog s5 (.set 5 (.call Gen.fid_tobj_tess_scratch_size [.var 2]))
      .normal s6 := by
    simpa [s6] using ExS.set hscrEv
  have hloadout : EvE Gen.prog s6 (.load Ty.ptr (Expr.field (.var 0) 32)) (.ptr ob oo) := by
    have hfield : EvE Gen.prog s6 (.field (.var 0) 32) (.ptr db 32) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, s3, s4, s5, s6, Mem.upd, hdl]
    apply EvE.load hfield
    simp [load, readBytes, hout, Ty.size, decodeLE_encodeLE, ptrUnpack, hdl, s6, s5, s4, s3, s2, Mem.upd, hne, hdb]
    rw [Nat.mod_eq_of_lt (by simpa using (Obj.C.Proofs.ptrPack_lt ob oo hob hoo))]
    exact ptrUnpack_pack ob oo hoo
  have hcapv : EvE Gen.prog s6 (Expr.load (Ty.int IntTy.u32) (Expr.field (.var 0) 40))
      (.int IntTy.u32 c) := by
    have hfield : EvE Gen.prog s6 (.field (.var 0) 40) (.ptr db 40) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, s3, s4, s5, s6, Mem.upd, hdl]
    apply EvE.load hfield
    simp [load, readBytes, hcap, Ty.size, IntTy.bytes, IntTy.u32, decodeLE_encodeLE, hdl,
      s6, s5, s4, s3, s2, Mem.upd, hne, hdb, hclt, Nat.mod_eq_of_lt hclt]
  have hgc : EvE Gen.prog s6
      (Expr.bin .ge (some IntTy.u32) (Expr.load (Ty.int IntTy.u32) (Expr.field (.var 0) 40))
        (Expr.var 4)) (boolVal true) := by
    apply EvE.bin (p := Gen.prog) (s := s6) (op := .ge) (t := some IntTy.u32)
      (a := Expr.load (Ty.int IntTy.u32) (Expr.field (.var 0) 40)) (b := Expr.var 4)
      (va := .int IntTy.u32 c) (vb := .int IntTy.u32 ((n - 2) * 3)) (v := boolVal true) hcapv
      (EvE.var (p := Gen.prog) (s := s6) (i := 4)
        (v := .int IntTy.u32 ((n - 2) * 3)) (by simp [s6, s5, s4, Locals.upd]))
    unfold evalBin evalBinInt binInt
    simp (disch := omega) [evalBin, evalBinInt, binInt, isPtr, intOf, hcbig, IntTy.u32]
    try omega
  have hloadscratch : EvE Gen.prog s6 (.load Ty.ptr (Expr.field (.var 0) 48)) (.ptr sb 0) := by
    have hfield : EvE Gen.prog s6 (.field (.var 0) 48) (.ptr db 48) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, s3, s4, s5, s6, Mem.upd, hdl]
    apply EvE.load hfield
    simp [load, readBytes, hsptr, Ty.size, decodeLE_encodeLE, ptrUnpack, hdl, s6, s5, s4, s3, s2, Mem.upd, hne, hdb]
    have hs0 : 0 < 4294967296 := by omega
    simpa [ptrUnpack, Nat.mod_eq_of_lt (by simpa using (Obj.C.Proofs.ptrPack_lt sb 0 hsb hs0))]
      using ptrUnpack_pack sb 0 hs0
  have hscapv : EvE Gen.prog s6 (Expr.load (Ty.int IntTy.u64) (Expr.field (.var 0) 56))
      (.int IntTy.u64 cs) := by
    have hfield : EvE Gen.prog s6 (.field (.var 0) 56) (.ptr db 56) := by
      apply EvE.field (EvE.var l0)
      simp [ptrAddN, hne, hdb, s2, s3, s4, s5, s6, Mem.upd, hdl]
    apply EvE.load hfield
    simp [load, readBytes, hscap, Ty.size, IntTy.bytes, IntTy.u64, decodeLE_encodeLE, hdl,
      s6, s5, s4, s3, s2, Mem.upd, hne, hdb, hcs64, Nat.mod_eq_of_lt hcs64]
  have hgs : EvE Gen.prog s6
      (Expr.bin .ge (some IntTy.u64) (Expr.load (Ty.int IntTy.u64) (Expr.field (.var 0) 56))
        (Expr.var 5)) (boolVal true) := by
    apply EvE.bin (p := Gen.prog) (s := s6) (op := .ge) (t := some IntTy.u64)
      (a := Expr.load (Ty.int IntTy.u64) (Expr.field (.var 0) 56)) (b := Expr.var 5)
      (va := .int IntTy.u64 cs) (vb := .int IntTy.u64 (Obj.C.Proofs.scratchRef n)) (v := boolVal true) hscapv
      (EvE.var (p := Gen.prog) (s := s6) (i := 5)
        (v := .int IntTy.u64 (Obj.C.Proofs.scratchRef n)) (by simp [s6, Locals.upd]))
    unfold evalBin evalBinInt binInt
    simp (disch := omega) [evalBin, evalBinInt, binInt, isPtr, intOf, hcs, IntTy.u64]
    try omega
  rcases hcore with ⟨sc', hcoreEx⟩
  have hguard : ExS Gen.prog s6
      (.ite (.land (.land (.land (.load Ty.ptr (Expr.field (.var 0) 32))
              (Expr.bin .ge (some IntTy.u32) (Expr.load (Ty.int IntTy.u32) (Expr.field (.var 0) 40)) (Expr.var 4)))
            (.load Ty.ptr (Expr.field (.var 0) 48)))
          (Expr.bin .ge (some IntTy.u64) (Expr.load (Ty.int IntTy.u64) (Expr.field (.var 0) 56)) (Expr.var 5)))
        (.seq (.call (some 6) Gen.fid_tobj_tess_polygon_core_f [(.var 0), (.var 1)])
          (.ret (some (.var 6)))) .skip)
      (.ret (some (.int IntTy.u32 st)))
      (⟨s6.locals.upd 6 (.int IntTy.u32 st), sc'.mem, false⟩ : State) := by
    have hc1 : EvE Gen.prog s6 (.load Ty.ptr (Expr.field (.var 0) 32)) (.ptr ob oo) := hloadout
    have hc3 : EvE Gen.prog s6 (.load Ty.ptr (Expr.field (.var 0) 48)) (.ptr sb 0) := hloadscratch
    apply ExS.ite (bc := true)
      (EvE.land_true (bb := true) (EvE.land_true (bb := true) (EvE.land_true (bb := true) hc1 (by simp [truthy, boolVal]) hgc (by simp [truthy, boolVal]))
        (by simp [truthy, boolVal]) hc3 (by simp [truthy, boolVal])) (by simp [truthy, boolVal]) hgs (by simp [truthy, boolVal]))
      (by simp [truthy, boolVal])
    have hcoreCall : ExS Gen.prog s6
        (.call (some 6) Gen.fid_tobj_tess_polygon_core_f [(.var 0), (.var 1)])
        .normal
        (⟨s6.locals.upd 6 (.int IntTy.u32 st), sc'.mem, false⟩ : State) := by
      apply ExS.call_dst (p := Gen.prog) (s := s6) (f := Gen.fid_tobj_tess_polygon_core_f) (d := 6) (v := .int IntTy.u32 st)
        (args := [.var 0, .var 1]) (vs := [.ptr db 0, .ptr rb 0])
        (fn := Gen.tobj_tess_polygon_core_f)
        (s' := sc')
      · apply EvArgs.cons (EvE.var (by simp [s6, s5, s4, s3, s2, sfull, L, hparams,
            frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        apply EvArgs.cons (EvE.var (by simp [s6, s5, s4, s3, s2, sfull, L, hparams,
            frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        exact EvArgs.nil
      · rfl
      · simp [Gen.tobj_tess_polygon_core_f]
      · simpa [s6, s5, s4, s3, s2, bytes] using hcoreEx
    have hretv : ExS Gen.prog (⟨s6.locals.upd 6 (.int IntTy.u32 st), sc'.mem, false⟩ : State)
        (.ret (some (.var 6))) (.ret (some (.int IntTy.u32 st)))
        (⟨s6.locals.upd 6 (.int IntTy.u32 st), sc'.mem, false⟩ : State) := by
      apply ExS.ret
      exact EvE.var (by simp [Locals.upd])
    exact ExS.seq hcoreCall hretv
  refine ⟨⟨s6.locals.upd 6 (.int IntTy.u32 st), sc'.mem, false⟩, ?_⟩
  unfold Gen.tobj_tess_polygon_f
  dsimp only
  exact ExS.seq hinit (ExS.seq hguard0 (ExS.seq hset2 (ExS.seq hguard1
    (ExS.seq hset3 (ExS.seq hset4 (ExS.seq hscr (ExS.seq_ret hguard)))))))


end Obj.Core
