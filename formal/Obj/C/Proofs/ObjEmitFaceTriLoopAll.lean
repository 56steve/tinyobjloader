import Obj.C.Proofs.ObjEmitFaceTriLoop
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

def emit_face_f_loop0_body : Stmt := match Gen.emit_face_f_loop0 with
  | .loop b _ => b
  | _ => .skip

def emit_face_f_loop0_step : Stmt := match Gen.emit_face_f_loop0 with
  | .loop _ t => t
  | _ => .skip

/-! The vertex-validation loop of `emit_face_f` when every corner index is
    valid: it runs `arity` iterations, leaves `idx10 = 1` and exits normally. -/
theorem emit_face_f_loop0_all_valid
    (s : State) (cb arity numv : Nat) (cblk : Block)
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ arity))
    (l2 : s.locals 2 = some (.ptr cb 0))
    (l9 : s.locals 9 = some (.int ⟨64, false⟩ numv))
    (l10 : s.locals 10 = some (.int ⟨8, false⟩ 1))
    (l11 : s.locals 11 = some (.int ⟨64, false⟩ 0))
    (hm : s.mem cb = some cblk)
    (hcells : ∀ i, i < arity → ∃ vi, Obj.Core.Cell cblk (12 * i) 4 vi ∧
      vi < numv ∧ vi < 2147483648)
    (harity : arity < 4294967296) (hnumv : numv < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f_loop0 .normal s' ∧
      s'.locals 10 = some (.int ⟨8, false⟩ 1) ∧
      s'.locals 11 = some (.int ⟨64, false⟩ arity) := by
  let P : Nat → State → Prop := fun j t =>
    j ≤ arity ∧ t.locals 11 = some (.int ⟨64, false⟩ (arity - j)) ∧
    t.locals 10 = some (.int ⟨8, false⟩ 1) ∧ t.locals 1 = some (.int ⟨64, false⟩ arity) ∧
    t.locals 2 = some (.ptr cb 0) ∧ t.locals 9 = some (.int ⟨64, false⟩ numv) ∧
    t.mem = s.mem
  have hP : P arity s := by
    refine ⟨by omega, ?_, l10, l1, l2, l9, rfl⟩
    simpa [Nat.sub_self] using l11
  have hstep : ∀ k t, P (k + 1) t → ∃ s1 s2,
      ExS Gen.prog t emit_face_f_loop0_body .normal s1 ∧
      ExS Gen.prog s1 emit_face_f_loop0_step .normal s2 ∧ P k s2 := by
    intro k t ht
    rcases ht with ⟨hle, hl11, hl10, hl1, hl2, hl9, hmem⟩
    have hkpos : 0 < k + 1 := by omega
    let i := arity - (k + 1)
    have hi : i < arity := by omega
    obtain ⟨vi, hcell, hviNumv, hviPos⟩ := hcells i hi
    rcases hcell with ⟨hcellLen, hcellEq, hviLt⟩
    have hk : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 11) (.var 1)) (boolVal true) := by
      exact EvE.bin (EvE.var (p := Gen.prog) (s := t) (i := 11)
          (v := .int ⟨64, false⟩ i) hl11)
        (EvE.var (p := Gen.prog) (s := t) (i := 1)
          (v := .int ⟨64, false⟩ arity) hl1)
        (by simpa [evalBin, u64, IntTy.u64, hi] using (u64_lt_val i arity))
    have hcbLong : 12 * i ≤ cblk.length := by omega
    have hidx : EvE Gen.prog t (.index (.var 2) (.var 11) 12) (.ptr cb (12 * i)) := by
      apply EvE.index
      · exact EvE.var (p := Gen.prog) (s := t) (i := 2) (v := .ptr cb 0) hl2
      · exact EvE.var hl11
      · have hcond : (arity - (k + 1)) * 12 ≤ cblk.length := by
          simpa [i, Nat.mul_comm] using hcbLong
        simp [ptrAddN, hmem, hm, hcond, i, Nat.mul_comm]
    have hfield : EvE Gen.prog t (.field (.index (.var 2) (.var 11) 12) 0) (.ptr cb (12 * i)) :=
      EvE.field hidx (by
        have hcond : (arity - (k + 1)) * 12 ≤ cblk.length := by
          simpa [i, Nat.mul_comm] using hcbLong
        simp [ptrAddN, hmem, hm, hcond, i, Nat.mul_comm])
    have hload : EvE Gen.prog t
        (.load (Ty.int ⟨32, true⟩) (.field (.index (.var 2) (.var 11) 12) 0))
        (.int ⟨32, true⟩ vi) := by
      apply EvE.load hfield
      have hc : Obj.Core.Cell cblk (12 * i) 4 vi := ⟨hcellLen, hcellEq, hviLt⟩
      simpa using (Obj.Core.load_int_cell t.mem cb (12 * i) vi
        (⟨32, true⟩ : IntTy) cblk (by simpa [hmem] using hm) hc)
    let t1 : State := { t with locals := t.locals.upd 12 (.int ⟨32, true⟩ vi) }
    have hset12 : ExS Gen.prog t
        (.set 12 (.load (Ty.int ⟨32, true⟩) (.field (.index (.var 2) (.var 11) 12) 0))) .normal t1 :=
      ExS.set hload
    have hv12 : EvE Gen.prog t1 (.var 12) (.int ⟨32, true⟩ vi) := by
      exact EvE.var (by simpa [t1, Locals.upd, i] using hl11)
    have hvcast : EvE Gen.prog t1 (.cast ⟨64, false⟩ (.var 12)) (.int ⟨64, false⟩ vi) := by
      apply EvE.cast hv12
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : vi < 18446744073709551616), show ¬ 2147483648 ≤ vi by omega]
    have hv9 : EvE Gen.prog t1 (.var 9) (.int ⟨64, false⟩ numv) := by
      exact EvE.var (by simpa [t1] using hl9)
    have hlt0 : EvE Gen.prog t1 (.bin .lt (some ⟨32, true⟩) (.var 12)
        (.const (.int ⟨32, true⟩ 0))) (boolVal false) := by
      exact EvE.bin hv12 (EvE.const _) (by simpa [evalBin, hviPos] using
        (i32_lt_val vi 0 hviPos (by omega)))
    have hge : EvE Gen.prog t1 (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 12)) (.var 9))
        (boolVal false) := by
      have hnotge : ¬ vi ≥ numv := by omega
      exact EvE.bin hvcast hv9 (by simpa [hnotge, Obj.C.Proofs.u64] using (u64_ge_val vi numv))
    have hlor : EvE Gen.prog t1
        (.lor (.bin .lt (some ⟨32, true⟩) (.var 12) (.const (.int ⟨32, true⟩ 0)))
          (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 12)) (.var 9)))
        (boolVal false) := EvE.lor_false hlt0 (by simp [truthy, boolVal]) hge (by rfl)
    have hskip : ExS Gen.prog t1
        (.ite (.lor (.bin .lt (some ⟨32, true⟩) (.var 12) (.const (.int ⟨32, true⟩ 0)))
          (.bin .ge (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 12)) (.var 9)))
          (.seq (.set 10 (.cond (.const (.int ⟨32, true⟩ 0))
            (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))) .brk) .skip)
        .normal t1 := ExS.ite hlor (bc := false) (by simp [truthy, boolVal]) ExS.skip
    have hbody : ExS Gen.prog t emit_face_f_loop0_body .normal t1 := by
      apply ExS.ite (vc := boolVal true) (bc := true) hk (by rfl)
      exact ExS.seq hset12 hskip
    have hstepv : EvE Gen.prog t1 (.var 11) (.int ⟨64, false⟩ i) := by
      exact EvE.var (by simpa [t1, Locals.upd, i] using hl11)
    have haddc : EvE Gen.prog t1 (.cast ⟨64, false⟩ (.var 11)) (.int ⟨64, false⟩ i) := by
      apply EvE.cast hstepv
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : i < 18446744073709551616)]
    have hadd : EvE Gen.prog t1
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 11))
          (.const (.int ⟨64, false⟩ 1))) (.int ⟨64, false⟩ (i + 1)) :=
      EvE.bin haddc (EvE.const _) (u64_add_val i 1 (by omega))
    have hcastadd : EvE Gen.prog t1 (.cast ⟨64, false⟩
        (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 11))
          (.const (.int ⟨64, false⟩ 1)))) (.int ⟨64, false⟩ (i + 1)) := by
      apply EvE.cast hadd
      simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus,
        Nat.mod_eq_of_lt (by omega : i + 1 < 18446744073709551616)]
    let t2 : State := { t1 with locals := t1.locals.upd 11 (.int ⟨64, false⟩ (i + 1)) }
    have hstepEx : ExS Gen.prog t1 emit_face_f_loop0_step .normal t2 :=
      ExS.set hcastadd
    refine ⟨t1, t2, hbody, hstepEx, ?_⟩
    refine ⟨by omega, ?_, ?_, hl1, hl2, hl9, ?_⟩
    · simp [t2, t1, Locals.upd]
      omega
    · simpa [t2, t1, Locals.upd, hmem] using hl10
    · simp [t2, t1, Locals.upd, hmem]
  have hexit : ∀ t, P 0 t → ∃ s1, ExS Gen.prog t emit_face_f_loop0_body .brk s1 ∧
      s1.locals 10 = some (.int ⟨8, false⟩ 1) ∧
      s1.locals 11 = some (.int ⟨64, false⟩ arity) := by
    intro t ht
    rcases ht with ⟨_, hl11, hl10, hl1, hl2, hl9, hmem⟩
    have hk : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 11) (.var 1)) (boolVal false) := by
      exact EvE.bin (EvE.var (p := Gen.prog) (s := t) (i := 11)
          (v := .int ⟨64, false⟩ arity) (by simpa [Nat.sub_zero] using hl11))
        (EvE.var (p := Gen.prog) (s := t) (i := 1)
          (v := .int ⟨64, false⟩ arity) hl1)
        (by simpa [evalBin, u64, IntTy.u64] using (u64_lt_val arity arity))
    refine ⟨t, ?_, hl10, by simpa using hl11⟩
    apply ExS.ite (vc := boolVal false) (bc := false) hk (by simp [truthy, boolVal])
    exact ExS.brk
  obtain ⟨sf, hloop, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun t => t.locals 10 = some (.int ⟨8, false⟩ 1) ∧
      t.locals 11 = some (.int ⟨64, false⟩ arity)) hP hstep
    (by intro t ht; exact hexit t ht)
  refine ⟨sf, ?_, hq.1, hq.2⟩
  simpa [Gen.emit_face_f_loop0, emit_face_f_loop0_body,
    emit_face_f_loop0_step] using hloop

end Obj.C.Proofs
