import Obj.C.Proofs.ObjEmitFaceFanInst
import Obj.C.Proofs.ObjEmitFace
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_loop2_fan
    (s : State) (tri ntri : Nat) (triBlk : Block)
    (l13 : s.locals 13 = some (.int IntTy.u32 ntri))
    (l15 : s.locals 15 = some (.ptr tri 0))
    (l25 : s.locals 25 = some (.int IntTy.u32 0))
    (htri : s.mem tri = some triBlk)
    (hlen : 12 * ntri ≤ triBlk.length)
    (hntri : ntri < 4294967296) (hntri2 : ntri + 3 < 4294967296)
    (h3ntri : 3 * ntri < 4294967296) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.emit_face_f_loop2 .normal s' ∧
      s'.mem tri = some (fanBlock triBlk 0 ntri) ∧
      s'.locals 25 = some (.int IntTy.u32 ntri) := by
  let P : Nat → State → Prop := fun j t =>
    ∃ k, t.locals 25 = some (.int IntTy.u32 k) ∧ j + k = ntri ∧
      t.locals 13 = some (.int IntTy.u32 ntri) ∧
      t.locals 15 = some (.ptr tri 0) ∧ t.ro = false ∧
      t.mem tri = some (fanBlock triBlk 0 k)
  let Q : State → Prop := fun t =>
    t.mem tri = some (fanBlock triBlk 0 ntri) ∧ t.locals 25 = some (.int IntTy.u32 ntri)
  have hinv : P ntri s := ⟨0, l25, by omega, l13, l15, hro, by simpa [fanBlock] using htri⟩
  have hL : ∀ k, k ≤ ntri → (fanBlock triBlk 0 k).length = triBlk.length := by
    intro k hk
    exact fanBlock_length triBlk 0 k (by omega)
  have hlenFB : ∀ k, k ≤ ntri → 12*ntri ≤ (fanBlock triBlk 0 k).length := by
    intro k hk; rw [hL k hk]; exact hlen
  have hval (t : State) (k q : Nat) (h25 : t.locals 25 = some (.int IntTy.u32 k))
      (hk : k ≤ ntri) (hq : q < 3) : EvE Gen.prog t
        (.bin .add (some IntTy.u32) (.var 25) (.cast IntTy.u32 (.const (.int IntTy.i32 q))))
        (.int IntTy.u32 (k + q)) := by
    apply EvE.bin (EvE.var h25)
      (EvE.cast (p := Gen.prog) (s := t) (t := IntTy.u32) (va := Val.int IntTy.i32 q) (v := Val.int IntTy.u32 q)
        (EvE.const (.int IntTy.i32 q))
        (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32,
          Nat.mod_eq_of_lt (by omega : q < 4294967296), show ¬ 2147483648 ≤ q by omega]))
      (by simpa [evalBin, u32, IntTy.u32] using (u32_add_val k q (by omega)))
  have hcast0 (t : State) : EvE Gen.prog t (.cast IntTy.u32 (.const (.int IntTy.i32 0))) (.int IntTy.u32 0) :=
    EvE.cast (p := Gen.prog) (s := t) (t := IntTy.u32) (va := Val.int IntTy.i32 0) (v := Val.int IntTy.u32 0)
      (EvE.const (.int IntTy.i32 0)) (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32])
  have hstep : ∀ j t, P (j+1) t →
      (∃ s1, ExS Gen.prog t emitFaceFanBody .brk s1 ∧ Q s1) ∨
      (∃ s1 s2, ExS Gen.prog t emitFaceFanBody .normal s1 ∧
        ExS Gen.prog s1 emitFaceFanStep .normal s2 ∧ P j s2) := by
    intro j t ht
    obtain ⟨k, h25, hjk, ht13, ht15, ht_ro, hmem⟩ := ht
    have hklt : k < ntri := by omega
    have hk : k ≤ ntri := by omega
    have hkmul : 12*k ≤ 12*ntri := Nat.mul_le_mul_left 12 hk
    have hcond : EvE Gen.prog t (.bin .lt (some IntTy.u32) (.var 25) (.var 13)) (boolVal true) := by
      exact EvE.bin (EvE.var h25) (EvE.var ht13)
        (by simpa [evalBin, u32, IntTy.u32, hklt] using (u32_lt_val k ntri (by omega) hntri))
    let t1 : State := ⟨t.locals, t.mem.upd tri (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)), t.ro⟩
    have haddr0 : EvE Gen.prog t (.index (.var 15) (.bin .add (some IntTy.u32)
        (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
        (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) 4) (.ptr tri (12*k + 4*0)) :=
      emit_face_f_fan_addr t tri ntri k 0 (fanBlock triBlk 0 k) ht15 h25 hmem hk hklt (by omega) hntri h3ntri (hlenFB k hk)
    have hstore0 : ExS Gen.prog t
        (.store (Ty.int IntTy.u32) (.index (.var 15) (.bin .add (some IntTy.u32)
          (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
          (.cast IntTy.u32 (.const (.int IntTy.i32 0)))) 4) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
        .normal t1 := by
      apply ExS.store haddr0 (hcast0 t) ht_ro
      rw [Obj.Core.store_int_cell (m := t.mem) (b := tri) (o := 12*k+4*0) (v := 0) (t := IntTy.u32)
        (blk := fanBlock triBlk 0 k) hmem
        (by
        have hb := emit_face_f_fan_store_bound (hlenFB k hk) hklt (by omega : 0 < 3)
        have hb4 : IntTy.u32.bytes = 4 := by simp [IntTy.u32, IntTy.bytes]
        omega)]
      rfl
    let t2 : State := ⟨t1.locals, t1.mem.upd tri (splice (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)) (12*k+4) (encodeLE 4 (k+1))), t1.ro⟩
    have hlen1 : 12*ntri ≤ (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)).length := by
      rw [Obj.C.splice_length (blk := fanBlock triBlk 0 k) (o := 12*k) (bs := encodeLE 4 0) (by rw [show (encodeLE 4 0).length = 4 by simp, hL k hk]; omega), hL k hk]; exact hlen
    have haddr1 : EvE Gen.prog t1 (.index (.var 15) (.bin .add (some IntTy.u32)
        (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
        (.cast IntTy.u32 (.const (.int IntTy.i32 1)))) 4) (.ptr tri (12*k + 4*1)) :=
      emit_face_f_fan_addr t1 tri ntri k 1 (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0))
        (by simp [t1, ht15]) (by simp [t1, h25]) (by simp [t1]) hk hklt (by omega) hntri h3ntri hlen1
    have hstore1 : ExS Gen.prog t1
        (.store (Ty.int IntTy.u32) (.index (.var 15) (.bin .add (some IntTy.u32)
          (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
          (.cast IntTy.u32 (.const (.int IntTy.i32 1)))) 4)
          (.bin .add (some IntTy.u32) (.var 25) (.cast IntTy.u32 (.const (.int IntTy.i32 1)))))
        .normal t2 := by
      apply ExS.store haddr1 (hval t1 k 1 (by simp [t1, h25]) hk (by omega)) (by simp [t1, ht_ro])
      rw [Obj.Core.store_int_cell (m := t1.mem) (b := tri) (o := 12*k+4*1) (v := k+1) (t := IntTy.u32)
        (blk := splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)) (by simp [t1])
        (by
        have hb := emit_face_f_fan_store_bound hlen1 hklt (by omega : 1 < 3)
        have hb4 : IntTy.u32.bytes = 4 := by simp [IntTy.u32, IntTy.bytes]
        omega)]
      rfl
    let t3 : State := ⟨t2.locals, t2.mem.upd tri (fanBlock triBlk 0 (k+1)), t2.ro⟩
    have hlen2 : 12*ntri ≤ (splice (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)) (12*k+4) (encodeLE 4 (k+1))).length := by
      rw [Obj.C.splice_length (blk := splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)) (o := 12*k+4) (bs := encodeLE 4 (k+1)) (by simp; omega), Obj.C.splice_length (blk := fanBlock triBlk 0 k) (o := 12*k) (bs := encodeLE 4 0) (by rw [show (encodeLE 4 0).length = 4 by simp, hL k hk]; omega), hL k hk]; exact hlen
    have haddr2 : EvE Gen.prog t2 (.index (.var 15) (.bin .add (some IntTy.u32)
        (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
        (.cast IntTy.u32 (.const (.int IntTy.i32 2)))) 4) (.ptr tri (12*k + 4*2)) :=
      emit_face_f_fan_addr t2 tri ntri k 2
        (splice (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)) (12*k+4) (encodeLE 4 (k+1)))
        (by simp [t2, t1, ht15]) (by simp [t2, t1, h25]) (by simp [t2, t1])
        hk hklt (by omega) hntri h3ntri hlen2
    have hstore2 : ExS Gen.prog t2
        (.store (Ty.int IntTy.u32) (.index (.var 15) (.bin .add (some IntTy.u32)
          (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
          (.cast IntTy.u32 (.const (.int IntTy.i32 2)))) 4)
          (.bin .add (some IntTy.u32) (.var 25) (.cast IntTy.u32 (.const (.int IntTy.i32 2)))))
        .normal t3 := by
      apply ExS.store haddr2 (hval t2 k 2 (by simp [t2, t1, h25]) hk (by omega)) (by simp [t2, t1, ht_ro])
      rw [Obj.Core.store_int_cell (m := t2.mem) (b := tri) (o := 12*k+4*2) (v := k+2) (t := IntTy.u32)
        (blk := splice (splice (fanBlock triBlk 0 k) (12*k) (encodeLE 4 0)) (12*k+4) (encodeLE 4 (k+1)))
        (by simp [t2, t1])
        (by
        have hb := emit_face_f_fan_store_bound hlen2 hklt (by omega : 2 < 3)
        have hb4 : IntTy.u32.bytes = 4 := by simp [IntTy.u32, IntTy.bytes]
        omega)]
      simp [t3, t2, t1, fanBlock, IntTy.u32, IntTy.bytes]
    have hbody : ExS Gen.prog t emitFaceFanBody .normal t3 := by
      unfold emitFaceFanBody
      apply ExS.ite (vc := boolVal true) (bc := true) hcond (by rfl)
      exact ExS.seq hstore0 (ExS.seq hstore1 hstore2)
    have hstepE : ExS Gen.prog t3 emitFaceFanStep .normal
        ⟨t3.locals.upd 25 (.int IntTy.u32 (k+1)), t3.mem, t3.ro⟩ := by
      unfold emitFaceFanStep
      apply ExS.set
      apply EvE.cast
      · apply EvE.bin
        · exact EvE.cast (p := Gen.prog) (s := t3) (t := IntTy.u32) (va := Val.int IntTy.u32 k) (v := Val.int IntTy.u32 k)
            (EvE.var (by simp [t3, t2, t1, h25])) (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.u32, Nat.mod_eq_of_lt (by omega : k < 4294967296)])
        · exact EvE.const (.int IntTy.u32 1)
        · simpa [evalBin, u32, IntTy.u32] using (u32_add_val k 1 (by omega))
      · simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.u32, Nat.mod_eq_of_lt (by omega : k+1 < 4294967296)]
    refine Or.inr ⟨t3, ⟨t3.locals.upd 25 (.int IntTy.u32 (k+1)), t3.mem, t3.ro⟩, hbody, hstepE, ?_⟩
    refine ⟨k+1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [t3]
    · omega
    · simp [t3, t2, t1, ht13]
    · simp [t3, t2, t1, ht15]
    · simpa [t3, t2, t1] using ht_ro
    · simp [t3, t2, t1, fanBlock]
  have hbrk : ∀ t, P 0 t → ∃ s1, ExS Gen.prog t emitFaceFanBody .brk s1 ∧ Q s1 := by
    intro t ht
    obtain ⟨k, h25, hk, ht13, ht15, ht_ro, hmem⟩ := ht
    have hk0 : k = ntri := by omega
    have hcond : EvE Gen.prog t (.bin .lt (some IntTy.u32) (.var 25) (.var 13)) (boolVal false) := by
      exact EvE.bin (EvE.var (by simpa [hk0] using h25)) (EvE.var ht13)
        (by simpa [evalBin, u32, IntTy.u32] using (u32_lt_val ntri ntri (by omega) hntri))
    unfold emitFaceFanBody
    refine ⟨t, ?_, ?_⟩
    · exact ExS.ite (vc := boolVal false) (bc := false) hcond (by simp [truthy, boolVal]) ExS.brk
    · have hm' : t.mem tri = some (fanBlock triBlk 0 ntri) := by simpa [hk0] using hmem
      have h25' : t.locals 25 = some (.int IntTy.u32 ntri) := by simpa [hk0] using h25
      exact ⟨hm', h25'⟩
  obtain ⟨s', hloop, hq⟩ := emit_face_f_loop2_refines s ntri P Q hinv hstep hbrk
  exact ⟨s', hloop, hq.1, hq.2⟩

end Obj.C.Proofs
