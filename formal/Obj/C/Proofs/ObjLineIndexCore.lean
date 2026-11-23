import Obj.C.Proofs.ObjLineIndexStep
import Obj.C.Proofs.ObjSkipBom
namespace Obj.C.Proofs
open Obj.C Obj

/-- **Allocation-free line-index core: count correctness.** -/
theorem tobj_build_line_index_core_count (m : Mem) (vb ob len b0 b1 b2 : Nat)
    (blk outblk : Block)
    (hm : m vb = some blk) (hmo : m ob = some outblk)
    (hlen : len ≤ blk.length) (h3 : 3 ≤ blk.length)
    (hb0 : (blk[0]'(by omega)).toNat = b0)
    (hb1 : (blk[1]'(by omega)).toNat = b1)
    (hb2 : (blk[2]'(by omega)).toNat = b2)
    (hb0lt : b0 < 256) (hb1lt : b1 < 256) (hb2lt : b2 < 256)
    (hcap : 16 * len ≤ outblk.length) (hne : vb ≠ ob)
    (hb64 : blk.length < 18446744073709551616) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_build_line_index_core.params
        [.ptr vb 0, .int ⟨64, false⟩ len, .ptr ob 0], m, false⟩
      Gen.tobj_build_line_index_core.body
      (.ret (some (.int ⟨64, false⟩
        (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length))) s' ∧
      s'.mem ob = some (writeLinesAt outblk 0
        (lineIndexAux blk (skipBomVal len b0 b1 b2) len)) ∧
      (∀ b, b ≠ ob → s'.mem b = m b) := by
  let s0 : State := ⟨frameLocals Gen.tobj_build_line_index_core.params
    [.ptr vb 0, .int ⟨64, false⟩ len, .ptr ob 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.tobj_build_line_index_core, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ len) := by
    simp [s0, frameLocals, Gen.tobj_build_line_index_core, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr ob 0) := by
    simp [s0, frameLocals, Gen.tobj_build_line_index_core, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  -- n = 0
  have hz : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, false⟩ 0) }
  have hset3 : ExS Gen.prog s0
      (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s1 :=
    ExS.set hz
  -- i = skipBomVal
  have hstart : skipBomVal len b0 b1 b2 ≤ len := by
    unfold skipBomVal isBom
    split
    · rename_i hb
      simp at hb
      omega
    · omega
  have hargs : EvArgs Gen.prog s1 [(.var 0), (.var 1)]
      [.ptr vb 0, .int ⟨64, false⟩ len] :=
    EvArgs.cons (EvE.var (by simp [s1, Locals.upd, l0]))
      (EvArgs.cons (EvE.var (by simp [s1, Locals.upd, l1])) EvArgs.nil)
  have hbody := tobj_skip_bom_refines m vb blk len b0 b1 b2 true hm h3 hb0 hb1 hb2
    hb0lt hb1lt hb2lt
  have hcall : EvE Gen.prog s1 (.call 16 [(.var 0), (.var 1)])
      (.int ⟨64, false⟩ (skipBomVal len b0 b1 b2)) :=
    EvE.call hargs (by rfl) (by simp [Gen.tobj_skip_bom]) hbody
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.int ⟨64, false⟩ (skipBomVal len b0 b1 b2)) }
  have hset4 : ExS Gen.prog s1
      (.set 4 (.call 16 [(.var 0), (.var 1)])) .normal s2 := ExS.set hcall
  -- invariant
  have l0' : s2.locals 0 = some (.ptr vb 0) := by simp [s2, s1, Locals.upd, l0]
  have l1' : s2.locals 1 = some (.int ⟨64, false⟩ len) := by simp [s2, s1, Locals.upd, l1]
  have l2' : s2.locals 2 = some (.ptr ob 0) := by simp [s2, s1, Locals.upd, l2]
  have l3' : s2.locals 3 = some (.int ⟨64, false⟩ 0) := by simp [s2, s1, Locals.upd]
  have l4' : s2.locals 4 = some (.int ⟨64, false⟩ (skipBomVal len b0 b1 b2)) := by
    simp [s2, Locals.upd]
  have hro2 : s2.ro = false := rfl
  have hLI : LIInv vb ob len (skipBomVal len b0 b1 b2) (skipBomVal len b0 b1 b2) 0
      outblk.length blk outblk outblk [] s2 :=
    ⟨hm, hmo, rfl, hro2, l0', l1', l2', l3', l4', hstart, by omega, rfl, by simp,
      rfl⟩
  obtain ⟨sL, hloop, hlocL, -, hmemL, hfrL⟩ :=
    lineIndex_loop_exs vb ob len (skipBomVal len b0 b1 b2) outblk.length blk
      (len - skipBomVal len b0 b1 b2) s2 (skipBomVal len b0 b1 b2) 0 outblk outblk []
      hLI hstart hcap hne hlen hb64 rfl
  have hret : EvE Gen.prog sL (.var 3)
      (.int ⟨64, false⟩ (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length) :=
    EvE.var hlocL
  -- assemble the body
  unfold Gen.tobj_build_line_index_core
  dsimp only
  refine ⟨sL, ExS.seq hset3 (ExS.seq hset4 (ExS.seq hloop (ExS.ret hret))), hmemL, ?_⟩
  intro b hb
  rw [hfrL b hb]

end Obj.C.Proofs
