import Obj.C.Proofs.ObjLineIndexCore
import Obj.C.Proofs.ObjVec
namespace Obj.C.Proofs
open Obj.C Obj

/-- **`tobj_build_line_index_prealloc` refines the preallocated line index.**
    The vec header holds `data = out`, `elem = 16`; the data block has room for
    `len` lines; the core runs as a statement call (writing) and the resulting
    count is stored in `v->count`. -/
theorem tobj_build_line_index_prealloc_refines (m : Mem) (vb vv ob len b0 b1 b2
    count cap : Nat) (blk hblk outblk tail : Block)
    (h0 : (⟨frameLocals Gen.tobj_build_line_index_prealloc.params
      [.ptr vb 0, .int ⟨64, false⟩ len, .ptr vv 0], m, false⟩ : State).locals 0 =
      some (.ptr vb 0))
    (h1 : (⟨frameLocals Gen.tobj_build_line_index_prealloc.params
      [.ptr vb 0, .int ⟨64, false⟩ len, .ptr vv 0], m, false⟩ : State).locals 1 =
      some (.int ⟨64, false⟩ len))
    (h2 : (⟨frameLocals Gen.tobj_build_line_index_prealloc.params
      [.ptr vb 0, .int ⟨64, false⟩ len, .ptr vv 0], m, false⟩ : State).locals 2 =
      some (.ptr vv 0))
    (hmb : m vb = some blk) (hmv : m vv = some
      (VecHeader ⟨.ptr ob 0, count, cap, 16⟩ tail)) (hmo : m ob = some outblk)
    (hlen : len ≤ blk.length) (h3 : 3 ≤ blk.length)
    (hb0 : (blk[0]'(by omega)).toNat = b0)
    (hb1 : (blk[1]'(by omega)).toNat = b1)
    (hb2 : (blk[2]'(by omega)).toNat = b2)
    (hb0lt : b0 < 256) (hb1lt : b1 < 256) (hb2lt : b2 < 256)
    (hcap : 16 * len ≤ outblk.length) (hne : vb ≠ ob) (hvne : vv ≠ ob)
    (hob : ob < 4294967295) (hvv : vv < 4294967295)
    (hb64 : blk.length < 18446744073709551616) (hcntlt : count < 18446744073709551616)
    (htail : 32 ≤ (VecHeader ⟨.ptr ob 0, count, cap, 16⟩ tail).length) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_build_line_index_prealloc.params
        [.ptr vb 0, .int ⟨64, false⟩ len, .ptr vv 0], m, false⟩
      Gen.tobj_build_line_index_prealloc.body .normal s' ∧
      s'.mem ob = some (writeLinesAt outblk 0
        (lineIndexAux blk (skipBomVal len b0 b1 b2) len)) ∧
      s'.mem vv = some (VecHeader
        ⟨.ptr ob 0, (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length, cap, 16⟩ tail) := by
  let s0 : State := ⟨frameLocals Gen.tobj_build_line_index_prealloc.params
    [.ptr vb 0, .int ⟨64, false⟩ len, .ptr vv 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by simpa [s0] using h0
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ len) := by simpa [s0] using h1
  have l2 : s0.locals 2 = some (.ptr vv 0) := by simpa [s0] using h2
  -- header pointer cell
  have hcell : (VecHeader ⟨.ptr ob 0, count, cap, 16⟩ tail) =
      encodeLE 8 (ptrPack (.ptr ob 0)) ++
        (encodeLE 8 count ++ encodeLE 8 cap ++ encodeLE 8 16 ++ tail) := by
    simp [VecHeader, List.append_assoc]
  have hmv' : m vv = some (encodeLE 8 (ptrPack (.ptr ob 0)) ++
      (encodeLE 8 count ++ encodeLE 8 cap ++ encodeLE 8 16 ++ tail)) := by
    rw [hmv, hcell]
  have hf0 : EvE Gen.prog s0 (.field (.var 2) 0) (.ptr vv 0) :=
    fa_at s0 (.var 2) vv 0 _ (EvE.var l2) hmv' (by simp [hmv', encodeLE_length])
  have hld : EvE Gen.prog s0 (.load .ptr (.field (.var 2) 0)) (.ptr ob 0) :=
    EvE.load hf0 (load_ptr_cell m vv ob 0
      (encodeLE 8 count ++ encodeLE 8 cap ++ encodeLE 8 16 ++ tail) hmv' hob (by omega))
  have hargs : EvArgs Gen.prog s0
      [(.var 0), (.var 1), (.load .ptr (.field (.var 2) 0))]
      [.ptr vb 0, .int ⟨64, false⟩ len, .ptr ob 0] :=
    EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l1) (EvArgs.cons hld EvArgs.nil))
  obtain ⟨sc, hcore, hmemOut, hframe⟩ :=
    tobj_build_line_index_core_count m vb ob len b0 b1 b2 blk outblk
      hmb hmo hlen h3 hb0 hb1 hb2 hb0lt hb1lt hb2lt hcap hne hb64
  have hcallBody : ExS Gen.prog
      ⟨frameLocals Gen.tobj_build_line_index_core.params
        [.ptr vb 0, .int ⟨64, false⟩ len, .ptr ob 0], m, false⟩
      Gen.tobj_build_line_index_core.body
      (.ret (some (.int ⟨64, false⟩
        (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length))) sc := hcore
  have hcall : ExS Gen.prog s0
      (.call (some 3) 82 [(.var 0), (.var 1), (.load .ptr (.field (.var 2) 0))])
      .normal (⟨(s0.locals.upd 3 (.int ⟨64, false⟩
          (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length)), sc.mem, s0.ro⟩ : State) :=
    ExS.call_dst (d := 3) (f := 82) (fn := Gen.tobj_build_line_index_core)
      hargs rfl (by simp [Gen.tobj_build_line_index_core]) hcallBody
  let s1 : State := ⟨(s0.locals.upd 3 (.int ⟨64, false⟩
      (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length)), sc.mem, s0.ro⟩
  have hs1memV : s1.mem vv = some (VecHeader ⟨.ptr ob 0, count, cap, 16⟩ tail) := by
    show sc.mem vv = _
    rw [hframe vv hvne]; exact hmv
  have hs1loc2 : s1.locals 2 = some (.ptr vv 0) := by
    simp [s1, Locals.upd, l2]
  have hs1loc3 : s1.locals 3 = some (.int ⟨64, false⟩
      (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length) := by simp [s1, Locals.upd]
  have hsf0 : EvE Gen.prog s1 (.field (.var 2) 8) (.ptr vv 8) :=
    fa_at s1 (.var 2) vv 8 _ (EvE.var hs1loc2) hs1memV
      (by simp [VecHeader, encodeLE_length])
  obtain ⟨s2, hstore, hmemV, -, hro2⟩ :=
    store_intK_exs s1 ⟨64, false⟩ 8 rfl (.field (.var 2) 8) (.var 3) vv 8
      (VecHeader ⟨.ptr ob 0, count, cap, 16⟩ tail)
      (lineIndexAux blk (skipBomVal len b0 b1 b2) len).length hsf0
      (EvE.var hs1loc3) hs1memV
      (by simp [VecHeader, encodeLE_length]; omega) rfl
  refine ⟨s2, ?_, ?_, ?_⟩
  · unfold Gen.tobj_build_line_index_prealloc
    dsimp only
    exact ExS.seq hcall hstore
  · rw [hmemV]
    simp [Mem.upd, Ne.symm hvne]
    show s1.mem ob = _
    show sc.mem ob = _
    exact hmemOut
  · rw [hmemV]
    simp [Mem.upd, VecHeader, List.take_append, List.drop_append, encodeLE_length,
      List.append_assoc]

end Obj.C.Proofs
