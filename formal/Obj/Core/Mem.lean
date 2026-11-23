import Obj.C.Splice
import Obj.C.Lemmas
import Obj.Core.Exec
/-!
# Memory cells

`Cell blk o k v`: bytes `[o, o+k)` of `blk` encode `v` (little endian).
Loads/stores of integers, doubles and pointers at cells, and the frame laws
of `splice` used by every structure/array proof of the verified core.
-/
-- `frameLocals_cons` (mc) evaluates frames; the legacy unfolding lemma would
-- pre-empt it.
attribute [-simp] Obj.C.frameLocals_apply

namespace Obj.Core
open Obj.C

def Cell (blk : Block) (o k v : Nat) : Prop :=
  o + k ≤ blk.length ∧ (blk.drop o).take k = encodeLE k v ∧ v < 256 ^ k

@[mc] theorem upd_mem_same (m : Mem) (b : Nat) (blk : Block) : (m.upd b blk) b = some blk := by
  simp [Mem.upd]
@[mc] theorem upd_mem_other (m : Mem) (b b' : Nat) (blk : Block) (h : b' ≠ b) :
    (m.upd b blk) b' = m b' := by simp [Mem.upd, h]

theorem readBytes_cell (m : Mem) (b o k v : Nat) (blk : Block) (hm : m b = some blk)
    (hc : Cell blk o k v) : readBytes m b o k = .ok (encodeLE k v) := by
  obtain ⟨h1, h2, _⟩ := hc
  unfold readBytes; simp [hm, h1, h2]

theorem load_int_cell (m : Mem) (b o v : Nat) (t : IntTy) (blk : Block) (hm : m b = some blk)
    (hc : Cell blk o t.bytes v) : load m (.int t) (.ptr b o) = .ok (.int t v) := by
  have hr := readBytes_cell m b o t.bytes v blk hm hc
  unfold load
  simp only [Ty.size, hr, Res.bind_eq, Res.bind_ok]
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hc.2.2]; rfl

theorem load_f64_cell (m : Mem) (b o v : Nat) (blk : Block) (hm : m b = some blk)
    (hc : Cell blk o 8 v) : load m .f64 (.ptr b o) = .ok (.f64 v) := by
  have hr := readBytes_cell m b o 8 v blk hm hc
  unfold load
  simp only [Ty.size, hr, Res.bind_eq, Res.bind_ok]
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hc.2.2]; rfl

theorem load_ptr_cell (m : Mem) (b o : Nat) (pv : Val) (blk : Block) (hm : m b = some blk)
    (hc : Cell blk o 8 (ptrPack pv)) : load m .ptr (.ptr b o) = .ok (ptrUnpack (ptrPack pv)) := by
  have hr := readBytes_cell m b o 8 (ptrPack pv) blk hm hc
  unfold load
  simp only [Ty.size, hr, Res.bind_eq, Res.bind_ok]
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hc.2.2]; rfl

theorem ptrUnpack_pack (b o : Nat) (ho : o < 4294967296) : ptrUnpack (ptrPack (.ptr b o)) = .ptr b o := by
  simp only [ptrPack, ptrUnpack]
  have h0 : ¬ (1 + b * 4294967296 + o = 0) := by omega
  simp only [h0, ite_false]
  have e1 : 1 + b * 4294967296 + o - 1 = o + 4294967296 * b := by omega
  rw [e1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ho, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ho]
  simp
theorem ptrUnpack_pack_null : ptrUnpack (ptrPack .null) = .null := rfl

theorem store_int_cell (m : Mem) (b o v : Nat) (t : IntTy) (blk : Block) (hm : m b = some blk)
    (h : o + t.bytes ≤ blk.length) :
    store m (.int t) (.ptr b o) (.int t v) = .ok (m.upd b (splice blk o (encodeLE t.bytes v))) :=
  store_int m b o blk hm t v h

theorem store_f64_cell (m : Mem) (b o v : Nat) (blk : Block) (hm : m b = some blk)
    (h : o + 8 ≤ blk.length) :
    store m .f64 (.ptr b o) (.f64 v) = .ok (m.upd b (splice blk o (encodeLE 8 v))) := by
  unfold store
  exact writeBytes_eq m b o blk hm _ (by simp; omega)

theorem store_ptr_cell (m : Mem) (b o : Nat) (pv : Val) (blk : Block) (hm : m b = some blk)
    (h : o + 8 ≤ blk.length) :
    store m .ptr (.ptr b o) pv = .ok (m.upd b (splice blk o (encodeLE 8 (ptrPack pv)))) := by
  unfold store
  cases pv <;> exact writeBytes_eq m b o blk hm _ (by simp; omega)

/-- After writing `encodeLE k v` at `o`, the cell holds `v` (if it fits). -/
theorem cell_splice_same (blk : Block) (o k v : Nat) (h : o + k ≤ blk.length) (hv : v < 256 ^ k) :
    Cell (splice blk o (encodeLE k v)) o k v := by
  have hl : o + (encodeLE k v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl]; exact h, ?_, hv⟩
  have := splice_inside blk o (encodeLE k v) hl
  simpa using this

/-- A write disjoint from a cell preserves it. -/
theorem cell_splice_other (blk : Block) (o k : Nat) (bs : Block) (o' k' v' : Nat)
    (h : o + bs.length ≤ blk.length) (hc : Cell blk o' k' v')
    (hd : o' + k' ≤ o ∨ o + bs.length ≤ o') : Cell (splice blk o bs) o' k' v' := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨by rw [splice_length _ _ _ h]; exact h1, ?_, h3⟩
  rcases hd with hd | hd
  · rw [read_prefix blk o bs h o' k' hd]; exact h2
  · rw [read_suffix blk o bs h o' k' hd]; exact h2

theorem splice_length' (blk : Block) (o k v : Nat) (h : o + k ≤ blk.length) :
    (splice blk o (encodeLE k v)).length = blk.length :=
  splice_length blk o _ (by simp; omega)

/-- Bytes of the input block are unchanged by writes to other blocks. -/
theorem bAt_cell (blk : Block) (o : Nat) (h : o < blk.length) : Cell blk o 1 ((blk.getD o 0).toNat) := by
  have hd : blk.drop o = blk[o] :: blk.drop (o + 1) := List.drop_eq_getElem_cons h
  have hg : blk.getD o 0 = blk[o] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hd, hg]
    simp only [List.take_succ_cons, List.take_zero, encodeLE]
    congr 1
    have := (blk[o]).toNat_lt
    rw [Nat.mod_eq_of_lt this]
    exact (UInt8.ofNat_toNat).symm
  · rw [hg]; have := (blk[o]).toNat_lt; simpa using this

end Obj.Core
