import Obj.Core.Corner3
/-!
# Output records of the verified core

`tobj_core_rec` (112 bytes) as a Lean structure, its byte encoding, the field
cells of a record in memory, `tobj_core_rec_init` and `tobj_core_emit`.
-/
namespace Obj.Core
open Obj.C

/-! Pointer comparisons with NULL. -/
@[mc] theorem ne_ptr_null (t : Option IntTy) (b o : Nat) :
    evalBin .ne t (.ptr b o) .null = .ok (boolVal true) := by unfold evalBin; rfl
@[mc] theorem ne_null_null (t : Option IntTy) : evalBin .ne t .null .null = .ok (boolVal false) := by
  unfold evalBin; rfl

/-! Memory operations on a block that was just updated (chains of stores). -/
theorem store_int_upd (m : Mem) (b o : Nat) (t : IntTy) (v : Nat) (X : Block)
    (h : o + t.width / 8 ≤ X.length) :
    store (m.upd b X) (.int t) (.ptr b o) (.int t v) = .ok (m.upd b (splice X o (encodeLE (t.width / 8) v))) := by
  rw [store_int_cell _ b o v t X (by simp [Mem.upd]) h, mem_upd_upd]; rfl
theorem store_f64_upd (m : Mem) (b o v : Nat) (X : Block) (h : o + 8 ≤ X.length) :
    store (m.upd b X) .f64 (.ptr b o) (.f64 v) = .ok (m.upd b (splice X o (encodeLE 8 v))) := by
  rw [store_f64_cell _ b o v X (by simp [Mem.upd]) h, mem_upd_upd]
theorem ptrAddN_upd (m : Mem) (b o k : Nat) (X : Block) (h : o + k ≤ X.length) :
    ptrAddN (m.upd b X) (.ptr b o) k = .ok (.ptr b (o + k)) := by
  unfold ptrAddN; simp [Mem.upd, h]
theorem ptrAdd_upd (m : Mem) (b o : Nat) (k : Int) (X : Block) (h0 : 0 ≤ (o : Int) + k)
    (h : (o : Int) + k ≤ X.length) :
    ptrAdd (m.upd b X) (.ptr b o) k = .ok (.ptr b ((o : Int) + k).toNat) := by
  unfold ptrAdd; simp [Mem.upd, h0, h]
theorem ptrAdd_ptr (m : Mem) (b o : Nat) (k : Int) (X : Block) (hm : m b = some X) (h0 : 0 ≤ (o : Int) + k)
    (h : (o : Int) + k ≤ X.length) :
    ptrAdd m (.ptr b o) k = .ok (.ptr b ((o : Int) + k).toNat) := by
  unfold ptrAdd; simp [hm, h0, h]

/-- A `tobj_core_rec`: integer fields as their (unsigned) representations,
    `d₀..d₇` as IEEE-754 bit patterns. -/
structure Rec where
  kind : Nat
  code : Nat
  i0 : Nat
  i1 : Nat
  i2 : Nat
  u0 : Nat
  u1 : Nat
  u2 : Nat
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat
  deriving DecidableEq, Repr

/-- The initial record of `tobj_core_rec_init`. -/
def recInit (kind : Nat) : Rec := ⟨kind, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Field layout: (offset, size, value). -/
def Rec.fields (r : Rec) : List (Nat × Nat × Nat) :=
  [(0, 4, r.kind), (4, 4, r.code), (8, 4, r.i0), (12, 4, r.i1), (16, 4, r.i2), (20, 4, 0),
   (24, 8, r.u0), (32, 8, r.u1), (40, 8, r.u2),
   (48, 8, r.d0), (56, 8, r.d1), (64, 8, r.d2), (72, 8, r.d3), (80, 8, r.d4), (88, 8, r.d5),
   (96, 8, r.d6), (104, 8, r.d7)]

/-- Byte encoding (little endian, no padding). -/
def encRec (r : Rec) : List UInt8 :=
  (r.fields.map fun f => encodeLE f.2.1 f.2.2).flatten

/-- The record `r` lies at `blk[o, o+112)`, field by field. -/
def RecAt (blk : Block) (o : Nat) (r : Rec) : Prop :=
  o + 112 ≤ blk.length ∧ ∀ f ∈ r.fields, Cell blk (o + f.1) f.2.1 f.2.2

/-- Field values fit their sizes. -/
def Rec.WF (r : Rec) : Prop := ∀ f ∈ r.fields, f.2.2 < 256 ^ f.2.1

theorem take_add_drop (B : Block) (o k1 k2 : Nat) :
    (B.drop o).take (k1 + k2) = (B.drop o).take k1 ++ (B.drop (o + k1)).take k2 := by
  rw [List.take_add, List.drop_drop]

theorem recAt_bytes (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) :
    (blk.drop o).take 112 = encRec r := by
  obtain ⟨_, hc⟩ := h
  have c := fun (off k v : Nat) (hm : (off, k, v) ∈ r.fields) => (hc _ hm).2.1
  simp only [encRec, Rec.fields, List.map, List.flatten]
  rw [show (112 : Nat) = 4 + (4 + (4 + (4 + (4 + (4 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 8)))))))))))))))
    from rfl]
  repeat rw [take_add_drop]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  have c0 := c 0 4 r.kind (by simp [Rec.fields]); simp only [Nat.add_zero] at c0
  rw [c0, c 4 4 r.code (by simp [Rec.fields]), c 8 4 r.i0 (by simp [Rec.fields]), c 12 4 r.i1 (by simp [Rec.fields]),
    c 16 4 r.i2 (by simp [Rec.fields]), c 20 4 0 (by simp [Rec.fields]), c 24 8 r.u0 (by simp [Rec.fields]), c 32 8 r.u1 (by simp [Rec.fields]),
    c 40 8 r.u2 (by simp [Rec.fields]), c 48 8 r.d0 (by simp [Rec.fields]), c 56 8 r.d1 (by simp [Rec.fields]), c 64 8 r.d2 (by simp [Rec.fields]),
    c 72 8 r.d3 (by simp [Rec.fields]), c 80 8 r.d4 (by simp [Rec.fields]), c 88 8 r.d5 (by simp [Rec.fields]), c 96 8 r.d6 (by simp [Rec.fields]),
    c 104 8 r.d7 (by simp [Rec.fields])]
  simp

theorem splice_window (B : Block) (o : Nat) (E : List UInt8) (j n : Nat) (h : o + E.length ≤ B.length)
    (hj : j + n ≤ E.length) : ((splice B o E).drop (o + j)).take n = (E.drop j).take n := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, splice_getElem? _ _ _ h, if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi, if_neg hi]

theorem encRec_length (r : Rec) : (encRec r).length = 112 := by
  simp [encRec, Rec.fields]

theorem flatten_window {α} : ∀ (xs : List (List α)) (j : Nat) (hj : j < xs.length),
    ((xs.flatten).drop ((xs.take j).map List.length).sum).take (xs[j]'hj).length = xs[j]'hj
  | [], j, hj => by simp at hj
  | x :: xs, 0, _ => by simp
  | x :: xs, j + 1, hj => by
    simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
    exact flatten_window xs j (by simp at hj; omega)

theorem recAt_splice (B : Block) (o : Nat) (r : Rec) (h : o + 112 ≤ B.length) (hwf : r.WF) :
    RecAt (splice B o (encRec r)) o r := by
  have hl : o + (encRec r).length ≤ B.length := by rw [encRec_length]; exact h
  refine ⟨by rw [splice_length _ _ _ hl]; exact h, fun f hf => ?_⟩
  have hv := hwf f hf
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 0 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 1 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 2 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 3 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 4 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 5 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 6 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 7 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 8 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 9 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 10 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 11 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 12 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 13 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 14 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 15 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw
  · have hw := flatten_window (r.fields.map fun f => encodeLE f.2.1 f.2.2) 16 (by simp [Rec.fields])
    refine ⟨by rw [splice_length _ _ _ hl]; simp; omega, ?_, hv⟩
    rw [splice_window _ _ _ _ _ hl (by rw [encRec_length]; simp)]
    simpa [Rec.fields, encRec] using hw

/-- Merge two adjacent writes (offset given as a numeral). -/
theorem splice_merge (blk : Block) (o k : Nat) (xs ys : Block) (hk : xs.length = k)
    (h : o + xs.length + ys.length ≤ blk.length) :
    splice (splice blk o xs) (o + k) ys = splice blk o (xs ++ ys) := by
  subst hk; exact splice_append blk o xs ys h

/-! Growing-prefix stores: the block is `splice RB o P` and the next field is
    written at `o + P.length`. -/
@[mc] theorem store_int_splice (m : Mem) (b o k : Nat) (t : IntTy) (v : Nat) (RB P : Block)
    (hk : P.length = k) (h : o + k + t.width / 8 ≤ RB.length) :
    store (m.upd b (splice RB o P)) (.int t) (.ptr b (o + k)) (.int t v) =
      .ok (m.upd b (splice RB o (P ++ encodeLE (t.width / 8) v))) := by
  have hl : (splice RB o P).length = RB.length := splice_length _ _ _ (by omega)
  rw [store_int_upd m b (o + k) t v _ (by rw [hl]; omega), splice_merge _ _ _ _ _ hk (by simp; omega)]
@[mc] theorem store_f64_splice (m : Mem) (b o k v : Nat) (RB P : Block)
    (hk : P.length = k) (h : o + k + 8 ≤ RB.length) :
    store (m.upd b (splice RB o P)) .f64 (.ptr b (o + k)) (.f64 v) =
      .ok (m.upd b (splice RB o (P ++ encodeLE 8 v))) := by
  have hl : (splice RB o P).length = RB.length := splice_length _ _ _ (by omega)
  rw [store_f64_upd m b (o + k) v _ (by rw [hl]; omega), splice_merge _ _ _ _ _ hk (by simp; omega)]
@[mc] theorem ptrAddN_splice (m : Mem) (b o o' j : Nat) (RB P : Block) (hP : o + P.length ≤ RB.length)
    (h : o' + j ≤ RB.length) :
    ptrAddN (m.upd b (splice RB o P)) (.ptr b o') j = .ok (.ptr b (o' + j)) :=
  ptrAddN_upd m b o' j _ (by rw [splice_length _ _ _ hP]; exact h)
@[mc] theorem ptrAdd_splice (m : Mem) (b o o' : Nat) (k : Int) (RB P : Block) (hP : o + P.length ≤ RB.length)
    (h0 : 0 ≤ k) (h : (o' : Int) + k ≤ RB.length) :
    ptrAdd (m.upd b (splice RB o P)) (.ptr b o') k = .ok (.ptr b (o' + k.toNat)) := by
  rw [ptrAdd_upd m b o' k _ (by omega) (by rw [splice_length _ _ _ hP]; exact h)]
  congr 2; omega

@[mc] theorem toInt_lit (w k : Nat) (h : k < 2 ^ (w - 1)) : (⟨w, true⟩ : IntTy).toInt k = k :=
  toInt_small ⟨w, true⟩ k h

theorem recInit_wf (kind : Nat) (hk : kind < 2 ^ 32) : (recInit kind).WF := by
  intro f hf
  simp only [Rec.fields, recInit, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp <;> omega

theorem fuel60' {P : Nat → Prop} (h : ∀ j, P (j + 100)) : ∀ n, 100 ≤ n → P n := by
  intro n hn; obtain ⟨j, rfl⟩ : ∃ j, n = j + 100 := ⟨n - 100, by omega⟩; exact h j

set_option maxHeartbeats 4000000 in
/-- **`tobj_core_rec_init`** writes `recInit kind` over `rb[ro, ro+112)`. -/
theorem rec_init_run (m : Mem) (rb ro kind : Nat) (RB : Block) (hm : m rb = some RB)
    (hl : ro + 112 ≤ RB.length) (hk : kind < 2 ^ 32) (ro_lt : ro < 2 ^ 32) :
    ∃ l, ∀ n, 100 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1] [.ptr rb ro, .int ⟨32, false⟩ kind], m, false⟩ Gen.tobj_core_rec_init.body =
      .ok (.normal, ⟨l, m.upd rb (splice RB ro (encRec (recInit kind))), false⟩) := by
  have hs0 := store_int_cell m rb ro kind ⟨32, false⟩ RB hm (by simp [IntTy.bytes]; omega)
  simp only [IntTy.bytes] at hs0
  have hp := fun k (hk : ro + k ≤ RB.length) => ptrAddN_ptr m rb ro k RB hm hk
  apply Exists.intro; apply fuel60'; intro j
  mc_simp [Gen.tobj_core_rec_init, hs0, hp, IntTy.bytes, Nat.add_assoc]
  refine ⟨rfl, ?_⟩
  simp [encRec, recInit, Rec.fields]

/-! Field updates of a record in memory. -/
theorem recAt_kind (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 32) :
    RecAt (splice blk (o + 0) (encodeLE 4 v)) o { r with kind := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 0 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 0) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_code (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 32) :
    RecAt (splice blk (o + 4) (encodeLE 4 v)) o { r with code := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 4 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 4) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_i0 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 32) :
    RecAt (splice blk (o + 8) (encodeLE 4 v)) o { r with i0 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 8 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 8) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_i1 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 32) :
    RecAt (splice blk (o + 12) (encodeLE 4 v)) o { r with i1 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 12 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 12) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_i2 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 32) :
    RecAt (splice blk (o + 16) (encodeLE 4 v)) o { r with i2 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 16 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 16) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_u0 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 24) (encodeLE 8 v)) o { r with u0 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 24 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 24) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_u1 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 32) (encodeLE 8 v)) o { r with u1 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 32 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 32) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_u2 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 40) (encodeLE 8 v)) o { r with u2 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 40 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 40) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d0 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 48) (encodeLE 8 v)) o { r with d0 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 48 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 48) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d1 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 56) (encodeLE 8 v)) o { r with d1 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 56 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 56) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d2 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 64) (encodeLE 8 v)) o { r with d2 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 64 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 64) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d3 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 72) (encodeLE 8 v)) o { r with d3 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 72 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 72) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d4 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 80) (encodeLE 8 v)) o { r with d4 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 80 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 80) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d5 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 88) (encodeLE 8 v)) o { r with d5 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 88 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 88) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d6 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 96) (encodeLE 8 v)) o { r with d6 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 96 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 96) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)

theorem recAt_d7 (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (v : Nat) (hv : v < 2 ^ 64) :
    RecAt (splice blk (o + 104) (encodeLE 8 v)) o { r with d7 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 104 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 104) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [Rec.fields])) (by simp <;> omega)


end Obj.Core
