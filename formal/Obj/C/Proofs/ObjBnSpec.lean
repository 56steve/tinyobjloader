import Obj.C.Proofs.ObjBnIsZero
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### W3.2 — the pure bignum specification model

`tobj_bn` is a fixed-capacity little-endian limb array plus a limb count
(`TOBJ_BN_LIMBS = 64`).  The formatter's mathematics does not depend on the
memory layout, so the specification is stated over a plain limb list, least
significant limb first, and the generated C bodies are refined against it.

This file builds the value model and the two structural operations the rest of
W3.2 depends on: trimming and the value-preservation lemmas.  `divmod_spec`,
`decExp`, `roundDigits` and `emitBytes` build on `bnVal` here. -/

/-- Number of limbs in a `tobj_bn`. -/
def bnLimbs : Nat := 64

/-- Limb base. -/
def bnBase : Nat := 4294967296

/-- Bytes a `tobj_bn` occupies: 64 limbs plus the `int n` count. -/
def bnSize : Nat := 260

/-- The value of the first `len` limbs (least significant first). -/
def bnVal : List Nat → Nat → Nat
  | _, 0 => 0
  | [], _ + 1 => 0
  | x :: xs, k + 1 => x + bnBase * bnVal xs k

/-- Every limb fits in a `u32`. -/
def bnCanon (limbs : List Nat) : Prop := ∀ x ∈ limbs, x < bnBase

theorem bnVal_zero_len (limbs : List Nat) : bnVal limbs 0 = 0 := by
  cases limbs <;> rfl

theorem bnVal_nil (k : Nat) : bnVal [] k = 0 := by
  cases k <;> rfl

/-- The zero bignum as `tobj_bn_zero` builds it: `bnLimbs` zero limbs, one used. -/
def bnZeroLimbs : List Nat := List.replicate bnLimbs 0

theorem bnVal_replicate_zero (k : Nat) : bnVal (List.replicate k 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [List.replicate, bnVal, ih]

theorem bnZero_val : bnVal bnZeroLimbs 1 = 0 := by
  cases bnLimbs <;> rfl

/-! ### Trimming

`tobj_bn_trim` repeatedly drops the most significant limb while it is zero,
stopping at one limb.  Because a dropped limb is zero, the value is unchanged. -/

/-- One trim step: drop the top limb iff it is zero and at least one remains. -/
def bnTrimStep (limbs : List Nat) (len : Nat) : Nat :=
  match len with
  | 0 => 1
  | 1 => 1
  | k + 2 => if limbs.getD (k + 1) 0 = 0 then k + 1 else k + 2

/-- The limb at index `k` is zero whenever `len ≤ k`. -/
def bnTailZero (limbs : List Nat) (len : Nat) : Prop := ∀ k, len ≤ k → limbs.getD k 0 = 0

theorem bnTailZero.mono {limbs : List Nat} {a b : Nat} (h : bnTailZero limbs a) (hab : a ≤ b) :
    bnTailZero limbs b := by
  intro k hk; exact h k (Nat.le_trans hab hk)

/-- The value ignores trailing (higher-index) zero limbs. -/
theorem bnVal_tail_zero (limbs : List Nat) :
    ∀ (len : Nat), bnTailZero limbs len → bnVal limbs (len + 1) = bnVal limbs len := by
  intro len
  induction len generalizing limbs with
  | zero =>
    intro h
    have h0 : limbs.getD 0 0 = 0 := h 0 (Nat.zero_le 0)
    cases limbs with
    | nil => rfl
    | cons x xs =>
      have hx : x = 0 := by simpa using h0
      subst hx
      simp [bnVal]
  | succ n ih =>
    intro h
    cases limbs with
    | nil => rfl
    | cons x xs =>
      have h' : bnTailZero xs n := by
        intro k hk
        have := h (k + 1) (by omega)
        simpa using this
      show x + bnBase * bnVal xs (n + 1) = x + bnBase * bnVal xs n
      rw [ih xs h']

/-- Trimming preserves the value, provided it only drops zero limbs. -/
theorem bnTrimStep_val (limbs : List Nat) (len : Nat)
    (h : bnTailZero limbs (len + 1)) :
    bnVal limbs (bnTrimStep limbs (len + 1)) = bnVal limbs (len + 1) := by
  cases len with
  | zero => rfl
  | succ k =>
    simp only [bnTrimStep]
    by_cases hz : limbs.getD (k + 1) 0 = 0
    · rw [if_pos hz]
      have hz' : bnTailZero limbs (k + 1) := by
        intro i hi
        by_cases hik : i = k + 1
        · subst hik; exact hz
        · exact h i (by omega)
      exact (bnVal_tail_zero limbs (k + 1) hz').symm
    · rw [if_neg hz]

/-! ### The limb-zeroing loop (memory level)

`tobj_bn_zero_loop0` clears limbs `0 … 63` with a 4-byte store each iteration
and leaves the limb count alone; the caller then writes `n = 1`. -/

/-- Limb `i` of the block stored at `b` in `m`. -/
def bnCell (m : Mem) (b i : Nat) : Nat :=
  ((m b).map (fun blk => decodeLE ((blk.drop (4 * i)).take 4))).getD 0

/-- Limbs `[0, j)` are all zero. -/
def bnZeroedTo (m : Mem) (b j : Nat) : Prop := ∀ i, i < j → bnCell m b i = 0

theorem bnZeroedTo.zero (m : Mem) (b : Nat) : bnZeroedTo m b 0 := by
  intro i hi; omega

/-- Splitting a limb cell out of a block: writing zero there and reading it back. -/
theorem bnCell_write (m : Mem) (b j : Nat) (blk : Block)
    (hm : m b = some blk) (hj : 4 * j + 4 ≤ blk.length) :
    bnCell (m.upd b (splice blk (4 * j) (encodeLE 4 0))) b j = 0 := by
  have hlen : 4 * j + 4 ≤ (splice blk (4 * j) (encodeLE 4 0)).length := by
    rw [splice_length blk (4 * j) (encodeLE 4 0) hj]; exact hj
  have hkey : (m.upd b (splice blk (4 * j) (encodeLE 4 0))) b
      = some (splice blk (4 * j) (encodeLE 4 0)) := Mem.upd_same _ _ _
  have hs : List.take 4 ((splice blk (4 * j) (encodeLE 4 0)).drop (4 * j))
      = encodeLE 4 0 := splice_inside blk (4 * j) (encodeLE 4 0) hj
  simp only [bnCell, hkey, Option.map_some, Option.getD_some]
  rw [hs]
  simp [decodeLE_encodeLE]

/-- Writing limb `j` zero leaves all limbs below `j` unchanged. -/
theorem bnCell_write_below (m : Mem) (b j i : Nat) (blk : Block)
    (hm : m b = some blk) (hi : i < j) (hj : 4 * j + 4 ≤ blk.length) :
    bnCell (m.upd b (splice blk (4 * j) (encodeLE 4 0))) b i = bnCell m b i := by
  have hkey : (m.upd b (splice blk (4 * j) (encodeLE 4 0))) b
      = some (splice blk (4 * j) (encodeLE 4 0)) := Mem.upd_same _ _ _
  have hlen : 4 * j ≤ blk.length := by omega
  have hs : List.take 4 ((splice blk (4 * j) (encodeLE 4 0)).drop (4 * i))
      = List.take 4 (blk.drop (4 * i)) := by
    rw [read_prefix blk (4 * j) (encodeLE 4 0) hj (4 * i) 4 (by omega)]
  simp only [bnCell, hkey, hm, Option.map_some, Option.getD_some, hs]

/-- Extending the zeroed prefix by one cleared limb. -/
theorem bnZeroedTo.succ (m : Mem) (b j : Nat) (blk : Block)
    (hm : m b = some blk) (hj : 4 * j + 4 ≤ blk.length)
    (h : bnZeroedTo m b j) :
    bnZeroedTo (m.upd b (splice blk (4 * j) (encodeLE 4 0))) b (j + 1) := by
  intro i hi
  by_cases hij : i = j
  · subst hij; exact bnCell_write m b i blk hm hj
  · have hlt : i < j := by omega
    rw [bnCell_write_below m b j i blk hm hlt hj]
    exact h i hlt

/-! ### `tobj_bn_zero` (fid 60) refines the zero value

The body sets the loop index to 0, runs the zeroing loop, then writes `n = 1`.
The generated shape is

```
.set 1 0 ; tobj_bn_zero_loop0 ;
.store (.int i32) (.field (.var 0) 256) 1
```
-/

/-- `i + 1` in binary32, for an index below `2^31 - 1` (so it never overflows). -/
theorem i32_add1_val (i : Nat) (hi : i < 2147483647) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ i) (.int ⟨32, true⟩ 1) =
      .ok (.int ⟨32, true⟩ (i + 1)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, IntTy.toInt,
    arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.wrap, Res.bind]
  have h1 : ¬(2147483648 ≤ i) := by omega
  have h2 : ¬(2147483648 ≤ (i : Int) * 1 + 1) := by omega
  simp [h1, h2]
  have hw : ((i : Int) + 1) % 4294967296 = ((i + 1 : Nat) : Int) := by
    rw [Int.emod_eq_of_lt] <;> omega
  rw [hw]
  simp
  omega

/-- `cast (i32) i = i`: an identity cast. -/
theorem bnCast_i32_i32 (i : Nat) (hi : i < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ i) = .ok (.int ⟨32, true⟩ i) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  have : ¬(2147483648 ≤ i) := by omega
  simp [this]
  omega

/-- The loop's `i < 64` test, as a binary32 comparison. -/
theorem i32_lt64_val (j : Nat) (hj : j < 2147483648) :
    evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ j) (.int ⟨32, true⟩ 64) =
      .ok (boolVal (decide (j < 64))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, IntTy.toInt, Res.bind]
  have hif : (if 2147483648 ≤ j then (j : Int) - 4294967296 else (j : Int)) = (j : Int) := by
    rw [if_neg]; omega
  rw [hif]
  by_cases h : j < 64
  · have h' : ((j : Int) < 64) := by exact_mod_cast h
    simp [h, h']
  · have h' : ¬((j : Int) < 64) := by exact_mod_cast h
    simp [h, h']

end Obj.C.Proofs
