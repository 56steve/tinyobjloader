import Mathlib.Tactic
import Obj.C.Proofs.ObjBnShl
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_dparts_of_bits` (fid 72)

Decodes a binary64 pattern into `tobj_dparts` (layout: `neg` i32 @0, `m` u64 @8,
`e` i32 @16, `is_zero` @20, `is_nan` @24, `is_inf` @28; 32 bytes). -/

/-- Decoded fields: sign, significand, exponent, zero/NaN/inf flags. -/
structure DP where
  neg : Nat
  m : Nat
  e : Int
  z : Nat
  nan : Nat
  inf : Nat

def dpOf (bits : Nat) : DP :=
  let ex : Nat := (bits / 2 ^ 52) % 2048
  let fr : Nat := bits % 2 ^ 52
  let ng : Nat := bits / 2 ^ 63
  if ex = 2047 then
    if fr ≠ 0 then ⟨ng, 0, -1074, 0, 1, 0⟩ else ⟨ng, 0, -1074, 0, 0, 1⟩
  else if ex = 0 then
    if fr = 0 then ⟨ng, 0, -1074, 1, 0, 0⟩ else ⟨ng, fr, -1074, 0, 0, 0⟩
  else ⟨ng, fr + 2 ^ 52, (ex : Int) - 1075, 0, 0, 0⟩

/-- The struct cells hold `d`. -/
def DpCells (blk : Block) (d : DP) : Prop :=
  (blk.drop 0).take 4 = encodeLE 4 d.neg ∧ (blk.drop 8).take 8 = encodeLE 8 d.m ∧
  (blk.drop 16).take 4 = encodeLE 4 (IntTy.wrap ⟨32, true⟩ d.e) ∧
  (blk.drop 20).take 4 = encodeLE 4 d.z ∧ (blk.drop 24).take 4 = encodeLE 4 d.nan ∧
  (blk.drop 28).take 4 = encodeLE 4 d.inf

/-- Reading a field after a disjoint write. -/
theorem field_other (blk : Block) (o : Nat) (bs : Block) (j n : Nat)
    (h : o + bs.length ≤ blk.length) (hd : j + n ≤ o ∨ o + bs.length ≤ j) :
    ((splice blk o bs).drop j).take n = (blk.drop j).take n := by
  rcases hd with hd | hd
  · exact read_prefix blk o bs h j n hd
  · exact read_suffix blk o bs h j n hd

theorem field_same (blk : Block) (o : Nat) (bs : Block) (h : o + bs.length ≤ blk.length) :
    ((splice blk o bs).drop o).take bs.length = bs := splice_inside blk o bs h

/-- A store of an integer field at offset `o` of the struct pointed to by local `v`. -/
theorem dp_store (s : State) (v pb o : Nat) (blk : Block) (t : IntTy) (w x : Nat) (e : Expr)
    (hw : t.bytes = w)
    (hv : s.locals v = some (.ptr pb 0)) (hm : s.mem pb = some blk) (hl : o + w ≤ blk.length)
    (he : EvE Gen.prog s e (.int t x)) (hro : s.ro = false) :
    ExS Gen.prog s (.store (.int t) (.field (.var v) o) e) .normal
      { s with mem := s.mem.upd pb (splice blk o (encodeLE w x)) } := by
  subst hw
  exact ExS.store (fa_at s (.var v) pb o blk (EvE.var hv) hm (by omega)) he hro
    (store_int s.mem pb o blk hm t x hl)

theorem i32_neg1074 :
    evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ 1074) =
      .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ (-1074))) := by
  simp [evalUn, intOf, arith, IntTy.toInt, IntTy.inRange, IntTy.minVal, IntTy.maxVal,
    IntTy.wrap, IntTy.modulus]

theorem i32_sub_int (a c : Nat) (ha : a < 2147483648) (hc : c < 2147483648) :
    evalBin .sub (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ c) =
      .ok (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ ((a : Int) - c))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.inRange,
    IntTy.minVal, IntTy.maxVal, Res.bind, show ¬ 2147483648 ≤ a from by omega,
    show ¬ 2147483648 ≤ c from by omega]
  omega

theorem u64_shr_val' (v k : Nat) (hk : k < 64) :
    evalBin .shr (some ⟨64, false⟩) (.int ⟨64, false⟩ v) (.int ⟨32, true⟩ k) =
      .ok (.int ⟨64, false⟩ (v / 2 ^ k)) := u64_shr_val v k hk

theorem u64_shl_1_52 :
    evalBin .shl (some ⟨64, false⟩) (.int ⟨64, false⟩ 1) (.int ⟨32, true⟩ 52) =
      .ok (.int ⟨64, false⟩ (2 ^ 52)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp [binInt, intOf, guard, IntTy.toInt, IntTy.modulus]

theorem u64_bor_val (a b : Nat) :
    evalBin .bor (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) =
      .ok (.int ⟨64, false⟩ (a ||| b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

/-- The six field byte ranges of a `tobj_dparts` block. -/
def DpF (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) : Prop :=
  32 ≤ blk.length ∧ (blk.drop 0).take 4 = a0 ∧ (blk.drop 8).take 8 = a8 ∧
  (blk.drop 16).take 4 = a16 ∧ (blk.drop 20).take 4 = a20 ∧ (blk.drop 24).take 4 = a24 ∧
  (blk.drop 28).take 4 = a28

theorem dpF_upd0 (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) (x : Nat)
    (h : DpF blk a0 a8 a16 a20 a24 a28) : DpF (splice blk 0 (encodeLE 4 x)) (encodeLE 4 x) a8 a16 a20 a24 a28 := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl,
    (by have := field_same blk 0 (encodeLE 4 x) (by rw [encodeLE_length]; omega); rwa [encodeLE_length] at this), (by rw [field_other blk 0 (encodeLE 4 x) 8 8 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h1), (by rw [field_other blk 0 (encodeLE 4 x) 16 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h2), (by rw [field_other blk 0 (encodeLE 4 x) 20 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h3), (by rw [field_other blk 0 (encodeLE 4 x) 24 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h4), (by rw [field_other blk 0 (encodeLE 4 x) 28 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h5)⟩

theorem dpF_upd8 (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) (x : Nat)
    (h : DpF blk a0 a8 a16 a20 a24 a28) : DpF (splice blk 8 (encodeLE 8 x)) a0 (encodeLE 8 x) a16 a20 a24 a28 := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl,
    (by rw [field_other blk 8 (encodeLE 8 x) 0 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h0), (by have := field_same blk 8 (encodeLE 8 x) (by rw [encodeLE_length]; omega); rwa [encodeLE_length] at this), (by rw [field_other blk 8 (encodeLE 8 x) 16 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h2), (by rw [field_other blk 8 (encodeLE 8 x) 20 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h3), (by rw [field_other blk 8 (encodeLE 8 x) 24 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h4), (by rw [field_other blk 8 (encodeLE 8 x) 28 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h5)⟩

theorem dpF_upd16 (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) (x : Nat)
    (h : DpF blk a0 a8 a16 a20 a24 a28) : DpF (splice blk 16 (encodeLE 4 x)) a0 a8 (encodeLE 4 x) a20 a24 a28 := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl,
    (by rw [field_other blk 16 (encodeLE 4 x) 0 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h0), (by rw [field_other blk 16 (encodeLE 4 x) 8 8 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h1), (by have := field_same blk 16 (encodeLE 4 x) (by rw [encodeLE_length]; omega); rwa [encodeLE_length] at this), (by rw [field_other blk 16 (encodeLE 4 x) 20 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h3), (by rw [field_other blk 16 (encodeLE 4 x) 24 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h4), (by rw [field_other blk 16 (encodeLE 4 x) 28 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h5)⟩

theorem dpF_upd20 (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) (x : Nat)
    (h : DpF blk a0 a8 a16 a20 a24 a28) : DpF (splice blk 20 (encodeLE 4 x)) a0 a8 a16 (encodeLE 4 x) a24 a28 := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl,
    (by rw [field_other blk 20 (encodeLE 4 x) 0 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h0), (by rw [field_other blk 20 (encodeLE 4 x) 8 8 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h1), (by rw [field_other blk 20 (encodeLE 4 x) 16 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h2), (by have := field_same blk 20 (encodeLE 4 x) (by rw [encodeLE_length]; omega); rwa [encodeLE_length] at this), (by rw [field_other blk 20 (encodeLE 4 x) 24 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h4), (by rw [field_other blk 20 (encodeLE 4 x) 28 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h5)⟩

theorem dpF_upd24 (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) (x : Nat)
    (h : DpF blk a0 a8 a16 a20 a24 a28) : DpF (splice blk 24 (encodeLE 4 x)) a0 a8 a16 a20 (encodeLE 4 x) a28 := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl,
    (by rw [field_other blk 24 (encodeLE 4 x) 0 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h0), (by rw [field_other blk 24 (encodeLE 4 x) 8 8 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h1), (by rw [field_other blk 24 (encodeLE 4 x) 16 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h2), (by rw [field_other blk 24 (encodeLE 4 x) 20 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h3), (by have := field_same blk 24 (encodeLE 4 x) (by rw [encodeLE_length]; omega); rwa [encodeLE_length] at this), (by rw [field_other blk 24 (encodeLE 4 x) 28 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h5)⟩

theorem dpF_upd28 (blk : Block) (a0 a8 a16 a20 a24 a28 : List UInt8) (x : Nat)
    (h : DpF blk a0 a8 a16 a20 a24 a28) : DpF (splice blk 28 (encodeLE 4 x)) a0 a8 a16 a20 a24 (encodeLE 4 x) := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl,
    (by rw [field_other blk 28 (encodeLE 4 x) 0 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h0), (by rw [field_other blk 28 (encodeLE 4 x) 8 8 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h1), (by rw [field_other blk 28 (encodeLE 4 x) 16 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h2), (by rw [field_other blk 28 (encodeLE 4 x) 20 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h3), (by rw [field_other blk 28 (encodeLE 4 x) 24 4 (by rw [encodeLE_length]; omega) (by rw [encodeLE_length]; omega)]; exact h4), (by have := field_same blk 28 (encodeLE 4 x) (by rw [encodeLE_length]; omega); rwa [encodeLE_length] at this)⟩

theorem cast_i32_u64_small (x : Nat) (hx : x < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨64, false⟩ x) = .ok (.int ⟨32, true⟩ x) := by
  simp [evalCast, IntTy.modulus]; omega

theorem cast_i32_u32_small (x : Nat) (hx : x < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, false⟩ x) = .ok (.int ⟨32, true⟩ x) := by
  simp [evalCast, IntTy.modulus]; omega

theorem and_mask (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

/-- **`tobj_dparts_of_bits` refines `dpOf`.** For a pattern `bits < 2^64` and a
    struct block of at least 32 bytes, the body leaves exactly `dpOf bits` in the
    six fields and changes no other block. -/
theorem tobj_dparts_of_bits_refines (mm : Mem) (pb : Nat) (blk : Block) (bits : Nat)
    (hmb : mm pb = some blk) (hlen : 32 ≤ blk.length) (hbits : bits < 18446744073709551616) :
    ∃ s' o, ExS Gen.prog
      ⟨frameLocals Gen.tobj_dparts_of_bits.params [.int ⟨64, false⟩ bits, .ptr pb 0], mm, false⟩
      Gen.tobj_dparts_of_bits.body o s' ∧ (o = .normal ∨ o = .ret none) ∧
      (∃ b', s'.mem pb = some b' ∧ b'.length = blk.length ∧ DpCells b' (dpOf bits)) ∧
      (∀ x, x ≠ pb → s'.mem x = mm x) := by
  let s0 : State :=
    ⟨frameLocals Gen.tobj_dparts_of_bits.params [.int ⟨64, false⟩ bits, .ptr pb 0], mm, false⟩
  have l0 : s0.locals 0 = some (.int ⟨64, false⟩ bits) := by
    simp [s0, frameLocals, Gen.tobj_dparts_of_bits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr pb 0) := by
    simp [s0, frameLocals, Gen.tobj_dparts_of_bits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  set ng : Nat := bits / 2 ^ 63 with hng
  set ex : Nat := (bits / 2 ^ 52) % 2048 with hex
  set fr : Nat := bits % 2 ^ 52 with hfr
  have hng1 : ng < 2 := by omega
  have hex1 : ex < 2048 := by omega
  have hfr1 : fr < 2 ^ 52 := Nat.mod_lt _ (by positivity)
  have hw : IntTy.wrap ⟨32, true⟩ (-1074) = 4294966222 := by native_decide
  -- the six initial stores
  have e1 : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.bin .shr (some ⟨64, false⟩) (.var 0)
      (.const (.int ⟨32, true⟩ 63)))) (.int ⟨32, true⟩ ng) :=
    EvE.cast (EvE.bin (EvE.var l0) (EvE.const _) (u64_shr_val bits 63 (by omega)))
      (cast_i32_u64_small _ (by omega))
  let b1 := splice blk 0 (encodeLE 4 ng)
  let t1 : State := { s0 with mem := s0.mem.upd pb b1 }
  have hS1 := dp_store s0 1 pb 0 blk ⟨32, true⟩ 4 ng _ rfl l1 hmb (by omega) e1 rfl
  have hl1 : 32 ≤ b1.length := by
    show 32 ≤ (splice blk 0 (encodeLE 4 ng)).length
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hlen
  have hm1 : t1.mem pb = some b1 := Mem.upd_same _ _ _
  have l1t1 : t1.locals 1 = some (.ptr pb 0) := l1
  let b2 := splice b1 20 (encodeLE 4 0)
  let t2 : State := { t1 with mem := t1.mem.upd pb b2 }
  have hS2 := dp_store t1 1 pb 20 b1 ⟨32, true⟩ 4 0 _ rfl l1t1 hm1 (by omega)
    (EvE.const _) rfl
  have hl2 : 32 ≤ b2.length := by
    show 32 ≤ (splice b1 20 (encodeLE 4 0)).length
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl1
  have hm2 : t2.mem pb = some b2 := Mem.upd_same _ _ _
  let b3 := splice b2 24 (encodeLE 4 0)
  let t3 : State := { t2 with mem := t2.mem.upd pb b3 }
  have hS3 := dp_store t2 1 pb 24 b2 ⟨32, true⟩ 4 0 _ rfl l1t1 hm2 (by omega)
    (EvE.const _) rfl
  have hl3 : 32 ≤ b3.length := by
    show 32 ≤ (splice b2 24 (encodeLE 4 0)).length
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl2
  have hm3 : t3.mem pb = some b3 := Mem.upd_same _ _ _
  let b4 := splice b3 28 (encodeLE 4 0)
  let t4 : State := { t3 with mem := t3.mem.upd pb b4 }
  have hS4 := dp_store t3 1 pb 28 b3 ⟨32, true⟩ 4 0 _ rfl l1t1 hm3 (by omega)
    (EvE.const _) rfl
  have hl4 : 32 ≤ b4.length := by
    show 32 ≤ (splice b3 28 (encodeLE 4 0)).length
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl3
  have hm4 : t4.mem pb = some b4 := Mem.upd_same _ _ _
  let b5 := splice b4 8 (encodeLE 8 0)
  let t5 : State := { t4 with mem := t4.mem.upd pb b5 }
  have hS5 := dp_store t4 1 pb 8 b4 ⟨64, false⟩ 8 0 _ rfl l1t1 hm4 (by omega)
    (EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))) rfl
  have hl5 : 32 ≤ b5.length := by
    show 32 ≤ (splice b4 8 (encodeLE 8 0)).length
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl4
  have hm5 : t5.mem pb = some b5 := Mem.upd_same _ _ _
  let b6 := splice b5 16 (encodeLE 4 (IntTy.wrap ⟨32, true⟩ (-1074)))
  let t6 : State := { t5 with mem := t5.mem.upd pb b6 }
  have hS6 := dp_store t5 1 pb 16 b5 ⟨32, true⟩ 4 (IntTy.wrap ⟨32, true⟩ (-1074)) _ rfl l1t1 hm5
    (by omega) (EvE.un (EvE.const _) i32_neg1074) rfl
  have hl6 : 32 ≤ b6.length := by
    show 32 ≤ (splice b5 16 (encodeLE 4 (IntTy.wrap ⟨32, true⟩ (-1074)))).length
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl5
  have hm6 : t6.mem pb = some b6 := Mem.upd_same _ _ _
  -- field tracking
  have hF0 : DpF blk ((blk.drop 0).take 4) ((blk.drop 8).take 8) ((blk.drop 16).take 4)
      ((blk.drop 20).take 4) ((blk.drop 24).take 4) ((blk.drop 28).take 4) :=
    ⟨hlen, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hF6 : DpF b6 (encodeLE 4 ng) (encodeLE 8 0) (encodeLE 4 (IntTy.wrap ⟨32, true⟩ (-1074)))
      (encodeLE 4 0) (encodeLE 4 0) (encodeLE 4 0) :=
    dpF_upd16 _ _ _ _ _ _ _ _ (dpF_upd8 _ _ _ _ _ _ _ _ (dpF_upd28 _ _ _ _ _ _ _ _
      (dpF_upd24 _ _ _ _ _ _ _ _ (dpF_upd20 _ _ _ _ _ _ _ _ (dpF_upd0 _ _ _ _ _ _ _ _ hF0)))))
  -- exp and frac locals
  have l0t6 : t6.locals 0 = some (.int ⟨64, false⟩ bits) := l0
  have hexE : EvE Gen.prog t6 (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩)
      (.bin .shr (some ⟨64, false⟩) (.var 0) (.const (.int ⟨32, true⟩ 52)))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2047))))) (.int ⟨32, false⟩ ex) := by
    have h1 := EvE.bin (p := Gen.prog) (EvE.bin (EvE.var l0t6) (EvE.const _) (u64_shr_val bits 52 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_u32_const 2047 (by decide))) (evalBin_band_u64 _ 2047)
    have h2 := EvE.cast h1 (cast_u32_u64 _)
    rw [show (2047 : Nat) = 2 ^ 11 - 1 from rfl, and_mask, Nat.mod_eq_of_lt (by omega)] at h2
    exact h2
  let t7 : State := { t6 with locals := t6.locals.upd 2 (.int ⟨32, false⟩ ex) }
  have l0t7 : t7.locals 0 = some (.int ⟨64, false⟩ bits) := by simpa [t7, Locals.upd] using l0t6
  have hfrE : EvE Gen.prog t7 (.cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 0)) (.const (.int ⟨64, false⟩ 4503599627370495))))
      (.int ⟨64, false⟩ fr) := by
    have h1 := EvE.bin (p := Gen.prog) (EvE.cast (EvE.var l0t7) (cast_u64_u64 bits hbits))
      (EvE.const _) (evalBin_band_u64 bits 4503599627370495)
    rw [show (4503599627370495 : Nat) = 2 ^ 52 - 1 from rfl, and_mask] at h1
    exact EvE.cast h1 (cast_u64_u64 _ (by omega))
  let t8 : State := { t7 with locals := t7.locals.upd 3 (.int ⟨64, false⟩ fr) }
  have l1t8 : t8.locals 1 = some (.ptr pb 0) := by simpa [t8, t7, Locals.upd] using l1t1
  have l2t8 : t8.locals 2 = some (.int ⟨32, false⟩ ex) := by simp [t8, t7, Locals.upd]
  have l3t8 : t8.locals 3 = some (.int ⟨64, false⟩ fr) := by simp [t8, Locals.upd]
  have hm8 : t8.mem pb = some b6 := hm6
  have hro8 : t8.ro = false := rfl
  have hpre : ∀ T o s', ExS Gen.prog t8 T o s' →
      ExS Gen.prog s0 (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 0) (.cast ⟨32, true⟩
        (.bin .shr (some ⟨64, false⟩) (.var 0) (.const (.int ⟨32, true⟩ 63)))))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 20) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 24) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 28) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 1) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 16) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1074))))
        (.seq (.set 2 (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.bin .shr (some ⟨64, false⟩) (.var 0)
            (.const (.int ⟨32, true⟩ 52))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2047))))))
        (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 0))
            (.const (.int ⟨64, false⟩ 4503599627370495))))) T)))))))) o s' := by
    intro T o s' hT
    exact ExS.seq hS1 (ExS.seq hS2 (ExS.seq hS3 (ExS.seq hS4 (ExS.seq hS5 (ExS.seq hS6
      (ExS.seq (ExS.set hexE) (ExS.seq (ExS.set hfrE) hT)))))))
  have hfr8 : ∀ x, x ≠ pb → t8.mem x = mm x := by
    intro x hx
    show (t5.mem.upd pb b6) x = _
    simp only [Mem.upd_ne _ _ hx]
    show (t4.mem.upd pb b5) x = _
    simp only [Mem.upd_ne _ _ hx]
    show (t3.mem.upd pb b4) x = _
    simp only [Mem.upd_ne _ _ hx]
    show (t2.mem.upd pb b3) x = _
    simp only [Mem.upd_ne _ _ hx]
    show (t1.mem.upd pb b2) x = _
    simp only [Mem.upd_ne _ _ hx]
    show (s0.mem.upd pb b1) x = _
    simp only [Mem.upd_ne _ _ hx]
    rfl
  have hbody : Gen.tobj_dparts_of_bits.body = .seq (.store (.int ⟨32, true⟩) (.field (.var 1) 0)
      (.cast ⟨32, true⟩ (.bin .shr (some ⟨64, false⟩) (.var 0) (.const (.int ⟨32, true⟩ 63)))))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 20) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 24) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 28) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨64, false⟩) (.field (.var 1) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
        (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 16) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1074))))
        (.seq (.set 2 (.cast ⟨32, false⟩ (.bin .band (some ⟨64, false⟩) (.bin .shr (some ⟨64, false⟩) (.var 0)
            (.const (.int ⟨32, true⟩ 52))) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2047))))))
        (.seq (.set 3 (.cast ⟨64, false⟩ (.bin .band (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 0))
            (.const (.int ⟨64, false⟩ 4503599627370495)))))
        (.seq (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 2047)))
            (.seq (.ite (.bin .ne (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
                (.store (.int ⟨32, true⟩) (.field (.var 1) 24) (.const (.int ⟨32, true⟩ 1)))
                (.store (.int ⟨32, true⟩) (.field (.var 1) 28) (.const (.int ⟨32, true⟩ 1)))) (.ret none))
            .skip)
          (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 0)))
            (.seq (.ite (.bin .eq (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
                (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 20) (.const (.int ⟨32, true⟩ 1))) (.ret none)) .skip)
              (.seq (.store (.int ⟨64, false⟩) (.field (.var 1) 8) (.var 3))
                (.store (.int ⟨32, true⟩) (.field (.var 1) 16) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1074))))))
            (.seq (.store (.int ⟨64, false⟩) (.field (.var 1) 8) (.cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
                (.cast ⟨64, false⟩ (.var 3)) (.bin .shl (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 1))
                  (.const (.int ⟨32, true⟩ 52))))))
              (.store (.int ⟨32, true⟩) (.field (.var 1) 16) (.bin .sub (some ⟨32, true⟩)
                (.cast ⟨32, true⟩ (.var 2)) (.const (.int ⟨32, true⟩ 1075)))))))))))))) := rfl
  rw [hbody]
  have hlb6 : b6.length = blk.length := by
    show (splice b5 16 _).length = _
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
    show (splice b4 8 _).length = _
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
    show (splice b3 28 _).length = _
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
    show (splice b2 24 _).length = _
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
    show (splice b1 20 _).length = _
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
    show (splice blk 0 _).length = _
    rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
  have hEx := EvE.bin (p := Gen.prog) (EvE.var l2t8) (EvE.const (.int ⟨32, false⟩ 2047)) (eq_u32 ex 2047)
  have hz8 : EvE Gen.prog t8 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_u32_const 0 (by decide))
  -- generic final-field helper
  have fin : ∀ (s' : State) (b' : Block) (d : DP), s'.mem pb = some b' →
      b'.length = blk.length → DpF b' (encodeLE 4 d.neg) (encodeLE 8 d.m)
        (encodeLE 4 (IntTy.wrap ⟨32, true⟩ d.e)) (encodeLE 4 d.z) (encodeLE 4 d.nan)
        (encodeLE 4 d.inf) →
      ∃ b', s'.mem pb = some b' ∧ b'.length = blk.length ∧ DpCells b' d := by
    intro s' b' d hm hl hF
    obtain ⟨_, h0, h1, h2, h3, h4, h5⟩ := hF
    exact ⟨b', hm, hl, h0, h1, h2, h3, h4, h5⟩
  by_cases h2047 : ex = 2047
  · rw [show decide (ex = 2047) = true from by simpa using h2047] at hEx
    have hNe := EvE.bin (p := Gen.prog) (EvE.var l3t8) hz8 (u64_ne_val fr 0)
    by_cases hfr0 : fr ≠ 0
    · rw [show decide (fr ≠ 0) = true from by simpa using hfr0] at hNe
      have hS := dp_store t8 1 pb 24 b6 ⟨32, true⟩ 4 1 _ rfl l1t8 hm8 (by omega)
        (EvE.const _) rfl
      refine ⟨_, .ret none, hpre _ _ _ (ExS.seq_ret (ExS.ite hEx (bc := true) (truthy_boolVal true)
        (ExS.seq (ExS.ite hNe (bc := true) (truthy_boolVal true) hS) ExS.ret_none))), Or.inr rfl, ?_, ?_⟩
      · refine fin _ _ (dpOf bits) (Mem.upd_same _ _ _) (by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlb6]) ?_
        have := dpF_upd24 _ _ _ _ _ _ _ 1 hF6
        have hd : dpOf bits = ⟨ng, 0, -1074, 0, 1, 0⟩ := by
          dsimp only [dpOf]; rw [if_pos h2047, if_pos hfr0]
        rw [hd]; exact this
      · intro x hx; show (t8.mem.upd pb _) x = _; rw [Mem.upd_ne _ _ hx]; exact hfr8 x hx
    · rw [show decide (fr ≠ 0) = false from by simpa using hfr0] at hNe
      have hS := dp_store t8 1 pb 28 b6 ⟨32, true⟩ 4 1 _ rfl l1t8 hm8 (by omega)
        (EvE.const _) rfl
      refine ⟨_, .ret none, hpre _ _ _ (ExS.seq_ret (ExS.ite hEx (bc := true) (truthy_boolVal true)
        (ExS.seq (ExS.ite hNe (bc := false) (truthy_boolVal false) hS) ExS.ret_none))), Or.inr rfl, ?_, ?_⟩
      · refine fin _ _ (dpOf bits) (Mem.upd_same _ _ _) (by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlb6]) ?_
        have := dpF_upd28 _ _ _ _ _ _ _ 1 hF6
        have hd : dpOf bits = ⟨ng, 0, -1074, 0, 0, 1⟩ := by
          dsimp only [dpOf]; rw [if_pos h2047, if_neg hfr0]
        rw [hd]; exact this
      · intro x hx; show (t8.mem.upd pb _) x = _; rw [Mem.upd_ne _ _ hx]; exact hfr8 x hx
  · rw [show decide (ex = 2047) = false from by simpa using h2047] at hEx
    have hE0 := EvE.bin (p := Gen.prog) (EvE.var l2t8) (EvE.const (.int ⟨32, false⟩ 0)) (eq_u32 ex 0)
    have hskip : ExS Gen.prog t8 (.ite (.bin .eq (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 2047)))
        (.seq (.ite (.bin .ne (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0))))
            (.store (.int ⟨32, true⟩) (.field (.var 1) 24) (.const (.int ⟨32, true⟩ 1)))
            (.store (.int ⟨32, true⟩) (.field (.var 1) 28) (.const (.int ⟨32, true⟩ 1)))) (.ret none))
        .skip) .normal t8 := ExS.ite hEx (bc := false) (truthy_boolVal false) ExS.skip
    by_cases hex0 : ex = 0
    · rw [show decide (ex = 0) = true from by simpa using hex0] at hE0
      have hEq := EvE.bin (p := Gen.prog) (EvE.var l3t8) hz8 (u64_eq_val fr 0)
      by_cases hfr0 : fr = 0
      · rw [show decide (fr = 0) = true from by simpa using hfr0] at hEq
        have hS := dp_store t8 1 pb 20 b6 ⟨32, true⟩ 4 1 _ rfl l1t8 hm8 (by omega)
          (EvE.const _) rfl
        refine ⟨_, .ret none, hpre _ _ _ (ExS.seq hskip (ExS.ite hE0 (bc := true) (truthy_boolVal true)
          (ExS.seq_ret (ExS.ite hEq (bc := true) (truthy_boolVal true) (ExS.seq hS ExS.ret_none))))),
          Or.inr rfl, ?_, ?_⟩
        · refine fin _ _ (dpOf bits) (Mem.upd_same _ _ _) (by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hlb6]) ?_
          have := dpF_upd20 _ _ _ _ _ _ _ 1 hF6
          have hd : dpOf bits = ⟨ng, 0, -1074, 1, 0, 0⟩ := by
            dsimp only [dpOf]; rw [if_neg h2047, if_pos hex0, if_pos hfr0]
          rw [hd]; exact this
        · intro x hx; show (t8.mem.upd pb _) x = _; rw [Mem.upd_ne _ _ hx]; exact hfr8 x hx
      · rw [show decide (fr = 0) = false from by simpa using hfr0] at hEq
        have hS := dp_store t8 1 pb 8 b6 ⟨64, false⟩ 8 fr _ rfl l1t8 hm8 (by omega)
          (EvE.var l3t8) rfl
        let u1 : State := { t8 with mem := t8.mem.upd pb (splice b6 8 (encodeLE 8 fr)) }
        have hmu : u1.mem pb = some (splice b6 8 (encodeLE 8 fr)) := Mem.upd_same _ _ _
        have hS' := dp_store u1 1 pb 16 (splice b6 8 (encodeLE 8 fr)) ⟨32, true⟩ 4
          (IntTy.wrap ⟨32, true⟩ (-1074)) _ rfl l1t8 hmu
          (by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega)
          (EvE.un (EvE.const _) i32_neg1074) rfl
        refine ⟨_, .normal, hpre _ _ _ (ExS.seq hskip (ExS.ite hE0 (bc := true) (truthy_boolVal true)
          (ExS.seq (ExS.ite hEq (bc := false) (truthy_boolVal false) ExS.skip) (ExS.seq hS hS')))),
          Or.inl rfl, ?_, ?_⟩
        · refine fin _ _ (dpOf bits) (Mem.upd_same _ _ _) ?_ ?_
          · rw [splice_length _ _ _ (by rw [encodeLE_length, splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega),
              splice_length _ _ _ (by rw [encodeLE_length]; omega), hlb6]
          · have := dpF_upd16 _ _ _ _ _ _ _ (IntTy.wrap ⟨32, true⟩ (-1074)) (dpF_upd8 _ _ _ _ _ _ _ fr hF6)
            have hd : dpOf bits = ⟨ng, fr, -1074, 0, 0, 0⟩ := by
              dsimp only [dpOf]; rw [if_neg h2047, if_pos hex0, if_neg hfr0]
            rw [hd]; exact this
        · intro x hx
          show ((u1.mem).upd pb _) x = _
          rw [Mem.upd_ne _ _ hx]
          show (t8.mem.upd pb _) x = _
          rw [Mem.upd_ne _ _ hx]; exact hfr8 x hx
    · rw [show decide (ex = 0) = false from by simpa using hex0] at hE0
      have hmE : EvE Gen.prog t8 (.cast ⟨64, false⟩ (.bin .bor (some ⟨64, false⟩)
          (.cast ⟨64, false⟩ (.var 3)) (.bin .shl (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 1))
            (.const (.int ⟨32, true⟩ 52))))) (.int ⟨64, false⟩ (fr + 2 ^ 52)) := by
        have h1 := EvE.bin (p := Gen.prog) (EvE.cast (EvE.var l3t8) (cast_u64_u64 fr (by omega)))
          (EvE.bin (EvE.const _) (EvE.const _) u64_shl_1_52) (u64_bor_val fr (2 ^ 52))
        have hor : fr ||| 2 ^ 52 = fr + 2 ^ 52 := by
          rw [Nat.or_comm, ← Nat.one_mul (2 ^ 52), ← Nat.shiftLeft_eq,
            ← Nat.shiftLeft_add_eq_or_of_lt hfr1 1, Nat.shiftLeft_eq]; ring
        rw [hor] at h1
        exact EvE.cast h1 (cast_u64_u64 _ (by omega))
      have hS := dp_store t8 1 pb 8 b6 ⟨64, false⟩ 8 (fr + 2 ^ 52) _ rfl l1t8 hm8
        (by omega) hmE rfl
      let u1 : State :=
        { t8 with mem := t8.mem.upd pb (splice b6 8 (encodeLE 8 (fr + 2 ^ 52))) }
      have hmu : u1.mem pb = some (splice b6 8 (encodeLE 8 (fr + 2 ^ 52))) := Mem.upd_same _ _ _
      have l2u : u1.locals 2 = some (.int ⟨32, false⟩ ex) := l2t8
      have heE : EvE Gen.prog u1 (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 2))
          (.const (.int ⟨32, true⟩ 1075))) (.int ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ ((ex : Int) - 1075))) :=
        EvE.bin (EvE.cast (EvE.var l2u) (cast_i32_u32_small ex (by omega))) (EvE.const _)
          (i32_sub_int ex 1075 (by omega) (by decide))
      have hS' := dp_store u1 1 pb 16 (splice b6 8 (encodeLE 8 (fr + 2 ^ 52))) ⟨32, true⟩ 4
        (IntTy.wrap ⟨32, true⟩ ((ex : Int) - 1075)) _ rfl l1t8 hmu
        (by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega)
        heE rfl
      refine ⟨_, .normal, hpre _ _ _ (ExS.seq hskip (ExS.ite hE0 (bc := false) (truthy_boolVal false)
        (ExS.seq hS hS'))), Or.inl rfl, ?_, ?_⟩
      · refine fin _ _ (dpOf bits) (Mem.upd_same _ _ _) ?_ ?_
        · rw [splice_length _ _ _ (by rw [encodeLE_length, splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega),
            splice_length _ _ _ (by rw [encodeLE_length]; omega), hlb6]
        · have := dpF_upd16 _ _ _ _ _ _ _ (IntTy.wrap ⟨32, true⟩ ((ex : Int) - 1075))
            (dpF_upd8 _ _ _ _ _ _ _ (fr + 2 ^ 52) hF6)
          have hd : dpOf bits = ⟨ng, fr + 2 ^ 52, (ex : Int) - 1075, 0, 0, 0⟩ := by
            dsimp only [dpOf]; rw [if_neg h2047, if_neg hex0]
          rw [hd]; exact this
      · intro x hx
        show ((u1.mem).upd pb _) x = _
        rw [Mem.upd_ne _ _ hx]
        show (t8.mem.upd pb _) x = _
        rw [Mem.upd_ne _ _ hx]; exact hfr8 x hx

end Obj.C.Proofs
