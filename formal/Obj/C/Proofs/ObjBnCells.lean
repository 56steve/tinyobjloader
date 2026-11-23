import Obj.C.Proofs.ObjBnIsZero
import Obj.C.Proofs.ObjBnSpec
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Cell-level view of a `tobj_bn` block

A `tobj_bn` is `uint32_t d[64]` followed by `int n` (260 bytes; `n` at offset
256). `BnCells blk L k` says limbs `0 … k-1` hold `L i`; `BnCount blk n` says
the count cell holds `n`. The write lemmas below are what every limb loop of the
formatter needs: a limb store changes exactly that limb, and never the count. -/

/-- Limb `i` of a `tobj_bn` block, as raw bytes. -/
def bnLimbBytes (blk : Block) (i : Nat) : List UInt8 := (blk.drop (4 * i)).take 4

/-- Limbs `[0, k)` hold `L`. -/
def BnCells (blk : Block) (L : Nat → Nat) (k : Nat) : Prop :=
  ∀ i, i < k → bnLimbBytes blk i = encodeLE 4 (L i)

/-- The limb-count cell holds `n`. -/
def BnCount (blk : Block) (n : Nat) : Prop := (blk.drop 256).take 4 = encodeLE 4 n

/-- Writing limb `j` makes it read back as the stored value. -/
theorem bnLimb_write_same (blk : Block) (j v : Nat) (hj : 4 * j + 4 ≤ blk.length) :
    bnLimbBytes (splice blk (4 * j) (encodeLE 4 v)) j = encodeLE 4 v := by
  have h := splice_inside blk (4 * j) (encodeLE 4 v) (by rw [encodeLE_length]; exact hj)
  rw [encodeLE_length] at h
  exact h

/-- Writing limb `j` leaves every other limb unchanged. -/
theorem bnLimb_write_other (blk : Block) (j i v : Nat) (hj : 4 * j + 4 ≤ blk.length)
    (hij : i ≠ j) :
    bnLimbBytes (splice blk (4 * j) (encodeLE 4 v)) i = bnLimbBytes blk i := by
  have hl : 4 * j + (encodeLE 4 v).length ≤ blk.length := by
    rw [encodeLE_length]; exact hj
  unfold bnLimbBytes
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact read_prefix blk (4 * j) (encodeLE 4 v) hl (4 * i) 4 (by omega)
  · exact read_suffix blk (4 * j) (encodeLE 4 v) hl (4 * i) 4
      (by rw [encodeLE_length]; omega)

/-- A limb write below the count cell leaves the count unchanged. -/
theorem bnCount_write_limb (blk : Block) (j v : Nat) (hj : j < 64)
    (hlen : 260 ≤ blk.length) :
    ((splice blk (4 * j) (encodeLE 4 v)).drop 256).take 4 = (blk.drop 256).take 4 := by
  exact read_suffix blk (4 * j) (encodeLE 4 v) (by rw [encodeLE_length]; omega) 256 4
    (by rw [encodeLE_length]; omega)

/-- Writing the count cell leaves every limb unchanged. -/
theorem bnLimb_write_count (blk : Block) (i v : Nat) (hi : i < 64)
    (hlen : 260 ≤ blk.length) :
    bnLimbBytes (splice blk 256 (encodeLE 4 v)) i = bnLimbBytes blk i := by
  unfold bnLimbBytes
  exact read_prefix blk 256 (encodeLE 4 v) (by rw [encodeLE_length]; omega) (4 * i) 4
    (by omega)

/-- Writing the count cell makes it read back. -/
theorem bnCount_write_same (blk : Block) (v : Nat) (hlen : 260 ≤ blk.length) :
    BnCount (splice blk 256 (encodeLE 4 v)) v := by
  have h := splice_inside blk 256 (encodeLE 4 v) (by rw [encodeLE_length]; omega)
  rw [encodeLE_length] at h
  exact h

/-- `&a->d[i]` for an in-range `int` index `i`. -/
theorem bn_limb_index (s : State) (v ab : Nat) (blk : Block) (i : Nat)
    (hv : s.locals v = some (.ptr ab 0)) (hm : s.mem ab = some blk)
    (hlen : 260 ≤ blk.length) (hi : i < 64) (iv : Nat) (hiv : s.locals iv = some (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.index (.field (.var v) 0) (.var iv) 4) (.ptr ab (4 * i)) := by
  have hf : EvE Gen.prog s (.field (.var v) 0) (.ptr ab 0) :=
    fa_at s (.var v) ab 0 blk (EvE.var hv) hm (by omega)
  refine EvE.index hf (EvE.var hiv) ?_
  have htoInt : IntTy.toInt ⟨32, true⟩ i = (i : Int) := by
    simp [IntTy.toInt]; omega
  simp only [if_true, show (⟨32, true⟩ : IntTy).signed = true from rfl]
  rw [htoInt]
  simp only [ptrAdd, hm]
  have h1 : (0 : Int) ≤ ((0 : Nat) : Int) + (i : Int) * ((4 : Nat) : Int) := by omega
  have h2 : ((0 : Nat) : Int) + (i : Int) * ((4 : Nat) : Int) ≤ (blk.length : Int) := by omega
  rw [if_pos ⟨h1, h2⟩]
  congr 2
  omega

end Obj.C.Proofs
