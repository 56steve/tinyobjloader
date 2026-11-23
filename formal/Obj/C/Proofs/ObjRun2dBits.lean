import Obj.C.Proofs.ObjRun2dReflex
namespace Obj.C.Proofs
open Obj.C Obj

/-- The byte value at offset `q` of a block. -/
def bt (R : Block) (q : Nat) : Nat := decodeLE ((R.drop q).take 1)

theorem enc1_dec1 (l : List UInt8) (h : l.length = 1) : encodeLE 1 (decodeLE l) = l := by
  match l, h with
  | [b], _ => simp [encodeLE, decodeLE]

theorem mask_testBit : ∀ t, t < 8 → ∀ i, i < 8 → (255 - 2 ^ t).testBit i = !decide (i = t) := by
  decide

theorem or_testBit_two_pow (x t i : Nat) : (x ||| 2 ^ t).testBit i = (x.testBit i || decide (t = i)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem bt_upd_same (R : Block) (o v : Nat) (ho : o < R.length) (hv : v < 256) :
    bt (R.take o ++ encodeLE 1 v ++ R.drop (o + 1)) o = v := by
  unfold bt
  have hl : (R.take o).length = o := by simp; omega
  rw [List.append_assoc, List.drop_left' hl]
  have : (encodeLE 1 v ++ R.drop (o + 1)).take 1 = encodeLE 1 v := by
    simp [encodeLE]
  rw [this, decodeLE_encodeLE]
  simp [Nat.mod_eq_of_lt hv]

theorem bt_upd_other (R : Block) (o v q : Nat) (ho : o < R.length) (hq : q ≠ o) :
    bt (R.take o ++ encodeLE 1 v ++ R.drop (o + 1)) q = bt R q := by
  unfold bt
  have hl : (R.take o).length = o := by simp; omega
  rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
  · rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    · rw [List.drop_take, List.take_take]
      congr 2
      omega
    · simp [List.length_drop]; omega
  · have hA : (R.take o ++ encodeLE 1 v).length = o + 1 := by simp; omega
    have hB : R.drop q = (R.drop (o + 1)).drop (q - (o + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [hB, show R.take o ++ encodeLE 1 v ++ R.drop (o + 1) = (R.take o ++ encodeLE 1 v) ++ R.drop (o + 1) from rfl,
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show q - (R.take o ++ encodeLE 1 v).length = q - (o + 1) by omega]

end Obj.C.Proofs
