import Mathlib.Tactic
#check @Int.toNat_natCast
#check @Int.toNat_ofNat
#check @Int.toNat_of_nonneg
#check @Int.natCast_add
#check @Int.toNat_sub_of_le
example (n : Nat) : ((n:Int) + 1076).toNat = n + 1076 := by
  have h : ((n:Int) + 1076) = ((n + 1076 : Nat) : Int) := by push_cast; ring
  rw [h, Int.toNat_natCast]
example (n : Nat) (hn : n ≤ 1074) : ((1074:Int) - (n:Int)).toNat = 1074 - n := by
  have h : ((1074:Int) - (n:Int)) = ((1074 - n : Nat) : Int) := by push_cast; omega
  rw [h, Int.toNat_natCast]
