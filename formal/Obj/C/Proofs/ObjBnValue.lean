import Mathlib.Tactic
import Obj.C.Proofs.ObjBnMulSmall
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Value layer for the formatter bignums

`bnValF L n = Σ_{i<n} L i · B^i` with `B = 2^32` is the number denoted by the
first `n` limbs of a cell function `L`. The cell-level refinements of
`ObjBn*.lean` are lifted here to arithmetic: `zero` is 0, `set_u64` is `v`,
`trim` keeps the value, `add1` adds one, `mul_small` multiplies, and `cmp`
orders normalized values. -/

def bnB : Nat := 4294967296

def bnValF (L : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bnValF L k + L k * bnB ^ k

/-- A count is normalized when there is no zero top limb above the first. -/
def BnNorm (L : Nat → Nat) (n : Nat) : Prop := 1 ≤ n ∧ (n = 1 ∨ L (n - 1) ≠ 0)

theorem bnValF_congr (L L' : Nat → Nat) : ∀ k, (∀ i, i < k → L i = L' i) →
    bnValF L k = bnValF L' k
  | 0 => by intro _; rfl
  | k + 1 => by
    intro h
    simp only [bnValF]
    rw [bnValF_congr L L' k (fun i hi => h i (by omega)), h k (by omega)]

theorem bnValF_lt (L : Nat → Nat) : ∀ k, (∀ i, i < k → L i < bnB) → bnValF L k < bnB ^ k
  | 0 => by intro _; simp [bnValF]
  | k + 1 => by
    intro h
    have ih := bnValF_lt L k (fun i hi => h i (by omega))
    have hk := h k (by omega)
    simp only [bnValF, pow_succ]
    have : L k * bnB ^ k ≤ (bnB - 1) * bnB ^ k := Nat.mul_le_mul_right _ (by omega)
    have hB : (bnB - 1) * bnB ^ k + bnB ^ k = bnB ^ k * bnB := by
      have h1 : 1 ≤ bnB := by decide
      rw [Nat.sub_mul, one_mul, mul_comm (bnB) (bnB ^ k)]
      have : bnB ^ k ≤ bnB ^ k * bnB := Nat.le_mul_of_pos_right _ (by decide)
      omega
    omega

theorem bnValF_zero_cells (k : Nat) : bnValF (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bnValF, ih]

/-- Zero limbs above the count do not contribute. -/
theorem bnValF_ge_lower (L : Nat → Nat) (k : Nat) : bnValF L k ≤ bnValF L (k + 1) := by
  simp [bnValF]

theorem bnValF_top_le (L : Nat → Nat) (k : Nat) :
    L k * bnB ^ k ≤ bnValF L (k + 1) := by
  simp [bnValF]

/-! #### `tobj_bn_set_u64` -/

theorem bnSet_value (v : Nat) (hv : v < 18446744073709551616) :
    bnValF (bnSetCells v) (bnSetCount v) = v := by
  unfold bnSetCount
  split
  · rename_i h
    simp [bnValF, bnSetCells]
    have : v < 4294967296 := by
      by_contra hc; have : 1 ≤ v / 4294967296 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
      omega
    exact this
  · simp [bnValF, bnSetCells, bnB]
    omega

theorem bnSet_norm (v : Nat) : BnNorm (bnSetCells v) (bnSetCount v) := by
  unfold BnNorm bnSetCount
  split
  · exact ⟨le_refl _, Or.inl rfl⟩
  · rename_i h
    exact ⟨by omega, Or.inr (by simpa [bnSetCells] using h)⟩

/-! #### `tobj_bn_trim` -/

theorem bnTrim_value (L : Nat → Nat) : ∀ n, bnValF L (bnTrimLen L n) = bnValF L n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [bnTrimLen]
    split
    · rename_i hz
      rw [bnTrim_value L (k + 1)]
      simp [bnValF, hz]
    · rfl

theorem bnTrim_norm (L : Nat → Nat) (n : Nat) (hn : 1 ≤ n) : BnNorm L (bnTrimLen L n) := by
  refine ⟨bnTrimLen_pos L n hn, ?_⟩
  rcases bnTrimLen_stop L n hn with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-! #### `tobj_bn_mul_small` -/

theorem bmCellsAt_mono (L : Nat → Nat) (m n : Nat) :
    ∀ i, i < n → bmCellsAt L m (n + 1) i = bmCellsAt L m n i := by
  intro i hi
  simp [bmCellsAt, hi, show i < n + 1 from by omega]

/-- The schoolbook carry identity. -/
theorem bmCarry_value (L : Nat → Nat) (m : Nat) : ∀ n,
    bnValF (bmCellsAt L m n) n + bmCarry L m n * bnB ^ n = bnValF L n * m
  | 0 => by simp [bnValF, bmCarry]
  | n + 1 => by
    have ih := bmCarry_value L m n
    have hc : bnValF (bmCellsAt L m (n + 1)) n = bnValF (bmCellsAt L m n) n :=
      bnValF_congr _ _ n (bmCellsAt_mono L m n)
    simp only [bnValF, hc, bmCarry]
    have hcell : bmCellsAt L m (n + 1) n = (L n * m + bmCarry L m n) % 4294967296 := by
      simp [bmCellsAt]
    rw [hcell]
    have hdm := Nat.mod_add_div (L n * m + bmCarry L m n) 4294967296
    have hB : bnB = 4294967296 := rfl
    rw [pow_succ, ← hB]
    rw [← hB] at hdm
    have hx : (L n * m + bmCarry L m n) % bnB * bnB ^ n +
        (L n * m + bmCarry L m n) / bnB * (bnB ^ n * bnB) =
        bnB ^ n * (L n * m + bmCarry L m n) := by
      conv_rhs => rw [← hdm]
      ring
    rw [add_assoc, hx]
    nlinarith [ih]

theorem bmFinal_value (L : Nat → Nat) (m n : Nat) (hret : bmRet L m n = 1) :
    bnValF (bmFinalCells L m n) (bmFinalCount L m n) = bnValF L n * m := by
  have hv := bmCarry_value L m n
  have hcon : ∀ i, i < n → bmFinalCells L m n i = bmCellsAt L m n i := by
    intro i hi; simp [bmFinalCells, show i ≠ n from by omega]
  unfold bmFinalCount
  split
  · rename_i h
    simp only [bnValF]
    rw [bnValF_congr _ _ n hcon]
    have : bmFinalCells L m n n = bmCarry L m n := by simp [bmFinalCells, h.1, h.2]
    rw [this]; omega
  · rename_i h
    rw [bnValF_congr _ _ n hcon]
    have hc0 : bmCarry L m n = 0 := by
      by_contra hne
      have : 64 ≤ n := by by_contra h2; exact h ⟨hne, by omega⟩
      simp [bmRet, hne, this] at hret
    rw [hc0] at hv; simpa using hv

/-! #### `tobj_bn_add1` -/

theorem bnValF_max (j : Nat) : bnValF (fun _ => bnMaxLimb) j + 1 = bnB ^ j := by
  induction j with
  | zero => simp [bnValF]
  | succ j ih =>
    simp only [bnValF, pow_succ]
    have : bnMaxLimb = bnB - 1 := rfl
    rw [this] at ih ⊢
    have h1 : 1 ≤ bnB := by decide
    have : (bnB - 1) * bnB ^ j + bnB ^ j = bnB ^ j * bnB := by
      rw [Nat.sub_mul, one_mul, mul_comm bnB]
      have : bnB ^ j ≤ bnB ^ j * bnB := Nat.le_mul_of_pos_right _ (by decide)
      omega
    omega

/-- Split the value at limb `a`. -/
theorem bnValF_split (F : Nat → Nat) (a : Nat) : ∀ b,
    bnValF F (a + b) = bnValF F a + bnB ^ a * bnValF (fun i => F (a + i)) b
  | 0 => by simp [bnValF]
  | b + 1 => by
    have ih := bnValF_split F a b
    show bnValF F (a + b) + F (a + b) * bnB ^ (a + b) =
      bnValF F a + bnB ^ a * (bnValF (fun i => F (a + i)) b + F (a + b) * bnB ^ b)
    rw [ih, pow_add]; ring

theorem bnAdd1_value (L : Nat → Nat) (n : Nat) (hfit : bnFirstNotMax L 0 n < n ∨ n < 64) :
    bnValF (bnAdd1Cells L n) (bnAdd1Count L n) = bnValF L n + 1 := by
  have hjn : bnFirstNotMax L 0 n ≤ n := by simpa using bnFirstNotMax_le L n 0
  have hbelow : ∀ x, x < bnFirstNotMax L 0 n → L x = bnMaxLimb := fun x hx =>
    bnFirstNotMax_below L n 0 x (Nat.zero_le _) hx
  have hpreL : bnValF L (bnFirstNotMax L 0 n) + 1 = bnB ^ (bnFirstNotMax L 0 n) := by
    rw [bnValF_congr L (fun _ => bnMaxLimb) _ hbelow]; exact bnValF_max _
  have hpreA : bnValF (bnAdd1Cells L n) (bnFirstNotMax L 0 n) = 0 := by
    rw [bnValF_congr _ (fun _ => 0) _ (fun x hx => by simp [bnAdd1Cells, hx])]
    exact bnValF_zero_cells _
  unfold bnAdd1Count
  set A := bnAdd1Cells L n with hA
  by_cases hjlt : bnFirstNotMax L 0 n < n
  · simp only [hjlt, if_true]
    obtain ⟨r, hr⟩ : ∃ r, n = bnFirstNotMax L 0 n + (1 + r) := ⟨n - bnFirstNotMax L 0 n - 1, by omega⟩
    have hA0 : A (bnFirstNotMax L 0 n + 0) = L (bnFirstNotMax L 0 n) + 1 := by
      simp [hA, bnAdd1Cells, hjlt]
    have htail : ∀ i, i < r → A (bnFirstNotMax L 0 n + (1 + i)) = L (bnFirstNotMax L 0 n + (1 + i)) := by
      intro i _
      simp only [hA, bnAdd1Cells, show ¬ bnFirstNotMax L 0 n + (1 + i) < bnFirstNotMax L 0 n from by omega,
        show bnFirstNotMax L 0 n + (1 + i) ≠ bnFirstNotMax L 0 n from by omega, if_false]
    generalize hJ : bnFirstNotMax L 0 n = j at hpreL hpreA hjlt hr hA0 htail
    rw [hr, bnValF_split A j (1 + r), bnValF_split L j (1 + r), hpreA,
      bnValF_split (fun i => A (j + i)) 1 r, bnValF_split (fun i => L (j + i)) 1 r]
    have ht : bnValF (fun i => (fun i => A (j + i)) (1 + i)) r =
        bnValF (fun i => (fun i => L (j + i)) (1 + i)) r :=
      bnValF_congr _ _ r (fun i hi => htail i hi)
    rw [ht]
    simp only [bnValF, pow_zero, zero_add, one_mul, pow_one]
    rw [hA0]
    rw [← hpreL]; ring
  · have hjeq : bnFirstNotMax L 0 n = n := by omega
    have hn : n < 64 := by rcases hfit with h | h <;> omega
    simp only [hjlt, if_false, hn, if_true]
    show bnValF A n + A n * bnB ^ n = bnValF L n + 1
    rw [hjeq] at hpreA hpreL
    rw [hpreA, hpreL]
    simp [hA, bnAdd1Cells, hjeq, hn]

/-! #### `tobj_bn_cmp` -/

def bnSign (a b : Nat) : Int := if a < b then -1 else if a = b then 0 else 1

/-- Equal-length comparison from the top limb is the value comparison. -/
theorem bnCmpFrom_value (LA LB : Nat → Nat) (hA : ∀ i, i < 64 → LA i < bnB)
    (hB : ∀ i, i < 64 → LB i < bnB) :
    ∀ k, k ≤ 64 → bnCmpFrom LA LB k = bnSign (bnValF LA k) (bnValF LB k)
  | 0 => by intro _; simp [bnCmpFrom, bnSign, bnValF]
  | k + 1 => by
    intro hk
    have ih := bnCmpFrom_value LA LB hA hB k (by omega)
    have hvA := bnValF_lt LA k (fun i hi => hA i (by omega))
    have hvB := bnValF_lt LB k (fun i hi => hB i (by omega))
    simp only [bnCmpFrom, bnValF]
    by_cases hd : LA k ≠ LB k
    · simp only [hd, if_true, ne_eq, not_false_eq_true]
      by_cases hl : LA k < LB k
      · have : bnValF LA k + LA k * bnB ^ k < bnValF LB k + LB k * bnB ^ k := by
          have : (LA k + 1) * bnB ^ k ≤ LB k * bnB ^ k := Nat.mul_le_mul_right _ hl
          nlinarith
        simp [hl, bnSign, this]
      · have hl' : LB k < LA k := by omega
        have : bnValF LB k + LB k * bnB ^ k < bnValF LA k + LA k * bnB ^ k := by
          have : (LB k + 1) * bnB ^ k ≤ LA k * bnB ^ k := Nat.mul_le_mul_right _ hl'
          nlinarith
        have h1 : ¬ bnValF LA k + LA k * bnB ^ k < bnValF LB k + LB k * bnB ^ k := by omega
        have h2 : bnValF LA k + LA k * bnB ^ k ≠ bnValF LB k + LB k * bnB ^ k := by omega
        simp [hl, bnSign, h1, h2]
    · have he : LA k = LB k := by simpa using hd
      simp only [he, ne_eq, not_true_eq_false, if_false]
      rw [ih]
      unfold bnSign
      by_cases h1 : bnValF LA k < bnValF LB k
      · simp [h1]
      · by_cases h2 : bnValF LA k = bnValF LB k
        · simp [h2]
        · have h3 : ¬ bnValF LA k + LB k * bnB ^ k < bnValF LB k + LB k * bnB ^ k := by omega
          have h4 : bnValF LA k + LB k * bnB ^ k ≠ bnValF LB k + LB k * bnB ^ k := by omega
          simp [h1, h2, h3, h4]

/-- A normalized value with `n ≥ 2` limbs is at least `B^(n-1)`. -/
theorem bnNorm_lower (L : Nat → Nat) (n : Nat) (h : BnNorm L n) (h2 : 2 ≤ n) :
    bnB ^ (n - 1) ≤ bnValF L n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnz : L k ≠ 0 := by
    rcases h.2 with h' | h'
    · omega
    · simpa using h'
  have := bnValF_top_le L k
  have : bnB ^ k ≤ L k * bnB ^ k := Nat.le_mul_of_pos_left _ (by omega)
  simpa using le_trans this (bnValF_top_le L k)

/-- **`tobj_bn_cmp` compares values** of normalized bignums. -/
theorem bnCmp_value (LA LB : Nat → Nat) (na nb : Nat)
    (hA : ∀ i, i < 64 → LA i < bnB) (hB : ∀ i, i < 64 → LB i < bnB)
    (hnA : BnNorm LA na) (hnB : BnNorm LB nb) (ha64 : na ≤ 64) (hb64 : nb ≤ 64) :
    bnCmpSpec LA LB na nb = bnSign (bnValF LA na) (bnValF LB nb) := by
  unfold bnCmpSpec
  by_cases hne : na ≠ nb
  · simp only [hne, if_true, ne_eq, not_false_eq_true]
    by_cases hl : na < nb
    · have hv : bnValF LA na < bnValF LB nb := by
        have h1 := bnValF_lt LA na (fun i hi => hA i (by omega))
        have h2 := bnNorm_lower LB nb hnB (by have := hnA.1; omega)
        have h3 : bnB ^ na ≤ bnB ^ (nb - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simp [hl, bnSign, hv]
    · have hl' : nb < na := by omega
      have hv : bnValF LB nb < bnValF LA na := by
        have h1 := bnValF_lt LB nb (fun i hi => hB i (by omega))
        have h2 := bnNorm_lower LA na hnA (by have := hnB.1; omega)
        have h3 : bnB ^ nb ≤ bnB ^ (na - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h1 : ¬ bnValF LA na < bnValF LB nb := by omega
      have h2 : bnValF LA na ≠ bnValF LB nb := by omega
      simp [hl, bnSign, h1, h2]
  · have he : na = nb := by simpa using hne
    subst he
    simp only [ne_eq, not_true_eq_false, if_false]
    exact bnCmpFrom_value LA LB hA hB na ha64

end Obj.C.Proofs
