/-
  Pure model of the writer's floating-point formatting.

  `Obj/Write.lean` deliberately keeps coordinates as raw token text, so its
  round-trip theorem never mentions floats.  This module supplies the numeric
  representation the writer relies on:

  * `f64Parts` / `f64Rat` decode a binary64 bit pattern exactly, mirroring the
    decomposition in `tobj_write_real.inc` (`tobj_dparts_of`);
  * `DecLit` is a decimal literal, `DecLit.value` its exact rational value;
  * `RoundsTo` says a literal lies within half an ulp of a double, i.e. is a
    valid 17-significant-digit rendering of it.

  Proved here: the decode is well-formed (`f64Parts_fst_lt`), zero decodes to
  zero (`f64Rat_zero`), and strict-separation uniqueness (`RoundsTo.unique`):
  two doubles farther apart than the sum of their half-ulps cannot share a
  rendering. The subtlety is that a 17-digit decimal *can* equal a binary64
  midpoint, so the non-strict form is false; see the open-gap note at the end.

  Scope: this file does NOT prove that `tobj_fmt_real` emits digits satisfying
  `RoundsTo`.  That refinement step is validated empirically (byte-identical
  to `%.17g` on the corpus, 400k random doubles round-trip, real scenes
  round-trip through the loader in `tests/write_tester.c`).  Stating a
  `sorry`-backed refinement theorem would overstate what is verified, so none
  is stated here.
-/
import Obj.Basic
namespace Obj

/-! ### Binary64 decomposition -/

/-- `(significand, binary exponent)` of a bit pattern, with `value = m * 2^e`.
    Subnormals (and zero) use `e = -1074` with `m = frac`. -/
def f64Parts (bits : Nat) : Nat × Int :=
  let exp : Nat := (bits / 2 ^ 52) % 2 ^ 11
  let frac : Nat := bits % 2 ^ 52
  if exp = 0 then (frac, -1074) else (frac + 2 ^ 52, (exp : Int) - 1075)

/-- Exact rational value of a finite nonnegative bit pattern. -/
def f64Rat (bits : Nat) : Rat :=
  let p := f64Parts bits
  let m : Rat := (p.1 : Rat)
  let two : Rat := 2
  if p.2 ≥ 0 then m * two ^ p.2.toNat else m / two ^ (-p.2).toNat

/-- The significand of any pattern is below `2^53` (52 fraction bits plus the
    implicit leading one). -/
theorem f64Parts_fst_lt (bits : Nat) : (f64Parts bits).1 < 2 ^ 53 := by
  unfold f64Parts
  dsimp only
  split
  · have := Nat.mod_lt bits (show 0 < 2 ^ 52 by decide)
    omega
  · have h1 := Nat.mod_lt bits (show 0 < 2 ^ 52 by decide)
    have h2 := Nat.mod_lt (bits / 2 ^ 52) (show 0 < 2 ^ 11 by decide)
    omega

theorem f64Rat_zero : f64Rat 0 = 0 := by
  unfold f64Rat f64Parts
  dsimp only
  split
  · show (0 : Rat) / (2 : Rat) ^ 1074 = 0
    rw [Rat.div_def, Rat.zero_mul]
  · exfalso; omega

/-- The bit pattern of the next double above `bits` (successor in the total
    order of doubles, for a positive finite value). -/
def nextUp (bits : Nat) : Nat := bits + 1

/-! ### Decimal literals -/

/-- A decimal literal `± digits * 10^exp`.  The formatter emits at most 17
    significant digits, i.e. `digits < 10^17`. -/
structure DecLit where
  neg : Bool
  digits : Nat
  exp : Int
  deriving DecidableEq, Repr

/-- Exact rational value of a decimal literal. -/
def DecLit.value (d : DecLit) : Rat :=
  let m : Rat := (d.digits : Rat)
  let ten : Rat := 10
  let v : Rat := if d.exp ≥ 0 then m * ten ^ d.exp.toNat
                 else m / ten ^ (-d.exp).toNat
  if d.neg then -v else v

/-- A literal is a valid rendering of a double `v` with ulp `u` when it lies
    within half an ulp of it. -/
def RoundsTo (v u : Rat) (d : DecLit) : Prop := Rat.abs (d.value - v) ≤ u / 2

/-! ### Absolute-value bounds for `Rat` -/

theorem le_abs_self (a : Rat) : a ≤ a.abs := by
  by_cases h : 0 ≤ a
  · rw [Rat.abs_of_nonneg h]; exact Rat.le_refl
  · have ha0 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    rw [Rat.abs_of_nonpos ha0]
    exact Rat.le_trans ha0 (by simpa [Rat.neg_zero] using Rat.neg_le_neg ha0)

theorem neg_le_abs (a : Rat) : -a ≤ a.abs := by
  by_cases h : 0 ≤ a
  · rw [Rat.abs_of_nonneg h]
    exact Rat.le_trans (by simpa [Rat.neg_zero] using Rat.neg_le_neg h) h
  · have ha0 : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    rw [Rat.abs_of_nonpos ha0]; exact Rat.le_refl

theorem abs_le_of {a c : Rat} (h : a ≤ c) (hn : -a ≤ c) : a.abs ≤ c := by
  by_cases h0 : 0 ≤ a
  · rw [Rat.abs_of_nonneg h0]; exact h
  · rw [Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h0))]; exact hn

theorem add_le_add' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := Rat.add_le_add_right.mpr h1
  have h2' : b + c ≤ b + d := Rat.add_le_add_left.mpr h2
  exact Rat.le_trans h1' h2'

theorem sub_add_sub_eq (a b c : Rat) : (a - b) + (b - c) = a - c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  rw [Rat.add_left_comm (a + -b) b (-c), Rat.add_assoc a (-b) (-c),
      Rat.add_left_comm b a (-b + -c), ← Rat.add_assoc b (-b) (-c),
      Rat.add_neg_cancel b, Rat.zero_add]

/-! ### Uniqueness of a rendering

  Two doubles whose separation exceeds the sum of their half-ulps cannot both
  be valid renderings of one literal. The strict hypothesis excludes the shared
  midpoint, and that case is genuinely reachable: a 17-digit decimal *can* sit
  exactly on a binary64 midpoint (`45035996273704965 * 10^-1` is the midpoint of
  `2^52` and `2^52 + 1 = 4503599627370497`). So the `≤`-form of uniqueness is
  false; this strict form is the true one. -/

theorem RoundsTo.unique {v1 v2 u1 u2 : Rat} {d : DecLit}
    (hsep : u1 / 2 + u2 / 2 < (v2 - v1).abs)
    (h1 : RoundsTo v1 u1 d) (h2 : RoundsTo v2 u2 d) : False := by
  unfold RoundsTo at h1 h2
  have hdv1 : d.value - v1 ≤ u1 / 2 := Rat.le_trans (le_abs_self _) h1
  have hv1d : v1 - d.value ≤ u1 / 2 := by
    simpa [Rat.neg_sub] using Rat.le_trans (neg_le_abs (d.value - v1)) h1
  have hdv2 : d.value - v2 ≤ u2 / 2 := Rat.le_trans (le_abs_self _) h2
  have hv2d : v2 - d.value ≤ u2 / 2 := by
    simpa [Rat.neg_sub] using Rat.le_trans (neg_le_abs (d.value - v2)) h2
  have hpos : v2 - v1 ≤ u1 / 2 + u2 / 2 := by
    have := add_le_add' hv2d hdv1
    rwa [sub_add_sub_eq v2 d.value v1, Rat.add_comm (u2/2) (u1/2)] at this
  have hneg : -(v2 - v1) ≤ u1 / 2 + u2 / 2 := by
    have := add_le_add' hv1d hdv2
    rw [sub_add_sub_eq v1 d.value v2, ← Rat.neg_sub] at this
    exact this
  have hle : (v2 - v1).abs ≤ u1 / 2 + u2 / 2 := abs_le_of hpos hneg
  exact (Rat.not_le.mpr hsep) hle

/-! ### Open gap: the load-bearing round-trip step

  What remains for a *verified* float writer is:

  * that `tobj_fmt_real` selects the nearest 17-significant-digit decimal, so
    its emitted `DecLit` satisfies `RoundsTo`; and
  * a round-trip argument that tolerates the shared-midpoint case above (the
    emitted decimal is strictly closer than half an ulp, or the reader's
    ties-to-even rounding is analysed directly). `RoundsTo.unique` covers only
    the strictly-separated case.

  Neither is proved here; the C formatter is validated empirically instead (see
  the scope note above). This is the honest boundary of `Obj/Real.lean`. -/

end Obj
