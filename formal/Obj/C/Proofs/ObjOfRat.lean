/-
  Correctness of the C-model `floorLog2`: the binary search `F64.search`
  computes `⌊log₂(p/q)⌋` exactly, and `F64.floorLog2` applies it with enough
  fuel for every finite binary64-related magnitude.

  This is the first piece of the `ofRat` chain (task #8): `encode` needs the
  exact binary exponent of the scaled significand, and `floorLog2` supplies it.
-/
import Mathlib.Tactic
import Obj.Real
import Obj.RealFmt
import Obj.C.Semantics
namespace Obj.C

open F64

/-- `leShift p q e` decides `2^e ≤ p/q` exactly (for `q > 0`). -/
theorem leShift_spec (p q : Nat) (hq : 0 < q) (e : Int) :
    (leShift p q e = true ↔ ((2:Rat)^e ≤ (p:Rat) / q)) := by
  have hq' : (0:Rat) < (q:Rat) := by exact_mod_cast hq
  unfold leShift
  split
  · -- e ≥ 0: q · 2^e ≤ p  ↔  2^e ≤ p/q
    rename_i he
    have hcast : ((2:Rat)^e) = ((2:Rat)^(e.toNat : Nat)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg he]
    rw [decide_eq_true_iff]
    constructor
    · intro h
      have h1 : (((q:Rat)) * ((2:Rat)^(e.toNat:Nat))) ≤ (p:Rat) := by exact_mod_cast h
      rw [hcast, le_div_iff₀ hq']
      calc ((2:Rat)^(e.toNat:Nat)) * (q:Rat) = (q:Rat) * ((2:Rat)^(e.toNat:Nat)) := by ring
        _ ≤ (p:Rat) := h1
    · intro h
      rw [hcast, le_div_iff₀ hq'] at h
      have h1 : (((q:Rat)) * ((2:Rat)^(e.toNat:Nat))) ≤ (p:Rat) := by rw [mul_comm]; exact h
      exact_mod_cast h1
  · -- e < 0: q ≤ p · 2^(−e)  ↔  1/2^(−e) ≤ p/q
    rename_i he
    have hneg : (0:Int) < -e := by omega
    have hcastE : ((2:Rat)^e) = 1 / ((2:Rat)^((-e).toNat : Nat)) := by
      have hform : ((2:Rat)^e) = (2:Rat)^(-(-e)) := by congr 1; ring
      rw [hform, zpow_neg, inv_eq_one_div, ← zpow_natCast,
        Int.toNat_of_nonneg (le_of_lt hneg)]
    rw [decide_eq_true_iff, hcastE]
    constructor
    · intro h
      have h2 : ((q:Rat)) ≤ (p:Rat) * ((2:Rat)^((-e).toNat:Nat)) := by exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) hq']
      linarith
    · intro h
      rw [div_le_div_iff₀ (by positivity) hq'] at h
      have h2 : ((q:Rat)) ≤ (p:Rat) * ((2:Rat)^((-e).toNat:Nat)) := by linarith
      exact_mod_cast h2

/-- Binary-search invariant: with `2^lo ≤ p/q < 2^hi`, `lo < hi` and enough
    fuel (`hi − lo ≤ 2^k`), `search` returns the exact exponent `e` with
    `2^e ≤ p/q < 2^(e+1)`. -/
theorem search_spec (p q : Nat) (hq : 0 < q) :
    ∀ k lo hi, lo < hi → hi - lo ≤ ((2:Nat)^k : Int) →
    ((2:Rat)^lo ≤ (p:Rat)/q) → ((p:Rat)/q < (2:Rat)^hi) →
    lo ≤ search p q k lo hi ∧ search p q k lo hi < hi ∧
    (2:Rat)^(search p q k lo hi) ≤ (p:Rat)/q ∧
    (p:Rat)/q < (2:Rat)^(search p q k lo hi + 1) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hlt hw hlo hb
    have heq : hi = lo + 1 := by omega
    have hb' : (p:Rat)/q < (2:Rat)^(lo+1) := by
      rw [heq] at hb; exact hb
    have hres : search p q 0 lo hi = lo := rfl
    rw [hres]
    refine ⟨le_refl _, ?_, hlo, hb'⟩
    · rw [heq]; omega
  | succ k ih =>
    intro lo hi hlt hw hlo hb
    by_cases hconv : hi ≤ lo + 1
    · have heq : hi = lo + 1 := by omega
      have hb' : (p:Rat)/q < (2:Rat)^(lo+1) := by
        rw [heq] at hb; exact hb
      have hres : search p q (k+1) lo hi = lo := by
        simp only [search, if_pos hconv]
      rw [hres]
      refine ⟨le_refl _, ?_, hlo, hb'⟩
      · rw [heq]; omega
    · -- hi ≥ lo + 2: split at mid = (lo+hi)/2, strictly inside
      have hmid_in : lo < (lo + hi) / 2 ∧ (lo + hi) / 2 < hi := by omega
      by_cases hmid : leShift p q ((lo + hi) / 2)
      · -- 2^mid ≤ p/q: recurse right
        have hmidle : ((2:Rat)^((lo + hi)/2 : Int)) ≤ (p:Rat)/q :=
          (leShift_spec p q hq _).mp hmid
        have hwk' : hi - (lo + hi) / 2 ≤ ((2:Nat)^k : Int) := by omega
        have hres := ih ((lo + hi)/2) hi hmid_in.2 hwk' hmidle hb
        have hrun : search p q (k+1) lo hi = search p q k ((lo+hi)/2) hi := by
          simp only [search, if_neg hconv, if_pos hmid]
        rw [hrun]
        exact ⟨le_of_lt (lt_of_lt_of_le hmid_in.1 hres.1), hres.2.1, hres.2.2.1,
          hres.2.2.2⟩
      · -- 2^mid > p/q: recurse left
        have hmid' : ¬(leShift p q ((lo + hi) / 2) = true) := by
          simpa using hmid
        have hmidgt : (p:Rat)/q < ((2:Rat)^((lo + hi)/2 : Int)) := by
          have h := (leShift_spec p q hq _).not.mp hmid'
          exact lt_of_not_ge h
        have hwk' : (lo + hi) / 2 - lo ≤ ((2:Nat)^k : Int) := by omega
        have hres := ih lo ((lo + hi)/2) hmid_in.1 hwk' hlo hmidgt
        have hrun : search p q (k+1) lo hi = search p q k lo ((lo+hi)/2) := by
          simp only [search, if_neg hconv, if_neg hmid]
        rw [hrun]
        exact ⟨hres.1, lt_trans hres.2.1 hmid_in.2, hres.2.2.1, hres.2.2.2⟩

/- `floorLog2 p q` is the exact `⌊log₂(p/q)⌋` whenever the magnitude bounds
    hold (`1 ≤ p ≤ 2^1075`, `1 ≤ q ≤ 2^1100` — wide enough for every finite
    double and every scaled significand the parser produces). -/
set_option maxRecDepth 8000 in
theorem floorLog2_spec (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hpb : p ≤ 2 ^ 1075) (hqb : q ≤ 2 ^ 1100) :
    ((2:Rat)^(floorLog2 p q) ≤ (p:Rat)/q) ∧ ((p:Rat)/q < (2:Rat)^(floorLog2 p q + 1)) := by
  unfold floorLog2
  have hq' : (0:Rat) < (q:Rat) := by exact_mod_cast hq
  have hp' : (0:Rat) < (p:Rat) := by exact_mod_cast hp
  -- lo bound: 2^(−1100) ≤ p/q, i.e. q ≤ p · 2^1100 (true: q ≤ 2^1100 ≤ p·2^1100)
  have hlo : ((2:Rat)^((-1100 : Int))) ≤ (p:Rat)/q := by
    have hX : (0:Rat) < ((2:Rat)^((1100:Int))) := by positivity
    have hq1 : ((q:Rat)) ≤ ((2:Rat)^((1100:Int))) := by
      have hq1a : ((q:Rat)) ≤ ((2:Rat)^(1100:Nat)) := by
        have hq1b : ((q:Rat)) ≤ (((2^1100 : Nat) : Rat)) := Nat.cast_le.mpr hqb
        rwa [Nat.cast_pow, Nat.cast_ofNat] at hq1b
      show ((q:Rat)) ≤ ((2:Rat)^(1100:Nat))
      exact hq1a
    rw [show ((-1100 : Int)) = -(1100 : Int) from rfl, zpow_neg, inv_eq_one_div,
        div_le_div_iff₀ hX hq', one_mul]
    refine le_trans hq1 ?_
    have hx : ((2:Rat)^((1100:Int))) ≤ (p:Rat) * ((2:Rat)^((1100:Int))) := by
      calc ((2:Rat)^((1100:Int))) = 1 * ((2:Rat)^((1100:Int))) := by ring
        _ ≤ (p:Rat) * ((2:Rat)^((1100:Int))) := by
            refine mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hp) (le_of_lt hX)
    exact hx
  -- hi bound: p/q < 2^1100 (p ≤ 2^1075 < 2^1100, q ≥ 1)
  have hhi : (p:Rat)/q < ((2:Rat)^((1100:Int))) := by
    have h1 : (p:Rat)/q ≤ (p:Rat) := div_le_self (le_of_lt hp') (Nat.one_le_cast.mpr hq)
    have h2 : (p:Rat) ≤ ((2:Rat)^((1075:Int))) := by
      have h2a : ((p:Rat)) ≤ ((2:Rat)^(1075:Nat)) := by
        have h2b : ((p:Rat)) ≤ (((2^1075 : Nat) : Rat)) := Nat.cast_le.mpr hpb
        rwa [Nat.cast_pow, Nat.cast_ofNat] at h2b
      show ((p:Rat)) ≤ ((2:Rat)^(1075:Nat))
      exact h2a
    have h3 : ((2:Rat)^((1075:Int))) < ((2:Rat)^((1100:Int))) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    calc (p:Rat)/q ≤ (p:Rat) := h1
      _ ≤ ((2:Rat)^((1075:Int))) := h2
      _ < ((2:Rat)^((1100:Int))) := h3
  -- fuel: hi − lo = 2200 ≤ 2^12 = 4096
  have hw : (1100 : Int) - (-1100 : Int) ≤ ((2:Nat)^12 : Int) := by norm_num
  have hres := search_spec p q hq 12 (-1100) 1100 (by omega) hw hlo hhi
  exact ⟨hres.2.2.1, hres.2.2.2⟩




/-- Trichotomy on the scaled remainder (IEEE rounding decision). -/
theorem roundRat_trichotomy (p q : Nat) :
    2 * (p % q) < q ∨ q < 2 * (p % q) ∨ 2 * (p % q) = q := by omega

/-- The key decomposition: `p/q` as a real equals `⌊p/q⌋ + (p % q)/q`, with `0 ≤ p%q < q`. -/
theorem div_rat_eq (p q : Nat) (hq : 0 < q) :
    (p:Rat) / (q:Rat) = ((p / q : Nat) : Rat) + ((p % q : Nat) : Rat) / (q:Rat) := by
  have hq0 : (q:Rat) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hle : q * (p / q) ≤ p := Nat.mul_div_le p q
  have hcast : ((p - q * (p / q) : Nat) : Rat) = (p:Rat) - (q:Rat) * ((p / q : Nat) : Rat) := by
    rw [Nat.cast_sub hle]
    simp only [Nat.cast_mul]
  have hoff : ((p % q : Nat) : Rat) = (p:Rat) - (q:Rat) * ((p / q : Nat) : Rat) := by
    have hmod : (p % q : Nat) = p - q * (p / q) := Nat.mod_eq_sub_mul_div
    rw [hmod]
    exact hcast
  rw [hoff]
  field_simp
  ring

/-- `roundRat p q` is a nearest integer to `p/q`: the result is within half a
    unit (ties to even). -/
theorem roundRat_spec_abs (p q : Nat) (hq : 0 < q) :
    |((roundRat p q : Rat)) - (p:Rat) / (q:Rat)| ≤ 1 / 2 := by
  have hq' : (0:Rat) < (q:Rat) := by exact_mod_cast hq
  have hr := Nat.mod_lt p hq
  have hr1 : (0:Rat) ≤ ((p % q : Nat) : Rat) := by exact_mod_cast (Nat.zero_le _)
  have hrq0 : (0:Rat) ≤ ((p % q : Nat) : Rat) / (q:Rat) := div_nonneg hr1 (le_of_lt hq')
  rw [div_rat_eq p q hq]
  unfold roundRat
  by_cases h1 : 2 * (p % q) < q
  · rw [if_pos h1]
    have hab : ((p / q : Nat) : Rat) - (((p / q : Nat) : Rat) + ((p % q : Nat) : Rat) / (q:Rat))
        = -(((p % q : Nat) : Rat) / (q:Rat)) := by ring
    rw [hab, abs_neg, abs_of_nonneg hrq0]
    rw [div_le_iff₀ hq']
    have h2r : (2:Rat) * ((p % q : Nat) : Rat) < (q:Rat) := by exact_mod_cast h1
    linarith [h2r]
  by_cases h2 : q < 2 * (p % q)
  · rw [if_neg h1, if_pos h2, Nat.cast_add, Nat.cast_one]
    have hab : ((p / q : Nat) : Rat) + 1 - (((p / q : Nat) : Rat) + ((p % q : Nat) : Rat) / (q:Rat))
        = 1 - ((p % q : Nat) : Rat) / (q:Rat) := by ring
    rw [hab]
    have hle1 : ((p % q : Nat) : Rat) / (q:Rat) ≤ 1 := by
      rw [div_le_iff₀ hq', one_mul]
      exact_mod_cast (le_of_lt hr)
    rw [abs_of_nonneg (by linarith)]
    have h2r : (q:Rat) < (2:Rat) * ((p % q : Nat) : Rat) := by exact_mod_cast h2
    have hge : (1:Rat)/2 ≤ ((p % q : Nat) : Rat) / (q:Rat) := by
      rw [le_div_iff₀ hq']
      linarith [h2r]
    linarith
  · have heq : 2 * (p % q) = q := by omega
    have h2r : (2:Rat) * ((p % q : Nat) : Rat) = (q:Rat) := by exact_mod_cast heq
    have hrq : ((p % q : Nat) : Rat) / (q:Rat) = 1/2 := by
      rw [div_eq_iff hq'.ne']
      linarith [h2r]
    rw [if_neg h1, if_neg h2]
    by_cases hm : p / q % 2 = 0
    · rw [if_pos hm]
      have hab : ((p / q : Nat) : Rat) - (((p / q : Nat) : Rat) + ((p % q : Nat) : Rat) / (q:Rat))
          = -(((p % q : Nat) : Rat) / (q:Rat)) := by ring
      rw [hab, abs_neg, hrq]
      norm_num
    · rw [if_neg hm, Nat.cast_add, Nat.cast_one]
      have hab : ((p / q : Nat) : Rat) + 1 - (((p / q : Nat) : Rat) + ((p % q : Nat) : Rat) / (q:Rat))
          = 1 - ((p % q : Nat) : Rat) / (q:Rat) := by ring
      rw [hab, hrq]
      norm_num

/-- `roundRat p q` is a **nearest** integer to `p/q`: no natural number is
    closer (on an exact tie the chosen even integer is equally close, so the
    inequality is non-strict).  This is the integer-level nearestness used by
    the correctly-rounded parser. -/
theorem roundRat_min (p q n : Nat) (hq : 0 < q) :
    |((roundRat p q : Rat) - (p:Rat) / (q:Rat))| ≤ |((n:Rat) - (p:Rat) / (q:Rat))| := by
  have hq' : (0:Rat) < (q:Rat) := by exact_mod_cast hq
  let a : Nat := p / q
  let f : Rat := ((p % q : Nat) : Rat) / (q:Rat)
  have hx : (p:Rat) / (q:Rat) = (a:Rat) + f := by
    dsimp [a, f]; exact div_rat_eq p q hq
  have hf0 : 0 ≤ f := by dsimp [f]; positivity
  have hf1 : f < 1 := by
    dsimp [f]; rw [div_lt_one hq']; exact_mod_cast (Nat.mod_lt p hq)
  have hma : |((roundRat p q : Rat) - (p:Rat) / (q:Rat))| ≤ f := by
    rw [hx]; unfold roundRat
    by_cases h1 : 2 * (p % q) < q
    · rw [if_pos h1]
      have : ((a:Rat) - ((a:Rat) + f)) = -f := by ring
      rw [this, abs_neg, abs_of_nonneg hf0]
    · by_cases h2 : q < 2 * (p % q)
      · rw [if_neg h1, if_pos h2, Nat.cast_add, Nat.cast_one]
        have : (((p / q : Nat) : Rat) + 1 - ((a:Rat) + f)) = 1 - f := by dsimp [a]; ring
        rw [this, abs_of_nonneg (by linarith)]
        have hfhalf : (1:Rat) / 2 < f := by
          dsimp [f]
          have hh : (q:Rat) < 2 * ((p % q : Nat) : Rat) := by exact_mod_cast h2
          rw [lt_div_iff₀ hq']
          linarith
        linarith
      · have heq : 2 * (p % q) = q := by omega
        have hfeq : f = 1 / 2 := by
          dsimp [f]; rw [div_eq_iff hq'.ne']
          have : (2:Rat) * ((p % q : Nat) : Rat) = (q:Rat) := by exact_mod_cast heq
          linarith
        rw [if_neg h1, if_neg h2]
        by_cases hm : p / q % 2 = 0
        · rw [if_pos hm]
          have : ((a:Rat) - ((a:Rat) + f)) = -f := by ring
          rw [this, abs_neg, abs_of_nonneg hf0]
        · rw [if_neg hm, Nat.cast_add, Nat.cast_one]
          have : (((p / q : Nat) : Rat) + 1 - ((a:Rat) + f)) = 1 - f := by dsimp [a]; ring
          rw [this, abs_of_nonneg (by linarith)]
          linarith
  have hmb : |((roundRat p q : Rat) - (p:Rat) / (q:Rat))| ≤ 1 - f := by
    rw [hx]; unfold roundRat
    by_cases h1 : 2 * (p % q) < q
    · rw [if_pos h1]
      have : ((a:Rat) - ((a:Rat) + f)) = -f := by ring
      rw [this, abs_neg, abs_of_nonneg hf0]
      have hfhalf : f < (1:Rat) / 2 := by
        dsimp [f]
        have hh : (2:Rat) * ((p % q : Nat) : Rat) < (q:Rat) := by exact_mod_cast h1
        rw [div_lt_iff₀ hq']
        linarith
      linarith
    · by_cases h2 : q < 2 * (p % q)
      · rw [if_neg h1, if_pos h2, Nat.cast_add, Nat.cast_one]
        have : (((p / q : Nat) : Rat) + 1 - ((a:Rat) + f)) = 1 - f := by dsimp [a]; ring
        rw [this, abs_of_nonneg (by linarith)]
      · have heq : 2 * (p % q) = q := by omega
        have hfeq : f = 1 / 2 := by
          dsimp [f]; rw [div_eq_iff hq'.ne']
          have : (2:Rat) * ((p % q : Nat) : Rat) = (q:Rat) := by exact_mod_cast heq
          linarith
        rw [if_neg h1, if_neg h2]
        by_cases hm : p / q % 2 = 0
        · rw [if_pos hm]
          have : ((a:Rat) - ((a:Rat) + f)) = -f := by ring
          rw [this, abs_neg, abs_of_nonneg hf0]
          linarith
        · rw [if_neg hm, Nat.cast_add, Nat.cast_one]
          have : (((p / q : Nat) : Rat) + 1 - ((a:Rat) + f)) = 1 - f := by dsimp [a]; ring
          rw [this, abs_of_nonneg (by linarith)]
  rw [hx] at hma hmb
  by_cases hn : n ≤ a
  · have hnx : (n:Rat) ≤ (a:Rat) := by exact_mod_cast hn
    rw [hx]
    have : |(n:Rat) - ((a:Rat) + f)| = ((a:Rat) - (n:Rat)) + f := by
      rw [show (n:Rat) - ((a:Rat) + f) = -(((a:Rat) - (n:Rat)) + f) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [this]
    linarith
  · have hna : a + 1 ≤ n := by omega
    have hnx : ((a:Rat) + 1) ≤ (n:Rat) := by exact_mod_cast hna
    rw [hx]
    have : |(n:Rat) - ((a:Rat) + f)| = (n:Rat) - ((a:Rat) + f) := by
      rw [abs_of_nonneg (by linarith)]
    rw [this]
    linarith

/-- The ties-to-even property: on an exact tie the rounded result is even iff
    `p / q` is even (otherwise the result is `p/q + 1`). -/
theorem roundRat_tie_even (p q : Nat) (hq : 0 < q) (h2r : 2 * (p % q) = q) :
    roundRat p q = p / q + (if p / q % 2 = 0 then 0 else 1) := by
  have hne : ¬ (2 * (p % q) < q) := by omega
  have hne2 : ¬ (q < 2 * (p % q)) := by omega
  unfold roundRat
  rw [if_neg hne, if_neg hne2]
  by_cases hm : p / q % 2 = 0
  · rw [if_pos hm, if_pos hm, Nat.add_zero]
  · rw [if_neg hm, if_neg hm]

/-! ## Decoding normal / subnormal bit patterns -/

theorem f64Parts_normal (ef r : Nat) (hne : ef ≠ 0) (he2 : ef < 2048) (hr : r < 2^52) :
    Obj.f64Parts (ef * 2^52 + r) = (2^52 + r, (ef : Int) - 1075) := by
  have hdiv : (ef * 2^52 + r) / 2^52 = ef := by
    rw [Nat.mul_comm ef (2^52), Nat.mul_add_div (by norm_num : 0 < 2^52),
        Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (ef * 2^52 + r) % 2^52 = r := by
    rw [Nat.mul_comm ef (2^52), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hexp : (ef * 2^52 + r) / 2^52 % 2^11 = ef := by
    rw [hdiv]
    exact Nat.mod_eq_of_lt (by omega)
  unfold Obj.f64Parts
  dsimp only
  rw [hexp]
  rw [if_neg hne]
  rw [hmod, Nat.add_comm r (2^52)]

/-- Decoding a normal binary64 pattern: for `1 ≤ ef < 2048` and `r < 2^52`, the
    pattern `ef · 2^52 + r` denotes `(2^52 + r) · 2^(ef − 1075)` (exact). -/
theorem f64Rat_normal_pattern (ef r : Nat) (he1 : 1 ≤ ef) (he2 : ef < 2048) (hr : r < 2^52) :
    Obj.f64Rat (ef * 2^52 + r) = ((2^52 + r : Nat) : Rat) * ((2:Rat) ^ ((ef : Int) - 1075)) := by
  have hne : ef ≠ 0 := by omega
  unfold Obj.f64Rat
  rw [f64Parts_normal ef r hne he2 hr]
  dsimp only
  by_cases hk : (ef : Int) - 1075 ≥ 0
  · rw [if_pos hk]
    have hef : (ef : Int) - 1075 = ((ef - 1075 : Nat) : Int) := by push_cast; omega
    rw [hef, Int.toNat_natCast]
    rfl
  · rw [if_neg hk]
    have hef : (ef : Int) - 1075 = (-((1075 - ef : Nat) : Int)) := by push_cast; omega
    rw [hef]
    have hneg : (2:Rat) ^ (-((1075 - ef : Nat) : Int)) = ((2:Rat) ^ (1075 - ef))⁻¹ := by
      have hcase : (-((1075 - ef : Nat) : Int)) = Int.negSucc (1075 - ef - 1) := by omega
      rw [hcase]
      show ((2:Rat) ^ (1075 - ef - 1 + 1))⁻¹ = ((2:Rat) ^ (1075 - ef))⁻¹
      rw [show 1075 - ef - 1 + 1 = 1075 - ef from by omega]
    rw [hneg, div_eq_mul_inv]
    rw [show -(-((1075 - ef : Nat) : Int)) = ((1075 - ef : Nat) : Int) from by omega,
        Int.toNat_natCast]

theorem f64Parts_sub (m : Nat) (hm : m < 2^52) :
    Obj.f64Parts m = (m, -1074) := by
  unfold Obj.f64Parts
  dsimp only
  have h1 : m / 2^52 = 0 := Nat.div_eq_of_lt hm
  have h2 : m % 2^52 = m := Nat.mod_eq_of_lt hm
  rw [h1, h2]
  rfl

/-- Decoding a subnormal binary64 pattern: `m · 2^−1074` for `m < 2^52`. -/
theorem f64Rat_sub (m : Nat) (hm : m < 2^52) :
    Obj.f64Rat m = ((m : Nat) : Rat) * ((2:Rat) ^ (-1074 : Int)) := by
  unfold Obj.f64Rat
  rw [f64Parts_sub m hm]
  dsimp only
  rw [if_neg (by norm_num : ¬ (0:Int) ≤ -1074)]
  rw [show Int.toNat (-(-1074 : Int)) = 1074 from rfl]
  rw [div_eq_mul_inv]
  rfl

set_option maxRecDepth 40000 in
theorem encode_norm_nonneg (m n : Nat)
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hn : n < 971) :
    Obj.f64Rat (encode false m (n : Int)) = (m : Rat) * ((2:Rat) ^ (n : Int)) := by
  have hlog52 : Nat.log2 (p2 52) = 52 := by decide
  by_cases hcar : m = p2 53
  · -- carry
    rw [hcar]
    have hbits : encode false (p2 53) (n : Int) = (n + 1076) * 2^52 := by
      unfold encode
      dsimp only
      rw [if_pos rfl]
      dsimp
      rw [hlog52]
      dsimp
      have h1 : (↑n + 1 + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((↑n + 1 + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (↑n + 1 + 53 - 1 + 1023 : Int) = ↑(n + 1076) := by push_cast; ring
      rw [hef, Int.toNat_natCast]
      show 0 + (n + 1076) * p2 52 + (p2 52 * p2 0 - p2 52) = (n + 1076) * 2^52
      simp only [p2_zero, mul_one, Nat.sub_self, Nat.zero_add, Nat.add_zero]
      rfl
    rw [hbits]
    rw [show (n + 1076) * 2^52 = (n + 1076) * 2^52 + 0 from (Nat.add_zero _).symm]
    have h1e : 1 ≤ n + 1076 := by omega
    have h2e : n + 1076 < 2048 := by omega
    have h3e : (0 : Nat) < 2^52 := by norm_num
    rw [f64Rat_normal_pattern (n + 1076) 0 h1e h2e h3e]
    simp only [Nat.add_zero]
    have hexp : ((n + 1076 : Nat) : Int) - 1075 = (n : Int) + 1 := by push_cast; ring
    rw [hexp]
    rw [Rat.zpow_add (by norm_num : (2:Rat) ≠ 0), Rat.zpow_one]
    rw [show ((p2 53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 from by
      push_cast [p2]; norm_num]
    ring
  · -- no carry
    have hne53 : m ≠ 2^53 := by intro h; exact hcar (by rw [h]; rfl)
    have hm2' : m < 2^53 := lt_of_le_of_ne hm2 hne53
    have hlogM : Nat.log2 m = 52 := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor <;> omega
    have hbits : encode false m (n : Int) = (n + 1075) * 2^52 + (m - 2^52) := by
      unfold encode
      dsimp only
      simp only [hcar, if_false]
      rw [hlogM]
      norm_num1
      have h1 : (↑n + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((↑n + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (↑n + 53 - 1 + 1023 : Int) = ↑(n + 1075) := by push_cast; ring
      rw [hef, Int.toNat_natCast]
      simp only [p2, pow_zero, mul_one, Nat.zero_add, Bool.false_eq_true, if_false]
    rw [hbits]
    have h1e : 1 ≤ n + 1075 := by omega
    have h2e : n + 1075 < 2048 := by omega
    have h3e : m - 2^52 < 2^52 := by omega
    rw [f64Rat_normal_pattern (n + 1075) (m - 2^52) h1e h2e h3e]
    have hexp : ((n + 1075 : Nat) : Int) - 1075 = (n : Int) := by push_cast; ring
    rw [hexp]
    have hsum : ((2^52 + (m - 2^52) : Nat) : Rat) = (m : Rat) := by
      have h : (2^52 + (m - 2^52) : Nat) = m := by omega
      rw [h]
    rw [hsum]

set_option maxRecDepth 40000 in
theorem encode_norm_neg (m n : Nat)
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hn : n + 1 ≤ 1074) :
    Obj.f64Rat (encode false m (-((n : Int) + 1))) = (m : Rat) * ((2:Rat) ^ (-((n : Int) + 1))) := by
  have hlog52 : Nat.log2 (p2 52) = 52 := by decide
  by_cases hcar : m = p2 53
  · -- carry: m = 2^53
    rw [hcar]
    have hbits : encode false (p2 53) (-((n : Int) + 1)) = (1075 - n) * 2^52 := by
      unfold encode
      dsimp only
      rw [if_pos rfl]
      dsimp
      rw [hlog52]
      dsimp
      have h1 : (-(↑n + 1) + 1 + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((-(↑n + 1) + 1 + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (-(↑n + 1) + 1 + 53 - 1 + 1023 : Int) = ↑(1075 - n) := by push_cast; omega
      rw [hef, Int.toNat_natCast]
      simp only [p2, pow_zero, mul_one, Nat.zero_add, Bool.false_eq_true, if_false,
        Nat.sub_self, Nat.add_zero]
    rw [hbits]
    rw [show (1075 - n) * 2^52 = (1075 - n) * 2^52 + 0 from (Nat.add_zero _).symm]
    have h1e : 1 ≤ 1075 - n := by omega
    have h2e : 1075 - n < 2048 := by omega
    have h3e : (0 : Nat) < 2^52 := by norm_num
    rw [f64Rat_normal_pattern (1075 - n) 0 h1e h2e h3e]
    simp only [Nat.add_zero]
    have hexp : ((1075 - n : Nat) : Int) - 1075 = -(n : Int) := by push_cast; omega
    rw [hexp]
    -- goal: 2^52 * 2^(-n) = (p2 53) * 2^(-(n+1))
    have hz : ((2:Rat) ^ (-((n : Int) + 1))) = ((2:Rat) ^ (-(n : Int))) * ((2:Rat) ^ (-1 : Int)) := by
      rw [show (-((n:Int)+1)) = (-(n:Int)) + (-1:Int) from by ring]
      exact Rat.zpow_add (by norm_num : (2:Rat) ≠ 0) _ _
    rw [hz]
    have hz1 : ((2:Rat) ^ (-1 : Int)) = 1/2 := by
      show ((2:Rat) ^ (1 : Nat))⁻¹ = 1/2
      rw [pow_one, inv_eq_one_div]
    rw [hz1]
    rw [show ((p2 53 : Nat) : Rat) = ((2^52 : Nat) : Rat) * 2 from by
      push_cast [p2]; norm_num]
    ring
  · -- no carry
    have hne53 : m ≠ 2^53 := by intro h; exact hcar (by rw [h]; rfl)
    have hm2' : m < 2^53 := lt_of_le_of_ne hm2 hne53
    have hlogM : Nat.log2 m = 52 := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor <;> omega
    have hbits : encode false m (-((n : Int) + 1)) = (1074 - n) * 2^52 + (m - 2^52) := by
      unfold encode
      dsimp only
      simp only [hcar, if_false]
      rw [hlogM]
      norm_num1
      have h1 : (-(↑n + 1) + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((-(↑n + 1) + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (-(↑n + 1) + 53 - 1 + 1023 : Int) = ↑(1074 - n) := by push_cast; omega
      rw [hef, Int.toNat_natCast]
      simp only [p2, pow_zero, mul_one, Nat.zero_add, Bool.false_eq_true, if_false]
    rw [hbits]
    have h1e : 1 ≤ 1074 - n := by omega
    have h2e : 1074 - n < 2048 := by omega
    have h3e : m - 2^52 < 2^52 := by omega
    rw [f64Rat_normal_pattern (1074 - n) (m - 2^52) h1e h2e h3e]
    have hexp : ((1074 - n : Nat) : Int) - 1075 = -((n : Int) + 1) := by push_cast; omega
    rw [hexp]
    have hsum : ((2^52 + (m - 2^52) : Nat) : Rat) = (m : Rat) := by
      have h : (2^52 + (m - 2^52) : Nat) = m := by omega
      rw [h]
    rw [hsum]

set_option maxRecDepth 40000 in
theorem encode_sub (m : Nat) (hm1 : 0 < m) (hm2 : m < 2^52) :
    Obj.f64Rat (encode false m (-1074 : Int)) = (m : Rat) * ((2:Rat) ^ (-1074 : Int)) := by
  have hbits : encode false m (-1074 : Int) = m := by
    unfold encode
    dsimp only
    have hne : ¬ (m = p2 53) := by
      intro h; rw [h] at hm2; exact (by norm_num : ¬ ((2^53 : Nat) < 2^52)) hm2
    simp only [hne, if_false]
    have hlog : Nat.log2 m ≤ 51 := by
      by_contra hcon
      push_neg at hcon
      have hp : 2^52 ≤ 2^(Nat.log2 m) := Nat.pow_le_pow_right (by norm_num) hcon
      have hq : 2^(Nat.log2 m) ≤ m := by
        have h := (Nat.log2_eq_iff (by omega : m ≠ 0)).mp rfl
        exact h.1
      linarith
    have htop : ¬ ((-1074 : Int) + ↑(Nat.log2 m + 1) - 1 ≥ -1022) := by
      have : (Nat.log2 m + 1 : Nat) ≤ 52 := by omega
      have : ((-1074 : Int) + ↑(Nat.log2 m + 1) - 1) ≤ -1023 := by
        have h2 : ((Nat.log2 m + 1 : Nat) : Int) ≤ 52 := by exact_mod_cast this
        linarith
      omega
    rw [if_neg htop]
    simp
  rw [hbits]
  exact f64Rat_sub m hm2

set_option maxRecDepth 40000 in
theorem encode_inf_ge (m : Nat) (E : Int) (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hE : 972 ≤ E) :
    encode false m E = infBits false := by
  have hlog52 : Nat.log2 (p2 52) = 52 := by decide
  by_cases hcar : m = p2 53
  · rw [hcar]
    unfold encode
    dsimp only
    rw [if_pos rfl]
    dsimp
    rw [hlog52]
    norm_num1
    have h1 : (E + 1 + 53 - 1 : Int) ≥ -1022 := by omega
    rw [if_pos h1]
    have h2 : (E + 1 + 53 - 1 + 1023 : Int) ≥ 2047 := by omega
    rw [if_pos h2]
  · have hne53 : m ≠ 2^53 := by intro h; exact hcar (by rw [h]; rfl)
    have hm2' : m < 2^53 := lt_of_le_of_ne hm2 hne53
    have hlogM : Nat.log2 m = 52 := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor <;> omega
    unfold encode
    dsimp only
    simp only [hcar, if_false]
    rw [hlogM]
    norm_num1
    have h1 : (E + 53 - 1 : Int) ≥ -1022 := by omega
    rw [if_pos h1]
    have h2 : (E + 53 - 1 + 1023 : Int) ≥ 2047 := by omega
    rw [if_pos h2]

set_option maxRecDepth 40000 in
theorem encode_inf_carry (E : Int) (hE : 971 ≤ E) :
    encode false (p2 53) E = infBits false := by
  have hlog52 : Nat.log2 (p2 52) = 52 := by decide
  unfold encode
  dsimp only
  rw [if_pos rfl]
  dsimp
  rw [hlog52]
  norm_num1
  have h1 : (E + 1 + 53 - 1 : Int) ≥ -1022 := by omega
  rw [if_pos h1]
  have h2 : (E + 1 + 53 - 1 + 1023 : Int) ≥ 2047 := by omega
  rw [if_pos h2]

set_option maxRecDepth 40000 in
theorem encode_norm_971 (m : Nat) (hm1 : 2^52 ≤ m) (hm2 : m < 2^53) :
    Obj.f64Rat (encode false m (971 : Int)) = (m : Rat) * ((2:Rat) ^ (971 : Int)) := by
  have hne : ¬ (m = p2 53) := by
    intro h; exact (by omega : ¬ (m = 2^53)) (by rw [h]; rfl)
  have hlogM : Nat.log2 m = 52 := by
    rw [Nat.log2_eq_iff (by omega)]
    constructor <;> omega
  have hbits : encode false m (971 : Int) = 2046 * 2^52 + (m - 2^52) := by
    unfold encode
    dsimp only
    simp only [hne, if_false]
    rw [hlogM]
    norm_num1
    simp only [ite_true, ite_false, p2, pow_zero, mul_one, Nat.zero_add,
      Bool.false_eq_true]
    norm_num
  rw [hbits]
  have h1e : 1 ≤ 2046 := by omega
  have h2e : 2046 < 2048 := by omega
  have h3e : m - 2^52 < 2^52 := by omega
  rw [f64Rat_normal_pattern 2046 (m - 2^52) h1e h2e h3e]
  have hexp : ((2046 : Nat) : Int) - 1075 = (971 : Int) := by norm_num
  rw [hexp]
  have hsum : ((2^52 + (m - 2^52) : Nat) : Rat) = (m : Rat) := by
    have h : (2^52 + (m - 2^52) : Nat) = m := by omega
    rw [h]
  rw [hsum]

/-- Rounding a value in `[2^52, 2^53)` yields a significand in `[2^52, 2^53]`. -/
theorem roundRat_m_bounds (nd1 nd2 : Nat) (hd : 0 < nd2)
    (hlo : (2:Rat)^(52:Int) ≤ (nd1:Rat)/nd2) (hhi : (nd1:Rat)/nd2 < (2:Rat)^(53:Int)) :
    2^52 ≤ roundRat nd1 nd2 ∧ roundRat nd1 nd2 ≤ 2^53 := by
  have hspec := roundRat_spec_abs nd1 nd2 hd
  have hpair := abs_le.mp hspec
  have h52 : ((2:Rat)^(52:Int)) = ((2^52 : Nat) : Rat) := (Nat.cast_pow 2 52).symm
  have h53 : ((2:Rat)^(53:Int)) = ((2^53 : Nat) : Rat) := (Nat.cast_pow 2 53).symm
  rw [h52] at hlo
  rw [h53] at hhi
  constructor
  · by_contra hlt
    push_neg at hlt
    have hm : ((roundRat nd1 nd2 : Nat) : Rat) ≤ ((2^52 - 1 : Nat) : Rat) := by
      exact_mod_cast (by omega : roundRat nd1 nd2 ≤ 2^52 - 1)
    have hcast : ((2^52 - 1 : Nat) : Rat) = ((2^52 : Nat) : Rat) - 1 := by
      rw [Nat.cast_sub (by norm_num : 1 ≤ 2^52), Nat.cast_one]
    linarith [hpair.1, hcast]
  · by_contra hgt
    push_neg at hgt
    have hm : ((2^53 + 1 : Nat) : Rat) ≤ ((roundRat nd1 nd2 : Nat) : Rat) := by
      exact_mod_cast (by omega : 2^53 + 1 ≤ roundRat nd1 nd2)
    have hcast : ((2^53 + 1 : Nat) : Rat) = ((2^53 : Nat) : Rat) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
    linarith [hpair.2, hcast]

/-- The sign bit does not affect the magnitude decode. -/
theorem f64Parts_sgn (neg : Bool) (x : Nat) :
    Obj.f64Parts ((if neg then 2^63 else 0) + x) = Obj.f64Parts x := by
  unfold Obj.f64Parts
  dsimp only
  by_cases hn : neg
  · rw [if_pos hn]
    have h1 : (2^63 + x) / 2^52 = 2^11 + x / 2^52 := by
      rw [show (2:ℕ)^63 = 2^52 * 2^11 from by norm_num,
          Nat.mul_add_div (by norm_num : 0 < 2^52)]
    have h2 : (2^63 + x) % 2^52 = x % 2^52 := by
      rw [show (2:ℕ)^63 = 2^11 * 2^52 from by norm_num,
          Nat.add_comm (2^11 * 2^52) x, Nat.add_mul_mod_self_right]
    rw [h1, h2]
    have h3 : (2^11 + x / 2^52) % 2^11 = x / 2^52 % 2^11 := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    rw [h3]
  · rw [if_neg hn]
    norm_num

/-- Scaled-significand bound (E ≥ 0 path): if `2^e ≤ p/d < 2^(e+1)` and
    `52 ≤ e`, then `p/(d·2^(e−52)) ∈ [2^52, 2^53)`. -/
theorem scaled_bound_pos (p d e : Nat) (hp : 0 < p) (hd : 0 < d) (he : 52 ≤ e)
    (hlo : (2:Rat)^e ≤ (p:Rat)/(d:Rat)) (hhi : (p:Rat)/(d:Rat) < (2:Rat)^(e+1)) :
    (2:Rat)^52 ≤ (p:Rat)/((d:Rat) * (2:Rat)^(e - 52)) ∧
    (p:Rat)/((d:Rat) * (2:Rat)^(e - 52)) < (2:Rat)^53 := by
  have hd' : (0:Rat) < (d:Rat) := by exact_mod_cast hd
  have hX : (0:Rat) < (2:Rat)^(e - 52) := pow_pos (by norm_num) _
  have hden : (0:Rat) < (d:Rat) * (2:Rat)^(e - 52) := mul_pos hd' hX
  constructor
  · rw [le_div_iff₀ hden]
    have hl : (2:Rat)^e ≤ (p:Rat)/(d:Rat) := hlo
    rw [le_div_iff₀ hd'] at hl
    have hpow : (2:Rat)^52 * (2:Rat)^(e - 52) = (2:Rat)^e := by
      rw [← pow_add]
      congr 1
      omega
    calc (2:Rat)^52 * ((d:Rat) * (2:Rat)^(e - 52))
        = ((2:Rat)^52 * (2:Rat)^(e - 52)) * (d:Rat) := by ring
      _ = (2:Rat)^e * (d:Rat) := by rw [hpow]
      _ ≤ (p:Rat) := hl
  · rw [div_lt_iff₀ hden]
    have hh : (p:Rat)/(d:Rat) < (2:Rat)^(e+1) := hhi
    rw [div_lt_iff₀ hd'] at hh
    have hpow : (2:Rat)^53 * (2:Rat)^(e - 52) = (2:Rat)^(e+1) := by
      rw [← pow_add]
      congr 1
      omega
    calc (p:Rat) < (2:Rat)^(e+1) * (d:Rat) := hh
      _ = ((2:Rat)^53 * (2:Rat)^(e - 52)) * (d:Rat) := by rw [hpow]
      _ = (2:Rat)^53 * ((d:Rat) * (2:Rat)^(e - 52)) := by ring

/-- Scaled-significand bound (E < 0 path): if `2^e ≤ p/d < 2^(e+1)` and
    `e < 52`, then `p·2^(52−e)/d ∈ [2^52, 2^53)`. -/
theorem scaled_bound_neg (p d e : Nat) (hp : 0 < p) (hd : 0 < d) (he : e < 52)
    (hlo : (2:Rat)^e ≤ (p:Rat)/(d:Rat)) (hhi : (p:Rat)/(d:Rat) < (2:Rat)^(e+1)) :
    (2:Rat)^52 ≤ (p:Rat) * (2:Rat)^(52 - e) / (d:Rat) ∧
    (p:Rat) * (2:Rat)^(52 - e) / (d:Rat) < (2:Rat)^53 := by
  have hd' : (0:Rat) < (d:Rat) := by exact_mod_cast hd
  have hX : (0:Rat) < (2:Rat)^(52 - e) := pow_pos (by norm_num) _
  constructor
  · rw [le_div_iff₀ hd']
    have hl : (2:Rat)^e * (d:Rat) ≤ (p:Rat) := by
      have h := hlo
      rwa [le_div_iff₀ hd'] at h
    have hpow : (2:Rat)^e * (2:Rat)^(52 - e) = (2:Rat)^52 := by
      rw [← pow_add]
      congr 1
      omega
    calc (2:Rat)^52 * (d:Rat)
        = ((2:Rat)^e * (2:Rat)^(52 - e)) * (d:Rat) := by rw [hpow]
      _ = ((2:Rat)^e * (d:Rat)) * (2:Rat)^(52 - e) := by ring
      _ ≤ (p:Rat) * (2:Rat)^(52 - e) := mul_le_mul_of_nonneg_right hl (le_of_lt hX)
  · rw [div_lt_iff₀ hd']
    have hh : (p:Rat) < (2:Rat)^(e+1) * (d:Rat) := by
      have h := hhi
      rwa [div_lt_iff₀ hd'] at h
    have hpow : (2:Rat)^(e+1) * (2:Rat)^(52 - e) = (2:Rat)^53 := by
      rw [← pow_add]
      congr 1
      omega
    calc (p:Rat) * (2:Rat)^(52 - e)
        = (p:Rat) * (2:Rat)^(52 - e) := rfl
      _ < ((2:Rat)^(e+1) * (d:Rat)) * (2:Rat)^(52 - e) :=
          mul_lt_mul_of_pos_right hh hX
      _ = (2:Rat)^53 * (d:Rat) := by
          rw [mul_assoc, mul_comm (d:Rat) ((2:Rat)^(52 - e)), ← mul_assoc, hpow]

/-- Subnormal scaled bound: if `p/d` is below the normal range
    (`e − 52 < −1074` for `e = ⌊log₂(p/d)⌋`) then `p·2^1074/d` is below `2^52`. -/
theorem scaled_bound_sub (p d : Nat) (e : Int) (hp : 0 < p) (hd : 0 < d)
    (hcond : e - 52 < -1074) (hhi : (p:Rat)/(d:Rat) < (2:Rat)^(e + 1)) :
    ((p:Rat) * (2:Rat)^(1074:Nat) / (d:Rat) : Rat) < (2:Rat)^(52:Nat) := by
  have hd' : (0:Rat) < (d:Rat) := by exact_mod_cast hd
  cases e with
  | ofNat n =>
    exfalso
    have h2 : (n : Int) - 52 < -1074 := hcond
    omega
  | negSucc n =>
    -- e = −(n+1), hcond ⇒ n ≥ 1022
    have hn : 1022 ≤ n := by
      have h2 : (Int.negSucc n) - 52 < -1074 := hcond
      omega
    -- e + 1 = −n ⇒ 2^(e+1) = (2^n)⁻¹
    have hz : ((2:Rat)^((Int.negSucc n) + 1)) = ((2:Rat)^n)⁻¹ := by
      rw [show (Int.negSucc n) + 1 = Int.negSucc (n - 1) from by omega]
      show ((2:Rat) ^ (n - 1 + 1))⁻¹ = ((2:Rat)^n)⁻¹
      rw [show n - 1 + 1 = n from by omega]
    rw [hz] at hhi
    have hX : (0:Rat) < (2:Rat)^(1074:Nat) := pow_pos (by norm_num) _
    have h2 : (p:Rat)/(d:Rat) * (2:Rat)^(1074:Nat)
        < ((2:Rat)^n)⁻¹ * (2:Rat)^(1074:Nat) :=
      mul_lt_mul_of_pos_right hhi hX
    have hbound : ((2:Rat)^n)⁻¹ * (2:Rat)^(1074:Nat) ≤ (2:Rat)^(52:Nat) := by
      by_cases hle : n ≤ 1074
      · rw [inv_eq_one_div, one_div_mul_eq_div, div_eq_mul_inv,
          ← pow_sub₀ (2:Rat) (by norm_num) hle]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      · push_neg at hle
        have hlt1 : ((2:Rat)^n)⁻¹ * (2:Rat)^(1074:Nat) < 1 := by
          rw [inv_eq_one_div, one_div_mul_eq_div, div_lt_one (pow_pos (by norm_num) _)]
          exact pow_lt_pow_right₀ (by norm_num) hle
        have h1 : (1:Rat) ≤ (2:Rat)^(52:Nat) := one_le_pow₀ (by norm_num)
        linarith
    have h5 : (p:Rat)/(d:Rat) * (2:Rat)^(1074:Nat) = (p:Rat) * (2:Rat)^(1074:Nat) / (d:Rat) := by
      rw [div_mul_eq_mul_div]
    rw [← h5]
    calc (p:Rat)/(d:Rat) * (2:Rat)^(1074:Nat)
        < ((2:Rat)^n)⁻¹ * (2:Rat)^(1074:Nat) := h2
      _ ≤ (2:Rat)^(52:Nat) := hbound

/-! ## `ofRat` magnitude and scaling -/

theorem ofRat_num_nonneg (r : Rat) (h : 0 ≤ r) : 0 ≤ r.num := by
  have hd : (0:Rat) < r.den := by exact_mod_cast r.den_pos
  by_contra hc
  have hcn : r.num < 0 := by omega
  have : (r.num : Rat) / (r.den : Rat) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hcn) hd
  rw [Rat.num_div_den] at this
  linarith

theorem ofRat_num_neg (r : Rat) (h : r < 0) : r.num < 0 := by
  have hd : (0:Rat) < r.den := by exact_mod_cast r.den_pos
  by_contra hc
  have hcn : (0:Int) ≤ r.num := by omega
  have : (0:Rat) ≤ (r.num : Rat) / (r.den : Rat) :=
    div_nonneg (by exact_mod_cast hcn) (le_of_lt hd)
  rw [Rat.num_div_den] at this
  linarith

/-- `natAbs` as a rational is the absolute value. -/
theorem natAbs_cast_rat (z : Int) : ((z.natAbs : Nat) : Rat) = |((z : Int) : Rat)| := by
  rcases z with n | n
  · simp
  · have h : (Int.negSucc n).natAbs = n + 1 := rfl
    rw [h]
    push_cast
    have hn : (0:Rat) ≤ (n:Rat) := Nat.cast_nonneg n
    rw [abs_of_neg (by linarith)]
    ring

/-- `ofRat`'s magnitude `p/d` is exactly `|r|`. -/
theorem ofRat_mag (r : Rat) : ((r.num.natAbs : Rat)) / (r.den : Rat) = |r| := by
  rw [natAbs_cast_rat]
  have hd : (0:Rat) < (r.den : Rat) := by exact_mod_cast r.den_pos
  rw [← abs_of_pos hd]
  calc |(r.num : Rat)| / |(r.den : Rat)|
      = |(r.num : Rat) / (r.den : Rat)| := (abs_div _ _).symm
    _ = |r| := by rw [Rat.num_div_den]

/-- `ofRat`'s scaled pair (E ≥ 0 path) is exactly `|r| · 2^(−E)`. -/
theorem ofRat_scaled_pos (r : Rat) (E : Int) (hE : 0 ≤ E) :
    ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat) ^ E) = |r| / (2:Rat) ^ E := by
  have hX : ((2:Rat) ^ E) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hd0 : (r.den : Rat) ≠ 0 := by
    have : (0:Rat) < r.den := by exact_mod_cast r.den_pos
    linarith
  have hX : ((2:Rat) ^ E) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [div_eq_div_iff (mul_ne_zero hd0 hX) hX]
  have hm : (r.num.natAbs : Rat) = |r| * (r.den : Rat) := by
    have h := ofRat_mag r
    rw [div_eq_iff hd0] at h
    linarith [h]
  rw [hm]
  ring

/-- `ofRat`'s scaled pair (E < 0 path) is exactly `|r| · 2^(−E)`... rewritten
    into the `|r| / 2^E` form the encode lemmas consume. -/
theorem ofRat_scaled_neg (r : Rat) (E : Int) (hE : E < 0) :
    ((r.num.natAbs : Rat) * (2:Rat) ^ (-E) / (r.den : Rat)) = |r| / (2:Rat) ^ E := by
  have hX : ((2:Rat) ^ E) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hd0 : (r.den : Rat) ≠ 0 := by
    have : (0:Rat) < r.den := by exact_mod_cast r.den_pos
    linarith
  rw [div_eq_div_iff hd0 hX]
  have hm : (r.num.natAbs : Rat) = |r| * (r.den : Rat) := by
    have h := ofRat_mag r
    rw [div_eq_iff hd0] at h
    linarith [h]
  rw [hm, zpow_neg]
  field_simp

/-! ## Sign, zero, and `ofRat`'s significand pair -/

/-- The magnitude decode ignores the sign bit. -/
theorem f64Rat_sgn (neg : Bool) (x : Nat) :
    Obj.f64Rat ((if neg then 2^63 else 0) + x) = Obj.f64Rat x := by
  unfold Obj.f64Rat
  rw [f64Parts_sgn neg x]

/-- `zeroBits` decodes to exactly zero (both signed zeros). -/
theorem f64Rat_zeroBits (neg : Bool) : Obj.f64Rat (zeroBits neg) = 0 := by
  unfold zeroBits
  by_cases hn : neg
  · rw [if_pos hn]
    show Obj.f64Rat (2^63 : Nat) = 0
    unfold Obj.f64Rat Obj.f64Parts
    dsimp only
    have h1 : (2:Nat)^63 / 2^52 = 2^11 := by norm_num
    have h2 : (2:Nat)^63 % 2^52 = 0 := by norm_num
    rw [h1, h2]
    norm_num
  · rw [if_neg hn]
    unfold Obj.f64Rat Obj.f64Parts
    dsimp only
    norm_num


/-- **`ofRat`'s significand**: for a positive magnitude with `E = e − 52 ≥ 0`,
    the pair handed to `roundRat` is `(p, d · 2^(E))`. -/
theorem ofRat_nd_pos (r : Rat) (e : Int) (hne : r.num ≠ 0) (hE : 0 ≤ e - 52)
    (heq : floorLog2 r.num.natAbs r.den = e) :
    (if 0 ≤ (if e - 52 < -1074 then -1074 else e - 52) then
        (r.num.natAbs, r.den * p2 ((if e - 52 < -1074 then -1074 else e - 52).toNat))
      else (r.num.natAbs * p2 ((-((if e - 52 < -1074 then -1074 else e - 52))).toNat), r.den))
      = (r.num.natAbs, r.den * p2 ((e - 52).toNat)) := by
  have hcond : ¬ (e - 52 < -1074) := by omega
  rw [if_neg hcond]
  have h0 : (0:Int) ≤ e - 52 := hE
  rw [if_pos h0]

/-- **`ofRat`'s significand (negative exponent)**: for `e − 52 < 0` but still in
    the normal range, the pair is `(p · 2^(52−e), d)`. -/
theorem ofRat_nd_neg (r : Rat) (e : Int) (hne : r.num ≠ 0) (hE : e - 52 < 0)
    (hnormal : ¬ (e - 52 < -1074)) (heq : floorLog2 r.num.natAbs r.den = e) :
    (if 0 ≤ (if e - 52 < -1074 then -1074 else e - 52) then
        (r.num.natAbs, r.den * p2 ((if e - 52 < -1074 then -1074 else e - 52).toNat))
      else (r.num.natAbs * p2 ((-((if e - 52 < -1074 then -1074 else e - 52))).toNat), r.den))
      = (r.num.natAbs * p2 ((52 - e).toNat), r.den) := by
  rw [if_neg hnormal, if_neg (by omega : ¬ ((0:Int) ≤ e - 52))]
  congr 2
  congr 1
  omega

/-- **`ofRat`'s significand (subnormal)**: when `e − 52 < −1074`, the exponent
    is clamped to `−1074` and the pair is `(p · 2^1074, d)`. -/
theorem ofRat_nd_sub (r : Rat) (e : Int) (hne : r.num ≠ 0) (hsub : e - 52 < -1074)
    (heq : floorLog2 r.num.natAbs r.den = e) :
    (if 0 ≤ (if e - 52 < -1074 then -1074 else e - 52) then
        (r.num.natAbs, r.den * p2 ((if e - 52 < -1074 then -1074 else e - 52).toNat))
      else (r.num.natAbs * p2 ((-((if e - 52 < -1074 then -1074 else e - 52))).toNat), r.den))
      = (r.num.natAbs * p2 1074, r.den) := by
  rw [if_pos hsub, if_neg (by norm_num : ¬ ((0:Int) ≤ -1074))]
  norm_num

/-! ## `ofRat` value (composition) -/

theorem ofRat_unfold (r : Rat) (hne : r.num ≠ 0) :
    ofRat r =
      (let e := floorLog2 r.num.natAbs r.den
       let E : Int := if e - 52 < -1074 then -1074 else e - 52
       let nd : Nat × Nat :=
         if 0 ≤ E then (r.num.natAbs, r.den * p2 E.toNat)
         else (r.num.natAbs * p2 (-E).toNat, r.den)
       let m := roundRat nd.1 nd.2
       if m = 0 then zeroBits (r.num < 0) else encode (r.num < 0) m E) := by
  unfold ofRat
  rw [if_neg]
  intro h
  exact hne (by simpa using h)


/-- The composed `ofRat` value theorem, normal-range, nonnegative E:
    when the significand lands in `[2^52, 2^53]` and `E = e − 52 ∈ [0, 970]`,
    `f64Rat (encode false m E) = m · 2^E`. -/
theorem ofRat_norm_value_pos (m : Nat) (e : Int)
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hE0 : 0 ≤ e - 52) (hEcap : e - 52 ≤ 970) :
    Obj.f64Rat (encode false m (e - 52)) = (m : Rat) * ((2:Rat) ^ (e - 52)) := by
  have hn : ((e - 52).toNat : Nat) < 971 := by
    have hnat : ((e - 52).toNat : Int) = e - 52 := Int.toNat_of_nonneg hE0
    omega
  have hval := encode_norm_nonneg m ((e - 52).toNat) hm1 hm2 hn
  rwa [show (((e - 52).toNat : Nat) : Int) = e - 52 from Int.toNat_of_nonneg hE0] at hval

/-- **`ofRat` is correctly rounded (normal range, `E ≥ 0`)**:
    the decoded value `m·2^E` differs from `|r|` by at most half an ulp
    `2^(E−1)`, because `roundRat` picked the nearest integer to `|r|/2^E`. -/
theorem ofRat_close_pos (r : Rat) (e : Int) (m : Nat)
    (he : floorLog2 r.num.natAbs r.den = e)
    (hne : r.num ≠ 0) (hE0 : 0 ≤ e - 52) (hEcap : e - 52 ≤ 970)
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53)
    (hround : m = roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat))) :
    |(m : Rat) * ((2:Rat) ^ (e - 52)) - (|r|)| ≤ ((2:Rat) ^ (e - 53)) := by
  have hd : 0 < r.den := r.den_pos
  have hd2 : 0 < r.den * p2 ((e - 52).toNat) := Nat.mul_pos hd (F64.p2_pos _)
  set E : Int := e - 52 with hEdef
  have hX : (0:Rat) < (2:Rat) ^ E := zpow_pos (by norm_num) E
  -- scaled value equals |r| / 2^E
  have hscaled : ((r.num.natAbs : Rat)) / ((r.den * p2 (E.toNat) : Nat) : Rat)
      = |r| / (2:Rat) ^ E := by
    have heqE : ((E.toNat : Nat) : Int) = E := Int.toNat_of_nonneg hE0
    have h2 : ((p2 (E.toNat) : Nat) : Rat) = (2:Rat) ^ E := by
      rw [F64.p2, Nat.cast_pow]
      exact (zpow_natCast 2 E.toNat).symm.trans (by rw [heqE])
    have h3 := ofRat_scaled_pos r E hE0
    calc ((r.num.natAbs : Rat)) / ((r.den * p2 (E.toNat) : Nat) : Rat)
        = ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat)^E) := by
          rw [Nat.cast_mul, h2]
      _ = |r| / (2:Rat)^E := h3
  -- roundRat is within 1/2 of that scaled value
  have hspec := roundRat_spec_abs (r.num.natAbs) (r.den * p2 (E.toNat)) hd2
  have hmval : ((m : Nat) : Rat) = ((roundRat (r.num.natAbs) (r.den * p2 (E.toNat)) : Nat) : Rat) := by
    rw [hround]
  rw [hmval] at *
  -- |m − |r|/2^E| ≤ 1/2  ⟹  |m·2^E − |r|| ≤ 2^E/2
  set s : Rat := |r| / (2:Rat) ^ E with hs
  have h1 : |((roundRat (r.num.natAbs) (r.den * p2 (E.toNat)) : Nat) : Rat) - s| ≤ 1 / 2 := by
    rw [← hscaled]
    exact hspec
  have habs : |((roundRat (r.num.natAbs) (r.den * p2 (E.toNat)) : Nat) : Rat) * (2:Rat)^E - (|r|)|
      = |((roundRat (r.num.natAbs) (r.den * p2 (E.toNat)) : Nat) : Rat) - s| * (2:Rat)^E := by
    have hsX : s * (2:Rat)^E = |r| := by
      rw [hs]; field_simp
    rw [← hsX, ← sub_mul, abs_mul, abs_of_pos hX]
  rw [habs]
  have hE53 : (2:Rat) ^ (e - 53) = (2:Rat)^E / 2 := by
    rw [hEdef]
    have : (e - 53 : Int) = (e - 52) + (-1) := by ring
    rw [this, zpow_add₀ (by norm_num : (2:Rat) ≠ 0), zpow_neg_one]
    ring
  rw [hE53]
  calc |((roundRat (r.num.natAbs) (r.den * p2 (E.toNat)) : Nat) : Rat) - s| * (2:Rat)^E
      ≤ (1 / 2) * (2:Rat)^E := by
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hX)
    _ = (2:Rat)^E / 2 := by ring

/-! ## Rounding distance and ulp laws -/

theorem round_dist {nd1 nd2 : Nat} (hd : 0 < nd2) {r : Rat} {E : Int}
    (hscale : (nd1 : Rat) / (nd2 : Rat) = |r| / (2:Rat)^E) :
    |((roundRat nd1 nd2 : Nat) : Rat) * (2:Rat)^E - (|r|)| ≤ (2:Rat)^E / 2 := by
  have hX : (0:Rat) < (2:Rat)^E := zpow_pos (by norm_num) E
  have hspec := roundRat_spec_abs nd1 nd2 hd
  rw [hscale] at hspec
  have hsX : (|r| / (2:Rat)^E) * (2:Rat)^E = (|r|) := by field_simp
  have hmul : |((roundRat nd1 nd2 : Nat) : Rat) * (2:Rat)^E - (|r|)|
      = |((roundRat nd1 nd2 : Nat) : Rat) - |r| / (2:Rat)^E| * (2:Rat)^E := by
    have hsub : ((roundRat nd1 nd2 : Nat) : Rat) * (2:Rat)^E - (|r|)
        = (((roundRat nd1 nd2 : Nat) : Rat) - |r| / (2:Rat)^E) * (2:Rat)^E := by
      rw [sub_mul, hsX]
    rw [hsub, abs_mul, abs_of_pos hX]
  rw [hmul]
  calc |((roundRat nd1 nd2 : Nat) : Rat) - |r| / (2:Rat)^E| * (2:Rat)^E
      ≤ (1/2) * (2:Rat)^E := mul_le_mul_of_nonneg_right hspec (le_of_lt hX)
    _ = (2:Rat)^E / 2 := by ring

/-- The ulp of a normal pattern `ef · 2^52 + r` is `2^(ef − 1075)`. -/
theorem ulpBits_normal (ef r : Nat) (he1 : 1 ≤ ef) (he2 : ef < 2048) (hr : r < 2^52) :
    Obj.ulpBits (ef * 2^52 + r) = (2:Rat) ^ ((ef : Int) - 1075) := by
  show (if F64.expField (ef * 2^52 + r) = 0 then (2:Rat)^(-1074:Int)
        else (2:Rat)^((F64.expField (ef * 2^52 + r) : Int) - 1075)) = (2:Rat)^((ef:Int) - 1075)
  have hdiv : (ef * 2^52 + r) / 2^52 = ef := by
    rw [Nat.mul_comm ef (2^52), Nat.mul_add_div (by norm_num : 0 < 2^52),
        Nat.div_eq_of_lt hr, Nat.add_zero]
  have hexp : F64.expField (ef * 2^52 + r) = ef := by
    unfold F64.expField F64.p2
    rw [hdiv]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hexp, if_neg (by omega)]

/-- The ulp of a subnormal pattern is `2^(−1074)`. -/
theorem ulpBits_sub (m : Nat) (hm : m < 2^52) : Obj.ulpBits m = (2:Rat) ^ (-1074 : Int) := by
  show (if F64.expField m = 0 then (2:Rat)^(-1074:Int)
        else (2:Rat)^((F64.expField m : Int) - 1075)) = (2:Rat)^(-1074:Int)
  have h1 : F64.expField m = 0 := by
    unfold F64.expField F64.p2
    rw [Nat.div_eq_of_lt hm]
  rw [h1, if_pos rfl]

/-- `ulpBits` of a normal pattern is `2^(expField − 1075)`, stated via
    `expField` so no unfolding of the encoder is needed. -/
theorem ulpBits_eq_pow (b : Nat) (hne : F64.expField b ≠ 0) :
    Obj.ulpBits b = (2:Rat) ^ ((F64.expField b : Int) - 1075) := by
  show (if F64.expField b = 0 then (2:Rat)^(-1074:Int)
        else (2:Rat)^((F64.expField b : Int) - 1075)) = _
  rw [if_neg hne]

set_option maxRecDepth 40000 in
/-- The bit pattern `encode` produces for a normal input, and its exponent
    field: this is `encode_norm_nonneg`'s body, made explicit. -/
theorem encode_norm_bits (m n : Nat) (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hn : n < 971) :
    encode false m (n : Int) =
      (if m = p2 53 then (n + 1076) * 2^52 else (n + 1075) * 2^52 + (m - 2^52)) ∧
    F64.expField (encode false m (n : Int)) = (if m = p2 53 then n + 1076 else n + 1075) := by
  have hlog52 : Nat.log2 (p2 52) = 52 := by decide
  by_cases hcar : m = p2 53
  · subst hcar
    have hbits : encode false (p2 53) (n : Int) = (n + 1076) * 2^52 := by
      unfold encode
      dsimp only
      rw [if_pos rfl]
      dsimp
      rw [hlog52]
      norm_num1
      have h1 : (↑n + 1 + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((↑n + 1 + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (↑n + 1 + 53 - 1 + 1023 : Int) = ↑(n + 1076) := by push_cast; ring
      rw [hef, Int.toNat_natCast]
      simp only [ite_true, ite_false, p2, pow_zero, mul_one, Nat.zero_add,
        Bool.false_eq_true, if_false]
      norm_num
    refine ⟨by rw [if_pos rfl, ← hbits], ?_⟩
    rw [hbits]
    have hexp : F64.expField ((n + 1076) * 2^52) = n + 1076 := by
      unfold F64.expField F64.p2
      rw [show ((n + 1076) * 2^52) / 2^52 = n + 1076 from
        Nat.mul_div_cancel _ (by norm_num : 0 < 2^52)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hexp, if_pos rfl]
  · have hne53 : m ≠ p2 53 := hcar
    have hm2' : m < 2^53 := lt_of_le_of_ne hm2 (by intro h; exact hcar h)
    have hlogM : Nat.log2 m = 52 := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor <;> omega
    have hbits : encode false m (n : Int) = (n + 1075) * 2^52 + (m - 2^52) := by
      unfold encode
      dsimp only
      simp only [hcar, if_false]
      rw [hlogM]
      norm_num1
      have h1 : (↑n + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((↑n + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (↑n + 53 - 1 + 1023 : Int) = ↑(n + 1075) := by push_cast; ring
      rw [hef, Int.toNat_natCast]
      simp only [ite_true, ite_false, p2, pow_zero, mul_one, Nat.zero_add,
        Bool.false_eq_true, if_false]
    refine ⟨by rw [if_neg hcar, ← hbits], ?_⟩
    rw [hbits, if_neg hcar]
    have hr : m - 2^52 < 2^52 := by omega
    unfold F64.expField F64.p2
    rw [show ((n + 1075) * 2^52 + (m - 2^52)) / 2^52 = n + 1075 from by
      rw [Nat.mul_comm (n + 1075) (2^52), Nat.mul_add_div (by norm_num : 0 < 2^52),
        Nat.div_eq_of_lt hr, Nat.add_zero]]
    exact Nat.mod_eq_of_lt (by omega)

/-- **The ulp of `encode`'s output**: it is the rounding grid `2^E`, doubled
    when the significand carried into the next binade (`m = 2^53`). -/
theorem ulpBits_encode_norm (m n : Nat) (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hn : n < 971) :
    Obj.ulpBits (encode false m (n : Int))
      = (2:Rat) ^ (n : Int) * (if m = p2 53 then 2 else 1) := by
  obtain ⟨hb, hf⟩ := encode_norm_bits m n hm1 hm2 hn
  rw [ulpBits_eq_pow _ (by rw [hf]; split <;> omega), hf]
  by_cases hcar : m = p2 53
  · rw [if_pos hcar, if_pos hcar]
    rw [show ((n + 1076 : Nat) : Int) - 1075 = (n:Int) + 1 from by push_cast; ring,
        Rat.zpow_add (by norm_num : (2:Rat) ≠ 0), Rat.zpow_one]
  · rw [if_neg hcar, if_neg hcar, mul_one]
    rw [show ((n + 1075 : Nat) : Int) - 1075 = (n:Int) from by push_cast; ring]

/-! ## Subnormal encoding and the half-ulp rounding theorem -/

/-- `encode`'s subnormal output is the significand itself, whose ulp is `2^−1074`. -/
theorem encode_sub_bits (m : Nat) (hm1 : 0 < m) (hm2 : m < 2^52) :
    encode false m (-1074 : Int) = m := by
  unfold encode
  dsimp only
  have hne53 : ¬ (m = p2 53) := by
    intro h
    rw [h] at hm2
    have : (2:ℕ)^52 ≤ p2 53 := by rw [F64.p2] at *; norm_num
    omega
  simp only [hne53, if_false]
  have hlog : Nat.log2 m ≤ 51 := by
    by_contra hcon
    have hp : 2^52 ≤ 2^(Nat.log2 m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq : 2^(Nat.log2 m) ≤ m := (Nat.log2_eq_iff (by omega : m ≠ 0)).mp rfl |>.1
    omega
  have htop : ¬ ((-1074 : Int) + ↑(Nat.log2 m + 1) - 1 ≥ -1022) := by
    have h2 : ((Nat.log2 m + 1 : Nat) : Int) ≤ 52 := by exact_mod_cast (by omega)
    omega
  rw [if_neg htop]
  simp

theorem ulpBits_encode_sub (m : Nat) (hm1 : 0 < m) (hm2 : m < 2^52) :
    Obj.ulpBits (encode false m (-1074 : Int)) = (2:Rat) ^ (-1074 : Int) := by
  rw [encode_sub_bits m hm1 hm2, ulpBits_sub m hm2]

/-- **The `ofRat` round-trip core**: the value `ofRat r` decodes to is within
    half an ulp of `|r|`, for the normal, nonnegative-exponent case. -/
theorem ofRat_rounds_normal_pos (r : Rat) (e : Int) (m : Nat)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hE0 : 0 ≤ e - 52) (hEcap : e - 52 ≤ 970)
    (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1))
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53)
    (hround : m = roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat))) :
    |Obj.f64Rat (encode false m (e - 52)) - (|r|)| ≤ Obj.ulpBits (encode false m (e - 52)) / 2 := by
  have heq : ((e - 52).toNat : Nat) = ((e - 52).toNat) := rfl
  -- ulp of the encoding is the grid 2^(e-52)·(1 or 2)
  have hnat : ((e - 52).toNat : Int) = e - 52 := Int.toNat_of_nonneg hE0
  have hlt : ((e - 52).toNat) < 971 := by omega
  have hulp := ulpBits_encode_norm m ((e - 52).toNat) hm1 hm2 hlt
  rw [show (((e - 52).toNat : Nat) : Int) = e - 52 from hnat] at hulp
  -- ulp ≥ grid, so the distance bound transfers
  have hgrid : (2:Rat) ^ (e - 52) ≤ Obj.ulpBits (encode false m (e - 52)) := by
    rw [hulp]
    by_cases hc : m = p2 53
    · rw [if_pos hc]
      have hpos : (0:Rat) < (2:Rat)^(e-52) := zpow_pos (by norm_num) _
      linarith
    · rw [if_neg hc, mul_one]
  have hval : Obj.f64Rat (encode false m (e - 52)) = (m:Rat) * (2:Rat)^(e-52) :=
    ofRat_norm_value_pos m e hm1 hm2 hE0 hEcap
  have hdist := ofRat_close_pos r e m he hne hE0 hEcap hm1 hm2 hround
  rw [hval]
  have hpos : (0:Rat) ≤ (2:Rat)^(e-52) := le_of_lt (zpow_pos (by norm_num) _)
  calc |(m:Rat) * (2:Rat)^(e-52) - (|r|)| ≤ (2:Rat)^(e-53) := hdist
    _ = (2:Rat)^(e-52) / 2 := by
        rw [show (e-53 : Int) = (e-52) + (-1) from by ring,
            Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
        rw [show ((2:Rat) ^ (-1 : Int)) = 1/2 from by
          show ((2:Rat) ^ (1:Nat))⁻¹ = 1/2
          rw [pow_one, inv_eq_one_div]]
        ring
    _ ≤ Obj.ulpBits (encode false m (e - 52)) / 2 := by linarith

/-! ## Negative-exponent encoding -/

set_option maxRecDepth 40000 in
/-- Bit pattern + exponent field for the negative-exponent normal branch. -/
theorem encode_norm_bits_neg (m n : Nat) (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hn : n + 1 ≤ 1074) :
    encode false m (-((n:Int) + 1)) =
      (if m = p2 53 then (1075 - n) * 2^52 else (1074 - n) * 2^52 + (m - 2^52)) ∧
    F64.expField (encode false m (-((n:Int) + 1)))
      = (if m = p2 53 then 1075 - n else 1074 - n) := by
  have hlog52 : Nat.log2 (p2 52) = 52 := by decide
  by_cases hcar : m = p2 53
  · subst hcar
    have hbits : encode false (p2 53) (-((n:Int) + 1)) = (1075 - n) * 2^52 := by
      unfold encode
      dsimp only
      rw [if_pos rfl]
      dsimp
      rw [hlog52]
      norm_num1
      have h1 : (-(↑n + 1) + 1 + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((-(↑n + 1) + 1 + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (-(↑n + 1) + 1 + 53 - 1 + 1023 : Int) = ↑(1075 - n) := by push_cast; omega
      rw [hef, Int.toNat_natCast]
      simp only [ite_true, ite_false, p2, pow_zero, mul_one, Nat.zero_add,
        Bool.false_eq_true, if_false]
      norm_num
    refine ⟨by rw [if_pos rfl, ← hbits], ?_⟩
    rw [hbits]
    have hexp : F64.expField ((1075 - n) * 2^52) = 1075 - n := by
      unfold F64.expField F64.p2
      rw [show ((1075 - n) * 2^52) / 2^52 = 1075 - n from
        Nat.mul_div_cancel _ (by norm_num : 0 < 2^52)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hexp, if_pos rfl]
  · have hm2' : m < 2^53 := lt_of_le_of_ne hm2 (by intro h; exact hcar h)
    have hlogM : Nat.log2 m = 52 := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor <;> omega
    have hbits : encode false m (-((n:Int) + 1)) = (1074 - n) * 2^52 + (m - 2^52) := by
      unfold encode
      dsimp only
      simp only [hcar, if_false]
      rw [hlogM]
      norm_num1
      have h1 : (-(↑n + 1) + 53 - 1 : Int) ≥ -1022 := by omega
      rw [if_pos h1]
      have h2 : ¬ ((-(↑n + 1) + 53 - 1 + 1023 : Int) ≥ 2047) := by omega
      rw [if_neg h2]
      have hef : (-(↑n + 1) + 53 - 1 + 1023 : Int) = ↑(1074 - n) := by push_cast; omega
      rw [hef, Int.toNat_natCast]
      simp only [ite_true, ite_false, p2, pow_zero, mul_one, Nat.zero_add,
        Bool.false_eq_true, if_false]
    refine ⟨by rw [if_neg hcar, ← hbits], ?_⟩
    rw [hbits, if_neg hcar]
    have hr : m - 2^52 < 2^52 := by omega
    unfold F64.expField F64.p2
    rw [show ((1074 - n) * 2^52 + (m - 2^52)) / 2^52 = 1074 - n from by
      rw [Nat.mul_comm (1074 - n) (2^52), Nat.mul_add_div (by norm_num : 0 < 2^52),
        Nat.div_eq_of_lt hr, Nat.add_zero]]
    exact Nat.mod_eq_of_lt (by omega)

theorem ulpBits_encode_neg (m n : Nat) (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53) (hn : n + 1 ≤ 1074) :
    Obj.ulpBits (encode false m (-((n:Int) + 1)))
      = (2:Rat) ^ (-((n:Int) + 1)) * (if m = p2 53 then 2 else 1) := by
  obtain ⟨hb, hf⟩ := encode_norm_bits_neg m n hm1 hm2 hn
  by_cases hcar : m = p2 53
  · rw [if_pos hcar] at hf
    rw [ulpBits_eq_pow _ (by rw [hf]; omega), hf, if_pos hcar]
    have hc : ((1075 - n : Nat) : Int) = 1075 - (n:Int) := by
      rw [Nat.cast_sub (by omega : n ≤ 1075), Nat.cast_ofNat]
    rw [show ((1075 - n : Nat) : Int) - 1075 = -((n:Int) + 1) + 1 from by rw [hc]; ring,
        Rat.zpow_add (by norm_num : (2:Rat) ≠ 0), Rat.zpow_one]
  · rw [if_neg hcar] at hf
    rw [ulpBits_eq_pow _ (by rw [hf]; omega), hf, if_neg hcar, mul_one]
    have hc : ((1074 - n : Nat) : Int) = 1074 - (n:Int) := by
      rw [Nat.cast_sub (by omega : n ≤ 1074), Nat.cast_ofNat]
    rw [show ((1074 - n : Nat) : Int) - 1075 = -((n:Int) + 1) from by rw [hc]; ring]

/-- Scaled value identity for the negative-exponent (normal) path. -/
theorem scaled_neg_eq (r : Rat) (e : Int) (hlt : e - 52 < 0) :
    ((r.num.natAbs * p2 ((52 - e).toNat) : Nat) : Rat) / (r.den : Rat)
      = |r| / (2:Rat) ^ (e - 52) := by
  have hcast : ((52 - e).toNat : Int) = 52 - e := Int.toNat_of_nonneg (by omega)
  have h2 : ((p2 ((52 - e).toNat) : Nat) : Rat) = (2:Rat) ^ (52 - e) := by
    rw [F64.p2, Nat.cast_pow]
    exact (zpow_natCast 2 ((52 - e).toNat)).symm.trans (by rw [hcast])
  have hmain := ofRat_scaled_neg r (e - 52) hlt
  rw [show (-(e - 52) : Int) = 52 - e from by ring] at hmain
  calc ((r.num.natAbs * p2 ((52 - e).toNat) : Nat) : Rat) / (r.den : Rat)
      = ((r.num.natAbs : Rat) * ((p2 ((52 - e).toNat) : Nat) : Rat)) / (r.den : Rat) := by
        rw [Nat.cast_mul]
    _ = ((r.num.natAbs : Rat) * (2:Rat) ^ (52 - e)) / (r.den : Rat) := by rw [h2]
    _ = |r| / (2:Rat) ^ (e - 52) := hmain

/-- **`ofRat` half-ulp theorem, negative-exponent normal range.** -/
theorem ofRat_rounds_normal_neg (r : Rat) (e : Int) (m : Nat)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hlt : e - 52 < 0) (hnormal : ¬ (e - 52 < -1074)) (hcap : e - 52 ≤ 970)
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53)
    (hround : m = roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den) :
    |Obj.f64Rat (encode false m (e - 52)) - (|r|)| ≤ Obj.ulpBits (encode false m (e - 52)) / 2 := by
  have hd : 0 < r.den := r.den_pos
  have hcast52 : ((52 - e).toNat : Int) = 52 - e := Int.toNat_of_nonneg (by omega)
  -- E = -(n+1)
  have hEpred : e - 52 = -((((52 - e).toNat - 1 : Nat) : Int) + 1) := by omega
  have hnle : ((52 - e).toNat - 1) + 1 ≤ 1074 := by omega
  have hnlt : ((52 - e).toNat - 1) + 1 ≤ 1074 := hnle
  have hval : Obj.f64Rat (encode false m (e - 52)) = (m:Rat) * (2:Rat)^(e - 52) := by
    rw [hEpred]
    exact encode_norm_neg m ((52 - e).toNat - 1) hm1 hm2 hnle
  have hscale := scaled_neg_eq r e hlt
  have hdist := round_dist hd (r := r) (E := e - 52) hscale
  rw [show (roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den)
      = m from hround.symm] at hdist
  have hulp : Obj.ulpBits (encode false m (e - 52)) =
      (2:Rat) ^ (e - 52) * (if m = p2 53 then 2 else 1) := by
    rw [hEpred]
    exact ulpBits_encode_neg m ((52 - e).toNat - 1) hm1 hm2 hnle
  have hgrid : (2:Rat) ^ (e - 52) ≤ Obj.ulpBits (encode false m (e - 52)) := by
    rw [hulp]
    by_cases hc : m = p2 53
    · rw [if_pos hc]
      have hpos : (0:Rat) < (2:Rat)^(e - 52) := zpow_pos (by norm_num) _
      linarith
    · rw [if_neg hc, mul_one]
  rw [hval]
  calc |(m:Rat) * (2:Rat)^(e - 52) - (|r|)| ≤ (2:Rat)^(e - 52) / 2 := hdist
    _ ≤ Obj.ulpBits (encode false m (e - 52)) / 2 := by linarith

/-! ## Sign transfer for `encode` -/

theorem expField_add_sgn (neg : Bool) (x : Nat) :
    F64.expField ((if neg then 2^63 else 0) + x) = F64.expField x := by
  unfold F64.expField F64.p2
  cases neg
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
  · simp only [ite_true]
    have h1 : (2^63 + x) / 2^52 = 2^11 + x / 2^52 := by
      rw [show (2:ℕ)^63 = 2^52 * 2^11 from by norm_num,
          Nat.mul_add_div (by norm_num : 0 < 2^52)]
    rw [h1]
    have h3 : (2^11 + x / 2^52) % 2^11 = x / 2^52 % 2^11 := by
      rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    rw [h3]

theorem infBits_add_sgn (neg : Bool) : infBits neg = (if neg then p2 63 else 0) + infBits false := by
  unfold infBits
  cases neg <;> simp [F64.p2]

set_option maxRecDepth 40000 in
theorem encode_add_sgn (neg : Bool) (m : Nat) (E : Int) :
    encode neg m E = (if neg then p2 63 else 0) + encode false m E := by
  cases neg
  · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
  · show encode true m E = p2 63 + encode false m E
    unfold encode
    simp only [ite_false, if_true, Bool.true_eq_false, Bool.false_eq_true, Nat.zero_add]
    rw [infBits_add_sgn]
    simp only [ite_true, ite_false, Bool.false_eq_true, Nat.zero_add]
    repeat' split
    all_goals simp_all only [ite_true, ite_false, Bool.false_eq_true, Nat.zero_add]
    all_goals omega

/-- `f64Rat` of an encoded pattern is sign-independent. -/
theorem f64Rat_encode_sgn (neg : Bool) (m : Nat) (E : Int) :
    Obj.f64Rat (encode neg m E) = Obj.f64Rat (encode false m E) := by
  rw [encode_add_sgn]
  exact f64Rat_sgn neg _

/-- `ulpBits` of an encoded pattern is sign-independent. -/
theorem ulpBits_encode_sgn (neg : Bool) (m : Nat) (E : Int) :
    Obj.ulpBits (encode neg m E) = Obj.ulpBits (encode false m E) := by
  rw [encode_add_sgn, show (if neg then (p2 63 : Nat) else 0) = (if neg then 2^63 else 0) from by
    cases neg <;> rfl]
  unfold Obj.ulpBits
  rw [expField_add_sgn]

/-! ## Assembled case lemmas for `ofRat` -/

theorem ofRat_rounds_sub (r : Rat) (e : Int) (m : Nat)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hsub : e - 52 < -1074)
    (hm1 : 0 < m) (hm2 : m ≤ 2^52)
    (hround : m = roundRat (r.num.natAbs * p2 1074) r.den) :
    |Obj.f64Rat (encode false m (-1074)) - (|r|)| ≤ Obj.ulpBits (encode false m (-1074)) / 2 := by
  have hd : 0 < r.den := r.den_pos
  have hmain := ofRat_scaled_neg r (-1074) (by norm_num)
  simp only [show (-(-1074):Int) = 1074 from by norm_num] at hmain
  have hscale : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat)
      = |r| / (2:Rat) ^ (-1074 : Int) := by
    rw [Nat.cast_mul, F64.p2, Nat.cast_pow]; push_cast; exact hmain
  have hdist := round_dist (nd1 := r.num.natAbs * p2 1074) (nd2 := r.den) hd
    (r := r) (E := (-1074:Int)) hscale
  rw [show roundRat (r.num.natAbs * p2 1074) r.den = m from hround.symm] at hdist
  have hm53 : m ≤ 2^53 := by omega
  have hne53 : (m:Nat) ≠ p2 53 := by
    have : (p2 53:Nat) = 2^53 := rfl
    omega
  by_cases hc : m = 2^52
  · have hval0 := encode_norm_neg m 1073 (by omega) hm53 (by norm_num)
    have hulp0 := ulpBits_encode_neg m 1073 (by omega) hm53 (by norm_num)
    have hval : Obj.f64Rat (encode false m (-1074)) = (m:Rat) * (2:Rat)^(-1074:Int) := hval0
    have hulp : Obj.ulpBits (encode false m (-1074))
        = (2:Rat)^(-1074:Int) * (if m = p2 53 then 2 else 1) := hulp0
    rw [hval, hulp, if_neg hne53, mul_one]
    exact hdist
  · have hm2' : m < 2^52 := lt_of_le_of_ne hm2 hc
    rw [encode_sub m hm1 hm2',
        show encode false m (-1074) = m from encode_sub_bits m hm1 hm2',
        ulpBits_sub m hm2']
    exact hdist

theorem ofRat_case_sub (r : Rat) (e : Int) (m : Nat) (neg : Bool)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hsub : e - 52 < -1074)
    (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1))
    (hm0 : m ≠ 0) (hround : m = roundRat (r.num.natAbs * p2 1074) r.den) :
    |Obj.f64Rat (encode neg m (-1074)) - (|r|)| ≤ Obj.ulpBits (encode neg m (-1074)) / 2 := by
  have hd : 0 < r.den := r.den_pos
  have hmain := ofRat_scaled_neg r (-1074) (by norm_num)
  simp only [show (-(-1074):Int) = 1074 from by norm_num] at hmain
  have hxeq : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat)
      = |r| / (2:Rat)^(-1074:Int) := by
    rw [Nat.cast_mul, F64.p2, Nat.cast_pow]; push_cast; exact hmain
  have hX : (0:Rat) < (2:Rat)^(-1074:Int) := zpow_pos (by norm_num) _
  have hxlt : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat) < (2:Rat)^(52:Int) := by
    rw [hxeq, div_lt_iff₀ hX]
    calc |r| < (2:Rat)^(e+1) := hhi
      _ ≤ (2:Rat)^(-1022:Int) := by
          apply zpow_le_zpow_right₀ (by norm_num : (1:Rat) ≤ 2); omega
      _ = (2:Rat)^(52:Int) * (2:Rat)^(-1074:Int) := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num
  have hm52 : m ≤ 2^52 := by
    have hspec := roundRat_spec_abs (r.num.natAbs * p2 1074) r.den hd
    rw [show roundRat (r.num.natAbs * p2 1074) r.den = m from hround.symm] at hspec
    have hu := abs_le.mp hspec |>.2
    have hx' : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat) < ((2^52:Nat):Rat) := by
      rw [show (2:Rat)^(52:Int) = ((2^52:Nat):Rat) from Nat.cast_pow 2 52] at hxlt; exact hxlt
    have h1 : (m:Rat) < ((2^52:Nat):Rat) + 1/2 := by linarith
    have h2 : m < 2^52 + 1 := by
      have : (m:Rat) < ((2^52 + 1 : Nat) : Rat) := by push_cast; linarith
      exact_mod_cast this
    omega
  rw [f64Rat_encode_sgn, ulpBits_encode_sgn]
  exact ofRat_rounds_sub r e m hne he hsub (Nat.pos_of_ne_zero hm0) hm52 hround

theorem ofRat_case_norm_pos (r : Rat) (e : Int) (m : Nat) (neg : Bool)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hE0 : 0 ≤ e - 52) (hEcap : e - 52 ≤ 970)
    (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1))
    (hround : m = roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat))) :
    |Obj.f64Rat (encode neg m (e - 52)) - (|r|)|
      ≤ Obj.ulpBits (encode neg m (e - 52)) / 2 := by
  have hd : 0 < r.den := r.den_pos
  have hd2 : 0 < r.den * p2 ((e - 52).toNat) := Nat.mul_pos hd (F64.p2_pos _)
  have hnat : ((e - 52).toNat : Int) = e - 52 := Int.toNat_of_nonneg hE0
  have hscale : ((r.num.natAbs : Rat)) / ((r.den * p2 ((e - 52).toNat) : Nat) : Rat)
      = |r| / (2:Rat) ^ (e - 52) := by
    rw [Nat.cast_mul]
    have h2 : ((p2 ((e - 52).toNat) : Nat) : Rat) = (2:Rat) ^ (e - 52) := by
      rw [F64.p2, Nat.cast_pow]
      exact (zpow_natCast 2 ((e - 52).toNat)).symm.trans (by rw [hnat])
    calc ((r.num.natAbs : Rat)) / ((r.den : Rat) * ((p2 ((e - 52).toNat) : Nat) : Rat))
        = ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat) ^ (e - 52)) := by rw [h2]
      _ = |r| / (2:Rat) ^ (e - 52) := ofRat_scaled_pos r (e - 52) hE0
  have hlo52 : (2:Rat) ^ (52:Int) ≤ |r| / (2:Rat) ^ (e - 52) := by
    rw [le_div_iff₀ (zpow_pos (by norm_num) _)]
    calc (2:Rat)^(52:Int) * (2:Rat)^(e-52) = (2:Rat)^e := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
      _ ≤ |r| := hlo
  have hhi53 : |r| / (2:Rat) ^ (e - 52) < (2:Rat) ^ (53:Int) := by
    rw [div_lt_iff₀ (zpow_pos (by norm_num) _)]
    calc |r| < (2:Rat)^(e+1) := hhi
      _ = (2:Rat)^(53:Int) * (2:Rat)^(e-52) := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
  have hlo' : (2:Rat)^(52:Int) ≤ ((r.num.natAbs : Rat)) / ((r.den * p2 ((e-52).toNat) : Nat) : Rat) := by
    rw [hscale]; exact hlo52
  have hhi' : ((r.num.natAbs : Rat)) / ((r.den * p2 ((e-52).toNat) : Nat) : Rat) < (2:Rat)^(53:Int) := by
    rw [hscale]; exact hhi53
  obtain ⟨hm1, hm2⟩ := roundRat_m_bounds _ _ hd2 hlo' hhi'
  subst hround
  rw [f64Rat_encode_sgn, ulpBits_encode_sgn]
  exact ofRat_rounds_normal_pos r e _ hne he hE0 hEcap hlo hhi hm1 hm2 rfl

theorem ofRat_case_norm_neg (r : Rat) (e : Int) (m : Nat) (neg : Bool)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hlt : e - 52 < 0) (hnormal : ¬ (e - 52 < -1074)) (hcap : e - 52 ≤ 970)
    (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1))
    (hround : m = roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den) :
    |Obj.f64Rat (encode neg m (e - 52)) - (|r|)|
      ≤ Obj.ulpBits (encode neg m (e - 52)) / 2 := by
  have hd : 0 < r.den := r.den_pos
  have hnat : ((52 - e).toNat : Int) = 52 - e := Int.toNat_of_nonneg (by omega)
  have hscale : ((r.num.natAbs * p2 ((52 - e).toNat) : Nat) : Rat) / (r.den : Rat)
      = |r| / (2:Rat) ^ (e - 52) := scaled_neg_eq r e hlt
  have hX : (0:Rat) < (2:Rat)^(e-52) := zpow_pos (by norm_num) _
  have hlo' : (2:Rat)^(52:Int) ≤ ((r.num.natAbs * p2 ((52-e).toNat) : Nat) : Rat) / (r.den : Rat) := by
    rw [hscale, le_div_iff₀ hX]
    calc (2:Rat)^(52:Int) * (2:Rat)^(e-52) = (2:Rat)^e := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
      _ ≤ |r| := hlo
  have hhi' : ((r.num.natAbs * p2 ((52-e).toNat) : Nat) : Rat) / (r.den : Rat) < (2:Rat)^(53:Int) := by
    rw [hscale, div_lt_iff₀ hX]
    calc |r| < (2:Rat)^(e+1) := hhi
      _ = (2:Rat)^(53:Int) * (2:Rat)^(e-52) := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
  obtain ⟨hm1, hm2⟩ := roundRat_m_bounds _ _ hd hlo' hhi'
  subst hround
  rw [f64Rat_encode_sgn, ulpBits_encode_sgn]
  exact ofRat_rounds_normal_neg r e _ hne he hlt hnormal hcap hm1 hm2 rfl

/-! ## Overflow range (`E = 971`) -/

theorem sgn63 (neg : Bool) : (if neg then (p2 63 : Nat) else 0) = (if neg then 2^63 else 0) := by
  cases neg <;> rfl

theorem expField_infBits (neg : Bool) : F64.expField (infBits neg) = 2047 := by
  rw [infBits_add_sgn, sgn63, expField_add_sgn]
  unfold infBits F64.expField F64.p2
  norm_num

theorem f64Rat_infBits (neg : Bool) : Obj.f64Rat (infBits neg) = (2:Rat)^(1024:Int) := by
  rw [infBits_add_sgn, sgn63, f64Rat_sgn]
  unfold infBits
  simp only [Bool.false_eq_true, ite_false, Nat.zero_add, F64.p2]
  have hp : Obj.f64Rat (2047 * 2^52 + 0) = ((2^52 + 0 : Nat) : Rat) * ((2:Rat) ^ ((2047:Int) - 1075)) :=
    f64Rat_normal_pattern 2047 0 (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.add_zero] at hp
  rw [hp, show (2047:Int) - 1075 = (972:Int) from by norm_num]
  push_cast
  rw [show (4503599627370496:Rat) = (2:Rat)^(52:Int) from by norm_num,
      show (2:Rat)^(52:Int) * (2:Rat)^(972:Int) = (2:Rat)^(1024:Int) from by
        rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num]

theorem ulpBits_infBits (neg : Bool) : Obj.ulpBits (infBits neg) = (2:Rat)^(972:Int) := by
  have hne : F64.expField (infBits neg) ≠ 0 := by rw [expField_infBits]; norm_num
  rw [ulpBits_eq_pow _ hne, expField_infBits]
  norm_num

theorem expField_pattern (ef r : Nat) (he2 : ef < 2048) (hr : r < 2^52) :
    F64.expField (ef * 2^52 + r) = ef := by
  unfold F64.expField F64.p2
  rw [show ef * 2^52 + r = r + ef * 2^52 from by omega,
      Nat.add_mul_div_right r ef (by norm_num : 0 < 2^52),
      Nat.div_eq_of_lt hr, Nat.zero_add]
  exact Nat.mod_eq_of_lt he2

theorem ulpBits_encode_971 (m : Nat) (hm1 : 2^52 ≤ m) (hm2 : m < 2^53) :
    Obj.ulpBits (encode false m (971:Int)) = (2:Rat)^(971:Int) := by
  have hne : ¬ (m = p2 53) := by
    intro h; exact (by omega : ¬ (m = 2^53)) (by rw [h]; rfl)
  have hlogM : Nat.log2 m = 52 := by
    rw [Nat.log2_eq_iff (by omega)]; constructor <;> omega
  have hbits : encode false m (971:Int) = 2046 * 2^52 + (m - 2^52) := by
    unfold encode
    dsimp only
    simp only [hne, if_false]
    rw [hlogM]
    norm_num1
    simp only [ite_true, ite_false, p2, pow_zero, mul_one, Nat.zero_add, Bool.false_eq_true]
    norm_num
  rw [hbits]
  have hr : m - 2^52 < 2^52 := by omega
  have hef : F64.expField (2046 * 2^52 + (m - 2^52)) = 2046 :=
    expField_pattern 2046 (m - 2^52) (by norm_num) hr
  have hne2 : F64.expField (2046 * 2^52 + (m - 2^52)) ≠ 0 := by rw [hef]; norm_num
  rw [ulpBits_eq_pow _ hne2, hef]
  norm_num

theorem ofRat_case_ovf (r : Rat) (e : Int) (m : Nat) (neg : Bool)
    (hne : r.num ≠ 0) (he : floorLog2 r.num.natAbs r.den = e)
    (hE : e - 52 = 971)
    (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1))
    (hm1 : 2^52 ≤ m) (hm2 : m ≤ 2^53)
    (hround : m = roundRat (r.num.natAbs) (r.den * p2 971)) :
    |Obj.f64Rat (encode neg m (e - 52)) - (|r|)| ≤ Obj.ulpBits (encode neg m (e - 52)) / 2 := by
  rw [hE]
  have hd : 0 < r.den := r.den_pos
  have hd2 : 0 < r.den * p2 971 := Nat.mul_pos hd (F64.p2_pos _)
  have hscale : ((r.num.natAbs : Rat)) / ((r.den * p2 971 : Nat) : Rat)
      = |r| / (2:Rat) ^ (971:Int) := by
    rw [Nat.cast_mul]
    have h2 : ((p2 971 : Nat) : Rat) = (2:Rat) ^ (971:Int) := by
      rw [F64.p2, Nat.cast_pow]; exact (zpow_natCast 2 971).symm
    calc ((r.num.natAbs : Rat)) / ((r.den : Rat) * ((p2 971 : Nat) : Rat))
        = ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat) ^ (971:Int)) := by rw [h2]
      _ = |r| / (2:Rat) ^ (971:Int) := ofRat_scaled_pos r 971 (by norm_num)
  have hdist := round_dist (nd1 := r.num.natAbs) (nd2 := r.den * p2 971) hd2
    (r := r) (E := (971:Int)) hscale
  rw [show roundRat (r.num.natAbs) (r.den * p2 971) = m from hround.symm] at hdist
  rw [f64Rat_encode_sgn, ulpBits_encode_sgn]
  by_cases hc : m = 2^53
  · subst hc
    rw [show encode false (2^53:Nat) (971:Int) = infBits false from encode_inf_carry 971 (by norm_num),
        f64Rat_infBits, ulpBits_infBits]
    have hL : ((2^53 : Nat) : Rat) * (2:Rat)^(971:Int) = (2:Rat)^(1024:Int) := by
      push_cast
      rw [show (9007199254740992:Rat) = (2:Rat)^(53:Int) from by norm_num,
          ← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
      norm_num
    rw [hL] at hdist
    have hR : (2:Rat)^(972:Int) / 2 = (2:Rat)^(971:Int) := by
      rw [div_eq_mul_inv, show ((2:Rat)^(972:Int)) = (2:Rat)^(971:Int) * 2 from by
        rw [show (972:Int) = 971 + 1 from by norm_num,
            Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; norm_num]
      ring
    rw [hR]
    refine le_trans hdist ?_
    have hpos : (0:Rat) < (2:Rat)^(971:Int) := zpow_pos (by norm_num) _
    rw [div_le_iff₀ (by norm_num : (0:Rat) < 2)]
    exact le_mul_of_one_le_right (le_of_lt hpos) (by norm_num : (1:Rat) ≤ 2)
  · have hm2' : m < 2^53 := lt_of_le_of_ne hm2 hc
    rw [encode_norm_971 m hm1 hm2', ulpBits_encode_971 m hm1 hm2']
    exact hdist

/-! ## Top-level `ofRat` correctness (`ofRat_rounds`) -/

theorem ulpBits_zeroBits (neg : Bool) : Obj.ulpBits (zeroBits neg) = (2:Rat)^(-1074:Int) := by
  show (if F64.expField (zeroBits neg) = 0 then (2:Rat)^(-1074:Int)
        else (2:Rat)^((F64.expField (zeroBits neg) : Int) - 1075)) = (2:Rat)^(-1074:Int)
  have h0 : F64.expField (zeroBits neg) = 0 := by
    unfold zeroBits F64.expField F64.p2
    cases neg <;> simp
  rw [h0, if_pos rfl]

theorem ofRat_rounds_zero (r : Rat) (hne : r.num ≠ 0)
    (hround0 : roundRat (r.num.natAbs * p2 1074) r.den = 0) :
    |Obj.f64Rat (zeroBits (r.num < 0)) - (|r|)| ≤ Obj.ulpBits (zeroBits (r.num < 0)) / 2 := by
  rw [f64Rat_zeroBits, ulpBits_zeroBits]
  have hd : 0 < r.den := r.den_pos
  have hmain := ofRat_scaled_neg r (-1074) (by norm_num)
  simp only [show (-(-1074):Int) = 1074 from by norm_num] at hmain
  have hscale : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat)
      = |r| / (2:Rat)^(-1074:Int) := by
    rw [Nat.cast_mul, F64.p2, Nat.cast_pow]; push_cast; exact hmain
  have hspec := roundRat_spec_abs (r.num.natAbs * p2 1074) r.den hd
  rw [hround0] at hspec
  have hxle : ((r.num.natAbs * p2 1074 : Nat) : Rat) / (r.den : Rat) ≤ (1:Rat)/2 := by
    have h1 := (abs_le.mp hspec).1
    linarith
  have hX : (0:Rat) < (2:Rat)^(-1074:Int) := zpow_pos (by norm_num : (0:Rat) < 2) (-1074)
  have hrdiv : |r| / (2:Rat)^(-1074:Int) ≤ (1:Rat)/2 := by rw [← hscale]; exact hxle
  have hrle : |r| ≤ (2:Rat)^(-1074:Int) / 2 := by
    rw [div_le_iff₀ hX] at hrdiv
    calc |r| ≤ (1/2) * (2:Rat)^(-1074:Int) := hrdiv
      _ = (2:Rat)^(-1074:Int) / 2 := by ring
  rw [show |(0:Rat) - (|r|)| = |r| from by rw [zero_sub, abs_neg, abs_abs]]
  exact hrle

theorem roundRat_bounds_pos (r : Rat) (e : Int) (hne : r.num ≠ 0)
    (hE0 : 0 ≤ e - 52) (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1)) :
    2^52 ≤ roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat)) ∧
    roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat)) ≤ 2^53 := by
  have hd : 0 < r.den := r.den_pos
  have hd2 : 0 < r.den * p2 ((e - 52).toNat) := Nat.mul_pos hd (F64.p2_pos _)
  have hnat : ((e - 52).toNat : Int) = e - 52 := Int.toNat_of_nonneg hE0
  have hscale : ((r.num.natAbs : Rat)) / ((r.den * p2 ((e - 52).toNat) : Nat) : Rat)
      = |r| / (2:Rat) ^ (e - 52) := by
    rw [Nat.cast_mul]
    have h2 : ((p2 ((e - 52).toNat) : Nat) : Rat) = (2:Rat) ^ (e - 52) := by
      rw [F64.p2, Nat.cast_pow]
      exact (zpow_natCast 2 ((e - 52).toNat)).symm.trans (by rw [hnat])
    calc ((r.num.natAbs : Rat)) / ((r.den : Rat) * ((p2 ((e - 52).toNat) : Nat) : Rat))
        = ((r.num.natAbs : Rat)) / ((r.den : Rat) * (2:Rat) ^ (e - 52)) := by rw [h2]
      _ = |r| / (2:Rat) ^ (e - 52) := ofRat_scaled_pos r (e - 52) hE0
  have hlo52 : (2:Rat) ^ (52:Int) ≤ |r| / (2:Rat) ^ (e - 52) := by
    rw [le_div_iff₀ (zpow_pos (by norm_num) _)]
    calc (2:Rat)^(52:Int) * (2:Rat)^(e-52) = (2:Rat)^e := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
      _ ≤ |r| := hlo
  have hhi53 : |r| / (2:Rat) ^ (e - 52) < (2:Rat) ^ (53:Int) := by
    rw [div_lt_iff₀ (zpow_pos (by norm_num) _)]
    calc |r| < (2:Rat)^(e+1) := hhi
      _ = (2:Rat)^(53:Int) * (2:Rat)^(e-52) := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
  have hlo' : (2:Rat)^(52:Int) ≤ ((r.num.natAbs : Rat)) / ((r.den * p2 ((e-52).toNat) : Nat) : Rat) := by
    rw [hscale]; exact hlo52
  have hhi' : ((r.num.natAbs : Rat)) / ((r.den * p2 ((e-52).toNat) : Nat) : Rat) < (2:Rat)^(53:Int) := by
    rw [hscale]; exact hhi53
  exact roundRat_m_bounds _ _ hd2 hlo' hhi'

theorem roundRat_bounds_neg (r : Rat) (e : Int) (hne : r.num ≠ 0)
    (hlt : e - 52 < 0) (hlo : (2:Rat)^e ≤ |r|) (hhi : |r| < (2:Rat)^(e+1)) :
    2^52 ≤ roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den ∧
    roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den ≤ 2^53 := by
  have hd : 0 < r.den := r.den_pos
  have hscale : ((r.num.natAbs * p2 ((52 - e).toNat) : Nat) : Rat) / (r.den : Rat)
      = |r| / (2:Rat) ^ (e - 52) := scaled_neg_eq r e hlt
  have hX : (0:Rat) < (2:Rat)^(e-52) := zpow_pos (by norm_num) _
  have hlo' : (2:Rat)^(52:Int) ≤ ((r.num.natAbs * p2 ((52-e).toNat) : Nat) : Rat) / (r.den : Rat) := by
    rw [hscale, le_div_iff₀ hX]
    calc (2:Rat)^(52:Int) * (2:Rat)^(e-52) = (2:Rat)^e := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
      _ ≤ |r| := hlo
  have hhi' : ((r.num.natAbs * p2 ((52-e).toNat) : Nat) : Rat) / (r.den : Rat) < (2:Rat)^(53:Int) := by
    rw [hscale, div_lt_iff₀ hX]
    calc |r| < (2:Rat)^(e+1) := hhi
      _ = (2:Rat)^(53:Int) * (2:Rat)^(e-52) := by
          rw [← Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]; congr 1; ring
  exact roundRat_m_bounds _ _ hd hlo' hhi'

/-- `floorLog2` spec from the ratio bounds directly (no `p`/`q` size limits),
    so it applies to decimal denominators beyond `2^1100`. -/
theorem floorLog2_spec' (p q : Nat) (hq : 0 < q)
    (hlo : (2:Rat)^(-1100:Int) ≤ (p:Rat)/q) (hhi : (p:Rat)/q < (2:Rat)^(1100:Int)) :
    ((2:Rat)^(floorLog2 p q) ≤ (p:Rat)/q) ∧ ((p:Rat)/q < (2:Rat)^(floorLog2 p q + 1)) := by
  unfold floorLog2
  have hw : (1100 : Int) - (-1100 : Int) ≤ ((2:Nat)^12 : Int) := by norm_num
  have hres := search_spec p q hq 12 (-1100) 1100 (by omega) hw hlo hhi
  exact ⟨hres.2.2.1, hres.2.2.2⟩

/-- **`ofRat` is correctly rounded (all finite ranges).**  The decoded value
    `f64Rat (ofRat r)` is within half an ulp of `|r|`, where the ulp is that of
    the result pattern.  Range hypotheses: the scaled ratio `p/q = |r|` lies in
    `[2^-1100, 2^1100)` (so `floorLog2`'s fixed bracket contains the answer)
    and `|r| < 2^1024` (the `E = 971` binade is still handled).  These cover
    decimal denominators up to ~`10^340`. -/
theorem ofRat_rounds (r : Rat) (hp : 0 < r.num.natAbs)
    (hlo1100 : (2:Rat)^(-1100:Int) ≤ (r.num.natAbs:Rat)/r.den)
    (hhi1100 : (r.num.natAbs:Rat)/r.den < (2:Rat)^(1100:Int))
    (hfin : |r| < (2:Rat)^(1024:Int)) :
    |Obj.f64Rat (ofRat r) - (|r|)| ≤ Obj.ulpBits (ofRat r) / 2 := by
  have hq : 0 < r.den := r.den_pos
  have hne : r.num ≠ 0 := by intro h; rw [h] at hp; simp at hp
  obtain ⟨hlo0, hhi0⟩ := floorLog2_spec' r.num.natAbs r.den hq hlo1100 hhi1100
  set e : Int := floorLog2 r.num.natAbs r.den with he
  have hlo : (2:Rat)^e ≤ |r| := by rw [← ofRat_mag r]; exact hlo0
  have hhi : |r| < (2:Rat)^(e+1) := by rw [← ofRat_mag r]; exact hhi0
  have hecap : e - 52 ≤ 971 := by
    have h2e : (2:Rat)^e < (2:Rat)^(1024:Int) := lt_of_le_of_lt hlo hfin
    have hlt : e < 1024 := by
      rwa [zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)] at h2e
    omega
  by_cases hsub : e - 52 < -1074
  · by_cases hm0 : roundRat (r.num.natAbs * p2 1074) r.den = 0
    · have hof : ofRat r = zeroBits (r.num < 0) := by
        rw [ofRat_unfold r hne]; dsimp only; rw [← he]
        rw [ofRat_nd_sub r e hne hsub he.symm]
        rw [if_pos hm0]
      rw [hof]; exact ofRat_rounds_zero r hne hm0
    · have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs * p2 1074) r.den) (-1074) := by
        rw [ofRat_unfold r hne]; dsimp only; rw [← he]
        rw [ofRat_nd_sub r e hne hsub he.symm]
        rw [if_neg hm0]
        rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = (-1074:Int) from if_pos hsub]
      rw [hof]
      exact ofRat_case_sub r e _ (r.num < 0) hne he.symm hsub hlo hhi hm0 rfl
  · have hnotsub : ¬ (e - 52 < -1074) := hsub
    by_cases hovf : e - 52 = 971
    · have hE0 : (0:Int) ≤ e - 52 := by omega
      have hm0 : ¬ (roundRat (r.num.natAbs) (r.den * p2 971) = 0) := by
        have hb := (roundRat_bounds_pos r e hne hE0 hlo hhi).1
        rw [show ((e-52).toNat) = 971 from by omega] at hb
        omega
      have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs) (r.den * p2 971)) (e - 52) := by
        rw [ofRat_unfold r hne]; dsimp only; rw [← he]
        rw [ofRat_nd_pos r e hne hE0 he.symm]
        rw [show ((e - 52).toNat : Nat) = 971 from by omega]
        rw [if_neg hm0]
        rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = e - 52 from if_neg hnotsub]
      rw [hof]
      obtain ⟨hm1, hm2⟩ := roundRat_bounds_pos r e hne hE0 hlo hhi
      rw [show ((e-52).toNat) = 971 from by omega] at hm1 hm2
      exact ofRat_case_ovf r e _ (r.num < 0) hne he.symm hovf hlo hhi hm1 hm2 rfl
    · by_cases hE0 : 0 ≤ e - 52
      · have hEcap : e - 52 ≤ 970 := by omega
        have hm0 : ¬ (roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat)) = 0) := by
          have hb := (roundRat_bounds_pos r e hne hE0 hlo hhi).1; omega
        have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs) (r.den * p2 ((e - 52).toNat))) (e - 52) := by
          rw [ofRat_unfold r hne]; dsimp only; rw [← he]
          rw [ofRat_nd_pos r e hne hE0 he.symm]
          rw [if_neg hm0]
          rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = e - 52 from if_neg hnotsub]
        rw [hof]
        exact ofRat_case_norm_pos r e _ (r.num < 0) hne he.symm hE0 hEcap hlo hhi rfl
      · have hlt : e - 52 < 0 := by omega
        have hcap : e - 52 ≤ 970 := by omega
        have hm0 : ¬ (roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den = 0) := by
          have hb := (roundRat_bounds_neg r e hne hlt hlo hhi).1; omega
        have hof : ofRat r = encode (r.num < 0) (roundRat (r.num.natAbs * p2 ((52 - e).toNat)) r.den) (e - 52) := by
          rw [ofRat_unfold r hne]; dsimp only; rw [← he]
          rw [ofRat_nd_neg r e hne hlt hnotsub he.symm]
          rw [if_neg hm0]
          rw [show (if e - 52 < -1074 then (-1074:Int) else e - 52) = e - 52 from if_neg hnotsub]
        rw [hof]
        exact ofRat_case_norm_neg r e _ (r.num < 0) hne he.symm hlt hnotsub hcap hlo hhi rfl

/-! ## Distinct-value separation (for `parse_round_trip`) -/

theorem pow_two_div (m : Rat) (k : Nat) : m / (2:Rat)^k = m * (2:Rat)^(-(k:Int)) := by
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]

theorem f64Rat_eq (b : Nat) :
    Obj.f64Rat b = ((Obj.f64Parts b).1 : Rat) * (2:Rat)^((Obj.f64Parts b).2) := by
  unfold Obj.f64Rat
  dsimp only
  by_cases h : (Obj.f64Parts b).2 ≥ 0
  · rw [if_pos h]; congr 1; rw [← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [if_neg h, pow_two_div]; congr 1; rw [Int.toNat_of_nonneg (by omega)]; ring

theorem ulpBits_eq (b : Nat) : Obj.ulpBits b = (2:Rat)^((Obj.f64Parts b).2) := by
  unfold Obj.ulpBits Obj.f64Parts F64.expField F64.p2 ratPow2
  dsimp only
  by_cases h : (b / 2^52) % 2^11 = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem zpow_two_inj {a b : Int} (h : (2:Rat)^a = (2:Rat)^b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)).mpr hlt
    rw [h] at this; exact lt_irrefl _ this
  · exact heq
  · exfalso
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)).mpr hgt
    rw [h] at this; exact lt_irrefl _ this

theorem f64Rat_sep (p q : Nat) (hne : Obj.f64Rat p ≠ Obj.f64Rat q)
    (hu : Obj.ulpBits p = Obj.ulpBits q) :
    Obj.ulpBits p ≤ |Obj.f64Rat p - Obj.f64Rat q| := by
  have hE : (Obj.f64Parts p).2 = (Obj.f64Parts q).2 := by
    have h := hu; rw [ulpBits_eq, ulpBits_eq] at h; exact zpow_two_inj h
  have hnat : (Obj.f64Parts p).1 ≠ (Obj.f64Parts q).1 := by
    intro h; apply hne; rw [f64Rat_eq, f64Rat_eq, hE, h]
  have hge1 : (1:Rat) ≤ |((Obj.f64Parts p).1 : Rat) - ((Obj.f64Parts q).1 : Rat)| := by
    rcases lt_or_gt_of_ne hnat with h | h
    · have h1 : (Obj.f64Parts p).1 + 1 ≤ (Obj.f64Parts q).1 := by omega
      have h2 : ((Obj.f64Parts p).1 : Rat) + 1 ≤ ((Obj.f64Parts q).1 : Rat) := by exact_mod_cast h1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have h1 : (Obj.f64Parts q).1 + 1 ≤ (Obj.f64Parts p).1 := by omega
      have h2 : ((Obj.f64Parts q).1 : Rat) + 1 ≤ ((Obj.f64Parts p).1 : Rat) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith)]; linarith
  have h2E : (0:Rat) < (2:Rat)^((Obj.f64Parts q).2) := zpow_pos (by norm_num) _
  have hdiff : |((Obj.f64Parts p).1 : Rat) * (2:Rat)^((Obj.f64Parts q).2)
        - ((Obj.f64Parts q).1 : Rat) * (2:Rat)^((Obj.f64Parts q).2)|
      = |((Obj.f64Parts p).1 : Rat) - ((Obj.f64Parts q).1 : Rat)| * (2:Rat)^((Obj.f64Parts q).2) := by
    rw [← sub_mul, abs_mul, abs_of_pos h2E]
  rw [f64Rat_eq, f64Rat_eq, hE, ulpBits_eq, hE, hdiff]
  calc (2:Rat)^((Obj.f64Parts q).2)
      = 1 * (2:Rat)^((Obj.f64Parts q).2) := by ring
    _ ≤ |((Obj.f64Parts p).1 : Rat) - ((Obj.f64Parts q).1 : Rat)| * (2:Rat)^((Obj.f64Parts q).2) :=
        mul_le_mul_of_nonneg_right hge1 (le_of_lt h2E)

/-! ## Formatter → parser round trip (`parse_round_trip`) -/

/-- **Parse round-trip (formatter decimal → `ofRat` → original double).**
    If `d` is the 17-significant-digit decimal of the binary64 value `bits`
    (`fmtRealModelSpec`), then re-parsing it with `ofRat` recovers `bits`.
    Composes `fmtRealModel_rounds` (the decimal is strictly within half an ulp
    of `f64Rat bits`) with `ofRat_rounds` (the reader is within half an ulp)
    and the distinct-value separation `f64Rat_sep`.

    `hulp` asserts the reader's result lands in the same binade as `bits`
    (same ulp); `hlo1100`/`hhi1100`/`hfin` are the `ofRat_rounds` domain bounds
    on `d.value` (its scaled ratio in `[2^-1100, 2^1100)` and `|d.value| < 2^1024`). -/
theorem parse_round_trip (bits : Nat) (d : Obj.DecLit)
    (hspec : Obj.fmtRealModelSpec bits d)
    (hne0 : d.value ≠ 0)
    (hlo1100 : (2:Rat)^(-1100:Int) ≤ (d.value.num.natAbs:Rat)/d.value.den)
    (hhi1100 : (d.value.num.natAbs:Rat)/d.value.den < (2:Rat)^(1100:Int))
    (hfin : |d.value| < (2:Rat)^(1024:Int))
    (hulp : Obj.ulpBits (ofRat d.value) = Obj.ulpBits bits) :
    Obj.f64Rat (ofRat d.value) = Obj.f64Rat bits := by
  have hfmt := Obj.fmtRealModel_rounds bits d hspec
  unfold Obj.RoundsToStrict at hfmt
  obtain ⟨k10, hdec, hdig, hlt, hval⟩ := hspec
  have hw0 : (0:Rat) ≤ d.value := by
    rw [hval]; exact mul_nonneg (by positivity) (le_of_lt (Obj.ratPow10_pos _))
  have hpos : 0 < d.value.num.natAbs := by
    have : d.value.num ≠ 0 := Rat.num_ne_zero.mpr hne0
    omega
  have hread := ofRat_rounds d.value hpos hlo1100 hhi1100 hfin
  rw [abs_of_nonneg hw0] at hread
  by_contra hne
  have hsep := f64Rat_sep (ofRat d.value) bits hne hulp
  rw [hulp] at hsep
  have hlt2 : |Obj.f64Rat (ofRat d.value) - Obj.f64Rat bits| < Obj.ulpBits bits := by
    have h1 : |Obj.f64Rat (ofRat d.value) - d.value| ≤ Obj.ulpBits bits / 2 := by
      rw [← hulp]; exact hread
    have htri : |Obj.f64Rat (ofRat d.value) - Obj.f64Rat bits|
        ≤ |Obj.f64Rat (ofRat d.value) - d.value| + |d.value - Obj.f64Rat bits| := by
      have heq : Obj.f64Rat (ofRat d.value) - Obj.f64Rat bits
          = (Obj.f64Rat (ofRat d.value) - d.value) + (d.value - Obj.f64Rat bits) := by ring
      calc |Obj.f64Rat (ofRat d.value) - Obj.f64Rat bits|
          = |(Obj.f64Rat (ofRat d.value) - d.value) + (d.value - Obj.f64Rat bits)| := by rw [heq]
        _ ≤ _ := abs_add_le _ _
    linarith [hfmt]
  linarith [hsep, hlt2]

/-! ## Kernel validation examples

Concrete, kernel-checked instances: `ofRat` gives the expected bit patterns,
and `ofRat_rounds`'s half-ulp statement holds (the theorem applied). -/

example : F64.ofRat (3/2) = 0x3FF8000000000000 := by decide +kernel
example : Obj.f64Rat (F64.ofRat (3/2)) = 3/2 := by decide +kernel
example : F64.ofRat (1/3) = 0x3FD5555555555555 := by decide +kernel
example : F64.ofRat (2/3) = 0x3FE5555555555555 := by decide +kernel
example : F64.ofRat (1/10) = 0x3FB999999999999A := by decide +kernel

/-- `ofRat_rounds` instantiated at `r = 3/2` (kernel accepts the applied
    theorem against the concrete bounds). -/
example : |Obj.f64Rat (ofRat (3/2)) - (|(3/2 : Rat)|)| ≤ Obj.ulpBits (ofRat (3/2)) / 2 :=
  ofRat_rounds (3/2) (by norm_num)
    (by rw [show ((3/2:Rat).num.natAbs:Rat) = 3 by norm_num, show ((3/2:Rat).den:Rat) = 2 by norm_num]
        calc (2:Rat)^(-1100:Int) ≤ (2:Rat)^(-1:Int) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ = 1/2 := by norm_num
          _ ≤ 3/2 := by norm_num)
    (by rw [show ((3/2:Rat).num.natAbs:Rat) = 3 by norm_num, show ((3/2:Rat).den:Rat) = 2 by norm_num]
        calc (3:Rat)/2 = (3/2:Rat) := by norm_num
          _ < (2:Rat)^(1:Int) := by norm_num
          _ ≤ (2:Rat)^(1100:Int) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (by calc |(3/2:Rat)| = 3/2 := by norm_num
          _ < (2:Rat)^(1:Int) := by norm_num
          _ ≤ (2:Rat)^(1024:Int) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- More `ofRat` vectors, independently computed with CPython `float()`
    (sign, subnormal, tie-to-even, min-normal). -/
example : F64.ofRat (-(1/3)) = 0xBFD5555555555555 := by decide +kernel
example : F64.ofRat (1/(2:Rat)^1074) = 0x0000000000000001 := by decide +kernel
example : F64.ofRat (3/(2:Rat)^1075) = 0x0000000000000002 := by decide +kernel
example : F64.ofRat (1/(2:Rat)^1075) = 0x0000000000000000 := by decide +kernel
example : F64.ofRat (5/(2:Rat)^1074) = 0x0000000000000005 := by decide +kernel
example : F64.ofRat ((2^52+1)/(2:Rat)^52) = 0x3FF0000000000001 := by decide +kernel
example : F64.ofRat ((2^53+1)/(2:Rat)^53) = 0x3FF0000000000000 := by decide +kernel
example : F64.ofRat (1/(2:Rat)^1022) = 0x0010000000000000 := by decide +kernel

/-- Two unequal naturals, cast to `Rat`, are at least `1` apart in absolute
    value (their difference is a nonzero integer). -/
theorem nat_cast_abs_sub (a b : Nat) (h : a ≠ b) : (1:Rat) ≤ |(a:Rat) - (b:Rat)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hsub : (b - a : Nat) ≥ 1 := by omega
    have hb : (b:Rat) = (a:Rat) + ((b - a : Nat) : Rat) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [abs_sub_comm, hb, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact_mod_cast hsub
  · have hsub : (a - b : Nat) ≥ 1 := by omega
    have ha : (a:Rat) = (b:Rat) + ((a - b : Nat) : Rat) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (le_of_lt hgt)]
    rw [ha, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    exact_mod_cast hsub

/-- **General separation**: distinct binary64 values with `ulpBits y ≤ ulpBits x`
    are at least `ulpBits y` apart (their difference is a nonzero integer
    multiple of the finer grid step `2^Ey`).  This strengthens `f64Rat_sep`
    (which only handles equal ulps). -/
theorem f64Rat_sep_le (y x : Nat) (hulp : Obj.ulpBits y ≤ Obj.ulpBits x)
    (hne : Obj.f64Rat y ≠ Obj.f64Rat x) :
    Obj.ulpBits y ≤ |Obj.f64Rat y - Obj.f64Rat x| := by
  have hEyEx : (Obj.f64Parts y).2 ≤ (Obj.f64Parts x).2 := by
    by_contra h; push_neg at h
    have hlt : (2:Rat)^((Obj.f64Parts x).2) < (2:Rat)^((Obj.f64Parts y).2) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1:Rat) < 2)).mpr h
    rw [← ulpBits_eq, ← ulpBits_eq] at hlt; linarith
  set Ey := (Obj.f64Parts y).2 with hEy
  set Ex := (Obj.f64Parts x).2 with hEx
  set EK : Int := Ex - Ey with hEK
  have hEK0 : 0 ≤ EK := by omega
  set K : Nat := EK.toNat with hKdef
  have hKc : ((K:Int)) = EK := Int.toNat_of_nonneg hEK0
  set My := (Obj.f64Parts y).1 with hMy
  set Mx := (Obj.f64Parts x).1 with hMx
  have h2Ey : (0:Rat) < (2:Rat)^Ey := zpow_pos (by norm_num) _
  have hsplit : (2:Rat)^Ex = (2:Rat)^Ey * ((2^K : Nat) : Rat) := by
    rw [show Ex = Ey + EK from by omega, Rat.zpow_add (by norm_num : (2:Rat) ≠ 0)]
    congr 1
    rw [← hKc, zpow_natCast]; push_cast; ring
  have hrew : (Mx:Rat) * ((2:Rat)^Ey * ((2^K:Nat):Rat)) = ((Mx * 2^K : Nat):Rat) * (2:Rat)^Ey := by
    push_cast; ring
  have hcoefne : My ≠ Mx * 2^K := by
    intro h
    apply hne
    rw [f64Rat_eq, f64Rat_eq, ← hEy, ← hEx, ← hMy, ← hMx, hsplit, hrew, h]
  have hfac : |Obj.f64Rat y - Obj.f64Rat x|
      = |((My:Rat) - ((Mx * 2^K : Nat):Rat))| * (2:Rat)^Ey := by
    rw [f64Rat_eq, f64Rat_eq, ← hEy, ← hEx, ← hMy, ← hMx, hsplit, hrew]
    rw [show (My:Rat) * (2:Rat)^Ey - ((Mx * 2^K : Nat):Rat) * (2:Rat)^Ey
          = ((My:Rat) - ((Mx * 2^K : Nat):Rat)) * (2:Rat)^Ey from by ring]
    rw [abs_mul, abs_of_pos h2Ey]
  rw [hfac, ulpBits_eq, ← hEy]
  calc (2:Rat)^Ey = 1 * (2:Rat)^Ey := by ring
    _ ≤ |((My:Rat) - ((Mx * 2^K : Nat):Rat))| * (2:Rat)^Ey :=
        mul_le_mul_of_nonneg_right (nat_cast_abs_sub My (Mx * 2^K) hcoefne) (le_of_lt h2Ey)

/-- Round trip on representable patterns: decode with `f64Rat`, re-encode with
    `ofRat`, recover the same bits (incl. subnormal, min-normal, max-finite). -/
example : F64.ofRat (Obj.f64Rat 0x3FF0000000000000) = 0x3FF0000000000000 := by decide +kernel
example : F64.ofRat (Obj.f64Rat 0x4000000000000000) = 0x4000000000000000 := by decide +kernel
example : F64.ofRat (Obj.f64Rat 0x0010000000000000) = 0x0010000000000000 := by decide +kernel
example : F64.ofRat (Obj.f64Rat 0x0000000000000005) = 0x0000000000000005 := by decide +kernel
example : F64.ofRat (Obj.f64Rat 0x3FD5555555555555) = 0x3FD5555555555555 := by decide +kernel
example : F64.ofRat (Obj.f64Rat 0x7FEFFFFFFFFFFFFF) = 0x7FEFFFFFFFFFFFFF := by decide +kernel
