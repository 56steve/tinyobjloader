import Obj.C.Proofs.ObjFmtRealBridge
namespace Obj.C.Proofs
open Obj.C Obj

theorem rdQ_carry (q : Nat) (h : ¬ q < 10 ^ 17) (he : q = 10 ^ 17) :
    rdQ q = 10 ^ 16 := by
  unfold rdQ
  rw [if_neg h, he]
  norm_num

/-- `fmtQ1` is within half a grid step `10^(16−K)` of the value. -/
theorem fmtQ1_half (bits : Nat) (K : Int) (hfin : (bits / 2 ^ 52) % 2048 ≠ 2047) :
    |(fmtQ1 bits K : Rat) - (Obj.f64Rat bits) * Obj.ratPow10 (16 - K)| ≤ 1 / 2 := by
  have hd : 0 < rdDS (dpOf bits).e K := by have := rdDS_pos (dpOf bits).e K; omega
  have hhalf := roundHalfUp_half (rdNS (dpOf bits).m (dpOf bits).e K) (rdDS (dpOf bits).e K) hd
  have hratio := rd_ratio (dpOf bits).m (dpOf bits).e K
  rw [hratio] at hhalf
  have hparts := dpOf_eq_f64Parts bits hfin
  have hv : Obj.f64Rat bits = ((dpOf bits).m : Rat) * Obj.ratPow2 ((dpOf bits).e) := by
    rw [f64Rat_eq, ← hparts.1, ← hparts.2]; rfl
  simpa [fmtQ1, hv] using hhalf

/-- The emitted literal is within half a `10^(K−16)` step of the value, in both
    the normal and the rounding-carry case. -/
theorem fmtLit_dist (bits : Nat) (K : Int) (hfin : (bits / 2 ^ 52) % 2048 ≠ 2047)
    (hlo : 0 ≤ cmpPow10Spec (dpOf bits).m (dpOf bits).e K)
    (hhi : cmpPow10Spec (dpOf bits).m (dpOf bits).e (K + 1) < 0) :
    |(fmtLit bits K).value - Obj.f64Rat bits|
      ≤ (1 / 2) * Obj.ratPow10 (K - 16) := by
  let Q1 : Rat := (fmtQ1 bits K : Rat)
  let v : Rat := Obj.f64Rat bits
  let g : Rat := Obj.ratPow10 (K - 16)
  have hg : 0 < g := Obj.ratPow10_pos _
  have h16 : Obj.ratPow10 (16 - K) = g⁻¹ := by
    have : (16 - K : Int) = -(K - 16) := by ring
    rw [this, Obj.ratPow10_neg]
  have hQ1 := fmtQ1_half bits K hfin
  change |Q1 - v * Obj.ratPow10 (16 - K)| ≤ 1 / 2 at hQ1
  rw [h16] at hQ1
  have hvmul : |(Q1 - v * g⁻¹) * g| = |Q1 * g - v| := by congr 1; field_simp
  have hd : |Q1 * g - v| ≤ (1 / 2) * g := by
    rw [← hvmul, abs_mul, abs_of_pos hg]
    exact mul_le_mul_of_nonneg_right hQ1 (le_of_lt hg)
  have hwin := rd_window (dpOf bits).m (dpOf bits).e K hlo hhi
  have hq := rd_q1_window (rdNS (dpOf bits).m (dpOf bits).e K) (rdDS (dpOf bits).e K)
    (rdDS_pos _ _) hwin.1 hwin.2
  by_cases hltq : fmtQ1 bits K < 10 ^ 17
  · have hltq' : fmtQ1 bits K < 100000000000000000 := by simpa using hltq
    have hval : (fmtLit bits K).value = Q1 * g := by
      rw [show (fmtLit bits K).value = ((rdQ (fmtQ1 bits K) : Nat) : Rat)
          * Obj.ratPow10 (rdE K (fmtQ1 bits K)) from decLit_value_rat _ _]
      have hq1 : rdQ (fmtQ1 bits K) = fmtQ1 bits K := by simp [rdQ, hltq']
      have he1 : rdE K (fmtQ1 bits K) = K - 16 := by simp [rdE, hltq']
      rw [hq1, he1]
    rw [hval]; exact hd
  · have hle : fmtQ1 bits K ≤ 10 ^ 17 := hq.2
    have hQ1eq : fmtQ1 bits K = 10 ^ 17 := Nat.le_antisymm hle (Nat.le_of_not_lt hltq)
    have hval : (fmtLit bits K).value = Q1 * g := by
      rw [show (fmtLit bits K).value = ((rdQ (fmtQ1 bits K) : Nat) : Rat)
          * Obj.ratPow10 (rdE K (fmtQ1 bits K)) from decLit_value_rat _ _]
      have hq1 : rdQ (fmtQ1 bits K) = 10 ^ 16 := rdQ_carry _ hltq hQ1eq
      have he1 : rdE K (fmtQ1 bits K) = K - 15 := by simp [rdE, hQ1eq]
      rw [hq1, he1]
      have hcarry := ratPow10_carry K
      have h1 : ((10 ^ 16 : Nat) : Rat) = (10 : Rat) ^ (16 : Nat) := by norm_num [Nat.cast_pow]
      have h2 : Q1 = (10 : Rat) ^ (17 : Nat) := by
        change (fmtQ1 bits K : Rat) = _
        rw [hQ1eq]; norm_num [Nat.cast_pow]
      rw [h1, h2]
      exact hcarry
    rw [hval]; exact hd

/-- **`fmtOut` rounds correctly.**  With the decimal exponent `K` supplied by
    `tobj_dec_exp` (`hlo`/`hhi`), the emitted literal is strictly within half an
    ulp of the value — including the rounding-carry branch, where the literal
    denotes `10^(K+1)` and `fmtRealModelSpec` is not applicable. -/
theorem fmtOut_rounds (bits : Nat) (K : Int)
    (hfin : (bits / 2 ^ 52) % 2048 ≠ 2047)
    (hlo : 0 ≤ cmpPow10Spec (dpOf bits).m (dpOf bits).e K)
    (hhi : cmpPow10Spec (dpOf bits).m (dpOf bits).e (K + 1) < 0) :
    Obj.RoundsToStrict (Obj.f64Rat bits) (Obj.ulpBits bits) (fmtLit bits K) :=
  roundsToStrict_of_half_grid bits (fmtLit bits K) K
    (decExpOf_of_cmp bits K hfin hlo hhi)
    (fmtLit_dist bits K hfin hlo hhi)

theorem dpOf_exp_ne (bits : Nat) (hn : (dpOf bits).nan = 0) (hi : (dpOf bits).inf = 0) :
    (bits / 2 ^ 52) % 2048 ≠ 2047 := by
  intro h
  unfold dpOf at hn hi
  rw [if_pos h] at hn hi
  split at hn <;> simp_all

/-- **`tobj_fmt_real_bits` emits a correctly-rounded literal.**  The C-side
    refinement (`tobj_fmt_real_bits_rep`, snprintf contract) plus the strict
    half-ulp bound for the emitted 17-digit literal.  This is the `RoundsToStrict`
    bridge; `fmtRealModelSpec` is deliberately not claimed, since the carry
    branch emits `10^(K+1)` rather than a `10^K`-scaled literal. -/
theorem tobj_fmt_real_bits_rounds (mm : Mem) (bufv : Val) (cap : Nat) (blk0 : Block) (bits : Nat)
    (hbits : bits < 18446744073709551616) (hcap : cap < 18446744073709551616)
    (hbuf : bufv = .null ∨ ∃ bb, bufv = .ptr bb 0 ∧ bb < 4294967295 ∧ cap ≤ blk0.length ∧
      mm bb = some blk0 ∧ ¬ FmtStatic bb)
    (hbn : ∀ b, 1002 ≤ b ∧ b ≤ 1014 → ∃ blk, mm b = some blk ∧ 260 ≤ blk.length)
    (h03 : ∃ blk, mm 1103 = some blk ∧ 24 ≤ blk.length) (h04 : ∃ blk, mm 1104 = some blk ∧ 32 ≤ blk.length)
    (h05 : ∃ blk, mm 1105 = some blk ∧ 260 ≤ blk.length) (h06 : ∃ blk, mm 1106 = some blk ∧ 4 ≤ blk.length)
    (h07 : ∃ blk, mm 1107 = some blk ∧ 4 ≤ blk.length) (h4 : ∃ blk, mm 10004 = some blk ∧ 19 ≤ blk.length)
    (h20 : ∃ blk, mm 10020 = some blk ∧ 8 ≤ blk.length) :
    ∃ s' K, ExS Gen.prog ⟨frameLocals Gen.tobj_fmt_real_bits.params [bufv, .int ⟨64, false⟩ cap,
        .int ⟨64, false⟩ bits], mm, false⟩ Gen.tobj_fmt_real_bits.body
        (.ret (some (.int ⟨64, false⟩ (fmtOut bits K).length))) s' ∧
      W2 s'.mem 1103 bufv cap blk0 (fmtOut bits K) ∧
      ((dpOf bits).nan = 0 → (dpOf bits).inf = 0 → (dpOf bits).z = 0 →
        Obj.RoundsToStrict (Obj.f64Rat bits) (Obj.ulpBits bits) (fmtLit bits K)) := by
  obtain ⟨s', K, hEx, hW, hcond, -⟩ :=
    tobj_fmt_real_bits_rep mm bufv cap blk0 bits hbits hcap hbuf hbn h03 h04 h05 h06 h07 h4 h20
  refine ⟨s', K, hEx, hW, ?_⟩
  intro hn hi hz
  obtain ⟨hlo, hhi, -, -⟩ := hcond hn hi hz
  exact fmtOut_rounds bits K (dpOf_exp_ne bits hn hi) hlo hhi

end Obj.C.Proofs
