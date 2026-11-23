import Obj.Core.Num
/-!
# Verified core: float helpers

`tobj_core_pow10`, `tobj_core_bitlen`, `tobj_core_pow10_big` refine bit-exact
models (IEEE operations are the semantics' `F64.*Bits`).
-/
namespace Obj.Core
open Obj.C

/-- Bit patterns of `1.0`, `10.0`, `0.0`, `1e308`. -/
def F_ONE : Nat := 4607182418800017408
def F_TEN : Nat := 4621819117588971520
def F_BIG : Nat := 9214871658872686752


/-- `tobj_core_pow10` model: `1.0` multiplied `k` times by `10.0`. -/
def pow10M (k : Nat) : Nat := foldUp (fun _ => true) (fun a _ => F64.mulBits a F_TEN) 0 k F_ONE

theorem pow10_body (k : Nat) (hk : k < 2 ^ 64) :
    ∀ x a s f, 0 ≤ x → x ≤ k → s.locals 0 = some (.int u64 k) → True →
      s.locals 2 = some (.int u64 x) → s.locals 1 = some (.f64 a) → 10 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_pow10_loop0) =
      if x < k ∧ (fun _ => true) x = true then
        .ok (.normal, { s with
          locals := (s.locals.upd 1 (.f64 (F64.mulBits a F_TEN))).upd 2 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro x a s f _ hx h0 _ h2 h1 hf
  obtain ⟨f, rfl⟩ : ∃ j, f = j + 10 := ⟨f - 10, by omega⟩
  by_cases hlt : x < k
  · mc_simp [loopBody, Gen.tobj_core_pow10_loop0, h0, h1, h2, hlt, F_TEN]
  · mc_simp [loopBody, Gen.tobj_core_pow10_loop0, h0, h1, h2, hlt]

/-- **`tobj_core_pow10` refines `pow10M`.** -/
theorem pow10_run (k : Nat) (m : Mem) (ro : Bool) (hk : k < 2 ^ 64) :
    ∃ l, ∀ n, k + 30 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.int u64 k], m, ro⟩ Gen.tobj_core_pow10.body =
      .ok (.ret (some (.f64 (pow10M k))), ⟨l, m, ro⟩) := by
  let s0 : State := ⟨frameLocals [0] [.int u64 k], m, ro⟩
  let s1 : State := { s0 with locals := (s0.locals.upd 1 (.f64 F_ONE)).upd 2 (.int u64 0) }
  have hl := loop_up_acc (p := Gen.prog) (body := loopBody Gen.tobj_core_pow10_loop0)
    (i := 2) (j := 1) (by decide) (fun _ => true) (fun a _ => F64.mulBits a F_TEN) (fun a => .f64 a)
    0 k 10 (fun s => s.locals 0 = some (.int u64 k)) (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun x a s f h1 h2 h3 h4 h5 h6 h7 => pow10_body k hk x a s f h1 h2 h3 h4 h5 h6 h7)
    (fun x a s h => by simp [Locals.upd, h]) 0 F_ONE s1 (Nat.le_refl _) (Nat.zero_le _)
    (by simp [-Obj.C.frameLocals_apply, s1, s0, mc]) trivial (by simp [s1, mc])
    (by simp [-Obj.C.frameLocals_apply, s1, s0, mc])
  refine ⟨(((s0.locals.upd 1 (.f64 F_ONE)).upd 2 (.int u64 0)).upd 1
    (.f64 (foldUp (fun _ => true) (fun a _ => F64.mulBits a F_TEN) 0 k F_ONE))).upd 2
    (.int u64 (upTo (fun _ => true) 0 k)), fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
  have hl' := hl (n + 9) (by omega)
  rw [show Stmt.loop (loopBody Gen.tobj_core_pow10_loop0) Stmt.skip = Gen.tobj_core_pow10_loop0
    from rfl] at hl'
  simp only [s1, s0, F_ONE] at hl'
  show execStmt Gen.prog (n + 12) s0 (.seq (.set 1 _) (.seq (.set 2 _) (.seq Gen.tobj_core_pow10_loop0 _))) = _
  mc_simp [s0, hl', pow10M, F_ONE]

/-- `tobj_core_bitlen` model: 1 + index of the highest set bit (0 for 0). -/
def bitlenM (mm : Nat) : Nat := downTo (fun y => decide ((mm / 2 ^ y) &&& 1 = 0)) 64 0

theorem bitlen_body (mm : Nat) (hmm : mm < 2 ^ 64) :
    ∀ x s f, 0 ≤ x → x ≤ 64 → s.locals 0 = some (.int u64 mm) → s.locals 1 = some (.int u64 x) →
      12 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_bitlen_loop0) =
      if 0 < x ∧ decide ((mm / 2 ^ (x - 1)) &&& 1 = 0) = true then
        .ok (.normal, { s with locals := s.locals.upd 1 (.int u64 (x - 1)) })
      else .ok (.brk, s) := by
  intro x s f _ hx h0 h1 hf
  obtain ⟨f, rfl⟩ : ∃ j, f = j + 12 := ⟨f - 12, by omega⟩
  by_cases hlt : 0 < x
  · have h1x : 1 ≤ x := hlt
    mc_simp [loopBody, Gen.tobj_core_bitlen_loop0, h0, h1, hlt, h1x]
  · have hx0 : x = 0 := by omega
    subst hx0
    mc_simp [loopBody, Gen.tobj_core_bitlen_loop0, h0, h1]

/-- **`tobj_core_bitlen` refines `bitlenM`.** -/
theorem bitlen_run (mm : Nat) (m : Mem) (ro : Bool) (hmm : mm < 2 ^ 64) :
    ∃ l, ∀ n, 100 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.int u64 mm], m, ro⟩ Gen.tobj_core_bitlen.body =
      .ok (.ret (some (.int u64 (bitlenM mm))), ⟨l, m, ro⟩) := by
  let s0 : State := ⟨frameLocals [0] [.int u64 mm], m, ro⟩
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int u64 64) }
  have hl := loop_down (p := Gen.prog) (body := loopBody Gen.tobj_core_bitlen_loop0) (i := 1)
    (fun y => decide ((mm / 2 ^ y) &&& 1 = 0)) 0 64 12 (fun s => s.locals 0 = some (.int u64 mm))
    (fun x s f h1 h2 h3 h4 h5 => bitlen_body mm hmm x s f h1 h2 h3 h4 h5)
    (fun x s h => by simp [Locals.upd, h]) 64 s1 (Nat.zero_le _) (Nat.le_refl _)
    (by simp [-Obj.C.frameLocals_apply, s1, s0, mc]) (by simp [s1, mc])
  refine ⟨s1.locals.upd 1 (.int u64 (downTo (fun y => decide ((mm / 2 ^ y) &&& 1 = 0)) 64 0)),
    fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 90 := ⟨n - 90, by omega⟩
  have hl' := hl (n + 88) (by omega)
  rw [show Stmt.loop (loopBody Gen.tobj_core_bitlen_loop0) Stmt.skip = Gen.tobj_core_bitlen_loop0
    from rfl] at hl'
  simp only [s1, s0] at hl'
  show execStmt Gen.prog (n + 90) s0 (.seq (.set 1 _) (.seq Gen.tobj_core_bitlen_loop0 _)) = _
  mc_simp [s0, s1, hl', bitlenM]

/-- Stop test of the slow path: `scale == 0.0 || scale > 1e308`. -/
def p10stop (sc : Nat) : Bool :=
  (!(f64IsNaN sc || f64IsNaN 0) && decide (f64Key sc = f64Key 0)) ||
    (!(f64IsNaN sc || f64IsNaN F_BIG) && decide (f64Key sc > f64Key F_BIG))

/-- `tobj_core_pow10_big` model (binary powering with early stop). -/
def p10bigGo (e sc ba : Nat) : Nat :=
  if h : e = 0 then sc else
    let sc' := if e &&& 1 ≠ 0 then F64.mulBits sc ba else sc
    if p10stop sc' then sc' else p10bigGo (e / 2) sc' (F64.mulBits ba ba)
termination_by e
decreasing_by omega

def pow10bigM (e : Nat) : Nat := p10bigGo e F_ONE F_TEN

theorem p10bigGo_eq (e sc ba : Nat) : p10bigGo e sc ba =
    if e = 0 then sc else
      let sc' := if e &&& 1 ≠ 0 then F64.mulBits sc ba else sc
      if p10stop sc' then sc' else p10bigGo (e / 2) sc' (F64.mulBits ba ba) := by
  rw [p10bigGo]; simp

theorem pow10_big_body (e sc ba : Nat) (s : State) (f : Nat) (he : e < 2 ^ 64)
    (h0 : s.locals 0 = some (.int u64 e)) (h1 : s.locals 1 = some (.f64 sc))
    (h2 : s.locals 2 = some (.f64 ba)) (hf : 15 ≤ f) :
    execStmt Gen.prog f s (loopBody Gen.tobj_core_pow10_big_loop0) =
      if e = 0 then .ok (.brk, s) else
        let sc' := if e &&& 1 ≠ 0 then F64.mulBits sc ba else sc
        .ok ((if p10stop sc' then .brk else .normal),
          { s with locals := (((s.locals.upd 1 (.f64 sc')).upd 2 (.f64 (F64.mulBits ba ba))).upd 0
            (.int u64 (e / 2))) }) := by
  obtain ⟨f, rfl⟩ : ∃ j, f = j + 15 := ⟨f - 15, by omega⟩
  by_cases hz : e = 0
  · subst hz
    mc_simp [loopBody, Gen.tobj_core_pow10_big_loop0, h0, h1, h2]
  · by_cases hb : e &&& 1 = 0
    · have hu : s.locals.upd 1 (.f64 sc) = s.locals := upd_self _ _ _ h1
      mc_simp [loopBody, Gen.tobj_core_pow10_big_loop0, h0, h1, h2, hz, hb, p10stop, F_BIG, hu]
    · have hb' : e % 2 = 1 := by have := Nat.and_one_is_mod e; omega
      mc_simp [loopBody, Gen.tobj_core_pow10_big_loop0, h0, h1, h2, hz, hb, hb', p10stop, F_BIG]

theorem pow10_big_loop : ∀ e sc ba (s : State), e < 2 ^ 64 →
    s.locals 0 = some (.int u64 e) → s.locals 1 = some (.f64 sc) → s.locals 2 = some (.f64 ba) →
    ∃ l, l 1 = some (.f64 (p10bigGo e sc ba)) ∧ ∀ n, e + 30 ≤ n →
      execStmt Gen.prog n s Gen.tobj_core_pow10_big_loop0 = .ok (.normal, { s with locals := l }) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro sc ba s he h0 h1 h2
    have hloop : Gen.tobj_core_pow10_big_loop0 = .loop (loopBody Gen.tobj_core_pow10_big_loop0) .skip := rfl
    by_cases hz : e = 0
    · subst hz
      refine ⟨s.locals, by rw [p10bigGo_eq]; simpa using h1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hb := pow10_big_body 0 sc ba s n he h0 h1 h2 (by omega)
      simp only [ite_true] at hb
      rw [hloop]; exact exec_loop_brk hb
    · let sc' := if e &&& 1 ≠ 0 then F64.mulBits sc ba else sc
      let L' := ((s.locals.upd 1 (.f64 sc')).upd 2 (.f64 (F64.mulBits ba ba))).upd 0 (.int u64 (e / 2))
      have hbody : ∀ n, 15 ≤ n → execStmt Gen.prog n s (loopBody Gen.tobj_core_pow10_big_loop0) =
          .ok ((if p10stop sc' then .brk else .normal), { s with locals := L' }) := by
        intro n hn; rw [pow10_big_body e sc ba s n he h0 h1 h2 hn, if_neg hz]
      have hgo : p10bigGo e sc ba = if p10stop sc' then sc' else p10bigGo (e / 2) sc' (F64.mulBits ba ba) := by
        rw [p10bigGo_eq, if_neg hz]
      by_cases hst : p10stop sc' = true
      · refine ⟨L', by rw [hgo, if_pos hst]; simp [L', Locals.upd], fun n hn => ?_⟩
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
        have hb := hbody n (by omega)
        rw [if_pos hst] at hb
        rw [hloop]; exact exec_loop_brk hb
      · obtain ⟨l, hl1, hl⟩ := ih (e / 2) (by omega) sc' (F64.mulBits ba ba) { s with locals := L' }
          (by omega) (by simp [L', Locals.upd]) (by simp [L', Locals.upd]) (by simp [L', Locals.upd])
        refine ⟨l, by rw [hgo, if_neg hst]; exact hl1, fun n hn => ?_⟩
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
        have hb := hbody (n + 1) (by omega)
        rw [if_neg hst] at hb
        rw [hloop]
        refine exec_loop_next hb (Or.inl rfl) ex_skip ?_
        rw [← hloop]
        exact hl (n + 1) (by omega)

/-- **`tobj_core_pow10_big` refines `pow10bigM`.** -/
theorem pow10_big_run (e : Nat) (m : Mem) (ro : Bool) (he : e < 2 ^ 64) :
    ∃ l, ∀ n, e + 40 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.int u64 e], m, ro⟩ Gen.tobj_core_pow10_big.body =
      .ok (.ret (some (.f64 (pow10bigM e))), ⟨l, m, ro⟩) := by
  let s0 : State := ⟨frameLocals [0] [.int u64 e], m, ro⟩
  let s1 : State := { s0 with locals := (s0.locals.upd 1 (.f64 F_ONE)).upd 2 (.f64 F_TEN) }
  obtain ⟨l, hl1, hl⟩ := pow10_big_loop e F_ONE F_TEN s1 he
    (by simp [-Obj.C.frameLocals_apply, s1, s0, mc]) (by simp [s1, mc]) (by simp [s1, mc])
  refine ⟨l, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 10 := ⟨n - 10, by omega⟩
  have hl' := hl (n + 7) (by omega)
  simp only [s1, s0, F_ONE, F_TEN] at hl'
  show execStmt Gen.prog (n + 10) s0 (.seq (.set 1 _) (.seq (.set 2 _) (.seq Gen.tobj_core_pow10_big_loop0 _))) = _
  mc_simp [s0, hl', hl1, pow10bigM]


/-- `tobj_core_scale_pow10` model: `mant * 10^(±mag)` (legacy algorithm). -/
def scaleM (mant mag : Nat) (neg : Bool) : Nat :=
  if mag = 0 then mant else
  if mag ≤ 22 then (if neg then F64.divBits mant (pow10M mag) else F64.mulBits mant (pow10M mag))
  else (if neg then F64.divBits mant (pow10bigM mag) else F64.mulBits mant (pow10bigM mag))

/-- **`tobj_core_scale_pow10` refines `scaleM`.** -/
theorem scale_pow10_run (mant mag : Nat) (neg : Bool) (m : Mem) (ro : Bool) (hmag : mag < 2 ^ 63) :
    ∃ l, ∀ n, mag + 100 ≤ n →
      execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2] [.f64 mant, .int u64 mag, .int ⟨8, false⟩ (if neg then 1 else 0)], m, ro⟩
        Gen.tobj_core_scale_pow10.body =
      .ok (.ret (some (.f64 (scaleM mant mag neg))), ⟨l, m, ro⟩) := by
  obtain ⟨l1, hp1⟩ := pow10_run mag m ro (by omega)
  obtain ⟨l2, hp2⟩ := pow10_big_run mag m ro (by omega)
  by_cases h0 : mag = 0
  · subst h0
    apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
    mc_simp [Gen.tobj_core_scale_pow10, scaleM]
    rfl
  · by_cases h22 : mag ≤ 22
    · cases neg
      · apply Exists.intro; intro n hn
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
        mc_simp [Gen.tobj_core_scale_pow10, scaleM, h0, h22, hp1]
        rfl
      · apply Exists.intro; intro n hn
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
        mc_simp [Gen.tobj_core_scale_pow10, scaleM, h0, h22, hp1]
        rfl
    · cases neg
      · apply Exists.intro; intro n hn
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
        mc_simp [Gen.tobj_core_scale_pow10, scaleM, h0, h22, hp2]
        rfl
      · apply Exists.intro; intro n hn
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
        mc_simp [Gen.tobj_core_scale_pow10, scaleM, h0, h22, hp2]
        rfl

/-- `tobj_core_round_shift` model: `mm >> d`, round to nearest, ties to even. -/
def roundShiftM (mm d : Nat) : Nat :=
  if mm &&& (2 ^ d - 1) > 2 ^ (d - 1) ∨
      (mm &&& (2 ^ d - 1) = 2 ^ (d - 1) ∧ (mm / 2 ^ d) &&& 1 ≠ 0)
  then mm / 2 ^ d + 1 else mm / 2 ^ d

theorem pow2_mod64 (d : Nat) (hd : d < 64) : 2 ^ d % 18446744073709551616 = 2 ^ d := by
  have : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hd
  exact Nat.mod_eq_of_lt (by simpa using this)

theorem pow2_pos' (d : Nat) : 1 ≤ 2 ^ d := Nat.one_le_two_pow

/-- **`tobj_core_round_shift` refines `roundShiftM`.** -/
theorem round_shift_run (mm d : Nat) (m : Mem) (ro : Bool) (hmm : mm < 2 ^ 64) (hd : 1 ≤ d)
    (hd2 : d < 64) :
    ∃ l, ∀ n, 50 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1] [.int u64 mm, .int u64 d], m, ro⟩
        Gen.tobj_core_round_shift.body =
      .ok (.ret (some (.int u64 (roundShiftM mm d))), ⟨l, m, ro⟩) := by
  have h1 := pow2_mod64 d hd2
  have h2 := pow2_mod64 (d - 1) (by omega)
  have h3 := pow2_pos' d
  have hq : mm / 2 ^ d < 2 ^ 63 := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
    exact Nat.div_lt_of_lt_mul (by omega)
  by_cases hc : mm &&& (2 ^ d - 1) > 2 ^ (d - 1) ∨
      (mm &&& (2 ^ d - 1) = 2 ^ (d - 1) ∧ (mm / 2 ^ d) &&& 1 ≠ 0)
  · apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
    have hr : roundShiftM mm d = mm / 2 ^ d + 1 := by simp only [roundShiftM]; rw [if_pos hc]
    rw [hr]
    mc_simp [Gen.tobj_core_round_shift, hd, h1, h2, h3]
    repeat' split
    all_goals first | rfl | (exfalso; simp_all <;> omega)
  · apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
    have hr : roundShiftM mm d = mm / 2 ^ d := by simp only [roundShiftM]; rw [if_neg hc]
    rw [hr]
    mc_simp [Gen.tobj_core_round_shift, hd, h1, h2, h3]
    repeat' split
    all_goals first | rfl | (exfalso; simp_all <;> omega)

theorem bitlenM_le (mm : Nat) : bitlenM mm ≤ 64 := downTo_le _ _ _

theorem bitlenM_pos (mm : Nat) (hmm : mm < 2 ^ 64) (h0 : mm ≠ 0) : 1 ≤ bitlenM mm := by
  rcases Nat.eq_zero_or_pos (bitlenM mm) with hz | hz
  · exfalso
    have hall := downTo_all (fun y => decide ((mm / 2 ^ y) &&& 1 = 0)) 64 0
    apply h0
    apply Nat.eq_of_testBit_eq
    intro y
    simp only [Nat.zero_testBit]
    by_cases hy : y < 64
    · have := hall y (by unfold bitlenM at hz; omega) hy
      simp only [decide_eq_true_eq, Nat.and_one_is_mod] at this
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, this]
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmm (Nat.pow_le_pow_right (by decide) (by omega)))
  · exact hz

/-- `tobj_core_f64_bits` model (rounded mantissa `q`, exponent from `bitlenM`). -/
def f64Q (mm : Nat) : Nat :=
  if bitlenM mm - 1 ≤ 52 then mm * 2 ^ (52 - (bitlenM mm - 1)) % 18446744073709551616
  else roundShiftM mm (bitlenM mm - 1 - 52)
def f64BitsM (mm : Nat) : Nat :=
  if mm = 0 then 0 else
  if f64Q mm = 9007199254740992 then
    (bitlenM mm + 1023) * 4503599627370496 ||| f64Q mm / 2 &&& 4503599627370495
  else (bitlenM mm - 1 + 1023) * 4503599627370496 ||| f64Q mm &&& 4503599627370495

theorem roundShiftM_lt (mm d : Nat) (hmm : mm < 2 ^ 64) (hd : 1 ≤ d) : roundShiftM mm d < 2 ^ 63 + 1 := by
  have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have h64 : (2 : Nat) ^ 64 = 2 * 2 ^ 63 := by decide
  have hq : mm / 2 ^ d < 2 ^ 63 := Nat.div_lt_of_lt_mul (by omega)
  unfold roundShiftM; split <;> omega

set_option maxHeartbeats 2000000 in
/-- **`tobj_core_f64_bits` refines `f64BitsM`.** -/
theorem f64_bits_run (mm : Nat) (m : Mem) (ro : Bool) (hmm : mm < 2 ^ 64) :
    ∃ l, ∀ n, 300 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.int u64 mm], m, ro⟩ Gen.tobj_core_f64_bits.body =
      .ok (.ret (some (.int u64 (f64BitsM mm))), ⟨l, m, ro⟩) := by
  obtain ⟨lb, hbl⟩ := bitlen_run mm m true hmm
  by_cases h0 : mm = 0
  · subst h0
    apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
    mc_simp [Gen.tobj_core_f64_bits, f64BitsM]
    rfl
  have hp := bitlenM_pos mm hmm h0
  have hl := bitlenM_le mm
  by_cases hle : bitlenM mm - 1 ≤ 52
  · have hq : f64Q mm = mm * 2 ^ (52 - (bitlenM mm - 1)) % 18446744073709551616 := by
      simp [f64Q, hle]
    by_cases h53 : mm * 2 ^ (52 - (bitlenM mm - 1)) % 18446744073709551616 = 9007199254740992
    · apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
      mc_simp [Gen.tobj_core_f64_bits, hbl, h0, hle, hp, f64BitsM, hq, h53]
      rfl
    · apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
      mc_simp [Gen.tobj_core_f64_bits, hbl, h0, hle, hp, f64BitsM, hq, h53]
      rfl
  · obtain ⟨lr, hrs⟩ := round_shift_run mm (bitlenM mm - 1 - 52) m ro hmm (by omega) (by omega)
    have hq : f64Q mm = roundShiftM mm (bitlenM mm - 1 - 52) := by simp [f64Q, hle]
    have hqlt := roundShiftM_lt mm (bitlenM mm - 1 - 52) hmm (by omega)
    have hge : 52 ≤ bitlenM mm - 1 := by omega
    by_cases h53 : roundShiftM mm (bitlenM mm - 1 - 52) = 9007199254740992
    · apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 100 := ⟨n - 100, by omega⟩
      mc_simp [Gen.tobj_core_f64_bits, hbl, hrs, h0, hle, hge, hp, f64BitsM, hq, h53]
      rfl
    · apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 100 := ⟨n - 100, by omega⟩
      mc_simp [Gen.tobj_core_f64_bits, hbl, hrs, h0, hle, hge, hp, f64BitsM, hq, h53]
      rfl

end Obj.Core
