import Obj.Core.Float2
/-!
# Verified core: `tobj_core_scan_double`
-/
set_option maxRecDepth 100000
namespace Obj.Core
open Obj.C

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)

def fracStartM (d e : Nat) : Nat := if e ≤ d then d else if bAt blk d ≠ 46 then d else d + 1
def expStartM (d e : Nat) : Nat :=
  if e ≤ d then 0 else if bAt blk d ≠ 101 ∧ bAt blk d ≠ 69 then 0 else
  if d + 1 < e ∧ (bAt blk (d + 1) = 43 ∨ bAt blk (d + 1) = 45) then d + 2 else d + 1
def expNegM (d e : Nat) : Bool :=
  if e ≤ d then false else if bAt blk d ≠ 101 ∧ bAt blk d ≠ 69 then false else
  if e ≤ d + 1 then false else decide (bAt blk (d + 1) = 45)

include hm in
theorem frac_start_run (d e : Nat) (ro : Bool) (hd : d ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, 40 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 d, .int u64 e], m, ro⟩ Gen.tobj_core_frac_start.body =
      .ok (.ret (some (.int u64 (fracStartM blk d e))), ⟨l, m, ro⟩) := by
  have hc := bAt_lt blk d
  by_cases h1 : e ≤ d
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 40 := ⟨n - 40, by omega⟩
    mc_simp [Gen.tobj_core_frac_start, fracStartM, h1]; rfl
  · by_cases h2 : bAt blk d = 46
    · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 40 := ⟨n - 40, by omega⟩
      mc_simp [Gen.tobj_core_frac_start, fracStartM, h1, h2, hm, load_u8 m vb d blk hm (by omega)]; rfl
    · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + 40 := ⟨n - 40, by omega⟩
      mc_simp [Gen.tobj_core_frac_start, fracStartM, h1, h2, hm, load_u8 m vb d blk hm (by omega)]; rfl

include hm in
theorem exp_start_run (d e : Nat) (ro : Bool) (hd : d ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, 60 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 d, .int u64 e], m, ro⟩ Gen.tobj_core_exp_start.body =
      .ok (.ret (some (.int u64 (expStartM blk d e))), ⟨l, m, ro⟩) := by
  by_cases h1 : e ≤ d
  · mc_fin [Gen.tobj_core_exp_start, expStartM, h1]
  have hc := bAt_lt blk d
  have hl := load_u8 m vb d blk hm (by omega)
  by_cases h2 : bAt blk d ≠ 101 ∧ bAt blk d ≠ 69
  · mc_fin [Gen.tobj_core_exp_start, expStartM, h1, h2, hm, hl]
  have h2' : bAt blk d = 101 ∨ bAt blk d = 69 := by omega
  by_cases h3 : d + 1 < e
  · have hc1 := bAt_lt blk (d + 1)
    have hl1 := load_u8 m vb (d + 1) blk hm (by omega)
    by_cases h4 : bAt blk (d + 1) = 43 ∨ bAt blk (d + 1) = 45
    · mc_fin [Gen.tobj_core_exp_start, expStartM, h1, h2, h2', h3, h4, hm, hl, hl1]
    · mc_fin [Gen.tobj_core_exp_start, expStartM, h1, h2, h2', h3, h4, hm, hl, hl1]
  · mc_fin [Gen.tobj_core_exp_start, expStartM, h1, h2, h2', h3, hm, hl]

include hm in
theorem exp_neg_run (d e : Nat) (ro : Bool) (hd : d ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, 60 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 d, .int u64 e], m, ro⟩ Gen.tobj_core_exp_neg.body =
      .ok (.ret (some (.int ⟨8, false⟩ (if expNegM blk d e then 1 else 0))), ⟨l, m, ro⟩) := by
  by_cases h1 : e ≤ d
  · mc_fin [Gen.tobj_core_exp_neg, expNegM, h1]
  have hc := bAt_lt blk d
  have hl := load_u8 m vb d blk hm (by omega)
  by_cases h2 : bAt blk d ≠ 101 ∧ bAt blk d ≠ 69
  · mc_fin [Gen.tobj_core_exp_neg, expNegM, h1, h2, hm, hl]
  have h2' : bAt blk d = 101 ∨ bAt blk d = 69 := by omega
  by_cases h3 : e ≤ d + 1
  · mc_fin [Gen.tobj_core_exp_neg, expNegM, h1, h2, h2', h3, hm, hl]
  · have hc1 := bAt_lt blk (d + 1)
    have hl1 := load_u8 m vb (d + 1) blk hm (by omega)
    by_cases h4 : bAt blk (d + 1) = 45
    · mc_fin [Gen.tobj_core_exp_neg, expNegM, h1, h2, h2', h3, h4, hm, hl, hl1]
    · mc_fin [Gen.tobj_core_exp_neg, expNegM, h1, h2, h2', h3, h4, hm, hl, hl1]

def nanEndM (p e : Nat) : Nat :=
  if e ≤ p then 0 else if bAt blk p ≠ 110 ∧ bAt blk p ≠ 78 then 0 else matchCiM blk Gen.literals p e 0 3
def infEndM (p e : Nat) : Nat :=
  if e ≤ p then 0 else if bAt blk p ≠ 105 ∧ bAt blk p ≠ 73 then 0 else
  if matchCiM blk Gen.literals p e 4 8 ≠ 0 then matchCiM blk Gen.literals p e 4 8
  else matchCiM blk Gen.literals p e 13 3

theorem literals_len : Gen.literals.length = 169 := by decide

include hm in
theorem nan_end_run (hL : m 4096 = some Gen.literals) (p e : Nat) (ro : Bool) (hp : p ≤ e)
    (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, 60 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩ Gen.tobj_core_nan_end.body =
      .ok (.ret (some (.int u64 (nanEndM blk p e))), ⟨l, m, ro⟩) := by
  by_cases h1 : e ≤ p
  · mc_fin [Gen.tobj_core_nan_end, nanEndM, h1]
  have hc := bAt_lt blk p
  have hl := load_u8 m vb p blk hm (by omega)
  by_cases h2 : bAt blk p ≠ 110 ∧ bAt blk p ≠ 78
  · mc_fin [Gen.tobj_core_nan_end, nanEndM, h1, h2, hm, hl]
  have h2' : bAt blk p = 110 ∨ bAt blk p = 78 := by omega
  obtain ⟨lm, hmc⟩ := match_ci_run blk Gen.literals m vb hm hL literals_ascii p e 0 3 true hp he
    (by omega) (by rw [literals_len]; omega)
  apply Exists.intro; apply fuel60; intro j
  mc_simp [Gen.tobj_core_nan_end, nanEndM, h1, h2, h2', hm, hl, hmc]
  rfl

include hm in
theorem inf_end_run (hL : m 4096 = some Gen.literals) (p e : Nat) (ro : Bool) (hp : p ≤ e)
    (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, 60 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩ Gen.tobj_core_inf_end.body =
      .ok (.ret (some (.int u64 (infEndM blk p e))), ⟨l, m, ro⟩) := by
  by_cases h1 : e ≤ p
  · mc_fin [Gen.tobj_core_inf_end, infEndM, h1]
  have hc := bAt_lt blk p
  have hl := load_u8 m vb p blk hm (by omega)
  by_cases h2 : bAt blk p ≠ 105 ∧ bAt blk p ≠ 73
  · mc_fin [Gen.tobj_core_inf_end, infEndM, h1, h2, hm, hl]
  have h2' : bAt blk p = 105 ∨ bAt blk p = 73 := by omega
  obtain ⟨lm1, hm1⟩ := match_ci_run blk Gen.literals m vb hm hL literals_ascii p e 4 8 true hp he
    (by omega) (by rw [literals_len]; omega)
  obtain ⟨lm2, hm2⟩ := match_ci_run blk Gen.literals m vb hm hL literals_ascii p e 13 3 true hp he
    (by omega) (by rw [literals_len]; omega)
  by_cases h3 : matchCiM blk Gen.literals p e 4 8 ≠ 0
  · apply Exists.intro; apply fuel60; intro j
    mc_simp [Gen.tobj_core_inf_end, infEndM, h1, h2, h2', h3, hm, hl, hm1]
    rfl
  · apply Exists.intro; apply fuel60; intro j
    mc_simp [Gen.tobj_core_inf_end, infEndM, h1, h2, h2', h3, hm, hl, hm1, hm2]
    rfl

def mantM (p d1 f0 d2 : Nat) : Nat :=
  let tint := if d1 - p < 19 then d1 - p else 19
  let tfrac := if d2 - f0 < 19 - tint then d2 - f0 else 19 - tint
  digvalU64M blk f0 (f0 + tfrac) (digvalU64M blk p (p + tint) 0)

def expValM (d2 e : Nat) : Nat :=
  if expStartM blk d2 e = 0 then 0 else
  if digendM blk (expStartM blk d2 e) e = expStartM blk d2 e then 0 else
  digvalExpM blk (expStartM blk d2 e) (digendM blk (expStartM blk d2 e) e)

def expEndM (d2 e : Nat) : Nat :=
  if expStartM blk d2 e = 0 then d2 else
  if digendM blk (expStartM blk d2 e) e = expStartM blk d2 e then d2 else
  digendM blk (expStartM blk d2 e) e

def expPosM (p d1 d2 e : Nat) : Nat :=
  (if expNegM blk d2 e then 0 else expValM blk d2 e) + ((d1 - p) - (if d1 - p < 19 then d1 - p else 19))

def expNegpM (p d1 f0 d2 e : Nat) : Nat :=
  let tint := if d1 - p < 19 then d1 - p else 19
  (if expNegM blk d2 e then expValM blk d2 e else 0) +
    (if d2 - f0 < 19 - tint then d2 - f0 else 19 - tint)

theorem expStartM_le (d e : Nat) : expStartM blk d e ≤ e := by
  unfold expStartM; split; · omega
  split; · omega
  split <;> omega

theorem digvalExp_le (p q : Nat) (hd : ∀ x, p ≤ x → x < q → isDg (bAt blk x) = true) :
    digvalExpM blk p q ≤ 999999 := by
  unfold digvalExpM
  suffices ∀ a, a ≤ 999999 → foldUp (fun _ => true) (expStep blk) p q a ≤ 999999 from this 0 (by omega)
  intro a
  induction h : q - p generalizing p a with
  | zero => intro ha; rw [foldUp_stop _ _ _ _ _ (by omega)]; exact ha
  | succ d ih =>
    intro ha
    rw [foldUp_step _ _ _ _ _ ⟨by omega, rfl⟩]
    have hdg := (isDg_iff _).1 (hd p (Nat.le_refl _) (by omega))
    exact ih (p + 1) (fun x h1 h2 => hd x (by omega) h2) (expStep blk a p) (by omega) (by
      unfold expStep; split <;> omega)

include hm in
theorem exp_val_run (d2 e : Nat) (ro : Bool) (hd : d2 ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, e + 100 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 d2, .int u64 e], m, ro⟩ Gen.tobj_core_exp_val.body =
      .ok (.ret (some (.int u64 (expValM blk d2 e))), ⟨l, m, ro⟩) := by
  obtain ⟨l1, h1⟩ := exp_start_run blk m vb hm d2 e true hd he he64
  have hq := expStartM_le blk d2 e
  generalize hQ : expStartM blk d2 e = q at h1 hq
  have h2 := digend_run blk m vb hm q e true he (by omega) hq
  have hqe := digendM_le blk q e hq
  have hqe' := digendM_ge blk q e
  generalize hQE : digendM blk q e = qe at h2 hqe hqe'
  have hdig : ∀ x, q ≤ x → x < qe → isDg (bAt blk x) = true := by
    intro x a b; rw [← hQE] at b; exact upTo_all _ _ _ x a b
  obtain ⟨l3, h3⟩ := digval_exp_run blk m vb hm q qe true hqe' (by omega) (by omega) hdig
  have hev := digvalExp_le blk q qe hdig
  by_cases c1 : q = 0
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_exp_val, expValM, hQ, c1, h1]; rfl
  by_cases c2 : qe = q
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_exp_val, expValM, hQ, hQE, c1, c2, h1, h2]; rfl
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_exp_val, expValM, hQ, hQE, c1, c2, h1, h2, h3]; rfl

include hm in
theorem exp_end_run (d2 e : Nat) (ro : Bool) (hd : d2 ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) :
    ∃ l, ∀ n, e + 100 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 d2, .int u64 e], m, ro⟩ Gen.tobj_core_exp_end.body =
      .ok (.ret (some (.int u64 (expEndM blk d2 e))), ⟨l, m, ro⟩) := by
  obtain ⟨l1, h1⟩ := exp_start_run blk m vb hm d2 e true hd he he64
  have hq := expStartM_le blk d2 e
  generalize hQ : expStartM blk d2 e = q at h1 hq
  have h2 := digend_run blk m vb hm q e true he (by omega) hq
  generalize hQE : digendM blk q e = qe at h2
  by_cases c1 : q = 0
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_exp_end, expEndM, hQ, c1, h1]; rfl
  by_cases c2 : qe = q
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_exp_end, expEndM, hQ, hQE, c1, c2, h1, h2]; rfl
  · apply Exists.intro; intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    mc_simp [Gen.tobj_core_exp_end, expEndM, hQ, hQE, c1, c2, h1, h2]; rfl

theorem digvalU64_lt (p q a : Nat) (ha : a < 2 ^ 64) : digvalU64M blk p q a < 2 ^ 64 := by
  unfold digvalU64M
  induction h : q - p generalizing p a with
  | zero => rw [foldUp_stop _ _ _ _ _ (by omega)]; exact ha
  | succ d ih =>
    rw [foldUp_step _ _ _ _ _ ⟨by omega, rfl⟩]
    exact ih (p + 1) (u64Step blk a p) (by unfold u64Step; exact Nat.mod_lt _ (by decide)) (by omega)

set_option maxHeartbeats 2000000 in
include hm in
theorem mantissa_run (p d1 f0 d2 : Nat) (ro : Bool) (h1 : p ≤ d1) (h2 : f0 ≤ d2) (hd1 : d1 ≤ blk.length)
    (hd2 : d2 ≤ blk.length) (h64 : d2 < 2 ^ 63) (h64' : d1 < 2 ^ 63)
    (hi : ∀ x, p ≤ x → x < d1 → isDg (bAt blk x) = true)
    (hf : ∀ x, f0 ≤ x → x < d2 → isDg (bAt blk x) = true) :
    ∃ l, ∀ n, d1 + d2 + 100 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 p, .int u64 d1, .int u64 f0, .int u64 d2], m, ro⟩
      Gen.tobj_core_mantissa.body =
      .ok (.ret (some (.int u64 (mantM blk p d1 f0 d2))), ⟨l, m, ro⟩) := by
  have run := fun (T F : Nat) (hT : T ≤ d1 - p) (hF : F ≤ d2 - f0) =>
    (⟨digval_u64_run blk m vb hm p (p + T) 0 ro (by omega) (by omega) (by omega) (by omega)
      (fun x a b => hi x a (by omega)),
     digval_u64_run blk m vb hm f0 (f0 + F) (digvalU64M blk p (p + T) 0) ro (by omega)
      (by omega) (by omega) (digvalU64_lt blk _ _ _ (by omega)) (fun x a b => hf x a (by omega))⟩ :
      (∃ l, _) ∧ (∃ l, _))
  by_cases c1 : d1 - p < 19
  · by_cases c2 : d2 - f0 < 19 - (d1 - p)
    · obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩⟩ := run (d1 - p) (d2 - f0) (by omega) (by omega)
      try simp only [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2] at ha hb
      try simp only [Nat.sub_self, Nat.add_zero] at hb
      apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + d1 + d2 + 100 := ⟨n - d1 - d2 - 100, by omega⟩
      mc_simp [Gen.tobj_core_mantissa, mantM, c1, c2, ha, hb, h1, h2, Nat.le_of_lt c1]
      try rfl
    · obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩⟩ := run (d1 - p) (19 - (d1 - p)) (by omega) (by omega)
      try simp only [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2] at ha hb
      try simp only [Nat.sub_self, Nat.add_zero] at hb
      apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + d1 + d2 + 100 := ⟨n - d1 - d2 - 100, by omega⟩
      mc_simp [Gen.tobj_core_mantissa, mantM, c1, c2, ha, hb, h1, h2, Nat.le_of_lt c1]
      try rfl
  · by_cases c2 : d2 - f0 < 19 - 19
    · exact absurd c2 (by omega)
    · obtain ⟨⟨la, ha⟩, ⟨lb, hb⟩⟩ := run (19) (19 - 19) (by omega) (by omega)
      try simp only [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h2] at ha hb
      try simp only [Nat.sub_self, Nat.add_zero] at hb
      apply Exists.intro; intro n hn
      obtain ⟨n, rfl⟩ : ∃ j, n = j + d1 + d2 + 100 := ⟨n - d1 - d2 - 100, by omega⟩
      mc_simp [Gen.tobj_core_mantissa, mantM, c1, c2, ha, hb, h1, h2, (show ¬ d1 - p ≤ 19 ∨ True from Or.inr trivial)]
      try rfl


theorem expValM_le (d2 e : Nat) : expValM blk d2 e ≤ 999999 := by
  unfold expValM; split; · omega
  split; · omega
  exact digvalExp_le blk _ _ (fun x a b => upTo_all _ _ _ x a b)

set_option maxHeartbeats 2000000 in
include hm in
theorem exp_pos_run (p d1 d2 e : Nat) (ro : Bool) (h1 : p ≤ d1) (hd : d2 ≤ e) (he : e ≤ blk.length)
    (he64 : e < 2 ^ 63) (hd1 : d1 < 2 ^ 63) :
    ∃ l, ∀ n, e + 200 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 p, .int u64 d1, .int u64 d2, .int u64 e], m, ro⟩
      Gen.tobj_core_exp_pos.body =
      .ok (.ret (some (.int u64 (expPosM blk p d1 d2 e))), ⟨l, m, ro⟩) := by
  obtain ⟨l1, hv⟩ := exp_val_run blk m vb hm d2 e true hd he he64
  obtain ⟨l2, hn⟩ := exp_neg_run blk m vb hm d2 e true hd he he64
  have hev := expValM_le blk d2 e
  by_cases c1 : d1 - p < 19
  · cases cn : expNegM blk d2 e
    all_goals
      apply Exists.intro; intro n hn'
      obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
      mc_simp [Gen.tobj_core_exp_pos, expPosM, c1, cn, hv, hn, h1, Nat.le_of_lt c1]
      try rfl
  · have c1' : 19 ≤ d1 - p := by omega
    cases cn : expNegM blk d2 e
    all_goals
      apply Exists.intro; intro n hn'
      obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
      mc_simp [Gen.tobj_core_exp_pos, expPosM, c1, c1', cn, hv, hn, h1]
      try rfl

set_option maxHeartbeats 2000000 in
include hm in
theorem exp_negp_run (p d1 f0 d2 e : Nat) (ro : Bool) (h1 : p ≤ d1) (h2 : f0 ≤ d2) (hd : d2 ≤ e)
    (he : e ≤ blk.length) (he64 : e < 2 ^ 63) (hd1 : d1 < 2 ^ 63) :
    ∃ l, ∀ n, e + 200 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5]
        [.ptr vb 0, .int u64 p, .int u64 d1, .int u64 f0, .int u64 d2, .int u64 e], m, ro⟩
      Gen.tobj_core_exp_negp.body =
      .ok (.ret (some (.int u64 (expNegpM blk p d1 f0 d2 e))), ⟨l, m, ro⟩) := by
  obtain ⟨l1, hv⟩ := exp_val_run blk m vb hm d2 e true hd he he64
  obtain ⟨l2, hn⟩ := exp_neg_run blk m vb hm d2 e true hd he he64
  have hev := expValM_le blk d2 e
  by_cases c1 : d1 - p < 19
  · by_cases c2 : d2 - f0 < 19 - (d1 - p)
    · cases cn : expNegM blk d2 e
      all_goals
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_exp_negp, expNegpM, c1, c2, cn, hv, hn, h1, h2, Nat.le_of_lt c1]
        try rfl
    · cases cn : expNegM blk d2 e
      all_goals
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
        mc_simp [Gen.tobj_core_exp_negp, expNegpM, c1, c2, cn, hv, hn, h1, h2, Nat.le_of_lt c1]
        try rfl
  · have c1' : 19 ≤ d1 - p := by omega
    cases cn : expNegM blk d2 e
    all_goals
      apply Exists.intro; intro n hn'
      obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
      mc_simp [Gen.tobj_core_exp_negp, expNegpM, c1, c1', cn, hv, hn, h1, h2]
      try rfl

/-- `tobj_core_scale_parts` model. -/
def scalePartsM (dm pos negp : Nat) : Nat :=
  if negp ≤ pos then scaleM dm (pos - negp) false else scaleM dm (negp - pos) true

theorem scale_parts_run (dm pos negp : Nat) (m' : Mem) (ro : Bool) (hp : pos < 2 ^ 62) (hn : negp < 2 ^ 62) :
    ∃ l, ∀ n, pos + negp + 200 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.f64 dm, .int u64 pos, .int u64 negp], m', ro⟩ Gen.tobj_core_scale_parts.body =
      .ok (.ret (some (.f64 (scalePartsM dm pos negp))), ⟨l, m', ro⟩) := by
  by_cases c : negp ≤ pos
  · obtain ⟨l1, hs⟩ := scale_pow10_run dm (pos - negp) false m' ro (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    apply Exists.intro; intro n hn'
    obtain ⟨n, rfl⟩ : ∃ j, n = j + pos + negp + 200 := ⟨n - pos - negp - 200, by omega⟩
    mc_simp [Gen.tobj_core_scale_parts, scalePartsM, c, hs]
    try rfl
  · obtain ⟨l1, hs⟩ := scale_pow10_run dm (negp - pos) true m' ro (by omega)
    simp only [↓reduceIte] at hs
    have c' : pos ≤ negp := by omega
    apply Exists.intro; intro n hn'
    obtain ⟨n, rfl⟩ : ∃ j, n = j + pos + negp + 200 := ⟨n - pos - negp - 200, by omega⟩
    mc_simp [Gen.tobj_core_scale_parts, scalePartsM, c, c', hs]
    try rfl

theorem fracStartM_ge (d e : Nat) : d ≤ fracStartM blk d e := by
  unfold fracStartM; split; · omega
  split <;> omega
theorem fracStartM_le (d e : Nat) (h : d ≤ e) : fracStartM blk d e ≤ e := by
  unfold fracStartM; split; · omega
  split <;> omega
theorem expEndM_le (d2 e : Nat) (h : d2 ≤ e) : expEndM blk d2 e ≤ e := by
  unfold expEndM; split; · omega
  split; · omega
  exact digendM_le blk _ _ (expStartM_le blk d2 e)

/-- `tobj_core_scan_num` model: `(end, value bits before the sign)`. -/
def scanNumM (p e : Nat) : Option (Nat × Nat) :=
  let d1 := digendM blk p e
  let f0 := fracStartM blk d1 e
  let d2 := digendM blk f0 e
  if d1 = p ∧ d2 = f0 then none else
  some (expEndM blk d2 e, scalePartsM (f64BitsM (mantM blk p d1 f0 d2)) (expPosM blk p d1 d2 e)
    (expNegpM blk p d1 f0 d2 e))
end

end Obj.Core

