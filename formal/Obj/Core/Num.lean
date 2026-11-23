import Obj.Core.Lex
import Obj.Core.Mem
/-!
# Verified core: integer scanners

`tobj_core_digend`, `tobj_core_digval_{sat,exp,u64}` and `tobj_core_scan_int`.
-/
namespace Obj.Core
open Obj.C



/-- `tobj_core_digend` model. -/
def digendM (blk : Block) (p e : Nat) : Nat := upTo (fun x => isDg (bAt blk x)) p e
def expStep (blk : Block) (a x : Nat) : Nat := if a < 100000 then a * 10 + (bAt blk x - 48) else a
/-- `tobj_core_digval_exp` model. -/
def digvalExpM (blk : Block) (p q : Nat) : Nat := foldUp (fun _ => true) (expStep blk) p q 0
def u64Step (blk : Block) (a x : Nat) : Nat := ((a * 10) % 2 ^ 64 + (bAt blk x - 48)) % 2 ^ 64
/-- `tobj_core_digval_u64` model. -/
def digvalU64M (blk : Block) (p q a : Nat) : Nat := foldUp (fun _ => true) (u64Step blk) p q a
def satStep (blk : Block) (a x : Nat) : Nat :=
  if a < 2147483647 then min (a * 10 + (bAt blk x - 48)) 2147483647 else a
/-- `tobj_core_digval_sat` model. -/
def digvalSatM (blk : Block) (p q : Nat) : Nat := foldUp (fun _ => true) (satStep blk) p q 0

theorem isDg_iff (c : Nat) : isDg c = true ↔ 48 ≤ c ∧ c ≤ 57 := by simp [isDg]

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)

include hm in
theorem digend_body (e : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) :
    ∀ x s f, x ≤ e → ScanP vb e m s → s.locals 1 = some (.int u64 x) → 15 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_digend_loop0) =
      if x < e ∧ isDg (bAt blk x) = true then
        .ok (.normal, { s with locals := s.locals.upd 1 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro p s f hpe ⟨h0, h2, hmem⟩ h1 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 15 := ⟨f - 15, by omega⟩
  have hc := bAt_lt blk p
  by_cases hlt : p < e
  · mc_simp [loopBody, Gen.tobj_core_digend_loop0, h0, h1, h2, hmem, hm, load_u8 m vb _ blk hm,
      dg_run _ hc, hlt]
    by_cases hs : isDg (bAt blk p) <;> mc_simp [hs]
  · mc_simp [loopBody, Gen.tobj_core_digend_loop0, h0, h1, h2, hmem, hm, hlt]

include hm in
/-- **`tobj_core_digend` refines `digendM`.** -/
theorem digend_run (p e : Nat) (ro : Bool) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) (hpe : p ≤ e) :
    ∀ n, (e - p) + 30 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩
        Gen.tobj_core_digend.body =
      .ok (.ret (some (.int u64 (digendM blk p e))),
        ⟨(frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e]).upd 1
          (.int u64 (digendM blk p e)), m, ro⟩) := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have hl := loop_up (p := Gen.prog) (body := loopBody Gen.tobj_core_digend_loop0) (i := 1)
    (fun x => isDg (bAt blk x)) e 15 (ScanP vb e m) (digend_body blk m vb hm e he he64)
    (fun x s h => scanP_upd1 vb e m x s h) p
    ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩ hpe
    ⟨by simp [-Obj.C.frameLocals_apply, mc], by simp [-Obj.C.frameLocals_apply, mc], rfl⟩ (by simp [-Obj.C.frameLocals_apply, mc]) (n + 1 + 1) (by omega)
  show execStmt Gen.prog (n + 1 + 1 + 1) _ (.seq Gen.tobj_core_digend_loop0 (.ret (some (.var 1)))) = _
  rw [ex_seq]
  erw [hl]
  simp [-Obj.C.frameLocals_apply, mc, digendM]

/-- Frame of the digit-value loops: block, digit bound, memory, digits in range. -/
def DigP (vb q : Nat) (m : Mem) (s : State) : Prop :=
  s.locals 0 = some (.ptr vb 0) ∧ s.locals 2 = some (.int u64 q) ∧ s.mem = m

include hm in
theorem digval_sat_body (p0 q : Nat) (hq : q ≤ blk.length) (hq64 : q < 2 ^ 64)
    (hd : ∀ x, p0 ≤ x → x < q → isDg (bAt blk x) = true) :
    ∀ x a s f, p0 ≤ x → x ≤ q → DigP vb q m s → a ≤ 2147483647 →
      s.locals 1 = some (.int u64 x) → s.locals 3 = some (.int ⟨64, true⟩ a) → 20 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_digval_sat_loop0) =
      if x < q ∧ (fun _ => true) x = true then
        .ok (.normal, { s with
          locals := (s.locals.upd 3 (.int ⟨64, true⟩ (satStep blk a x))).upd 1 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro x a s f hlo hx ⟨h0, h2, hmem⟩ ha h1 h3 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 20 := ⟨f - 20, by omega⟩
  by_cases hlt : x < q
  · have hdg := (isDg_iff _).1 (hd x hlo hlt)
    have hc := bAt_lt blk x
    by_cases hA : a < 2147483647
    · by_cases hB : a * 10 + (bAt blk x - 48) > 2147483647
      · have hs : satStep blk a x = 2147483647 := by simp [satStep, hA]; omega
        rw [hs]
        mc_simp [loopBody, Gen.tobj_core_digval_sat_loop0, h0, h1, h2, h3, hmem, hm, hlt,
          load_u8 m vb _ blk hm, hA, hB]
      · have hs : satStep blk a x = a * 10 + (bAt blk x - 48) := by simp [satStep, hA]; omega
        rw [hs]
        mc_simp [loopBody, Gen.tobj_core_digval_sat_loop0, h0, h1, h2, h3, hmem, hm, hlt,
          load_u8 m vb _ blk hm, hA, hB]
    · have hs : satStep blk a x = a := by simp [satStep, hA]
      rw [hs]
      mc_simp [loopBody, Gen.tobj_core_digval_sat_loop0, h0, h1, h2, h3, hmem, hm, hlt,
        load_u8 m vb _ blk hm, hA, upd_self _ _ _ h3]
  · mc_simp [loopBody, Gen.tobj_core_digval_sat_loop0, h0, h1, h2, h3, hmem, hlt]

theorem digP_upd (vb q : Nat) (m : Mem) (j : Nat) (hj0 : j ≠ 0) (hj2 : j ≠ 2) (v x : Val) (s : State)
    (h : DigP vb q m s) :
    DigP vb q m { s with locals := (s.locals.upd j v).upd 1 x } := by
  obtain ⟨h0, h2, h3⟩ := h
  exact ⟨by simp [Locals.upd, h0, Ne.symm hj0], by simp [Locals.upd, h2, Ne.symm hj2], h3⟩

include hm in
/-- **`tobj_core_digval_sat` refines `digvalSatM`.** -/
theorem digval_sat_run (p q : Nat) (ro : Bool) (hpq : p ≤ q) (hq : q ≤ blk.length) (hq64 : q < 2 ^ 64)
    (hd : ∀ x, p ≤ x → x < q → isDg (bAt blk x) = true) :
    ∃ l, ∀ n, (q - p) + 40 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 q], m, ro⟩
        Gen.tobj_core_digval_sat.body =
      .ok (.ret (some (.int ⟨64, true⟩ (digvalSatM blk p q))), ⟨l, m, ro⟩) := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 q], m, ro⟩
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨64, true⟩ 0) }
  have hl := loop_up_acc (p := Gen.prog) (body := loopBody Gen.tobj_core_digval_sat_loop0)
    (i := 1) (j := 3) (by decide) (fun _ => true) (satStep blk) (fun a => .int ⟨64, true⟩ a) p q 20
    (DigP vb q m) (fun a => a ≤ 2147483647)
    (fun a x ha _ _ _ => by unfold satStep; split <;> omega)
    (digval_sat_body blk m vb hm p q hq hq64 hd)
    (fun x a s h => digP_upd vb q m 3 (by decide) (by decide) _ _ s h) p 0 s1 (Nat.le_refl _) hpq
    ⟨by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc], rfl⟩
    (by omega) (by simp [-Obj.C.frameLocals_apply, s1, s0, mc]) (by simp [s1, mc])
  refine ⟨(s0.locals.upd 3 (.int ⟨64, true⟩ (foldUp (fun _ => true) (satStep blk) p q 0))).upd 1 (.int u64 (upTo (fun _ => true) p q)), fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have hl' := hl (n + 8) (by omega)
  rw [show Stmt.loop (loopBody Gen.tobj_core_digval_sat_loop0) Stmt.skip = Gen.tobj_core_digval_sat_loop0
    from rfl] at hl'
  simp only [s1, s0] at hl'
  show execStmt Gen.prog (n + 10) s0 (.seq (.set 3 _) (.seq Gen.tobj_core_digval_sat_loop0 _)) = _
  mc_simp [s0, hl', digvalSatM]

include hm in
theorem digval_exp_body (p0 q : Nat) (hq : q ≤ blk.length) (hq64 : q < 2 ^ 64)
    (hd : ∀ x, p0 ≤ x → x < q → isDg (bAt blk x) = true) :
    ∀ x a s f, p0 ≤ x → x ≤ q → DigP vb q m s → a ≤ 999999 →
      s.locals 1 = some (.int u64 x) → s.locals 3 = some (.int ⟨32, true⟩ a) → 20 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_digval_exp_loop0) =
      if x < q ∧ (fun _ => true) x = true then
        .ok (.normal, { s with
          locals := (s.locals.upd 3 (.int ⟨32, true⟩ (expStep blk a x))).upd 1 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro x a s f hlo hx ⟨h0, h2, hmem⟩ ha h1 h3 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 20 := ⟨f - 20, by omega⟩
  by_cases hlt : x < q
  · have hdg := (isDg_iff _).1 (hd x hlo hlt)
    have hc := bAt_lt blk x
    by_cases hA : a < 100000
    · have hs : expStep blk a x = a * 10 + (bAt blk x - 48) := by simp [expStep, hA]
      rw [hs]
      mc_simp [loopBody, Gen.tobj_core_digval_exp_loop0, h0, h1, h2, h3, hmem, hm, hlt,
        load_u8 m vb _ blk hm, hA]
    · have hs : expStep blk a x = a := by simp [expStep, hA]
      rw [hs]
      mc_simp [loopBody, Gen.tobj_core_digval_exp_loop0, h0, h1, h2, h3, hmem, hm, hlt,
        load_u8 m vb _ blk hm, hA, upd_self _ _ _ h3]
  · mc_simp [loopBody, Gen.tobj_core_digval_exp_loop0, h0, h1, h2, h3, hmem, hlt]

include hm in
/-- **`tobj_core_digval_exp` refines `digvalExpM`.** -/
theorem digval_exp_run (p q : Nat) (ro : Bool) (hpq : p ≤ q) (hq : q ≤ blk.length) (hq64 : q < 2 ^ 64)
    (hd : ∀ x, p ≤ x → x < q → isDg (bAt blk x) = true) :
    ∃ l, ∀ n, (q - p) + 40 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 q], m, ro⟩
        Gen.tobj_core_digval_exp.body =
      .ok (.ret (some (.int ⟨32, true⟩ (digvalExpM blk p q))), ⟨l, m, ro⟩) := by
  let s0 : State := ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 q], m, ro⟩
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have hl := loop_up_acc (p := Gen.prog) (body := loopBody Gen.tobj_core_digval_exp_loop0)
    (i := 1) (j := 3) (by decide) (fun _ => true) (expStep blk) (fun a => .int ⟨32, true⟩ a) p q 20
    (DigP vb q m) (fun a => a ≤ 999999)
    (fun a x ha hlo hx _ => by
      have := (isDg_iff _).1 (hd x hlo hx); unfold expStep; split <;> omega)
    (digval_exp_body blk m vb hm p q hq hq64 hd)
    (fun x a s h => digP_upd vb q m 3 (by decide) (by decide) _ _ s h) p 0 s1 (Nat.le_refl _) hpq
    ⟨by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc], rfl⟩
    (by omega) (by simp [-Obj.C.frameLocals_apply, s1, s0, mc]) (by simp [s1, mc])
  refine ⟨(s0.locals.upd 3 (.int ⟨32, true⟩ (foldUp (fun _ => true) (expStep blk) p q 0))).upd 1 (.int u64 (upTo (fun _ => true) p q)), fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have hl' := hl (n + 8) (by omega)
  rw [show Stmt.loop (loopBody Gen.tobj_core_digval_exp_loop0) Stmt.skip = Gen.tobj_core_digval_exp_loop0
    from rfl] at hl'
  simp only [s1, s0] at hl'
  show execStmt Gen.prog (n + 10) s0 (.seq (.set 3 _) (.seq Gen.tobj_core_digval_exp_loop0 _)) = _
  mc_simp [s0, hl', digvalExpM]

include hm in
theorem digval_u64_body (p0 q : Nat) (hq : q ≤ blk.length) (hq64 : q < 2 ^ 64)
    (hd : ∀ x, p0 ≤ x → x < q → isDg (bAt blk x) = true) :
    ∀ x a s f, p0 ≤ x → x ≤ q → DigP vb q m s → a < 2 ^ 64 →
      s.locals 1 = some (.int u64 x) → s.locals 3 = some (.int u64 a) → 20 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_digval_u64_loop0) =
      if x < q ∧ (fun _ => true) x = true then
        .ok (.normal, { s with
          locals := (s.locals.upd 3 (.int u64 (u64Step blk a x))).upd 1 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro x a s f hlo hx ⟨h0, h2, hmem⟩ ha h1 h3 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 20 := ⟨f - 20, by omega⟩
  by_cases hlt : x < q
  · have hdg := (isDg_iff _).1 (hd x hlo hlt)
    have hc := bAt_lt blk x
    mc_simp [loopBody, Gen.tobj_core_digval_u64_loop0, h0, h1, h2, h3, hmem, hm, hlt,
      load_u8 m vb _ blk hm, u64Step]
  · mc_simp [loopBody, Gen.tobj_core_digval_u64_loop0, h0, h1, h2, h3, hmem, hlt]

include hm in
/-- **`tobj_core_digval_u64` refines `digvalU64M`.** -/
theorem digval_u64_run (p q a : Nat) (ro : Bool) (hpq : p ≤ q) (hq : q ≤ blk.length) (hq64 : q < 2 ^ 64)
    (ha : a < 2 ^ 64) (hd : ∀ x, p ≤ x → x < q → isDg (bAt blk x) = true) :
    ∃ l, ∀ n, (q - p) + 40 ≤ n →
      execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3] [.ptr vb 0, .int u64 p, .int u64 q, .int u64 a], m, ro⟩
        Gen.tobj_core_digval_u64.body =
      .ok (.ret (some (.int u64 (digvalU64M blk p q a))), ⟨l, m, ro⟩) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3] [.ptr vb 0, .int u64 p, .int u64 q, .int u64 a], m, ro⟩
  have hl := loop_up_acc (p := Gen.prog) (body := loopBody Gen.tobj_core_digval_u64_loop0)
    (i := 1) (j := 3) (by decide) (fun _ => true) (u64Step blk) (fun a => .int u64 a) p q 20
    (DigP vb q m) (fun a => a < 2 ^ 64)
    (fun a x _ _ _ _ => by unfold u64Step; exact Nat.mod_lt _ (by decide))
    (digval_u64_body blk m vb hm p q hq hq64 hd)
    (fun x a s h => digP_upd vb q m 3 (by decide) (by decide) _ _ s h) p a s0 (Nat.le_refl _) hpq
    ⟨by simp [-Obj.C.frameLocals_apply, s0, mc], by simp [-Obj.C.frameLocals_apply, s0, mc], rfl⟩
    ha (by simp [-Obj.C.frameLocals_apply, s0, mc]) (by simp [-Obj.C.frameLocals_apply, s0, mc])
  refine ⟨(s0.locals.upd 3 (.int u64 (foldUp (fun _ => true) (u64Step blk) p q a))).upd 1 (.int u64 (upTo (fun _ => true) p q)), fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have hl' := hl (n + 9) (by omega)
  rw [show Stmt.loop (loopBody Gen.tobj_core_digval_u64_loop0) Stmt.skip = Gen.tobj_core_digval_u64_loop0
    from rfl] at hl'
  simp only [s0] at hl'
  show execStmt Gen.prog (n + 10) s0 (.seq Gen.tobj_core_digval_u64_loop0 _) = _
  mc_simp [s0, hl', digvalU64M]
end

/-- `tobj_core_scan_int` model: new cursor and value. -/
def scanIntM (blk : Block) (p0 e : Nat) : Option (Nat × Int) :=
  let p := skipM blk p0 e
  if e ≤ p then none else
  let c := bAt blk p
  let p1 := if c = 43 ∨ c = 45 then p + 1 else p
  let q := digendM blk p1 e
  if q = p1 then none else
  some (q, if c = 45 then -((digvalSatM blk p1 q : Nat) : Int) else ((digvalSatM blk p1 q : Nat) : Int))

theorem skipM_le (blk : Block) (p e : Nat) (h : p ≤ e) : skipM blk p e ≤ e := upTo_le _ _ _ h
theorem skipM_ge (blk : Block) (p e : Nat) : p ≤ skipM blk p e := upTo_ge _ _ _
theorem digendM_le (blk : Block) (p e : Nat) (h : p ≤ e) : digendM blk p e ≤ e := upTo_le _ _ _ h
theorem digendM_ge (blk : Block) (p e : Nat) : p ≤ digendM blk p e := upTo_ge _ _ _
theorem digvalSat_le (blk : Block) (p q : Nat) : digvalSatM blk p q ≤ 2147483647 := by
  unfold digvalSatM
  suffices ∀ a, a ≤ 2147483647 → foldUp (fun _ => true) (satStep blk) p q a ≤ 2147483647 from this 0 (by omega)
  intro a
  induction h : q - p generalizing p a with
  | zero => intro ha; rw [foldUp_stop _ _ _ _ _ (by omega)]; exact ha
  | succ d ih =>
    intro ha
    rw [foldUp_step _ _ _ _ _ ⟨by omega, rfl⟩]
    exact ih (p + 1) (satStep blk a p) (by omega) (by unfold satStep; split <;> omega)

@[mc] theorem un_neg_i64 (v : Nat) (hv : v < 2 ^ 63) :
    evalUn .neg ⟨64, true⟩ (.int ⟨64, true⟩ v) = .ok (.int ⟨64, true⟩ ((⟨64, true⟩ : IntTy).wrap (-(v : Int)))) := by
  unfold evalUn
  simp only [intOf, ite_true, Res.bind_eq, Res.bind_ok]
  rw [toInt_small ⟨64, true⟩ v (by simpa using hv)]
  simp only [arith, ite_true, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  have hp : (2 : Int) ^ (64 - 1) = 9223372036854775808 := by simp
  have hv' : (v : Int) < 9223372036854775808 := by
    have : v < 9223372036854775808 := by simpa using hv
    omega
  have h1 : -(2 : Int) ^ (64 - 1) ≤ -(v : Int) := by rw [hp]; omega
  have h2 : -(v : Int) ≤ (2 : Int) ^ (64 - 1) - 1 := by rw [hp]; omega
  simp only [h1, h2, decide_true, Bool.and_self, ite_true]

theorem cast_s_gen (w w' : Nat) (sg : Bool) (n : Nat) :
    evalCast ⟨w', sg⟩ (.int ⟨w, true⟩ n) =
      .ok (.int ⟨w', sg⟩ ((⟨w', sg⟩ : IntTy).wrap ((⟨w, true⟩ : IntTy).toInt n))) := by
  unfold evalCast; simp

/-- `i32` representation of the value stored by `scan_int`. -/
def i32rep (z : Int) : Nat := (⟨32, true⟩ : IntTy).wrap z

theorem neg_rep (v : Nat) (hv : v ≤ 2147483647) :
    (⟨32, true⟩ : IntTy).wrap ((⟨64, true⟩ : IntTy).toInt ((⟨64, true⟩ : IntTy).wrap (-(v : Int)))) =
      i32rep (-(v : Int)) := by
  unfold i32rep
  congr 1
  simp only [IntTy.wrap, IntTy.toInt, IntTy.modulus]
  have hm : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
  rw [hm]
  by_cases h0 : v = 0
  · subst h0; simp
  · have h1 : (-(v : Int)) % 18446744073709551616 = 18446744073709551616 - v := by omega
    rw [h1]
    have h2 : (18446744073709551616 - (v : Int)).toNat = 18446744073709551616 - v := by omega
    rw [h2]
    simp only [show (64 - 1 : Nat) = 63 from rfl]
    have h3 : 2 ^ 63 ≤ 18446744073709551616 - v := by
      have : (2 : Nat) ^ 63 = 9223372036854775808 := by decide
      omega
    simp only [true_and, h3, ite_true, decide_true]
    have h4 : ((18446744073709551616 - v : Nat) : Int) = 18446744073709551616 - (v : Int) := by omega
    rw [h4]; omega

@[mc] theorem cast_negrep (v : Nat) (hv : v ≤ 2147483647) :
    evalCast ⟨32, true⟩ (.int ⟨64, true⟩ ((⟨64, true⟩ : IntTy).wrap (-(v : Int)))) =
      .ok (.int ⟨32, true⟩ (i32rep (-(v : Int)))) := by
  rw [cast_s_gen, neg_rep v hv]

theorem pos_rep (v : Nat) (hv : v ≤ 2147483647) : i32rep (v : Int) = v := by
  unfold i32rep; exact wrap_nat _ v (by simp; omega)


section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)
  (qb qo p0 : Nat) (qblk : Block) (hq : m qb = some qblk) (hcq : Cell qblk qo 8 p0)
  (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk) (hoo : oo + 4 ≤ oblk.length)
  (hvq : vb ≠ qb) (hvo : vb ≠ ob) (hqo : qb ≠ ob)

set_option maxHeartbeats 2000000 in
include hm hq hcq ho hoo hvq hvo hqo in
/-- **`tobj_core_scan_int` refines `scanIntM`** (cursor cell `*pp` at `qb:qo`, output cell at `ob:oo`). -/
theorem scan_int_run (e : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) (hpe : p0 ≤ e) :
    ∃ l, ∀ n, 3 * e + 400 ≤ n →
      execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr ob oo], m, false⟩
        Gen.tobj_core_scan_int.body =
      match scanIntM blk p0 e with
      | none => .ok (.ret (some (.int ⟨8, false⟩ 0)), ⟨l, m, false⟩)
      | some (q, z) => .ok (.ret (some (.int ⟨8, false⟩ 1)),
          ⟨l, (m.upd ob (splice oblk oo (encodeLE 4 (i32rep z)))).upd qb (splice qblk qo (encodeLE 8 q)),
            false⟩) := by
  have hld := load_int_cell m qb qo p0 ⟨64, false⟩ qblk hq hcq
  have hsk := skip_run blk m vb hm p0 e true he (by omega) hpe
  have hple := skipM_le blk p0 e hpe
  have hpge := skipM_ge blk p0 e
  by_cases hA : e ≤ skipM blk p0 e
  · have hM : scanIntM blk p0 e = none := by simp [scanIntM, hA]
    rw [hM]
    apply Exists.intro
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
    mc_simp [Gen.tobj_core_scan_int, hld, hsk, hA]
    rfl
  · have hlt : skipM blk p0 e < e := by omega
    generalize hP : skipM blk p0 e = p at hsk hlt hple hpge
    have hnle : ¬ e ≤ p := by omega
    have hc := bAt_lt blk p
    -- sign handling
    have hsign : ∃ p1 neg, p1 = (if bAt blk p = 43 ∨ bAt blk p = 45 then p + 1 else p) ∧
        neg = (if bAt blk p = 45 then 1 else 0) ∧ p1 ≤ e := ⟨_, _, rfl, rfl, by split <;> omega⟩
    obtain ⟨p1, neg, hp1, hneg, hp1e⟩ := hsign
    have hde := digend_run blk m vb hm p1 e true he (by omega) hp1e
    have hqle := digendM_le blk p1 e hp1e
    have hqge := digendM_ge blk p1 e
    generalize hQ : digendM blk p1 e = q at hde hqle hqge
    by_cases hB : q = p1
    · have hM : scanIntM blk p0 e = none := by
        simp only [scanIntM, hP]; rw [if_neg (by omega)]; simp only [← hp1, hQ, hB, ite_true]
      rw [hM]
      by_cases hs1 : bAt blk p = 45
      · have h43 : bAt blk p = 43 ∨ bAt blk p = 45 := Or.inr hs1
        have hp1' : p1 = p + 1 := by rw [hp1, if_pos h43]
        clear hp1; subst hp1'
        apply Exists.intro
        intro n hn
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
        mc_simp [Gen.tobj_core_scan_int, hld, hsk, hnle, hm, load_u8 m vb p blk hm (by omega), hs1,
          hde, hB]
        rfl
      · by_cases hs2 : bAt blk p = 43
        · have h43 : bAt blk p = 43 ∨ bAt blk p = 45 := Or.inl hs2
          have hp1' : p1 = p + 1 := by rw [hp1, if_pos h43]
          clear hp1; subst hp1'
          apply Exists.intro
          intro n hn
          obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
          mc_simp [Gen.tobj_core_scan_int, hld, hsk, hnle, hm, load_u8 m vb p blk hm (by omega), hs1,
            hs2, hde, hB]
          rfl
        · have h43 : ¬ (bAt blk p = 43 ∨ bAt blk p = 45) := by omega
          have hp1' : p1 = p := by rw [hp1, if_neg h43]
          clear hp1; subst hp1'
          apply Exists.intro
          intro n hn
          obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
          mc_simp [Gen.tobj_core_scan_int, hld, hsk, hnle, hm, load_u8 m vb p1 blk hm (by omega), hs1,
            hs2, hde, hB]
          rfl
    · have hdig : ∀ x, p1 ≤ x → x < q → isDg (bAt blk x) = true := by
        intro x h1 h2; rw [← hQ] at h2; exact upTo_all _ _ _ x h1 h2
      have hq64 : q < 2 ^ 64 := by omega
      obtain ⟨l7, hdv⟩ := digval_sat_run blk m vb hm p1 q true hqge (by omega) hq64 hdig
      have hvle := digvalSat_le blk p1 q
      generalize hV : digvalSatM blk p1 q = v at hdv hvle
      have hst1 : ∀ R, store m (.int ⟨32, true⟩) (.ptr ob oo) (.int ⟨32, true⟩ R) =
          .ok (m.upd ob (splice oblk oo (encodeLE 4 R))) := fun R =>
        store_int_cell m ob oo R ⟨32, true⟩ oblk ho (by simpa [IntTy.bytes] using hoo)
      have hm1 : ∀ R, (m.upd ob (splice oblk oo (encodeLE 4 R))) qb = some qblk := by
        intro R; simp [Mem.upd, hqo, hq]
      have hst2 : ∀ R, store (m.upd ob (splice oblk oo (encodeLE 4 R))) (.int ⟨64, false⟩) (.ptr qb qo)
          (.int ⟨64, false⟩ q) =
          .ok ((m.upd ob (splice oblk oo (encodeLE 4 R))).upd qb (splice qblk qo (encodeLE 8 q))) := fun R =>
        store_int_cell _ qb qo q ⟨64, false⟩ qblk (hm1 R) (by have := hcq.1; simpa [IntTy.bytes] using this)
      by_cases hs1 : bAt blk p = 45
      · have h43 : bAt blk p = 43 ∨ bAt blk p = 45 := Or.inr hs1
        have hp1' : p1 = p + 1 := by rw [hp1, if_pos h43]
        have hM : scanIntM blk p0 e = some (q, -(v : Int)) := by
          have e1 : (if bAt blk p = 43 ∨ bAt blk p = 45 then p + 1 else p) = p1 := by rw [hp1']; exact if_pos h43
          simp only [scanIntM, hP, if_neg hnle, e1]
          simp only [hQ, hB, ite_false, hs1, ite_true, hV]
        rw [hM]
        clear hp1; subst hp1'
        apply Exists.intro
        intro n hn
        obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
        mc_simp [Gen.tobj_core_scan_int, hld, hsk, hnle, hm, load_u8 m vb p blk hm (by omega), hs1,
          hde, hB, hdv, hst1, hst2, IntTy.bytes]
        rfl
      · by_cases hs2 : bAt blk p = 43
        · have h43 : bAt blk p = 43 ∨ bAt blk p = 45 := Or.inl hs2
          have hp1' : p1 = p + 1 := by rw [hp1, if_pos h43]
          have hM : scanIntM blk p0 e = some (q, (v : Int)) := by
            have e1 : (if bAt blk p = 43 ∨ bAt blk p = 45 then p + 1 else p) = p1 := by rw [hp1']; exact if_pos h43
            simp only [scanIntM, hP, if_neg hnle, e1]
            simp only [hQ, hB, ite_false, hs1, hV]
          rw [hM]
          clear hp1; subst hp1'
          apply Exists.intro
          intro n hn
          obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
          mc_simp [Gen.tobj_core_scan_int, hld, hsk, hnle, hm, load_u8 m vb p blk hm (by omega), hs1,
            hs2, hde, hB, hdv, hst1, hst2, IntTy.bytes, pos_rep v hvle]
          rfl
        · have h43 : ¬ (bAt blk p = 43 ∨ bAt blk p = 45) := by omega
          have hp1' : p1 = p := by rw [hp1, if_neg h43]
          have hM : scanIntM blk p0 e = some (q, (v : Int)) := by
            have e1 : (if bAt blk p = 43 ∨ bAt blk p = 45 then p + 1 else p) = p1 := by rw [hp1']; exact if_neg h43
            simp only [scanIntM, hP, if_neg hnle, e1]
            simp only [hQ, hB, ite_false, hs1, hV]
          rw [hM]
          clear hp1; subst hp1'
          apply Exists.intro
          intro n hn
          obtain ⟨n, rfl⟩ : ∃ k, n = k + 100 := ⟨n - 100, by omega⟩
          mc_simp [Gen.tobj_core_scan_int, hld, hsk, hnle, hm, load_u8 m vb p1 blk hm (by omega), hs1,
            hs2, hde, hB, hdv, hst1, hst2, IntTy.bytes, pos_rep v hvle]
          rfl
end

end Obj.Core
