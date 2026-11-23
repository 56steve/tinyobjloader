import Obj.Core.Exec
/-!
# A general loop rule with a state invariant and a decreasing measure
-/
namespace Obj.Core
open Obj.C

variable {p : Prog}

theorem exec_skip_succ (f : Nat) (s : State) : execStmt p (f + 1) s .skip = .ok (.normal, s) := by
  simp [execStmt]

/-- Each iteration either breaks (establishing `Post`) or continues normally with a
    smaller measure, re-establishing `Inv`. -/
theorem loop_meas {body : Stmt} (Inv Post : State → Prop) (μ : State → Nat)
    (hstep : ∀ s, Inv s → ∃ K s', ((∀ f, K ≤ f → execStmt p f s body = .ok (.brk, s')) ∧ Post s') ∨
      ((∀ f, K ≤ f → execStmt p f s body = .ok (.normal, s')) ∧ Inv s' ∧ μ s' < μ s)) :
    ∀ s, Inv s → ∃ K s', (∀ n, K ≤ n → execStmt p n s (.loop body .skip) = .ok (.normal, s')) ∧ Post s' := by
  suffices H : ∀ N s, μ s < N → Inv s →
      ∃ K s', (∀ n, K ≤ n → execStmt p n s (.loop body .skip) = .ok (.normal, s')) ∧ Post s' from
    fun s hs => H (μ s + 1) s (by omega) hs
  intro N
  induction N with
  | zero => intro s h; omega
  | succ N ih =>
    intro s hμ hs
    obtain ⟨K, s', h⟩ := hstep s hs
    rcases h with ⟨hb, hpost⟩ | ⟨hb, hinv, hlt⟩
    · refine ⟨K + 1, s', fun n hn => ?_, hpost⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      exact exec_loop_brk (hb f (by omega))
    · obtain ⟨K', s'', hl, hpost⟩ := ih s' (by omega) hinv
      refine ⟨K + K' + 2, s'', fun n hn => ?_, hpost⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 + 1 := ⟨n - 2, by omega⟩
      exact exec_loop_next (hb (f + 1) (by omega)) (Or.inl rfl) (exec_skip_succ f s') (hl (f + 1) (by omega))

/-- `loop_meas` where the body may also return (e.g. an error path). -/
theorem loop_meas_ret {body : Stmt} (Inv Post : State → Prop) (PostR : Option Val → State → Prop) (μ : State → Nat)
    (hstep : ∀ s, Inv s → ∃ K s', ((∀ f, K ≤ f → execStmt p f s body = .ok (.brk, s')) ∧ Post s') ∨
      ((∀ f, K ≤ f → execStmt p f s body = .ok (.normal, s')) ∧ Inv s' ∧ μ s' < μ s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt p f s body = .ok (.ret v, s')) ∧ PostR v s')) :
    ∀ s, Inv s → ∃ K s' o, (∀ n, K ≤ n → execStmt p n s (.loop body .skip) = .ok (o, s')) ∧
      ((o = .normal ∧ Post s') ∨ (∃ v, o = .ret v ∧ PostR v s')) := by
  suffices H : ∀ N s, μ s < N → Inv s →
      ∃ K s' o, (∀ n, K ≤ n → execStmt p n s (.loop body .skip) = .ok (o, s')) ∧
        ((o = .normal ∧ Post s') ∨ (∃ v, o = .ret v ∧ PostR v s')) from
    fun s hs => H (μ s + 1) s (by omega) hs
  intro N
  induction N with
  | zero => intro s h; omega
  | succ N ih =>
    intro s hμ hs
    obtain ⟨K, s', h⟩ := hstep s hs
    rcases h with ⟨hb, hpost⟩ | ⟨hb, hinv, hlt⟩ | ⟨v, hb, hpost⟩
    · refine ⟨K + 1, s', .normal, fun n hn => ?_, Or.inl ⟨rfl, hpost⟩⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      exact exec_loop_brk (hb f (by omega))
    · obtain ⟨K', s'', o, hl, hpost⟩ := ih s' (by omega) hinv
      refine ⟨K + K' + 2, s'', o, fun n hn => ?_, hpost⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 + 1 := ⟨n - 2, by omega⟩
      exact exec_loop_next (hb (f + 1) (by omega)) (Or.inl rfl) (exec_skip_succ f s') (hl (f + 1) (by omega))
    · refine ⟨K + 1, s', .ret v, fun n hn => ?_, Or.inr ⟨v, rfl, hpost⟩⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      exact exec_loop_ret (hb f (by omega))

/-- `for` loops: body then step; the body may break, return, or continue (then the step runs). -/
theorem loop_meas_for {body step : Stmt} (Inv Post : State → Prop) (PostR : Option Val → State → Prop)
    (μ : State → Nat)
    (hstep : ∀ s, Inv s → ∃ K s', ((∀ f, K ≤ f → execStmt p f s body = .ok (.brk, s')) ∧ Post s') ∨
      (∃ s1, (∀ f, K ≤ f → execStmt p f s body = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt p f s1 step = .ok (.normal, s')) ∧ Inv s' ∧ μ s' < μ s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt p f s body = .ok (.ret v, s')) ∧ PostR v s')) :
    ∀ s, Inv s → ∃ K s' o, (∀ n, K ≤ n → execStmt p n s (.loop body step) = .ok (o, s')) ∧
      ((o = .normal ∧ Post s') ∨ (∃ v, o = .ret v ∧ PostR v s')) := by
  suffices H : ∀ N s, μ s < N → Inv s →
      ∃ K s' o, (∀ n, K ≤ n → execStmt p n s (.loop body step) = .ok (o, s')) ∧
        ((o = .normal ∧ Post s') ∨ (∃ v, o = .ret v ∧ PostR v s')) from
    fun s hs => H (μ s + 1) s (by omega) hs
  intro N
  induction N with
  | zero => intro s h; omega
  | succ N ih =>
    intro s hμ hs
    obtain ⟨K, s', h⟩ := hstep s hs
    rcases h with ⟨hb, hpost⟩ | ⟨s1, hb, hst, hinv, hlt⟩ | ⟨v, hb, hpost⟩
    · refine ⟨K + 1, s', .normal, fun n hn => ?_, Or.inl ⟨rfl, hpost⟩⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      exact exec_loop_brk (hb f (by omega))
    · obtain ⟨K', s'', o, hl, hpost⟩ := ih s' (by omega) hinv
      refine ⟨K + K' + 2, s'', o, fun n hn => ?_, hpost⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 + 1 := ⟨n - 2, by omega⟩
      exact exec_loop_next (hb (f + 1) (by omega)) (Or.inl rfl) (hst (f + 1) (by omega)) (hl (f + 1) (by omega))
    · refine ⟨K + 1, s', .ret v, fun n hn => ?_, Or.inr ⟨v, rfl, hpost⟩⟩
      obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
      exact exec_loop_ret (hb f (by omega))

end Obj.Core
