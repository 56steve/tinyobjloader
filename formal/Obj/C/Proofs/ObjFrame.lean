import Obj.C.Shape
import Obj.C.Logic
namespace Obj.C
open Obj.C

/-- Syntactic over-approximation of the locals a statement may assign. -/
def Stmt.writesLocal (t : Nat) : Stmt → Bool
  | .skip => false
  | .set i _ => i == t
  | .store _ _ _ => false
  | .eval _ => false
  | .call dst _ _ => match dst with
    | none => false
    | some d => d == t
  | .callInd dst _ _ => match dst with
    | none => false
    | some d => d == t
  | .seq a b => a.writesLocal t || b.writesLocal t
  | .ite _ a b => a.writesLocal t || b.writesLocal t
  | .loop body step => body.writesLocal t || step.writesLocal t
  | .brk => false
  | .cont => false
  | .ret _ => false

theorem Locals.upd_ne' (l : Locals) (i t : Nat) (v : Val) (h : i ≠ t) :
    (l.upd i v) t = l t := by
  unfold Locals.upd
  exact if_neg (fun e => h e.symm)

theorem bind_ok_inv {α β : Type} {x : Res α} {f : α → Res β} {r : β}
    (h : x >>= f = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | ok a => exact ⟨a, rfl, by simpa [Res.bind] using h⟩
  | ub => simp [Res.bind] at h
  | timeout => simp [Res.bind] at h

/-- Fuel-level frame lemma: a loop-free statement that does not assign local `t`
    leaves `locals t` unchanged. -/
theorem execStmt_frame (p : Prog) : ∀ (fuel : Nat) (s : State) (st : Stmt) (t : Nat)
    (o : Outcome) (s' : State), st.writesLocal t = false →
    execStmt p fuel s st = .ok (o, s') → s'.locals t = s.locals t := by
  intro fuel
  induction fuel with
  | zero => intro s st t o s' _ h; simp [execStmt] at h
  | succ n ih =>
    intro s st t o s' hw h
    cases st with
    | skip =>
      simp only [execStmt] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h)
      rfl
    | set i e =>
      have hne : i ≠ t := by
        intro e'; subst e'; simp [Stmt.writesLocal] at hw
      simp only [execStmt] at h
      obtain ⟨v, -, h2⟩ := bind_ok_inv h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      exact Locals.upd_ne' _ _ _ _ hne
    | store ty a e =>
      simp only [execStmt] at h
      obtain ⟨pa, -, h2⟩ := bind_ok_inv h
      obtain ⟨v, -, h3⟩ := bind_ok_inv h2
      obtain ⟨u, -, h4⟩ := bind_ok_inv h3
      obtain ⟨m, -, h5⟩ := bind_ok_inv h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h5)
      rfl
    | eval e =>
      simp only [execStmt] at h
      obtain ⟨v, -, h2⟩ := bind_ok_inv h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      rfl
    | call dst f args =>
      simp only [execStmt] at h
      obtain ⟨vs, -, h2⟩ := bind_ok_inv h
      cases hpf : p f with
      | none => simp [hpf] at h2
      | some fn =>
        simp only [hpf] at h2
        split at h2
        · obtain ⟨⟨o1, s1'⟩, -, h3⟩ := bind_ok_inv h2
          cases dst with
          | none =>
            cases o1 with
            | ret v =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              rfl
            | normal =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              rfl
            | brk => simp at h3
            | cont => simp at h3
          | some d =>
            have hd : d ≠ t := by
              intro e'; subst e'; simp [Stmt.writesLocal] at hw
            cases o1 with
            | ret v =>
              cases v with
              | none => simp at h3
              | some v' =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact Locals.upd_ne' _ _ _ _ hd
            | normal => simp at h3
            | brk => simp at h3
            | cont => simp at h3
        · simp at h2
    | callInd dst f args =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨vf, -, h2⟩ := h
      cases vf with
      | int _ fid =>
        obtain ⟨vs, -, h3⟩ := h2
        cases hpf : p fid with
        | none => simp [hpf] at h3
        | some fn =>
          simp only [hpf] at h3
          split at h3
          · obtain ⟨⟨o1, s1'⟩, -, h3⟩ := bind_ok_inv h3
            cases dst with
            | none =>
              cases o1 with
              | ret v =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                rfl
              | normal =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                rfl
              | brk => simp at h3
              | cont => simp at h3
            | some d =>
              have hd : d ≠ t := by
                intro e'; subst e'; simp [Stmt.writesLocal] at hw
              cases o1 with
              | ret v =>
                cases v with
                | none => simp at h3
                | some v' =>
                  simp only [pure, Res.pure_eq] at h3
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                  exact Locals.upd_ne' _ _ _ _ hd
              | normal => simp at h3
              | brk => simp at h3
              | cont => simp at h3
          · simp at h3
      | _ => simp [Res.bind] at h2
    | seq a b =>
      simp only [Stmt.writesLocal, Bool.or_eq_false_iff] at hw
      simp only [execStmt] at h
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv h
      have ha' : s1.locals t = s.locals t := ih s a t o1 s1 hw.1 ha
      cases o1 with
      | normal =>
        have hb : s'.locals t = s1.locals t := ih s1 b t o s' hw.2 h2
        exact hb.trans ha'
      | ret v =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact ha'
      | brk =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact ha'
      | cont =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact ha'
    | ite c a b =>
      simp only [Stmt.writesLocal, Bool.or_eq_false_iff] at hw
      simp only [execStmt] at h
      obtain ⟨vc, -, h2⟩ := bind_ok_inv h
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      cases bc
      · exact ih s b t o s' hw.2 h3
      · exact ih s a t o s' hw.1 h3
    | loop body step =>
      simp only [Stmt.writesLocal, Bool.or_eq_false_iff] at hw
      simp only [execStmt] at h
      obtain ⟨⟨o1, s1⟩, hbody, hrest⟩ := bind_ok_inv h
      have hbodyFrame := ih s body t o1 s1 hw.1 hbody
      cases o1 with
      | brk =>
        simp only [pure, Res.pure_eq] at hrest
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest)
        exact hbodyFrame
      | ret v =>
        simp only [pure, Res.pure_eq] at hrest
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest)
        exact hbodyFrame
      | normal | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hrec⟩ := bind_ok_inv hrest
        have hstepFrame := ih s1 step t o2 s2 hw.2 hstep
        cases o2 with
        | normal =>
          have hwLoop : Stmt.writesLocal t (.loop body step) = false := by
            simp [Stmt.writesLocal, hw.1, hw.2]
          exact (ih s2 (.loop body step) t o s' hwLoop hrec).trans
            (hstepFrame.trans hbodyFrame)
        | ret v => simp at hrec
        | brk => simp at hrec
        | cont => simp at hrec
    | brk => simp only [execStmt] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h); rfl
    | cont => simp only [execStmt] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h); rfl
    | ret e =>
      cases e with
      | none =>
        simp only [execStmt] at h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h)
        rfl
      | some e' =>
        simp only [execStmt] at h
        obtain ⟨v, -, h2⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        rfl

/-- A successful statement execution cannot make an already-defined local
    undefined. Assignments and call destinations write a value; every other
    operation preserves the caller's locals. -/
theorem execStmt_local_defined (p : Prog) : ∀ (fuel : Nat) (s : State)
    (st : Stmt) (t : Nat) (o : Outcome) (s' : State),
    (∃ v, s.locals t = some v) →
    execStmt p fuel s st = .ok (o, s') → ∃ v, s'.locals t = some v := by
  intro fuel
  induction fuel with
  | zero => intro s st t o s' _ h; simp [execStmt] at h
  | succ n ih =>
    intro s st t o s' hDefined hExec
    cases st with
    | skip | brk | cont =>
      simp only [execStmt] at hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
      exact hDefined
    | ret e =>
      cases e with
      | none =>
        simp only [execStmt] at hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
        exact hDefined
      | some e =>
        simp only [execStmt] at hExec
        obtain ⟨v, -, hResult⟩ := bind_ok_inv hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
        exact hDefined
    | set i e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, hResult⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
      by_cases hEq : i = t
      · subst i
        exact ⟨v, by simp [Locals.upd]⟩
      · rcases hDefined with ⟨old, hold⟩
        have hNe : t ≠ i := Ne.symm hEq
        exact ⟨old, by simpa [Locals.upd, hNe] using hold⟩
    | store ty a e =>
      simp only [execStmt] at hExec
      obtain ⟨pa, hpa, h2⟩ := bind_ok_inv hExec
      obtain ⟨v, -, h3⟩ := bind_ok_inv h2
      obtain ⟨u, -, h4⟩ := bind_ok_inv h3
      obtain ⟨m, -, h5⟩ := bind_ok_inv h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h5)
      exact hDefined
    | eval e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      exact hDefined
    | call dst f args =>
      simp only [execStmt] at hExec
      obtain ⟨vs, -, h2⟩ := bind_ok_inv hExec
      cases hpf : p f with
      | none => simp [hpf] at h2
      | some fn =>
        simp only [hpf] at h2
        split at h2
        · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h2
          cases dst with
          | none =>
            cases o1 with
            | ret v =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hDefined
            | normal =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hDefined
            | brk => simp at h3
            | cont => simp at h3
          | some d =>
            by_cases hd : d = t
            · subst d
              cases o1 with
              | ret v =>
                cases v with
                | none => simp at h3
                | some value =>
                  simp only [pure, Res.pure_eq] at h3
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                  exact ⟨value, by simp [Locals.upd]⟩
              | normal => simp at h3
              | brk => simp at h3
              | cont => simp at h3
            · cases o1 with
              | ret v =>
                cases v with
                | none => simp at h3
                | some value =>
                  simp only [pure, Res.pure_eq] at h3
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                  rcases hDefined with ⟨old, hold⟩
                  have hNe : t ≠ d := Ne.symm hd
                  exact ⟨old, by simpa [Locals.upd, hNe] using hold⟩
              | normal => simp at h3
              | brk => simp at h3
              | cont => simp at h3
        · simp at h2
    | callInd dst f args =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at hExec
      obtain ⟨vf, -, h2⟩ := hExec
      cases vf with
      | int _ fid =>
        obtain ⟨vs, -, h3⟩ := h2
        cases hpf : p fid with
        | none => simp [hpf] at h3
        | some fn =>
          simp only [hpf] at h3
          split at h3
          · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h3
            cases dst with
            | none =>
              cases o1 with
              | ret v =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hDefined
              | normal =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hDefined
              | brk => simp at h3
              | cont => simp at h3
            | some d =>
              by_cases hd : d = t
              · subst d
                cases o1 with
                | ret v =>
                  cases v with
                  | none => simp at h3
                  | some value =>
                    simp only [pure, Res.pure_eq] at h3
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                    exact ⟨value, by simp [Locals.upd]⟩
                | normal => simp at h3
                | brk => simp at h3
                | cont => simp at h3
              · cases o1 with
                | ret v =>
                  cases v with
                  | none => simp at h3
                  | some value =>
                    simp only [pure, Res.pure_eq] at h3
                    obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                    rcases hDefined with ⟨old, hold⟩
                    have hNe : t ≠ d := Ne.symm hd
                    exact ⟨old, by simpa [Locals.upd, hNe] using hold⟩
                | normal => simp at h3
                | brk => simp at h3
                | cont => simp at h3
          · simp at h3
      | _ => simp [Res.bind] at h2
    | seq a b =>
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv hExec
      have hDefined1 := ih s a t o1 s1 hDefined ha
      cases o1 with
      | normal => exact ih s1 b t o s' hDefined1 h2
      | ret v | brk | cont =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact hDefined1
    | ite c a b =>
      simp only [execStmt] at hExec
      obtain ⟨vc, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      cases bc
      · exact ih s b t o s' hDefined h3
      · exact ih s a t o s' hDefined h3
    | loop body step =>
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, hbody, hrest⟩ := bind_ok_inv hExec
      have hDefined1 := ih s body t o1 s1 hDefined hbody
      cases o1 with
      | brk | ret _ =>
        simp only [pure, Res.pure_eq] at hrest
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest)
        exact hDefined1
      | normal | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hrec⟩ := bind_ok_inv hrest
        have hDefined2 := ih s1 step t o2 s2 hDefined1 hstep
        cases o2 with
        | normal => exact ih s2 (.loop body step) t o s' hDefined2 hrec
        | ret _ | brk | cont => simp at hrec

/-- Terminating executions preserve definedness of any local. -/
theorem ExS.local_defined {p : Prog} {s : State} {st : Stmt} {o : Outcome}
    {s' : State} (h : ExS p s st o s') (t : Nat)
    (hDefined : ∃ v, s.locals t = some v) :
    ∃ v, s'.locals t = some v := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_local_defined p K s st t o s' hDefined (hK K (Nat.le_refl K))

/-- A loop-free statement that does not assign local `t` leaves `locals t` unchanged
    along any terminating run. -/
theorem ExS.frame {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State} (h : ExS p s st o s')
    (t : Nat) (hw : st.writesLocal t = false) : s'.locals t = s.locals t := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_frame p K s st t o s' hw (hK K (Nat.le_refl K))

/-- Every terminating statement preserves the read-only mode of its caller.
    Calls execute with the caller mode and return only updated memory/locals. -/
theorem execStmt_ro_frame (p : Prog) : ∀ (fuel : Nat) (s : State) (st : Stmt)
    (o : Outcome) (s' : State),
    execStmt p fuel s st = .ok (o, s') → s'.ro = s.ro := by
  intro fuel
  induction fuel with
  | zero => intro s st o s' h; simp [execStmt] at h
  | succ n ih =>
    intro s st o s' h
    cases st with
    | skip => simp only [execStmt] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h); rfl
    | set i e =>
      simp only [execStmt] at h
      obtain ⟨v, -, h2⟩ := bind_ok_inv h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      rfl
    | store ty a e =>
      simp only [execStmt] at h
      obtain ⟨pa, -, h2⟩ := bind_ok_inv h
      obtain ⟨v, -, h3⟩ := bind_ok_inv h2
      obtain ⟨u, -, h4⟩ := bind_ok_inv h3
      obtain ⟨m, -, h5⟩ := bind_ok_inv h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h5)
      rfl
    | eval e =>
      simp only [execStmt] at h
      obtain ⟨v, -, h2⟩ := bind_ok_inv h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      rfl
    | call dst f args =>
      simp only [execStmt] at h
      obtain ⟨vs, -, h2⟩ := bind_ok_inv h
      cases hpf : p f with
      | none => simp [hpf] at h2
      | some fn =>
        simp only [hpf] at h2
        split at h2
        · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h2
          cases o1 with
          | ret v =>
            cases dst with
            | none => simp only [pure] at h3; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3); rfl
            | some d =>
              cases v with
              | none => simp at h3
              | some value => simp only [pure] at h3; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3); rfl
          | normal =>
            cases dst with
            | none => simp only [pure] at h3; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3); rfl
            | some d => simp at h3
          | brk => simp at h3
          | cont => simp at h3
        · simp at h2
    | callInd dst f args =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨vf, -, h2⟩ := h
      cases vf with
      | int _ fid =>
        obtain ⟨vs, -, h3⟩ := h2
        cases hpf : p fid with
        | none => simp [hpf] at h3
        | some fn =>
          simp only [hpf] at h3
          split at h3
          · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h3
            cases o1 with
            | ret v =>
              cases dst with
              | none => simp only [pure] at h3; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3); rfl
              | some d =>
                cases v with
                | none => simp at h3
                | some value => simp only [pure] at h3; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3); rfl
            | normal =>
              cases dst with
              | none => simp only [pure] at h3; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3); rfl
              | some d => simp at h3
            | brk => simp at h3
            | cont => simp at h3
          · simp at h3
      | _ => simp [Res.bind] at h2
    | seq a b =>
      simp only [execStmt] at h
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv h
      have hro1 := ih s a o1 s1 ha
      cases o1 with
      | normal => exact (ih s1 b o s' h2).trans hro1
      | ret v => simp only [pure, Res.pure_eq] at h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2); exact hro1
      | brk => simp only [pure, Res.pure_eq] at h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2); exact hro1
      | cont => simp only [pure, Res.pure_eq] at h2; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2); exact hro1
    | ite c a b =>
      simp only [execStmt] at h
      obtain ⟨vc, -, h2⟩ := bind_ok_inv h
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      cases bc
      · exact ih s b o s' h3
      · exact ih s a o s' h3
    | loop body step =>
      simp only [execStmt] at h
      obtain ⟨⟨o1, s1⟩, hbody, hrest⟩ := bind_ok_inv h
      have hro1 := ih s body o1 s1 hbody
      cases o1 with
      | brk => simp only [pure, Res.pure_eq] at hrest; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest); exact hro1
      | ret v => simp only [pure, Res.pure_eq] at hrest; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest); exact hro1
      | normal | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hrec⟩ := bind_ok_inv hrest
        have hro2 := ih s1 step o2 s2 hstep
        cases o2 with
        | normal => exact (ih s2 (.loop body step) o s' hrec).trans (hro2.trans hro1)
        | ret v => simp at hrec
        | brk => simp at hrec
        | cont => simp at hrec
    | brk => simp only [execStmt] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h); rfl
    | cont => simp only [execStmt] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h); rfl
    | ret e =>
      cases e with
      | none => simp only [execStmt] at h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h); rfl
      | some e' =>
        simp only [execStmt] at h
        obtain ⟨v, -, h2⟩ := bind_ok_inv h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        rfl

theorem ExS.ro_frame {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') : s'.ro = s.ro := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_ro_frame p K s st o s' (hK K (Nat.le_refl K))

/-- A cast to `u32` always yields a `u32`-typed integer value, whatever the
    operand was. This is the shape fact that turns `local 14`'s `.cast u32 …`
    assignments into `some (.int u32 _)`. -/
theorem evalCast_u32_shape (v w : Val)
    (h : evalCast IntTy.u32 v = .ok w) : ∃ m, w = .int IntTy.u32 m := by
  cases v with
  | int t' n =>
    simp only [evalCast] at h
    split at h
    · exact ⟨_, (Res.ok.inj h).symm⟩
    · exact ⟨_, (Res.ok.inj h).symm⟩
  | f64 bits => simp [evalCast, IntTy.u32] at h
  | ptr b o => simp [evalCast, IntTy.u32] at h
  | null => simp [evalCast, IntTy.u32] at h

/-- The expression `(.cast u32 e)` evaluates to a `u32`-typed integer. -/
theorem evE_cast_u32_shape {p : Prog} {s : State} {e : Expr} {v : Val}
    (h : EvE p s (.cast IntTy.u32 e) v) : ∃ m, v = .int IntTy.u32 m := by
  obtain ⟨K, hK⟩ := h
  have h1 : evalExpr p (K+1) s (.cast IntTy.u32 e) = .ok v := hK (K+1) (by omega)
  simp only [evalExpr] at h1
  obtain ⟨va, -, h2⟩ := bind_ok_inv h1
  exact evalCast_u32_shape va v h2

/-- Fuel-level form of `evE_cast_u32_shape`: a successful evaluation of a
    `u32` cast yields a `u32`-typed integer. -/
theorem evalExpr_cast_u32_shape (p : Prog) : ∀ (fuel : Nat) (s : State) (e : Expr)
    (v : Val), evalExpr p fuel s (.cast IntTy.u32 e) = .ok v →
    ∃ m, v = .int IntTy.u32 m := by
  intro fuel
  cases fuel with
  | zero => intro s e v h; simp [evalExpr] at h
  | succ n =>
    intro s e v h
    simp only [evalExpr] at h
    obtain ⟨va, -, h2⟩ := bind_ok_inv h
    exact evalCast_u32_shape va v h2

/-- Syntactic check: every assignment to local `t` in the statement is a
    `(.set t (.cast u32 _))`. `run2d`'s status local 14 is written only by such
    casts, so its `u32` shape survives the whole loop. -/
def Stmt.writesU32Only (t : Nat) : Stmt → Bool
  | .skip => true
  | .set i e => if i == t then (match e with | .cast ty _ => decide (ty = IntTy.u32) | _ => false) else true
  | .store _ _ _ => true
  | .eval _ => true
  | .call dst _ _ => match dst with
    | none => true
    | some d => d != t
  | .callInd dst _ _ => match dst with
    | none => true
    | some d => d != t
  | .seq a b => a.writesU32Only t && b.writesU32Only t
  | .ite _ a b => a.writesU32Only t && b.writesU32Only t
  | .loop body step => body.writesU32Only t && step.writesU32Only t
  | .brk => true
  | .cont => true
  | .ret _ => true

theorem execStmt_writesU32Only (p : Prog) : ∀ (fuel : Nat) (s : State) (st : Stmt)
    (t : Nat) (o : Outcome) (s' : State), st.writesU32Only t = true →
    execStmt p fuel s st = .ok (o, s') →
    (∃ m, s.locals t = some (.int IntTy.u32 m)) →
    ∃ m, s'.locals t = some (.int IntTy.u32 m) := by
  intro fuel
  induction fuel with
  | zero => intro s st t o s' _ h _; simp [execStmt] at h
  | succ n ih =>
    intro s st t o s' hw hExec hShape
    cases st with
    | skip | brk | cont =>
      simp only [execStmt] at hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
      exact hShape
    | ret e =>
      cases e with
      | none =>
        simp only [execStmt] at hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
        exact hShape
      | some e =>
        simp only [execStmt] at hExec
        obtain ⟨v, -, hResult⟩ := bind_ok_inv hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
        exact hShape
    | set i e =>
      simp only [execStmt] at hExec
      obtain ⟨v, hEv, hResult⟩ := bind_ok_inv hExec
      simp only [pure, Res.pure_eq] at hResult
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
      by_cases hEq : i = t
      · subst i
        simp only [Stmt.writesU32Only, beq_self_eq_true, if_pos] at hw
        cases e with
        | cast ty inner =>
          have hty : ty = IntTy.u32 := by simpa using hw
          subst hty
          obtain ⟨m, hm⟩ := evalExpr_cast_u32_shape p n s inner v hEv
          exact ⟨m, by simp [Locals.upd, hm]⟩
        | _ => simp at hw
      · rcases hShape with ⟨old, hold⟩
        have hNe : t ≠ i := Ne.symm hEq
        exact ⟨old, by simpa [Locals.upd, hNe] using hold⟩
    | store ty a e =>
      simp only [execStmt] at hExec
      obtain ⟨pa, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨v, -, h3⟩ := bind_ok_inv h2
      obtain ⟨u, -, h4⟩ := bind_ok_inv h3
      obtain ⟨m, -, h5⟩ := bind_ok_inv h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h5)
      exact hShape
    | eval e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      exact hShape
    | call dst f args =>
      have hw' := hw
      simp only [execStmt] at hExec
      obtain ⟨vs, -, h2⟩ := bind_ok_inv hExec
      cases hpf : p f with
      | none => simp [hpf] at h2
      | some fn =>
        simp only [hpf] at h2
        split at h2
        · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h2
          cases dst with
          | none =>
            cases o1 with
            | ret v =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hShape
            | normal =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hShape
            | brk => simp at h3
            | cont => simp at h3
          | some d =>
            have hd : d ≠ t := by
              intro e'; subst e'; simp [Stmt.writesU32Only] at hw'
            cases o1 with
            | ret v =>
              cases v with
              | none => simp at h3
              | some value =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                rcases hShape with ⟨old, hold⟩
                have hNe : t ≠ d := Ne.symm hd
                exact ⟨old, by simpa [Locals.upd, hNe] using hold⟩
            | normal => simp at h3
            | brk => simp at h3
            | cont => simp at h3
        · simp at h2
    | callInd dst f args =>
      have hw' := hw
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at hExec
      obtain ⟨vf, -, h2⟩ := hExec
      cases vf with
      | int _ fid =>
        obtain ⟨vs, -, h3⟩ := h2
        cases hpf : p fid with
        | none => simp [hpf] at h3
        | some fn =>
          simp only [hpf] at h3
          split at h3
          · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h3
            cases dst with
            | none =>
              cases o1 with
              | ret v =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hShape
              | normal =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hShape
              | brk => simp at h3
              | cont => simp at h3
            | some d =>
              have hd : d ≠ t := by
                intro e'; subst e'; simp [Stmt.writesU32Only] at hw'
              cases o1 with
              | ret v =>
                cases v with
                | none => simp at h3
                | some value =>
                  simp only [pure, Res.pure_eq] at h3
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                  rcases hShape with ⟨old, hold⟩
                  have hNe : t ≠ d := Ne.symm hd
                  exact ⟨old, by simpa [Locals.upd, hNe] using hold⟩
              | normal => simp at h3
              | brk => simp at h3
              | cont => simp at h3
          · simp at h3
      | _ => simp [Res.bind] at h2
    | seq a b =>
      simp only [Stmt.writesU32Only, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv hExec
      have hShape1 := ih s a t o1 s1 hw.1 ha hShape
      cases o1 with
      | normal => exact ih s1 b t o s' hw.2 h2 hShape1
      | ret v | brk | cont =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact hShape1
    | ite c a b =>
      simp only [Stmt.writesU32Only, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨vc, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      cases bc
      · exact ih s b t o s' hw.2 h3 hShape
      · exact ih s a t o s' hw.1 h3 hShape
    | loop body step =>
      simp only [Stmt.writesU32Only, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, hbody, hrest⟩ := bind_ok_inv hExec
      have hShape1 := ih s body t o1 s1 hw.1 hbody hShape
      cases o1 with
      | brk | ret _ =>
        simp only [pure, Res.pure_eq] at hrest
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest)
        exact hShape1
      | normal | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hrec⟩ := bind_ok_inv hrest
        have hShape2 := ih s1 step t o2 s2 hw.2 hstep hShape1
        cases o2 with
        | normal =>
          have hwLoop : Stmt.writesU32Only t (.loop body step) = true := by
            simp [Stmt.writesU32Only, hw.1, hw.2]
          exact ih s2 (.loop body step) t o s' hwLoop hrec hShape2
        | ret v => simp at hrec
        | brk => simp at hrec
        | cont => simp at hrec

/-- Terminating executions of a statement whose writes to `t` are all `u32`
    casts preserve `t`'s `u32` shape. -/
theorem ExS.writesU32Only_shape {p : Prog} {s : State} {st : Stmt} {t : Nat}
    {o : Outcome} {s' : State} (h : ExS p s st o s')
    (hw : st.writesU32Only t = true) (hShape : ∃ m, s.locals t = some (.int IntTy.u32 m)) :
    ∃ m, s'.locals t = some (.int IntTy.u32 m) := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_writesU32Only p K s st t o s' hw (hK K (Nat.le_refl K)) hShape

/-- Bounded form of `evalCast_u32_shape`: the `u32` payload is reduced
    modulo `2^32`. -/
theorem evalCast_u32_shape_lt (v w : Val)
    (h : evalCast IntTy.u32 v = .ok w) :
    ∃ m, m < 4294967296 ∧ w = .int IntTy.u32 m := by
  cases v with
  | int t' n =>
    simp only [evalCast] at h
    split at h
    · refine ⟨_, ?_, (Res.ok.inj h).symm⟩
      simp only [IntTy.wrap, IntTy.u32, IntTy.modulus]
      omega
    · refine ⟨_, ?_, (Res.ok.inj h).symm⟩
      simp only [IntTy.u32, IntTy.modulus]
      omega
  | f64 bits => simp [evalCast, IntTy.u32] at h
  | ptr b o => simp [evalCast, IntTy.u32] at h
  | null => simp [evalCast, IntTy.u32] at h

theorem evalExpr_cast_u32_shape_lt (p : Prog) : ∀ (fuel : Nat) (s : State) (e : Expr)
    (v : Val), evalExpr p fuel s (.cast IntTy.u32 e) = .ok v →
    ∃ m, m < 4294967296 ∧ v = .int IntTy.u32 m := by
  intro fuel
  cases fuel with
  | zero => intro s e v h; simp [evalExpr] at h
  | succ n =>
    intro s e v h
    simp only [evalExpr] at h
    obtain ⟨va, -, h2⟩ := bind_ok_inv h
    exact evalCast_u32_shape_lt va v h2

theorem execStmt_writesU32Only_lt (p : Prog) : ∀ (fuel : Nat) (s : State) (st : Stmt)
    (t : Nat) (o : Outcome) (s' : State), st.writesU32Only t = true →
    execStmt p fuel s st = .ok (o, s') →
    (∃ m, m < 4294967296 ∧ s.locals t = some (.int IntTy.u32 m)) →
    ∃ m, m < 4294967296 ∧ s'.locals t = some (.int IntTy.u32 m) := by
  intro fuel
  induction fuel with
  | zero => intro s st t o s' _ h _; simp [execStmt] at h
  | succ n ih =>
    intro s st t o s' hw hExec hShape
    cases st with
    | skip | brk | cont =>
      simp only [execStmt] at hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
      exact hShape
    | ret e =>
      cases e with
      | none =>
        simp only [execStmt] at hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
        exact hShape
      | some e =>
        simp only [execStmt] at hExec
        obtain ⟨v, -, hResult⟩ := bind_ok_inv hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
        exact hShape
    | set i e =>
      simp only [execStmt] at hExec
      obtain ⟨v, hEv, hResult⟩ := bind_ok_inv hExec
      simp only [pure, Res.pure_eq] at hResult
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
      by_cases hEq : i = t
      · subst i
        simp only [Stmt.writesU32Only, beq_self_eq_true, if_pos] at hw
        cases e with
        | cast ty inner =>
          have hty : ty = IntTy.u32 := by simpa using hw
          subst hty
          obtain ⟨m, hlt, hm⟩ := evalExpr_cast_u32_shape_lt p n s inner v hEv
          exact ⟨m, hlt, by simp [Locals.upd, hm]⟩
        | _ => simp at hw
      · rcases hShape with ⟨old, hlt, hold⟩
        have hNe : t ≠ i := Ne.symm hEq
        exact ⟨old, hlt, by simpa [Locals.upd, hNe] using hold⟩
    | store ty a e =>
      simp only [execStmt] at hExec
      obtain ⟨pa, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨v, -, h3⟩ := bind_ok_inv h2
      obtain ⟨u, -, h4⟩ := bind_ok_inv h3
      obtain ⟨m, -, h5⟩ := bind_ok_inv h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h5)
      exact hShape
    | eval e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      exact hShape
    | call dst f args =>
      have hw' := hw
      simp only [execStmt] at hExec
      obtain ⟨vs, -, h2⟩ := bind_ok_inv hExec
      cases hpf : p f with
      | none => simp [hpf] at h2
      | some fn =>
        simp only [hpf] at h2
        split at h2
        · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h2
          cases dst with
          | none =>
            cases o1 with
            | ret v =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hShape
            | normal =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hShape
            | brk => simp at h3
            | cont => simp at h3
          | some d =>
            have hd : d ≠ t := by
              intro e'; subst e'; simp [Stmt.writesU32Only] at hw'
            cases o1 with
            | ret v =>
              cases v with
              | none => simp at h3
              | some value =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                rcases hShape with ⟨old, hlt, hold⟩
                have hNe : t ≠ d := Ne.symm hd
                exact ⟨old, hlt, by simpa [Locals.upd, hNe] using hold⟩
            | normal => simp at h3
            | brk => simp at h3
            | cont => simp at h3
        · simp at h2
    | callInd dst f args =>
      have hw' := hw
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at hExec
      obtain ⟨vf, -, h2⟩ := hExec
      cases vf with
      | int _ fid =>
        obtain ⟨vs, -, h3⟩ := h2
        cases hpf : p fid with
        | none => simp [hpf] at h3
        | some fn =>
          simp only [hpf] at h3
          split at h3
          · obtain ⟨⟨o1, s1⟩, -, h3⟩ := bind_ok_inv h3
            cases dst with
            | none =>
              cases o1 with
              | ret v =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hShape
              | normal =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hShape
              | brk => simp at h3
              | cont => simp at h3
            | some d =>
              have hd : d ≠ t := by
                intro e'; subst e'; simp [Stmt.writesU32Only] at hw'
              cases o1 with
              | ret v =>
                cases v with
                | none => simp at h3
                | some value =>
                  simp only [pure, Res.pure_eq] at h3
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                  rcases hShape with ⟨old, hlt, hold⟩
                  have hNe : t ≠ d := Ne.symm hd
                  exact ⟨old, hlt, by simpa [Locals.upd, hNe] using hold⟩
              | normal => simp at h3
              | brk => simp at h3
              | cont => simp at h3
          · simp at h3
      | _ => simp [Res.bind] at h2
    | seq a b =>
      simp only [Stmt.writesU32Only, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv hExec
      have hShape1 := ih s a t o1 s1 hw.1 ha hShape
      cases o1 with
      | normal => exact ih s1 b t o s' hw.2 h2 hShape1
      | ret v | brk | cont =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact hShape1
    | ite c a b =>
      simp only [Stmt.writesU32Only, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨vc, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      cases bc
      · exact ih s b t o s' hw.2 h3 hShape
      · exact ih s a t o s' hw.1 h3 hShape
    | loop body step =>
      simp only [Stmt.writesU32Only, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, hbody, hrest⟩ := bind_ok_inv hExec
      have hShape1 := ih s body t o1 s1 hw.1 hbody hShape
      cases o1 with
      | brk | ret _ =>
        simp only [pure, Res.pure_eq] at hrest
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest)
        exact hShape1
      | normal | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hrec⟩ := bind_ok_inv hrest
        have hShape2 := ih s1 step t o2 s2 hw.2 hstep hShape1
        cases o2 with
        | normal =>
          have hwLoop : Stmt.writesU32Only t (.loop body step) = true := by
            simp [Stmt.writesU32Only, hw.1, hw.2]
          exact ih s2 (.loop body step) t o s' hwLoop hrec hShape2
        | ret v => simp at hrec
        | brk => simp at hrec
        | cont => simp at hrec

/-- Terminating executions of a statement whose writes to `t` are all `u32`
    casts preserve `t`'s `u32` shape. -/
theorem ExS.writesU32Only_shape_lt {p : Prog} {s : State} {st : Stmt} {t : Nat}
    {o : Outcome} {s' : State} (h : ExS p s st o s')
    (hw : st.writesU32Only t = true) (hShape : ∃ m, m < 4294967296 ∧ s.locals t = some (.int IntTy.u32 m)) :
    ∃ m, m < 4294967296 ∧ s'.locals t = some (.int IntTy.u32 m) := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_writesU32Only_lt p K s st t o s' hw (hK K (Nat.le_refl K)) hShape

/-! ### Memory purity

`memPure` is the syntactic dual of `writesLocal`: `true` means the statement has
no `store` and no `call`, so its execution cannot change memory at all. This is
all that is needed for the ring-path frame, because every memory write in
`l3Body` sits in the two clip blocks, which already have exact `s'.mem`
postconditions. -/

def memPure : Stmt → Bool
  | .skip => true
  | .set _ _ => true
  | .eval _ => true
  | .store _ _ _ => false
  | .call _ _ _ => false
  | .callInd _ _ _ => false
  | .seq a b => memPure a && memPure b
  | .ite _ a b => memPure a && memPure b
  | .loop b s => memPure b && memPure s
  | .brk => true
  | .cont => true
  | .ret _ => true

theorem memPure_frame (p : Prog) : ∀ (fuel : Nat) (s : State) (st : Stmt)
    (o : Outcome) (s' : State), memPure st = true →
    execStmt p fuel s st = .ok (o, s') → s'.mem = s.mem := by
  intro fuel
  induction fuel with
  | zero => intro s st o s' _ h; simp [execStmt] at h
  | succ n ih =>
    intro s st o s' hw hExec
    cases st with
    | skip | brk | cont =>
      simp only [execStmt] at hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec); rfl
    | ret e =>
      cases e with
      | none => simp only [execStmt] at hExec; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec); rfl
      | some e =>
        simp only [execStmt] at hExec
        obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2); rfl
    | set i e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2); rfl
    | eval e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2); rfl
    | store ty a e => simp [memPure] at hw
    | call dst f args => simp [memPure] at hw
    | callInd dst f args => simp [memPure] at hw
    | seq a b =>
      simp only [memPure, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv hExec
      have ha' := ih s a o1 s1 hw.1 ha
      cases o1 with
      | normal =>
        have hb := ih s1 b o s' hw.2 h2
        exact hb.trans ha'
      | ret v =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact ha'
      | brk =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact ha'
      | cont =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact ha'
    | ite c a b =>
      simp only [memPure, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨vc, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      split at h3
      · exact ih s a o s' hw.1 h3
      · exact ih s b o s' hw.2 h3
    | loop body step =>
      simp only [memPure, Bool.and_eq_true] at hw
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, hb, hrest⟩ := bind_ok_inv hExec
      have hb' : s1.mem = s.mem := ih s body o1 s1 hw.1 hb
      cases o1 with
      | brk => simp only [pure, Res.pure_eq] at hrest; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest); exact hb'
      | ret v => simp only [pure, Res.pure_eq] at hrest; obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest); exact hb'
      | normal =>
        obtain ⟨⟨o2, s2⟩, hstep, hloop⟩ := bind_ok_inv hrest
        have hstep' : s2.mem = s1.mem := ih s1 step o2 s2 hw.2 hstep
        cases o2 with
        | normal =>
          have h3 : s'.mem = s2.mem := ih s2 (.loop body step) o s' (by simpa [memPure] using hw) hloop
          rw [h3, hstep', hb']
        | _ => simp at hloop
      | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hloop⟩ := bind_ok_inv hrest
        have hstep' : s2.mem = s1.mem := ih s1 step o2 s2 hw.2 hstep
        cases o2 with
        | normal =>
          have h3 : s'.mem = s2.mem := ih s2 (.loop body step) o s' (by simpa [memPure] using hw) hloop
          rw [h3, hstep', hb']
        | _ => simp at hloop

/-- Eventual form of `memPure_frame`: a memory-pure statement preserves memory. -/
theorem ExS.mem_pure {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (hw : memPure st = true) : s'.mem = s.mem := by
  obtain ⟨K, hK⟩ := h
  exact memPure_frame p K s st o s' hw (hK K (Nat.le_refl K))

/-- `evalExpr`, `evalArgs` and `execStmt` are monotone in fuel: a successful run
    at fuel `k` also succeeds, identically, at any larger fuel. -/
theorem fuel_mono (p : Prog) : ∀ k,
    (∀ (s : State) (e : Expr) (v : Val), evalExpr p k s e = .ok v →
      ∀ n, k ≤ n → evalExpr p n s e = .ok v) ∧
    (∀ (s : State) (es : List Expr) (vs : List Val), evalArgs p k s es = .ok vs →
      ∀ n, k ≤ n → evalArgs p n s es = .ok vs) ∧
    (∀ (s : State) (st : Stmt) (o : Outcome) (s' : State),
      execStmt p k s st = .ok (o, s') → ∀ n, k ≤ n → execStmt p n s st = .ok (o, s')) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun s e v h => by simp [evalExpr] at h,
            fun s es vs h => by cases es <;> simp [evalArgs] at h,
            fun s st o s' h => by simp [execStmt] at h⟩
  | succ k ih =>
    obtain ⟨ihE, ihA, ihS⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro s e v h n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : k ≤ m := by omega
      cases e with
      | const v' => simpa [evalExpr] using h
      | var i => simpa [evalExpr] using h
      | load ty a =>
        simp only [evalExpr] at h ⊢
        obtain ⟨pa, ha, hl⟩ := bind_ok_inv h
        rw [ihE s a pa ha m hm]; exact hl
      | index base idx elem =>
        simp only [evalExpr] at h ⊢
        obtain ⟨pb, hb, h2⟩ := bind_ok_inv h
        obtain ⟨vi, hi, h3⟩ := bind_ok_inv h2
        rw [ihE s base pb hb m hm, ihE s idx vi hi m hm]; exact h3
      | field base off =>
        simp only [evalExpr] at h ⊢
        obtain ⟨pb, hb, h2⟩ := bind_ok_inv h
        rw [ihE s base pb hb m hm]; exact h2
      | bin op t a b =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        obtain ⟨vb, hbb, h3⟩ := bind_ok_inv h2
        rw [ihE s a va ha m hm, ihE s b vb hbb m hm]; exact h3
      | un op t a =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        rw [ihE s a va ha m hm]; exact h2
      | cast t a =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        rw [ihE s a va ha m hm]; exact h2
      | land a b =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        obtain ⟨ba, hba, h3⟩ := bind_ok_inv h2
        rw [ihE s a va ha m hm]
        simp only [Res.bind_ok, Res.bind_eq]
        rw [hba]
        cases ba with
        | false => simp only [Res.bind_ok, Res.bind_eq] at h3 ⊢; exact h3
        | true =>
          simp only [Res.bind_ok, Res.bind_eq] at h3 ⊢
          obtain ⟨vb, hb, h4⟩ := bind_ok_inv h3
          obtain ⟨bb, hbb, h5⟩ := bind_ok_inv h4
          rw [ihE s b vb hb m hm]; simp only [Res.bind_ok, Res.bind_eq]; rw [hbb]; exact h5
      | lor a b =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        obtain ⟨ba, hba, h3⟩ := bind_ok_inv h2
        rw [ihE s a va ha m hm]
        simp only [Res.bind_ok, Res.bind_eq]
        rw [hba]
        cases ba with
        | true => simp only [Res.bind_ok, Res.bind_eq] at h3 ⊢; exact h3
        | false =>
          simp only [Res.bind_ok, Res.bind_eq] at h3 ⊢
          obtain ⟨vb, hb, h4⟩ := bind_ok_inv h3
          obtain ⟨bb, hbb, h5⟩ := bind_ok_inv h4
          rw [ihE s b vb hb m hm]; simp only [Res.bind_ok, Res.bind_eq]; rw [hbb]; exact h5
      | cond c a b =>
        simp only [evalExpr] at h ⊢
        obtain ⟨vc, hc, h2⟩ := bind_ok_inv h
        obtain ⟨bc, hbc, h3⟩ := bind_ok_inv h2
        rw [ihE s c vc hc m hm]
        simp only [Res.bind_ok, Res.bind_eq]
        rw [hbc]
        cases bc with
        | true => exact ihE s a v h3 m hm
        | false => exact ihE s b v h3 m hm
      | memcmp pa pb pn =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        obtain ⟨vb, hb, h3⟩ := bind_ok_inv h2
        obtain ⟨vn, hn2, h4⟩ := bind_ok_inv h3
        rw [ihE s pa va ha m hm, ihE s pb vb hb m hm, ihE s pn vn hn2 m hm]
        exact h4
      | strlen pa =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        rw [ihE s pa va ha m hm]; exact h2
      | fma a b c =>
        simp only [evalExpr] at h ⊢
        obtain ⟨va, ha, h2⟩ := bind_ok_inv h
        obtain ⟨vb, hb, h3⟩ := bind_ok_inv h2
        obtain ⟨vc, hc, h4⟩ := bind_ok_inv h3
        rw [ihE s a va ha m hm, ihE s b vb hb m hm, ihE s c vc hc m hm]
        exact h4
      | call f args =>
        simp only [evalExpr] at h ⊢
        obtain ⟨vs, hvs, h2⟩ := bind_ok_inv h
        rw [ihA s args vs hvs m hm]
        cases hpf : p f with
        | none => simp [hpf] at h2
        | some fn =>
          simp only [hpf] at h2 ⊢
          by_cases hlen : fn.params.length = vs.length
          · simp only [hlen, ite_true, Res.bind_ok, Res.bind_eq] at h2 ⊢
            obtain ⟨⟨o1, s1⟩, he, h3⟩ := bind_ok_inv h2
            rw [ihS ⟨frameLocals fn.params vs, s.mem, true⟩ fn.body o1 s1 he m hm]
            cases o1 with
            | ret vo => cases vo <;> simpa [Res.pure_eq] using h3
            | normal => simp at h3
            | brk => simp at h3
            | cont => simp at h3
          · simp only [hlen, ite_false] at h2
            simp at h2
      | callW f args =>
        simp only [evalExpr] at h ⊢
        obtain ⟨vs, hvs, h2⟩ := bind_ok_inv h
        rw [ihA s args vs hvs m hm]
        cases hpf : p f with
        | none => simp [hpf] at h2
        | some fn =>
          simp only [hpf] at h2 ⊢
          by_cases hlen : fn.params.length = vs.length
          · simp only [hlen, ite_true, Res.bind_ok, Res.bind_eq] at h2 ⊢
            obtain ⟨⟨o1, s1⟩, he, h3⟩ := bind_ok_inv h2
            rw [ihS ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o1 s1 he m hm]
            cases o1 with
            | ret vo => cases vo <;> simpa [Res.pure_eq] using h3
            | normal => simp at h3
            | brk => simp at h3
            | cont => simp at h3
          · simp only [hlen, ite_false] at h2
            simp at h2
      | callInd f args =>
        simp only [evalExpr, Res.bind_eq, bind_ok_iff] at h ⊢
        obtain ⟨vf, hvf, h2⟩ := h
        cases hvfi : vf with
        | int t fid =>
          rw [hvfi] at hvf
          rw [ihE s f (.int t fid) hvf m hm]
          obtain ⟨vs, hvs, h3⟩ := h2
          rw [ihA s args vs hvs m hm]
          cases hpf : p fid with
          | none => simp [hpf, hvfi] at h3 ⊢
          | some fn =>
            simp [hpf, hvfi] at h3 ⊢
            by_cases hlen : fn.params.length = vs.length
            · simp only [hlen, ite_true, Res.bind_ok, Res.bind_eq] at h3 ⊢
              obtain ⟨⟨o1, s1⟩, he, h4⟩ := bind_ok_inv h3
              rw [ihS ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o1 s1 he m hm]
              cases o1 with
              | ret vo => cases vo <;> simpa [Res.pure_eq] using h4
              | normal => simp at h4
              | brk => simp at h4
              | cont => simp at h4
            · simp only [hlen, ite_false] at h3
              simp at h3
        | _ => simp [hvfi, Res.bind] at h2
    · intro s es vs h n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : k ≤ m := by omega
      cases es with
      | nil => simpa [evalArgs] using h
      | cons e es' =>
        simp only [evalArgs] at h ⊢
        obtain ⟨v, hv, h2⟩ := bind_ok_inv h
        obtain ⟨vs', hvs, h3⟩ := bind_ok_inv h2
        rw [ihE s e v hv m hm, ihA s es' vs' hvs m hm]; exact h3
    · intro s st o s' h n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : k ≤ m := by omega
      cases st with
      | skip => simpa [execStmt] using h
      | brk => simpa [execStmt] using h
      | cont => simpa [execStmt] using h
      | ret e =>
        cases e with
        | none => simpa [execStmt] using h
        | some e =>
          simp only [execStmt] at h ⊢
          obtain ⟨v, hv, h2⟩ := bind_ok_inv h
          rw [ihE s e v hv m hm]; exact h2
      | set i e =>
        simp only [execStmt] at h ⊢
        obtain ⟨v, hv, h2⟩ := bind_ok_inv h
        rw [ihE s e v hv m hm]; exact h2
      | eval e =>
        simp only [execStmt] at h ⊢
        obtain ⟨v, hv, h2⟩ := bind_ok_inv h
        rw [ihE s e v hv m hm]; exact h2
      | store ty a e =>
        simp only [execStmt] at h ⊢
        obtain ⟨pa, ha, h2⟩ := bind_ok_inv h
        obtain ⟨v, hv, h3⟩ := bind_ok_inv h2
        obtain ⟨u, hu, h4⟩ := bind_ok_inv h3
        obtain ⟨mm, hm2, h5⟩ := bind_ok_inv h4
        rw [ihE s a pa ha m hm, ihE s e v hv m hm]
        simp only [Res.bind_ok, Res.bind_eq]
        simp only [Res.bind_ok, Res.bind_eq, hu, hm2, Res.pure_eq] at h5 ⊢
        obtain ⟨rfl, hst⟩ := Prod.mk.inj (Res.ok.inj h5)
        rw [hst]
      | call dst f args =>
        simp only [execStmt] at h ⊢
        obtain ⟨vs, hvs, h2⟩ := bind_ok_inv h
        rw [ihA s args vs hvs m hm]
        cases hpf : p f with
        | none => simp [hpf] at h2
        | some fn =>
          simp only [hpf] at h2 ⊢
          by_cases hlen : fn.params.length = vs.length
          · simp only [hlen, ite_true, Res.bind_ok, Res.bind_eq] at h2 ⊢
            obtain ⟨⟨o1, s1⟩, he, h3⟩ := bind_ok_inv h2
            rw [ihS ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o1 s1 he m hm]
            simp only [Res.bind_ok, Res.bind_eq] at h3 ⊢
            cases o1 <;> cases dst <;> simp_all [Res.pure_eq]
          · simp only [hlen, ite_false] at h2
            simp at h2
      | callInd dst f args =>
        simp only [execStmt, Res.bind_eq, bind_ok_iff] at h ⊢
        obtain ⟨vf, hvf, h2⟩ := h
        cases hvfi : vf with
        | int t fid =>
          rw [hvfi] at hvf
          rw [ihE s f (.int t fid) hvf m hm]
          obtain ⟨vs, hvs, h3⟩ := h2
          rw [ihA s args vs hvs m hm]
          cases hpf : p fid with
          | none => simp [hpf, hvfi] at h3 ⊢
          | some fn =>
            simp [hpf, hvfi] at h3 ⊢
            by_cases hlen : fn.params.length = vs.length
            · simp only [hlen, ite_true, Res.bind_ok, Res.bind_eq] at h3 ⊢
              obtain ⟨⟨o1, s1⟩, he, h4⟩ := bind_ok_inv h3
              rw [ihS ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body o1 s1 he m hm]
              simp only [Res.bind_ok, Res.bind_eq] at h4 ⊢
              cases o1 <;> cases dst <;> simp_all [Res.pure_eq]
            · simp only [hlen, ite_false] at h3
              simp at h3
        | _ => simp [hvfi, Res.bind] at h2
      | seq a b =>
        simp only [execStmt] at h ⊢
        obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv h
        rw [ihS s a o1 s1 ha m hm]
        simp only [Res.bind_ok, Res.bind_eq]
        cases o1 with
        | normal =>
          rw [ihS s1 b o s' h2 m hm]
        | ret v => simpa using h2
        | brk => simpa using h2
        | cont => simpa using h2
      | ite c a b =>
        simp only [execStmt] at h ⊢
        obtain ⟨vc, hc, h2⟩ := bind_ok_inv h
        obtain ⟨bc, hbc, h3⟩ := bind_ok_inv h2
        rw [ihE s c vc hc m hm]
        simp only [Res.bind_ok, Res.bind_eq] at h2 h3 ⊢
        rw [hbc]
        cases bc with
        | true =>
          simpa only [Res.bind_ok, ite_true] using ihS s a o s' h3 m hm
        | false =>
          simp only [Res.bind_ok] at h3 ⊢
          rw [if_neg (by decide)]
          rw [ihS s b o s' h3 m hm]
      | loop body step =>
        simp only [execStmt] at h ⊢
        obtain ⟨⟨o1, s1⟩, hb, h2⟩ := bind_ok_inv h
        rw [ihS s body o1 s1 hb m hm]
        simp only [Res.bind_ok, Res.bind_eq]
        cases o1 with
        | brk => simpa using h2
        | ret v => simpa using h2
        | normal =>
          simp only [Res.bind_ok, Res.bind_eq] at h2 ⊢
          obtain ⟨⟨o2, s2⟩, hst, h3⟩ := bind_ok_inv h2
          rw [ihS s1 step o2 s2 hst m hm]
          simp only [Res.bind_ok, Res.bind_eq]
          cases o2 with
          | normal => rw [ihS s2 (.loop body step) o s' h3 m hm]
          | ret v => simp at h3
          | brk => simp at h3
          | cont => simp at h3
        | cont =>
          simp only [Res.bind_ok, Res.bind_eq] at h2 ⊢
          obtain ⟨⟨o2, s2⟩, hst, h3⟩ := bind_ok_inv h2
          rw [ihS s1 step o2 s2 hst m hm]
          simp only [Res.bind_ok, Res.bind_eq]
          cases o2 with
          | normal => rw [ihS s2 (.loop body step) o s' h3 m hm]
          | ret v => simp at h3
          | brk => simp at h3
          | cont => simp at h3
/-- Inversion for `seq`, with the outcome split: either `a` runs normally and
    `b` runs, or `a` terminates abruptly and `b` never runs. -/
theorem ExS.seq_inv {p : Prog} {s : State} {a b : Stmt} {r : Outcome} {s2 : State}
    (h : ExS p s (.seq a b) r s2) :
    (∃ s1, ExS p s a .normal s1 ∧ ExS p s1 b r s2) ∨
    (∃ s1 o, ExS p s a o s1 ∧ o ≠ .normal ∧ r = o ∧ s2 = s1) := by
  obtain ⟨K, hK⟩ := h
  have hstep : execStmt p (K + 1) s (.seq a b) = .ok (r, s2) := hK (K + 1) (by omega)
  simp only [execStmt] at hstep
  obtain ⟨⟨o1, s1⟩, ha, hb⟩ := bind_ok_inv hstep
  cases o1 with
  | normal =>
    left
    exact ⟨s1, ⟨K, fun n hn => (fuel_mono p K).2.2 s a .normal s1 ha n hn⟩,
      ⟨K, fun n hn => (fuel_mono p K).2.2 s1 b r s2 hb n hn⟩⟩
  | ret v =>
    right
    refine ⟨s1, .ret v, ⟨K, fun n hn => (fuel_mono p K).2.2 s a (.ret v) s1 ha n hn⟩,
      by simp, ?_, ?_⟩
    · simp only [Res.pure_eq] at hb
      exact congrArg Prod.fst (Res.ok.inj hb).symm
    · simp only [Res.pure_eq] at hb
      exact congrArg Prod.snd (Res.ok.inj hb).symm
  | brk =>
    right
    refine ⟨s1, .brk, ⟨K, fun n hn => (fuel_mono p K).2.2 s a .brk s1 ha n hn⟩,
      by simp, ?_, ?_⟩
    · simp only [Res.pure_eq] at hb
      exact congrArg Prod.fst (Res.ok.inj hb).symm
    · simp only [Res.pure_eq] at hb
      exact congrArg Prod.snd (Res.ok.inj hb).symm
  | cont =>
    right
    refine ⟨s1, .cont, ⟨K, fun n hn => (fuel_mono p K).2.2 s a .cont s1 ha n hn⟩,
      by simp, ?_, ?_⟩
    · simp only [Res.pure_eq] at hb
      exact congrArg Prod.fst (Res.ok.inj hb).symm
    · simp only [Res.pure_eq] at hb
      exact congrArg Prod.snd (Res.ok.inj hb).symm

/-- Decompose a `seq` chain of three statements. -/
theorem ExS.seq3_inv {p : Prog} {s : State} {a b c : Stmt} {r : Outcome} {s2 : State}
    (h : ExS p s (.seq a (.seq b c)) r s2) :
    (∃ s1 sm2, ExS p s a .normal s1 ∧ ExS p s1 b .normal sm2 ∧ ExS p sm2 c r s2) ∨
    (∃ s1 o, ExS p s a o s1 ∧ o ≠ .normal ∧ r = o ∧ s2 = s1) ∨
    (∃ s1 s1' o, ExS p s a .normal s1 ∧ ExS p s1 b o s1' ∧ o ≠ .normal ∧ r = o ∧ s2 = s1') := by
  rcases ExS.seq_inv h with ⟨sm, ha, hbc⟩ | ⟨sm, o, ha, hne, hr, hs⟩
  · rcases ExS.seq_inv hbc with ⟨sm2, hb, hc⟩ | ⟨sm2, o, hb, hne, hr, hs⟩
    · exact Or.inl ⟨sm, sm2, ha, hb, hc⟩
    · exact Or.inr (Or.inr ⟨sm, sm2, o, ha, hb, hne, hr, hs⟩)
  · exact Or.inr (Or.inl ⟨sm, o, ha, hne, hr, hs⟩)

end Obj.C
