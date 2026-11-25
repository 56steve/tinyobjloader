import Obj.C.Semantics
/-!
# Execution preserves the memory shape

No MiniC statement allocates, frees or resizes a block: `store` rewrites bytes
in place and expression evaluation never returns a memory.  Hence after any
successful execution every block exists iff it existed before, with the same
length.
-/
namespace Obj.C

def Shape (m m' : Mem) : Prop := ∀ b, (m b).map List.length = (m' b).map List.length

theorem shape_refl (m : Mem) : Shape m m := fun _ => rfl
theorem shape_trans {m1 m2 m3 : Mem} (h1 : Shape m1 m2) (h2 : Shape m2 m3) : Shape m1 m3 :=
  fun b => (h1 b).trans (h2 b)

theorem bind_ok_iff {α β} (x : Res α) (f : α → Res β) (r : β) :
    x.bind f = .ok r ↔ ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x <;> simp [Res.bind]

theorem writeBytes_shape (m m' : Mem) (b o : Nat) (bs : List UInt8) (h : writeBytes m b o bs = .ok m') :
    Shape m m' := by
  unfold writeBytes at h
  cases hb : m b with
  | none => simp only [hb] at h; cases h
  | some blk =>
    simp only [hb] at h
    by_cases hl : o + bs.length ≤ blk.length
    · rw [if_pos hl] at h
      cases h
      intro b'
      by_cases e : b' = b
      · subst e; simp [Mem.upd, hb]; try omega
      · simp [Mem.upd, e]
    · rw [if_neg hl] at h; cases h

theorem store_shape (m m' : Mem) (ty : Ty) (pv v : Val) (h : store m ty pv v = .ok m') : Shape m m' := by
  unfold store at h
  split at h
  · split at h
    · exact writeBytes_shape _ _ _ _ _ h
    · cases h
  · exact writeBytes_shape _ _ _ _ _ h
  · exact writeBytes_shape _ _ _ _ _ h
  · exact writeBytes_shape _ _ _ _ _ h
  · cases h

theorem exec_shape (p : Prog) : ∀ fuel s st o s', execStmt p fuel s st = .ok (o, s') → Shape s.mem s'.mem := by
  intro fuel
  induction fuel with
  | zero => intro s st o s' h; simp [execStmt] at h
  | succ n ih =>
    intro s st o s' h
    cases st with
    | skip => simp only [execStmt, Res.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact shape_refl _
    | brk => simp only [execStmt, Res.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact shape_refl _
    | cont => simp only [execStmt, Res.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact shape_refl _
    | set i e =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h; exact shape_refl _
    | eval e =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, rfl⟩ := h; exact shape_refl _
    | ret e =>
      cases e with
      | none => simp only [execStmt, Res.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact shape_refl _
      | some e =>
        simp only [execStmt, Res.bind_eq, bind_ok_iff, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, _, rfl⟩ := h; exact shape_refl _
    | store ty a e =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, _, _, m, hm, _, rfl⟩ := h
      exact store_shape _ _ _ _ _ hm
    | seq a b =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨⟨o1, s1⟩, h1, h2⟩ := h
      have := ih _ _ _ _ h1
      cases o1 <;> simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h2
      all_goals first
        | (rw [← h2.2]; exact this)
        | exact shape_trans this (ih _ _ _ _ h2)
    | ite c a b =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨_, _, _, _, h2⟩ := h
      split at h2 <;> exact ih _ _ _ _ h2
    | loop body step =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨⟨o1, s1⟩, h1, h2⟩ := h
      have := ih _ _ _ _ h1
      cases o1 <;> simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq, bind_ok_iff] at h2
      all_goals first
        | (rw [← h2.2]; exact this)
        | (obtain ⟨⟨o2, s2⟩, h3, h4⟩ := h2
           have h5 := ih _ _ _ _ h3
           cases o2 <;> simp at h4
           exact shape_trans this (shape_trans h5 (ih _ _ _ _ h4)))
    | call dst f args =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨vs, _, h2⟩ := h
      split at h2
      · cases h2
      · split at h2
        · simp only [bind_ok_iff] at h2
          obtain ⟨⟨o1, s1⟩, h3, h4⟩ := h2
          have := ih _ _ _ _ h3
          split at h4 <;> (try simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h4)
          all_goals first
            | (rw [← h4.2]; exact this)
            | cases h4
        · cases h2
    | callInd dst f args =>
      simp only [execStmt, Res.bind_eq, bind_ok_iff] at h
      obtain ⟨vf, _, h2⟩ := h
      cases vf with
      | int _ fid =>
        obtain ⟨vs, _, h3⟩ := h2
        cases hp : p fid with
        | none => simp [hp] at h3
        | some fn =>
          simp only [hp] at h3
          split at h3
          · simp only [bind_ok_iff] at h3
            obtain ⟨⟨o1, s1⟩, h4, h5⟩ := h3
            have := ih _ _ _ _ h4
            split at h5 <;> (try simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h5)
            all_goals first
              | (rw [← h5.2]; exact this)
              | cases h5
          · cases h3
      | _ => simp at h2

/-- Corollary: a block that existed keeps existing with the same length. -/
theorem exec_block (p : Prog) (fuel : Nat) (s s' : State) (st : Stmt) (o : Outcome)
    (h : execStmt p fuel s st = .ok (o, s')) (b : Nat) (B : Block) (hb : s.mem b = some B) :
    ∃ B', s'.mem b = some B' ∧ B'.length = B.length := by
  have := exec_shape p fuel s st o s' h b
  rw [hb] at this
  cases h' : s'.mem b with
  | none => rw [h'] at this; cases this
  | some B' => rw [h'] at this; simp at this; exact ⟨B', rfl, this.symm⟩

end Obj.C
