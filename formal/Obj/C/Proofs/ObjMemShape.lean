import Obj.C.Proofs.ObjFrame
import Obj.C.Lemmas
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Memory shape is invariant

MiniC never allocates or frees: a store overwrites bytes inside an existing
block. So every execution keeps each block's presence and length. This lets
callers reuse a scratch block after any call without tracking its length
through the callee's postcondition. -/

/-- Same blocks, same lengths. -/
def MemShape (m m' : Mem) : Prop := ∀ x, (m' x).map List.length = (m x).map List.length

theorem MemShape.refl (m : Mem) : MemShape m m := fun _ => rfl

theorem MemShape.trans {a b c : Mem} (h1 : MemShape a b) (h2 : MemShape b c) : MemShape a c :=
  fun x => (h2 x).trans (h1 x)

theorem writeBytes_shape (m : Mem) (b o : Nat) (bs : List UInt8) (m' : Mem)
    (h : writeBytes m b o bs = .ok m') : MemShape m m' := by
  unfold writeBytes at h
  cases hb : m b with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h
    split at h
    · rename_i hl
      have h' := (Res.ok.inj h).symm
      subst h'
      intro x
      by_cases hx : x = b
      · subst hx
        rw [Mem.upd_same, hb]
        simp only [Option.map_some]
        congr 1
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      · rw [Mem.upd_ne _ _ hx]
    · simp at h

theorem store_shape (m : Mem) (ty : Ty) (pa v : Val) (m' : Mem)
    (h : store m ty pa v = .ok m') : MemShape m m' := by
  unfold store at h
  split at h
  · split at h
    · exact writeBytes_shape _ _ _ _ _ h
    · simp at h
  · exact writeBytes_shape _ _ _ _ _ h
  · exact writeBytes_shape _ _ _ _ _ h
  · exact writeBytes_shape _ _ _ _ _ h
  · simp at h

theorem execStmt_shape (p : Prog) : ∀ (fuel : Nat) (s : State) (st : Stmt) (o : Outcome)
    (s' : State), execStmt p fuel s st = .ok (o, s') → MemShape s.mem s'.mem := by
  intro fuel
  induction fuel with
  | zero => intro s st o s' h; simp [execStmt] at h
  | succ n ih =>
    intro s st o s' hExec
    cases st with
    | skip | brk | cont =>
      simp only [execStmt] at hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
      exact MemShape.refl _
    | ret e =>
      cases e with
      | none =>
        simp only [execStmt] at hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hExec)
        exact MemShape.refl _
      | some e =>
        simp only [execStmt] at hExec
        obtain ⟨v, -, hResult⟩ := bind_ok_inv hExec
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
        exact MemShape.refl _
    | set i e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, hResult⟩ := bind_ok_inv hExec
      simp only [pure, Res.pure_eq] at hResult
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hResult)
      exact MemShape.refl _
    | store ty a e =>
      simp only [execStmt] at hExec
      obtain ⟨pa, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨v, -, h3⟩ := bind_ok_inv h2
      obtain ⟨u, -, h4⟩ := bind_ok_inv h3
      obtain ⟨m, hm, h5⟩ := bind_ok_inv h4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h5)
      exact store_shape _ _ _ _ _ hm
    | eval e =>
      simp only [execStmt] at hExec
      obtain ⟨v, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
      exact MemShape.refl _
    | call dst f args =>
      simp only [execStmt] at hExec
      obtain ⟨vs, -, h2⟩ := bind_ok_inv hExec
      cases hpf : p f with
      | none => simp [hpf] at h2
      | some fn =>
        simp only [hpf] at h2
        split at h2
        · obtain ⟨⟨o1, s1⟩, hbody, h3⟩ := bind_ok_inv h2
          have hsh := ih _ _ _ _ hbody
          cases dst with
          | none =>
            cases o1 with
            | ret v =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hsh
            | normal =>
              simp only [pure, Res.pure_eq] at h3
              obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
              exact hsh
            | brk => simp at h3
            | cont => simp at h3
          | some d =>
            cases o1 with
            | ret v =>
              cases v with
              | none => simp at h3
              | some value =>
                simp only [pure, Res.pure_eq] at h3
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h3)
                exact hsh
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
          · obtain ⟨⟨o1, s1⟩, hbody, h4⟩ := bind_ok_inv h3
            have hsh := ih _ _ _ _ hbody
            cases dst with
            | none =>
              cases o1 with
              | ret v =>
                simp only [pure, Res.pure_eq] at h4
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h4)
                exact hsh
              | normal =>
                simp only [pure, Res.pure_eq] at h4
                obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h4)
                exact hsh
              | brk => simp at h4
              | cont => simp at h4
            | some d =>
              cases o1 with
              | ret v =>
                cases v with
                | none => simp at h4
                | some value =>
                  simp only [pure, Res.pure_eq] at h4
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h4)
                  exact hsh
              | normal => simp at h4
              | brk => simp at h4
              | cont => simp at h4
          · simp at h3
      | _ => simp [Res.bind] at h2
    | seq a b =>
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, ha, h2⟩ := bind_ok_inv hExec
      have h1 := ih s a o1 s1 ha
      cases o1 with
      | normal => exact h1.trans (ih s1 b o s' h2)
      | ret v | brk | cont =>
        simp only [pure, Res.pure_eq] at h2
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj h2)
        exact h1
    | ite c a b =>
      simp only [execStmt] at hExec
      obtain ⟨vc, -, h2⟩ := bind_ok_inv hExec
      obtain ⟨bc, -, h3⟩ := bind_ok_inv h2
      cases bc
      · exact ih s b o s' h3
      · exact ih s a o s' h3
    | loop body step =>
      simp only [execStmt] at hExec
      obtain ⟨⟨o1, s1⟩, hbody, hrest⟩ := bind_ok_inv hExec
      have h1 := ih s body o1 s1 hbody
      cases o1 with
      | brk | ret _ =>
        simp only [pure, Res.pure_eq] at hrest
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Res.ok.inj hrest)
        exact h1
      | normal | cont =>
        obtain ⟨⟨o2, s2⟩, hstep, hrec⟩ := bind_ok_inv hrest
        have h2 := ih s1 step o2 s2 hstep
        cases o2 with
        | normal => exact h1.trans (h2.trans (ih s2 _ o s' hrec))
        | ret v => simp at hrec
        | brk => simp at hrec
        | cont => simp at hrec

/-- **Executions preserve the memory shape.** -/
theorem ExS.shape {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') : MemShape s.mem s'.mem := by
  obtain ⟨K, hK⟩ := h
  exact execStmt_shape p K s st o s' (hK K (Nat.le_refl K))

/-- A block present with at least `n` bytes stays so. -/
theorem ExS.block_len {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ExS p s st o s') (b : Nat) (blk : Block) (hb : s.mem b = some blk) :
    ∃ blk', s'.mem b = some blk' ∧ blk'.length = blk.length := by
  have := ExS.shape h b
  rw [hb] at this
  cases h' : s'.mem b with
  | none => rw [h'] at this; simp at this
  | some blk' =>
    rw [h'] at this
    exact ⟨blk', rfl, by simpa using this⟩

end Obj.C.Proofs
