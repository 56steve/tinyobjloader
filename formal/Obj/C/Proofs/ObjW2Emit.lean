import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Exp
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Byte-emitting counted loops (loops 4–8 of `tobj_w2_emit`) -/

def runOut (G : Nat → List Nat) (lo i : Nat) : List Nat := (List.range' lo (i - lo)).flatMap G

theorem runOut_succ (G : Nat → List Nat) (lo i : Nat) (h : lo ≤ i) :
    runOut G lo (i + 1) = runOut G lo i ++ G i := by
  unfold runOut
  rw [show i + 1 - lo = (i - lo) + 1 from by omega, List.range'_concat]
  simp [List.flatMap_append, show lo + (i - lo) = i from by omega]

theorem runOut_len (G : Nat → List Nat) (hG : ∀ i, (G i).length ≤ 2) (lo : Nat) :
    ∀ i, lo ≤ i → (runOut G lo i).length ≤ 2 * (i - lo) := by
  intro i hi
  induction i with
  | zero => simp [runOut]
  | succ i ih =>
    by_cases h : lo ≤ i
    · rw [runOut_succ G lo i h, List.length_append]
      have := ih h; have := hG i; omega
    · have : lo = i + 1 := by omega
      subst this; simp [runOut]

/-- Context of an emitting loop: `w2` state plus fixed locals (all but `c`). -/
def ELInv (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (c : Nat) (L0 : Locals) (m0 : Mem)
    (out0 : List Nat) (G : Nat → List Nat) (lo : Nat) (i : Nat) (s : State) : Prop :=
  WS wb bufv cap blk0 s (out0 ++ runOut G lo i) ∧ s.locals c = some (.int ⟨32, true⟩ i) ∧
  (∀ j, j ≠ c → s.locals j = L0 j) ∧ W2Fr wb bufv m0 s.mem

theorem emit_loop (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (c : Nat) (L0 : Locals) (m0 : Mem)
    (out0 : List Nat) (G : Nat → List Nat) (hG : ∀ i, (G i).length ≤ 2) (lo hi : Nat) (hc0 : c ≠ 0)
    (hhi : hi < 2147483647) (hlohi : lo ≤ hi) (hlen : out0.length + 2 * (hi - lo) + 2 < 2 ^ 40)
    (cond : Expr) (body : Stmt)
    (ht : ∀ i s out, lo ≤ i → i < hi → WS wb bufv cap blk0 s out → s.locals c = some (.int ⟨32, true⟩ i) →
      (∀ j, j ≠ c → s.locals j = L0 j) → W2Fr wb bufv m0 s.mem → out.length + 2 < 2 ^ 40 →
      ∃ m', EvE Gen.prog s cond (boolVal true) ∧ ExS Gen.prog s body .normal { s with mem := m' } ∧
        WS wb bufv cap blk0 { s with mem := m' } (out ++ G i) ∧ W2Fr wb bufv s.mem m')
    (hf : ∀ s, s.locals c = some (.int ⟨32, true⟩ hi) → (∀ j, j ≠ c → s.locals j = L0 j) →
      W2Fr wb bufv m0 s.mem → EvE Gen.prog s cond (boolVal false))
    (s : State) (hs : ELInv wb bufv cap blk0 c L0 m0 out0 G lo lo s) :
    ∃ sf, ExS Gen.prog s (.loop (.ite cond body .brk) (incStep c)) .normal sf ∧
      ELInv wb bufv cap blk0 c L0 m0 out0 G lo hi sf := by
  refine count_loop c lo hi hhi cond body (fun i s => lo ≤ i ∧ i ≤ hi ∧ ELInv wb bufv cap blk0 c L0 m0 out0 G lo i s)
    (fun i s h => h.2.2.2.1) ?_ ?_ s hlohi ⟨le_rfl, hlohi, hs⟩ |>.imp fun _ h => ⟨h.1, h.2.2.2⟩
  · intro i t hlo hhi' ⟨_, _, hW, l, hfix, hfr⟩
    have hl := runOut_len G hG lo i hlo
    obtain ⟨m', hc, hb, hW', hfr'⟩ := ht i t _ hlo hhi' hW l hfix hfr (by simp; omega)
    refine ⟨{ t with mem := m' }, hc, hb, rfl, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rw [runOut_succ G lo i hlo, ← List.append_assoc]
      obtain ⟨l0, hro, hw, hlen'⟩ := hW'
      exact ⟨by simpa [Locals.upd, Ne.symm hc0] using l0, hro, hw, hlen'⟩
    · show (t.locals.upd c _) c = _; simp [Locals.upd]
    · intro j hj; show (t.locals.upd c _) j = _; simp [Locals.upd, hj]; exact hfix j hj
    · exact w2fr_trans hfr hfr'
  · intro t ⟨_, _, _, l, hfix, hfr⟩
    exact hf t l hfix hfr

end Obj.C.Proofs
