import Obj.Core.HLine
/-! Size/shape bounds of one line's effect (for the parse-loop invariant). -/
namespace Obj.Core
open Obj.C

/-- `σ'` differs from `σ` only in counters, each grown by at most one per line. -/
def Grow (σ σ' : CSt) : Prop :=
  σ'.buf = σ.buf ∧ σ'.lim = σ.lim ∧ σ'.out = σ.out ∧ σ'.cap = σ.cap ∧ σ'.line = σ.line ∧
  σ'.nv ≤ σ.nv + 1 ∧ σ'.nvt ≤ σ.nvt + 1 ∧ σ'.nvn ≤ σ.nvn + 1 ∧ σ'.nev ≤ σ.nev + 1 ∧ σ.nev ≤ σ'.nev ∧
  (σ'.ev1 = σ.ev1 ∨ σ'.ev1 = σ'.nev) ∧ σ'.sg < 2 ^ 32 ∧ σ'.err < 2 ^ 32

theorem grow_nrec (σ : CSt) (k : Nat) (hs : σ.sg < 2 ^ 32) (he : σ.err < 2 ^ 32) : Grow σ { σ with nrec := k } := by
  simp [Grow, hs, he] <;> omega

theorem cornersM_grow (blk : Block) (kind : Nat) (keep : Bool) (ts : List (Nat × Nat)) (σ : CSt)
    (hs : σ.sg < 2 ^ 32) (he : σ.err < 2 ^ 32) :
    Grow σ (cornersM blk kind keep ts σ 1).2.1 ∧
      (cornersM blk kind keep ts σ 1).2.2.length ≤ 2 * ts.length := by
  obtain ⟨c1, c2, _, c4⟩ := cornersM_props blk kind keep ts σ 1 (by decide)
  refine ⟨?_, by omega⟩
  rw [c1]; exact grow_nrec σ _ hs he

theorem vwLoop_props (blk : Block) (e : Nat) : ∀ d q σ np, e - q = d → q ≤ e →
    (vwLoop blk e q σ np).2.1 = { σ with nrec := (vwLoop blk e q σ np).2.1.nrec } ∧
    (vwLoop blk e q σ np).2.2.1.length ≤ e - q := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro q σ np hd hq
    by_cases hc : q < e ∧ bAt blk q ≠ 35
    · cases hj : (jwM blk q e σ).1 with
      | false => rw [vwLoop_fail blk e q σ np hc hj]; simp
      | true =>
        rw [vwLoop_go blk e q σ np hc hj]
        obtain ⟨hs1, hs2⟩ := (jwM_state blk q e σ).1 hj
        have hp := jwM_progress blk q e σ hj
        have hle : (jwM blk q e σ).2.1 ≤ e := by
          simp only [jwM]; split <;> (try split) <;> exact realsM_le blk 1 _ e (realsM_le blk 1 q e hq)
        have hsk := skipM_ge blk (jwM blk q e σ).2.1 e
        have hsk2 := skipM_le blk (jwM blk q e σ).2.1 e hle
        obtain ⟨i1, i2⟩ := ih (e - skipM blk (jwM blk q e σ).2.1 e) (by omega) _ (jwM blk q e σ).2.2.1 (np + 1) rfl hsk2
        rw [hs1] at i1 i2 ⊢
        refine ⟨?_, ?_⟩
        · exact i1.trans (with_nrec_eq _ _ _ rfl)
        · simp only [List.length_append]; rw [hs2] at *; omega
    · rw [vwLoop_stop blk e q σ np hc]; simp

theorem vM_grow (blk : Block) (p e : Nat) (σ : CSt) (LV : Nat) (hs : σ.sg < 2 ^ 32) (he : σ.err < 2 ^ 32) :
    Grow σ (vM blk p e σ LV).2.1 ∧ (vM blk p e σ LV).2.2.length ≤ 2 := by
  simp only [vM]; split <;> split <;> simp [Grow, hs, he] <;> omega

theorem fM_grow (blk : Block) (p e : Nat) (σ : CSt) (LA : Nat) (hp : p ≤ e) (hs : σ.sg < 2 ^ 32)
    (he : σ.err < 2 ^ 32) : Grow σ (fM blk p e σ LA).2.1 ∧ (fM blk p e σ LA).2.2.length ≤ 2 * (e - p) + 1 := by
  have hl := toks_len blk (skipM blk p e) e
  have hp0 := skipM_ge blk p e
  obtain ⟨g, gl⟩ := cornersM_grow blk 4 (decide (3 ≤ (toks blk (skipM blk p e) e).length))
    (toks blk (skipM blk p e) e) σ hs he
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g13, g10, g11, g12⟩ := g
  simp only [fM]
  split
  · simp [Grow, hs] <;> omega
  · split <;> (refine ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g13, g10, g11, g12⟩, ?_⟩; simp; omega)

theorem lM_grow (blk : Block) (p e : Nat) (σ : CSt) (LA : Nat) (hp : p ≤ e) (hs : σ.sg < 2 ^ 32)
    (he : σ.err < 2 ^ 32) : Grow σ (lM blk p e σ LA).2.1 ∧ (lM blk p e σ LA).2.2.length ≤ 2 * (e - p) + 1 := by
  have hl := toks_len blk (skipM blk p e) e
  have hp0 := skipM_ge blk p e
  obtain ⟨g, gl⟩ := cornersM_grow blk 6 (decide (2 ≤ (toks blk (skipM blk p e) e).length))
    (toks blk (skipM blk p e) e) σ hs he
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g13, g10, g11, g12⟩ := g
  simp only [lM]
  split
  · simp [Grow, hs] <;> omega
  · split <;> (refine ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g13, g10, g11, g12⟩, ?_⟩; simp; omega)

theorem pM_grow (blk : Block) (p e : Nat) (σ : CSt) (hp : p ≤ e) (hs : σ.sg < 2 ^ 32)
    (he : σ.err < 2 ^ 32) : Grow σ (pM blk p e σ).1 ∧ (pM blk p e σ).2.length ≤ 2 * (e - p) := by
  have hl := toks_len blk (skipM blk p e) e
  have hp0 := skipM_ge blk p e
  obtain ⟨g, gl⟩ := cornersM_grow blk 8 true (toks blk (skipM blk p e) e) σ hs he
  exact ⟨g, by simp only [pM] <;> omega⟩

theorem scanIdxM_ge (blk : Block) (q e r neg mag : Nat) (h : scanIdxM blk q e = some (r, neg, mag)) : q ≤ r := by
  unfold scanIdxM at h
  simp only at h
  have hsk := skipM_ge blk q e
  by_cases h1 : e ≤ skipM blk q e
  · simp [h1] at h
  · rw [if_neg h1] at h
    have hp1 : skipM blk q e ≤ (if bAt blk (skipM blk q e) = 43 ∨ bAt blk (skipM blk q e) = 45 then skipM blk q e + 1
        else skipM blk q e) := by split <;> omega
    generalize (if bAt blk (skipM blk q e) = 43 ∨ bAt blk (skipM blk q e) = 45 then skipM blk q e + 1
        else skipM blk q e) = p1 at h hp1
    by_cases h2 : digendM blk p1 e = p1
    · simp [h2] at h
    · rw [if_neg h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have := upTo_ge (fun x => isDg (bAt blk x)) p1 e
      unfold digendM; omega

theorem vwM_grow (blk : Block) (p e : Nat) (σ : CSt) (hp : p ≤ e) (hs : σ.sg < 2 ^ 32)
    (he : σ.err < 2 ^ 32) : Grow σ (vwM blk p e σ).2.1 ∧ (vwM blk p e σ).2.2.length ≤ (e - p) + 1 := by
  cases hsi : scanIdxM blk p e with
  | none => simp [vwM, hsi, Grow, hs] <;> omega
  | some x =>
    obtain ⟨q1, ng, mag⟩ := x
    simp only [vwM, hsi]
    obtain ⟨_, _, hq1⟩ := scanIdxM_bounds blk p e q1 ng mag hsi hp
    have hq1g := scanIdxM_ge blk p e q1 ng mag hsi
    have hq0g := skipM_ge blk q1 e
    obtain ⟨v1, v2⟩ := vwLoop_props blk e _ (skipM blk q1 e) σ 0 rfl (skipM_le blk q1 e hq1)
    split
    · rw [v1]; simp [Grow, hs, he] <;> omega
    · rw [v1]; simp [Grow, hs] <;> omega

theorem sSt_grow (blk : Block) (σ : CSt) (p e : Nat) (hs : σ.sg < 2 ^ 32) (he : σ.err < 2 ^ 32) :
    Grow σ (sSt blk σ p e) := by
  unfold sSt; dsimp only; split
  · simp [Grow, hs, he] <;> omega
  split
  · simp [Grow, he] <;> omega
  · split
    · rename_i mag hsi
      have := scanIdxM_bounds blk _ _ _ _ _ hsi (tokendM_ge blk _ _)
      simp [Grow, he] <;> omega
    · simp [Grow, he] <;> omega

theorem evSt_grow (σ : CSt) (k : Nat) (hs : σ.sg < 2 ^ 32) (he : σ.err < 2 ^ 32) : Grow σ (evSt σ k) := by
  unfold evSt; split <;> simp [Grow, hs, he] <;> omega

theorem lineM_grow (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat) (hp : p ≤ e) (hs : σ.sg < 2 ^ 32)
    (he : σ.err < 2 ^ 32) :
    Grow σ (lineM blk p e σ LV LA LL).2.1 ∧ (lineM blk p e σ LV LA LL).2.2.length ≤ 3 * (e - p) + 3 := by
  have hq := skipM_le blk p e hp
  have hqg := skipM_ge blk p e
  have ht := tokendM_le blk (skipM blk p e) e hq
  have htg := tokendM_ge blk (skipM blk p e) e
  have hn := skipM_le blk (tokendM blk (skipM blk p e) e) e ht
  have g0 := grow_nrec σ σ.nrec hs he
  have g1 := grow_nrec σ (σ.nrec + 1) hs he
  unfold lineM
  dsimp only
  repeat' split
  all_goals (try dsimp only)
  all_goals first
    | (refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, Or.inl rfl, hs, he⟩, ?_⟩ <;> first | omega | (simp; done))
    | (refine ⟨?_, ?_⟩ <;> first | (simp [Grow, hs] <;> omega) | (simp; done))
    | (refine ⟨?_, ?_⟩ <;> first | (simpa using g0) | (simp; done))
    | (have := vM_grow blk (tokendM blk (skipM blk p e) e) e σ LV hs he; refine ⟨this.1, ?_⟩; omega)
    | (have := fM_grow blk (tokendM blk (skipM blk p e) e) e σ LA ht hs he; refine ⟨this.1, ?_⟩; omega)
    | (have := lM_grow blk (tokendM blk (skipM blk p e) e) e σ LA ht hs he; refine ⟨this.1, ?_⟩; omega)
    | (have := pM_grow blk (tokendM blk (skipM blk p e) e) e σ ht hs he; refine ⟨this.1, ?_⟩; omega)
    | (have := vwM_grow blk (tokendM blk (skipM blk p e) e) e σ ht hs he; refine ⟨this.1, ?_⟩; omega)
    | (refine ⟨sSt_grow blk σ _ e hs he, ?_⟩; simp)
    | (refine ⟨evSt_grow σ _ hs he, ?_⟩; simp)

end Obj.Core
