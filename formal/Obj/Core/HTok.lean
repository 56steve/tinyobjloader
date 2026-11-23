import Obj.Core.HC
import Obj.Core.Loop
/-! Tokens of `[q, e)`: `tobj_core_ntok` and the corner loop `tobj_core_corners`. -/
namespace Obj.Core
open Obj.C

theorem upTo_false (c : Nat → Bool) (x e : Nat) (h : upTo c x e < e) : c (upTo c x e) = false := by
  induction hd : e - x generalizing x with
  | zero => rw [upTo_stop c x e (by omega)] at h ⊢; omega
  | succ d ih =>
    by_cases hc : x < e ∧ c x = true
    · rw [upTo_step c x e hc] at h ⊢; exact ih (x + 1) h (by omega)
    · rw [upTo_stop c x e hc] at h ⊢
      simp only [not_and] at hc
      cases hcx : c x
      · rfl
      · exact absurd hcx (by simpa using hc h)

theorem skipM_ns (blk : Block) (p e : Nat) (h : skipM blk p e < e) : isSp (bAt blk (skipM blk p e)) = false :=
  upTo_false _ _ _ h

theorem tokendM_gt (blk : Block) (q e : Nat) (hq : q < e) (hns : isSp (bAt blk q) = false) : q < tokendM blk q e := by
  unfold tokendM
  rw [upTo_step _ q e ⟨hq, by simp [hns]⟩]
  have := upTo_ge (fun x => !isSp (bAt blk x)) (q + 1) e
  omega

theorem tokendM_le (blk : Block) (q e : Nat) (hq : q ≤ e) : tokendM blk q e ≤ e := upTo_le _ _ _ hq
theorem tokendM_ge (blk : Block) (q e : Nat) : q ≤ tokendM blk q e := upTo_ge _ _ _

/-- The blank-separated tokens `(start, end)` of `[q, e)` (`q` at a token start or `e`). -/
def toks (blk : Block) (q e : Nat) : List (Nat × Nat) :=
  if h : q < e ∧ isSp (bAt blk q) = false then
    (q, tokendM blk q e) :: toks blk (skipM blk (tokendM blk q e) e) e
  else []
termination_by e - q
decreasing_by
  have := tokendM_gt blk q e h.1 h.2
  have := skipM_ge blk (tokendM blk q e) e
  omega

theorem toks_cons (blk : Block) (q e : Nat) (hq : q < e) (hns : isSp (bAt blk q) = false) :
    toks blk q e = (q, tokendM blk q e) :: toks blk (skipM blk (tokendM blk q e) e) e := by
  rw [toks]; simp [hq, hns]

theorem toks_nil (blk : Block) (q e : Nat) (hq : e ≤ q) : toks blk q e = [] := by
  rw [toks]; simp; omega

theorem toks_len (blk : Block) (q e : Nat) : (toks blk q e).length ≤ e - q := by
  induction hd : e - q using Nat.strongRecOn generalizing q with
  | _ d ih =>
    by_cases h : q < e ∧ isSp (bAt blk q) = false
    · rw [toks_cons blk q e h.1 h.2]
      have h1 := tokendM_gt blk q e h.1 h.2
      have h2 := skipM_ge blk (tokendM blk q e) e
      have := ih (e - skipM blk (tokendM blk q e) e) (by omega) _ rfl
      simp only [List.length_cons]; omega
    · rw [toks, dif_neg h]; simp

/-- A cursor at a token start (or the end). -/
def AtTok (blk : Block) (q e : Nat) : Prop := q ≤ e ∧ (q < e → isSp (bAt blk q) = false)

theorem atTok_skip (blk : Block) (p e : Nat) (hp : p ≤ e) : AtTok blk (skipM blk p e) e :=
  ⟨skipM_le blk p e hp, skipM_ns blk p e⟩

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)

def NtP (p e N : Nat) (ro : Bool) (s : State) : Prop :=
  ∃ k q, s.locals 0 = some (.ptr vb 0) ∧ s.locals 1 = some (.int u64 p) ∧ s.locals 2 = some (.int u64 e) ∧
    s.locals 3 = some (.int u64 k) ∧ s.locals 4 = some (.int u64 q) ∧ s.mem = m ∧ s.ro = ro ∧
    AtTok blk q e ∧ k + (toks blk q e).length = N

def NtQ (p e N : Nat) (ro : Bool) (s : State) : Prop :=
  s.locals 3 = some (.int u64 N) ∧ s.mem = m ∧ s.ro = ro

def ntMeasure (e : Nat) (s : State) : Nat :=
  match s.locals 4 with
  | some (.int _ q) => e - q
  | _ => 0

set_option maxHeartbeats 4000000 in
include hm in
/-- **`tobj_core_ntok` counts `toks`.** -/
theorem ntok_run (p e : Nat) (ro : Bool) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩
      Gen.tobj_core_ntok.body = .ok (.ret (some (.int u64 (toks blk (skipM blk p e) e).length)), s')) ∧
      s'.mem = m ∧ s'.ro = ro := by
  have hstep : ∀ s, NtP blk m vb p e (toks blk (skipM blk p e) e).length ro s →
      ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_ntok_loop0) = .ok (.brk, s')) ∧
        NtQ m p e (toks blk (skipM blk p e) e).length ro s') ∨
      ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_ntok_loop0) = .ok (.normal, s')) ∧
        NtP blk m vb p e (toks blk (skipM blk p e) e).length ro s' ∧ ntMeasure e s' < ntMeasure e s) := by
    intro s ⟨k, q, h0, h1, h2, h3, h4, hmem, hro, ⟨hqe, hns⟩, hN⟩
    have hNl := toks_len blk (skipM blk p e) e
    have hk : k < 2 ^ 62 := by omega
    by_cases hq : q < e
    · have htk := tokend_run blk m vb hm q e ro he (by omega) hqe
      have hte := tokendM_gt blk q e hq (hns hq)
      have hte2 := tokendM_le blk q e hqe
      have hsk := skip_run blk m vb hm (tokendM blk q e) e ro he (by omega) hte2
      have hc := toks_cons blk q e hq (hns hq)
      have hlen := toks_len blk q e
      refine ⟨e + 100, ⟨(s.locals.upd 4
        (.int u64 (skipM blk (tokendM blk q e) e))).upd 3 (.int u64 (k + 1)), m, ro⟩, Or.inr ⟨fun f hf => ?_, ?_, ?_⟩⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + e + 100 := ⟨f - e - 100, by omega⟩
        have : s = ⟨s.locals, m, ro⟩ := by cases s; simp_all
        rw [this]
        mc_simp [loopBody, Gen.tobj_core_ntok_loop0, h0, h1, h2, h3, h4, hq, htk, hsk]
      · have hts := skipM_ge blk (tokendM blk q e) e
        refine ⟨k + 1, skipM blk (tokendM blk q e) e, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
          atTok_skip blk _ e hte2, ?_⟩
        · mc_simp [h0]
        · mc_simp [h1]
        · mc_simp [h2]
        · mc_simp
        · mc_simp
        · rw [hc] at hN; simp at hN; omega
      · have := skipM_ge blk (tokendM blk q e) e
        mc_simp [ntMeasure, h4]
        omega
    · have hnil := toks_nil blk q e (by omega)
      refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_, hmem, hro⟩⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
        mc_simp [loopBody, Gen.tobj_core_ntok_loop0, h2, h4, hq]
      · rw [hnil] at hN; simp at hN; rw [h3, hN]
  have hsk := skip_run blk m vb hm p e true he (by omega) hp
  have hinv : NtP blk m vb p e (toks blk (skipM blk p e) e).length ro
      ⟨((frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e]).upd 3 (.int u64 0)).upd 4
        (.int u64 (skipM blk p e)), m, ro⟩ := by
    refine ⟨0, skipM blk p e, ?_, ?_, ?_, ?_, ?_, rfl, rfl, atTok_skip blk p e hp, by simp⟩ <;>
      simp [-Obj.C.frameLocals_apply, mc]
  obtain ⟨K, s', hl, h3, hmem, hro⟩ := loop_meas (p := Gen.prog) (body := loopBody Gen.tobj_core_ntok_loop0)
    _ _ (ntMeasure e) hstep _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n ⟨((frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e]).upd 3
      (.int u64 0)).upd 4 (.int u64 (skipM blk p e)), m, ro⟩ Gen.tobj_core_ntok_loop0 = .ok (.normal, s') := hl
  refine ⟨K + e + 100, s', fun n hn => ?_, hmem, hro⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 100 := ⟨n - K - e - 100, by omega⟩
  mc_simp [Gen.tobj_core_ntok, hsk, hl', h3]
end

/-- Model of the corner loop: (all in range, final state, records). -/
def cornersM (blk : Block) (kind : Nat) (keep : Bool) : List (Nat × Nat) → CSt → Nat → Nat × CSt × List Rec
  | [], σ, acc => (acc, σ, [])
  | (q, te) :: ts, σ, acc =>
    let r := crM blk q te σ kind keep
    let rest := cornersM blk kind keep ts r.2.1 (acc &&& r.1)
    (rest.1, rest.2.1, r.2.2 ++ rest.2.2)

theorem crM_nrec (blk : Block) (q te : Nat) (σ : CSt) (kind : Nat) (keep : Bool) :
    (crM blk q te σ kind keep).2.1 = { σ with nrec := (crM blk q te σ kind keep).2.1.nrec } ∧
    (crM blk q te σ kind keep).2.1.nrec ≤ σ.nrec + 2 ∧
    (crM blk q te σ kind keep).2.1.nrec = σ.nrec + (crM blk q te σ kind keep).2.2.length ∧
    (crM blk q te σ kind keep).1 ≤ 1 := by
  simp only [crM]; split <;> split <;> simp <;> split <;> simp

theorem bnd_nrec' (σ σ' : CSt) (h : Bnd σ) (he : σ' = { σ with nrec := σ'.nrec }) (hr : σ'.nrec < 2 ^ 60) : Bnd σ' := by
  obtain ⟨_, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
  rw [he]; exact ⟨hr, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block) (LV LA LL : Nat) (σ0 : CSt) (recs0 : List Rec)
  (kind : Nat) (keep : Bool) (p e : Nat)

def cF : Nat × CSt × List Rec := cornersM blk kind keep (toks blk (skipM blk p e) e) σ0 1

def CInv (s : State) : Prop := ∃ q σ' acc dn rest,
  s.locals 0 = some (.ptr sb so) ∧ s.locals 1 = some (.int u64 p) ∧ s.locals 2 = some (.int u64 e) ∧
  s.locals 3 = some (.int ⟨32, false⟩ kind) ∧ s.locals 4 = some (.int ⟨8, false⟩ (if keep then 1 else 0)) ∧
  s.locals 5 = some (.int ⟨32, false⟩ acc) ∧ s.locals 6 = some (.int u64 q) ∧ s.ro = false ∧
  AtTok blk q e ∧ acc ≤ 1 ∧ σ' = { σ0 with nrec := σ'.nrec } ∧
  σ'.nrec + 2 * (toks blk q e).length ≤ σ0.nrec + 2 * (toks blk (skipM blk p e) e).length ∧
  Env blk vb sb so lb lo LB LV LA LL s.mem σ' (recs0 ++ dn) ∧
  cornersM blk kind keep (toks blk q e) σ' acc = ((cF blk σ0 kind keep p e).1, (cF blk σ0 kind keep p e).2.1, rest) ∧
  dn ++ rest = (cF blk σ0 kind keep p e).2.2

def CPost (s : State) : Prop :=
  s.locals 5 = some (.int ⟨32, false⟩ (cF blk σ0 kind keep p e).1) ∧ s.ro = false ∧
  Env blk vb sb so lb lo LB LV LA LL s.mem (cF blk σ0 kind keep p e).2.1 (recs0 ++ (cF blk σ0 kind keep p e).2.2)

def cMeasure (s : State) : Nat :=
  match s.locals 6 with
  | some (.int _ q) => e - q
  | _ => 0

set_option maxHeartbeats 16000000 in
theorem corners_step (hd : EnvDis vb sb so lb lo σ0) (hb : Bnd σ0) (hroom : σ0.nrec + 2 * (e - p) + 2 < 2 ^ 60)
    (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) (hk : kind < 2 ^ 32) (s : State)
    (hs : CInv blk vb sb so lb lo LB LV LA LL σ0 recs0 kind keep p e s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_corners_loop0) = .ok (.brk, s')) ∧
        CPost blk vb sb so lb lo LB LV LA LL σ0 recs0 kind keep p e s') ∨
      ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_corners_loop0) = .ok (.normal, s')) ∧
        CInv blk vb sb so lb lo LB LV LA LL σ0 recs0 kind keep p e s' ∧ cMeasure e s' < cMeasure e s) := by
  obtain ⟨q, σ', acc, dn, rest, h0, h1, h2, h3, h4, h5, h6, hro, ⟨hqe, hns⟩, hacc, hσ, hcnt, hE, hcm, hdn⟩ := hs
  have hd' := envDis_congr vb sb so lb lo σ0 σ' hd (by rw [hσ])
  by_cases hq : q < e
  · have hns' := hns hq
    have hm := hE.1
    obtain ⟨pa, _, lbuf, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ' _ hE hd'
    have htk := tokend_run blk s.mem vb hm q e true he (by omega) hqe
    have hte := tokendM_gt blk q e hq hns'
    have hte2 := tokendM_le blk q e hqe
    have hc := toks_cons blk q e hq hns'
    have hl0 := toks_len blk (skipM blk p e) e
    have hp0 := skipM_ge blk p e
    rw [hc] at hcnt hcm
    simp only [List.length_cons] at hcnt
    have hb' : Bnd σ' := bnd_nrec' σ0 σ' hb hσ (by omega)
    obtain ⟨K1, s1, hex1, hE1⟩ := corner_rec_run blk vb sb so lb lo LB LV LA LL s.mem σ' _ hE hd' hb' (by omega)
      q (tokendM blk q e) kind keep (by omega) (by omega) (by omega) hk
    obtain ⟨hσ1, hn1, hn1', hr1⟩ := crM_nrec blk q (tokendM blk q e) σ' kind keep
    have hd1 := envDis_congr vb sb so lb lo σ0 (crM blk q (tokendM blk q e) σ' kind keep).2.1 hd (by rw [hσ1, hσ])
    have hm1 := hE1.1
    obtain ⟨pa1, _, lbuf1, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE1 hd1
    have hsk := skip_run blk s1.mem vb hm1 (tokendM blk q e) e false he (by omega) hte2
    simp only [cornersM] at hcm
    generalize hR : crM blk q (tokendM blk q e) σ' kind keep = R at hex1 hE1 hσ1 hn1 hn1' hr1 hcm hd1
    generalize hRest : cornersM blk kind keep (toks blk (skipM blk (tokendM blk q e) e) e) R.2.1 (acc &&& R.1) = RS at hcm
    simp only [Prod.mk.injEq] at hcm
    obtain ⟨hF1, hF2, hF3⟩ := hcm
    have hacc' : acc &&& R.1 ≤ 1 := Nat.le_trans Nat.and_le_left hacc
    refine ⟨K1 + e + 100, ⟨(((s.locals.upd 7 (.int u64 (tokendM blk q e))).upd 8 (.int ⟨32, false⟩ R.1)).upd 5
      (.int ⟨32, false⟩ (acc &&& R.1))).upd 6 (.int u64 (skipM blk (tokendM blk q e) e)), s1.mem, false⟩,
      Or.inr ⟨fun f hf => ?_, ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ j, f = j + K1 + e + 100 := ⟨f - K1 - e - 100, by omega⟩
      have : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
      rw [this]
      mc_simp [loopBody, Gen.tobj_core_corners_loop0, h0, h1, h2, h3, h4, h5, h6, hq, pa, lbuf, htk, hex1, pa1, lbuf1,
        hsk]
    · refine ⟨skipM blk (tokendM blk q e) e, R.2.1, acc &&& R.1, dn ++ R.2.2, RS.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
        atTok_skip blk _ e hte2, hacc', by rw [hσ1, hσ], ?_, by rw [← List.append_assoc]; exact hE1, ?_, ?_⟩
      · mc_simp [h0]
      · mc_simp [h1]
      · mc_simp [h2]
      · mc_simp [h3]
      · mc_simp [h4]
      · mc_simp
      · mc_simp
      · omega
      · rw [← hF1, ← hF2, hRest]
      · rw [← hdn, ← hF3, List.append_assoc]
    · have := skipM_ge blk (tokendM blk q e) e
      mc_simp [cMeasure, h6]
      omega
  · have hnil := toks_nil blk q e (by omega)
    rw [hnil] at hcm
    simp only [cornersM, Prod.mk.injEq] at hcm
    obtain ⟨ha, hs', hr⟩ := hcm
    subst hr
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
      mc_simp [loopBody, Gen.tobj_core_corners_loop0, h2, h6, hq]
    · rw [List.append_nil] at hdn
      refine ⟨by rw [h5, ha], hro, ?_⟩
      rw [← hs', ← hdn]; exact hE

set_option maxHeartbeats 16000000 in
/-- **`tobj_core_corners`**: one `corner_rec` per token of `[p, e)`. -/
theorem corners_run (m : Mem) (h : Env blk vb sb so lb lo LB LV LA LL m σ0 recs0) (hd : EnvDis vb sb so lb lo σ0)
    (hb : Bnd σ0) (hroom : σ0.nrec + 2 * (e - p) + 2 < 2 ^ 60)
    (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) (hk : kind < 2 ^ 32) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr sb so, .int u64 p, .int u64 e, .int ⟨32, false⟩ kind,
        .int ⟨8, false⟩ (if keep then 1 else 0)], m, false⟩ Gen.tobj_core_corners.body =
        .ok (.ret (some (.int ⟨32, false⟩ (cF blk σ0 kind keep p e).1)), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (cF blk σ0 kind keep p e).2.1 (recs0 ++ (cF blk σ0 kind keep p e).2.2) := by
  have hm := h.1
  obtain ⟨pa, _, lbuf, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL m σ0 recs0 h hd
  have hsk := skip_run blk m vb hm p e true he (by omega) hp
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4] [.ptr sb so, .int u64 p, .int u64 e,
      .int ⟨32, false⟩ kind, .int ⟨8, false⟩ (if keep then 1 else 0)] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : CInv blk vb sb so lb lo LB LV LA LL σ0 recs0 kind keep p e
      ⟨(L0.upd 5 (.int ⟨32, false⟩ 1)).upd 6 (.int u64 (skipM blk p e)), m, false⟩ := by
    refine ⟨skipM blk p e, σ0, 1, [], (cF blk σ0 kind keep p e).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
      atTok_skip blk p e hp, by decide, rfl, Nat.le_refl _, by simpa using h, rfl, by simp⟩ <;>
      (subst hL0; simp [-Obj.C.frameLocals_apply, mc])
  obtain ⟨K, s', hl, h5, _, hE⟩ := loop_meas (p := Gen.prog) (body := loopBody Gen.tobj_core_corners_loop0)
    _ _ (cMeasure e) (fun s hs => corners_step blk vb sb so lb lo LB LV LA LL σ0 recs0 kind keep p e hd hb hroom hp he
      he64 hk s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n ⟨(L0.upd 5 (.int ⟨32, false⟩ 1)).upd 6 (.int u64 (skipM blk p e)), m,
      false⟩ Gen.tobj_core_corners_loop0 = .ok (.normal, s') := hl
  refine ⟨K + e + 100, s', fun n hn => ?_, hE⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 100 := ⟨n - K - e - 100, by omega⟩
  subst hL0
  mc_simp [Gen.tobj_core_corners, pa, lbuf, hsk, hl', h5]
end

end Obj.Core
