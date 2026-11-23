import Obj.Core.ScanDbl
import Obj.Core.Hand
import Obj.Core.Loop
/-! `tobj_core_reals`: up to `n` doubles into `r->d[at ..]`. -/
namespace Obj.Core
open Obj.C

theorem matchCiM_le (blk L : Block) (p e o wn : Nat) (hp : p ≤ e) : matchCiM blk L p e o wn ≤ e := by
  unfold matchCiM
  split
  · rename_i h
    cases wn with
    | zero => omega
    | succ w =>
      have := upTo_all _ 0 (w + 1) w (by omega) (by rw [h]; omega)
      simp at this; omega
  · omega

theorem nanEndM_le (blk : Block) (p e : Nat) (hp : p ≤ e) : nanEndM blk p e ≤ e := by
  unfold nanEndM; split; · omega
  split; · omega
  exact matchCiM_le _ _ _ _ _ _ hp

theorem infEndM_le (blk : Block) (p e : Nat) (hp : p ≤ e) : infEndM blk p e ≤ e := by
  unfold infEndM; split; · omega
  split; · omega
  split
  · exact matchCiM_le _ _ _ _ _ _ hp
  · exact matchCiM_le _ _ _ _ _ _ hp

theorem scanNumM_le (blk : Block) (p e : Nat) (hp : p ≤ e) (pe v : Nat) (h : scanNumM blk p e = some (pe, v)) :
    pe ≤ e := by
  unfold scanNumM at h
  simp only at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact expEndM_le blk _ e (digendM_le blk _ e (fracStartM_le blk _ e (digendM_le blk p e hp)))

theorem scanDM_le (blk : Block) (p e : Nat) (hp : p ≤ e) (pe v : Nat) (h : scanDM blk p e = some (pe, v)) :
    pe ≤ e := by
  have h0 := skipM_le blk p e hp
  unfold scanDM at h
  dsimp only at h
  split at h
  · simp at h
  have hq : (if bAt blk (skipM blk p e) = 43 ∨ bAt blk (skipM blk p e) = 45 then skipM blk p e + 1
      else skipM blk p e) ≤ e := by split <;> omega
  generalize (if bAt blk (skipM blk p e) = 43 ∨ bAt blk (skipM blk p e) = 45 then skipM blk p e + 1
      else skipM blk p e) = p1 at h hq
  generalize decide (bAt blk (skipM blk p e) = 45) = ng at h
  by_cases hn : nanEndM blk p1 e ≠ 0
  · rw [if_pos hn] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact nanEndM_le blk _ e hq
  rw [if_neg hn] at h
  by_cases hi : infEndM blk p1 e ≠ 0
  · rw [if_pos hi] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact infEndM_le blk _ e hq
  rw [if_neg hi] at h
  cases hs : scanNumM blk p1 e with
  | none => rw [hs] at h; simp at h
  | some x =>
    rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact scanNumM_le blk _ e hq x.1 x.2 hs

/-- Model of `tobj_core_reals`: at most `c` successful scans from `q`. -/
def realsM (blk : Block) : Nat → Nat → Nat → List Nat × Nat
  | 0, q, _ => ([], q)
  | c + 1, q, e => match scanDM blk q e with
    | none => ([], q)
    | some (pe, v) => ((v % 256 ^ 8 :: (realsM blk c pe e).1), (realsM blk c pe e).2)

def Rec.setD (r : Rec) (j v : Nat) : Rec :=
  match j with
  | 0 => { r with d0 := v } | 1 => { r with d1 := v } | 2 => { r with d2 := v } | 3 => { r with d3 := v }
  | 4 => { r with d4 := v } | 5 => { r with d5 := v } | 6 => { r with d6 := v } | 7 => { r with d7 := v }
  | _ => r

def setDs (r : Rec) (a : Nat) : List Nat → Rec
  | [] => r
  | v :: vs => setDs (r.setD a v) (a + 1) vs

theorem setDs_append (r : Rec) (a : Nat) (xs : List Nat) (v : Nat) :
    setDs r a (xs ++ [v]) = (setDs r a xs).setD (a + xs.length) v := by
  induction xs generalizing r a with
  | nil => simp [setDs]
  | cons x xs ih => simp only [List.cons_append, setDs, ih, List.length_cons]; congr 1; omega

theorem recAt_setD (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (j v : Nat) (hj : j < 8)
    (hv : v < 2 ^ 64) : RecAt (splice blk (o + 48 + 8 * j) (encodeLE 8 v)) o (r.setD j v) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals first
    | (have := recAt_d0 blk o r h v hv; simpa [Rec.setD] using this)
    | (have := recAt_d1 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)
    | (have := recAt_d2 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)
    | (have := recAt_d3 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)
    | (have := recAt_d4 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)
    | (have := recAt_d5 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)
    | (have := recAt_d6 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)
    | (have := recAt_d7 blk o r h v hv; simpa [Rec.setD, Nat.add_assoc] using this)

theorem realsM_len (blk : Block) : ∀ c q e, (realsM blk c q e).1.length ≤ c
  | 0, _, _ => by simp [realsM]
  | c + 1, q, e => by
    unfold realsM; split
    · simp
    · rename_i pe v _
      simp only [List.length_cons]; have := realsM_len blk c pe e; omega

section
variable (blk : Block) (m0 : Mem) (vb : Nat) (hm : m0 vb = some blk) (hL : m0 4096 = some Gen.literals)
  (qb qo rb ro a c e : Nat) (r0 : Rec)

/-- Memory during `tobj_core_reals`: cursor cell, record, the `d` cell, scratch, frame. -/
def RMem (M : Mem) (q : Nat) (r : Rec) : Prop :=
  (∃ QB, M qb = some QB ∧ qo + 8 ≤ QB.length ∧ Cell QB qo 8 q) ∧
  (∃ RB, M rb = some RB ∧ RecAt RB ro r) ∧
  (∃ D, M 1007 = some D ∧ 8 ≤ D.length) ∧ Scr8 M ∧
  (∀ b, b ≠ qb → b ≠ rb → b ≠ 1007 → b ≠ 1001 → b ≠ 1002 → M b = m0 b)

def RLoc (L : Locals) (k : Nat) : Prop :=
  L 0 = some (.ptr vb 0) ∧ L 1 = some (.ptr qb qo) ∧ L 2 = some (.int u64 e) ∧ L 3 = some (.ptr rb ro) ∧
  L 4 = some (.int ⟨32, true⟩ a) ∧ L 5 = some (.int ⟨32, true⟩ c) ∧ L 6 = some (.int ⟨32, true⟩ k)

def RInv (vs : List Nat) (qf : Nat) (s : State) : Prop :=
  ∃ k q, RLoc vb qb qo rb ro a c e s.locals k ∧ s.ro = false ∧ k ≤ c ∧ k ≤ vs.length ∧ q ≤ e ∧
    realsM blk (c - k) q e = (vs.drop k, qf) ∧ RMem m0 qb qo rb ro s.mem q (setDs r0 a (vs.take k))

def RPost (vs : List Nat) (qf : Nat) (s : State) : Prop :=
  RLoc vb qb qo rb ro a c e s.locals vs.length ∧ s.ro = false ∧ RMem m0 qb qo rb ro s.mem qf (setDs r0 a vs)

def rMeasure (s : State) : Nat :=
  match s.locals 6 with
  | some (.int _ k) => c - k
  | _ => 0

theorem rLoc_upd (L : Locals) (k i : Nat) (v : Val) (hi : 6 < i) (h : RLoc vb qb qo rb ro a c e L k) :
    RLoc vb qb qo rb ro a c e (L.upd i v) k := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [upd_other _ _ _ _ (by omega)] <;> assumption

theorem rLoc_step (L : Locals) (k k' : Nat) (v : Val) (h : RLoc vb qb qo rb ro a c e L k) :
    RLoc vb qb qo rb ro a c e ((L.upd 8 v).upd 6 (.int ⟨32, true⟩ k')) k' := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, upd_same _ _ _⟩ <;>
    rw [upd_other _ _ _ _ (by omega), upd_other _ _ _ _ (by omega)] <;> assumption

theorem realsM_stop (q : Nat) (vs : List Nat) (qf k : Nat) (h : realsM blk 0 q e = (vs.drop k, qf))
    (hk : k ≤ vs.length) : k = vs.length ∧ qf = q := by
  simp only [realsM, Prod.mk.injEq] at h
  have := h.1.symm; rw [List.drop_eq_nil_iff] at this; exact ⟨by omega, h.2.symm⟩

set_option maxHeartbeats 8000000 in
include hm hL in
theorem reals_step (vs : List Nat) (qf : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 60)
    (hac : a + c ≤ 8) (hd : vb ≠ qb ∧ vb ≠ rb ∧ vb ≠ 1007 ∧ vb ≠ 1001 ∧ vb ≠ 1002 ∧ qb ≠ rb ∧ qb ≠ 1007 ∧
      qb ≠ 1001 ∧ qb ≠ 1002 ∧ rb ≠ 1007 ∧ rb ≠ 1001 ∧ rb ≠ 1002 ∧ qb ≠ 4096 ∧ rb ≠ 4096)
    (hro : ro < 2 ^ 32) (s : State) (hs : RInv blk m0 vb qb qo rb ro a c e r0 vs qf s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_reals_loop0) = .ok (.brk, s')) ∧
        RPost m0 vb qb qo rb ro a c e r0 vs qf s') ∨
      ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_reals_loop0) = .ok (.normal, s')) ∧
        RInv blk m0 vb qb qo rb ro a c e r0 vs qf s' ∧ rMeasure c s' < rMeasure c s) := by
  obtain ⟨hvq, hvr, hv7, hv1, hv2, hqr, hq7, hq1, hq2, hr7, hr1, hr2, hq4, hr4⟩ := hd
  obtain ⟨k, q, hl, hsro, hkc, hkv, hqe, hR, hM⟩ := hs
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hl
  by_cases hk : k < c
  · obtain ⟨⟨QB, hQB, hQl, hQc⟩, ⟨RB, hRB, hRa⟩, ⟨D, hD, hDl⟩, hscr, hfr⟩ := hM
    have hvb : s.mem vb = some blk := by rw [hfr vb hvq hvr hv7 hv1 hv2]; exact hm
    have h4096 : s.mem 4096 = some Gen.literals := by
      rw [hfr 4096 (Ne.symm hq4) (Ne.symm hr4) (by decide) (by decide) (by decide)]; exact hL
    have hs0 := store_f64_cell s.mem 1007 0 0 D hD (by omega)
    have hk31 : k < 2 ^ 31 := by omega
    obtain ⟨K, hK⟩ := scan_double_run (blk := blk) (m := s.mem.upd 1007 (splice D 0 (encodeLE 8 0))) (vb := vb)
      (hm := by simp [Mem.upd, hv7, hvb]) (hL := by simp [Mem.upd, h4096]) (qb := qb) (qo := qo) (qblk := QB)
      (hq := by simp [Mem.upd, hq7, hQB]) (hqo := hQl) (ob := 1007) (oo := 0)
      (oblk := splice D 0 (encodeLE 8 0)) (ho := by simp [Mem.upd])
      (hoo := by rw [splice_length _ _ _ (by simp; omega)]; omega)
      (hdis := ⟨hvq, hv7, hq7, hq1, hq2, by decide, by decide, hv1, hv2⟩) (p00 := q) (e := e) (hcq := hQc)
      (hs := by obtain ⟨⟨D1, h1, h1l⟩, ⟨B1, h2, h2l⟩⟩ := hscr; exact ⟨⟨D1, by simp [Mem.upd, h1], h1l⟩,
        ⟨B1, by simp [Mem.upd, h2], h2l⟩⟩) (hp := hqe) (he := he) (he64 := he64)
    rw [show c - k = (c - k - 1) + 1 by omega] at hR
    cases hsd : scanDM blk q e with
    | none =>
      rw [hsd] at hK
      obtain ⟨l, hex⟩ := hK
      simp only [realsM, hsd] at hR
      obtain ⟨hk', hq'⟩ := realsM_stop blk e q vs qf k (by simp only [realsM]; exact hR) hkv
      refine ⟨K + 40, ⟨s.locals.upd 8 (.int ⟨8, false⟩ 0), s.mem.upd 1007 (splice D 0 (encodeLE 8 0)), false⟩,
        Or.inl ⟨fun f hf => ?_, ?_⟩⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + K + 40 := ⟨f - K - 40, by omega⟩
        mc_simp [loopBody, Gen.tobj_core_reals_loop0, h0, h1, h2, h3, h4, h5, h6, hk, hs0, hex, hsro]
      · refine ⟨rLoc_upd vb qb qo rb ro a c e _ _ 8 _ (by omega) ⟨h0, h1, h2, h3, h4, h5, hk' ▸ h6⟩, rfl, ?_⟩
        rw [hk', List.take_length] at hRa
        rw [hq']
        refine ⟨⟨QB, by simp [Mem.upd, hq7, hQB], hQl, hQc⟩, ⟨RB, by simp [Mem.upd, hr7, hRB], hRa⟩,
          ⟨splice D 0 (encodeLE 8 0), by simp [Mem.upd],
            by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega⟩, ?_, ?_⟩
        · obtain ⟨⟨D1, e1, e1l⟩, ⟨B1, e2, e2l⟩⟩ := hscr
          exact ⟨⟨D1, by simp [Mem.upd, e1], e1l⟩, ⟨B1, by simp [Mem.upd, e2], e2l⟩⟩
        · intro b b1 b2 b3 b4 b5; simp [Mem.upd, b3]; exact hfr b b1 b2 b3 b4 b5
    | some x =>
      obtain ⟨pe, v⟩ := x
      rw [hsd] at hK
      obtain ⟨s1, hex, hp1, hp2, hp3, hp4⟩ := hK
      simp only [realsM, hsd, Prod.mk.injEq] at hR
      obtain ⟨hR1, hR2⟩ := hR
      have hpe := scanDM_le blk q e hqe pe v hsd
      let V := v % 256 ^ 8
      have hV : V < 256 ^ 8 := Nat.mod_lt _ (by decide)
      have hD1l : (splice D 0 (encodeLE 8 0)).length = D.length := splice_length _ _ _ (by simp; omega)
      have hld := load_f64_cell s1.mem 1007 0 V _ hp1 (by
        rw [← encodeLE_mod_pow 8 v]; exact cell_splice_same _ _ _ _ (by omega) hV)
      have hs1rb : s1.mem rb = some RB := by
        rw [hp3 rb hr7 (Ne.symm hqr) hr1 hr2]; simp [Mem.upd, hr7, hRB]
      have hRl := hRa.1
      have hpa48 := ptrAddN_ptr s1.mem rb ro 48 RB hs1rb (by omega)
      have hpix : ∀ z : Int, z = ((a + k : Nat) : Int) * 8 →
          ptrAdd s1.mem (.ptr rb (ro + 48)) z = .ok (.ptr rb (ro + 48 + 8 * (a + k))) := by
        intro z hz; subst hz
        rw [ptrAdd_ptr s1.mem rb (ro + 48) _ RB hs1rb (by omega) (by omega)]; congr 2; omega
      have hst := store_f64_cell s1.mem rb (ro + 48 + 8 * (a + k)) V RB hs1rb (by omega)
      refine ⟨K + 40, ⟨(s.locals.upd 8 (.int ⟨8, false⟩ 1)).upd 6 (.int ⟨32, true⟩ (k + 1)),
        s1.mem.upd rb (splice RB (ro + 48 + 8 * (a + k)) (encodeLE 8 V)), false⟩, Or.inr ⟨fun f hf => ?_, ?_, ?_⟩⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + K + 40 := ⟨f - K - 40, by omega⟩
        mc_simp [loopBody, Gen.tobj_core_reals_loop0, h0, h1, h2, h3, h4, h5, h6, hk, hs0, hex, hsro, hld,
          hpa48, hst, hpix (((a : Int) + k) * 8) (by omega)]
      · have hdk : vs.drop k = V :: (realsM blk (c - k - 1) pe e).1 := hR1.symm
        have hkl : k < vs.length := by
          have := congrArg List.length hdk; simp at this; omega
        have hgk : vs[k]? = some V := by rw [← List.head?_drop, hdk]; rfl
        have htk : vs.take (k + 1) = vs.take k ++ [V] := by
          rw [List.take_succ, hgk]; rfl
        have hdk1 : vs.drop (k + 1) = (realsM blk (c - k - 1) pe e).1 := by
          rw [← List.drop_drop, hdk]; rfl
        refine ⟨k + 1, pe, rLoc_step vb qb qo rb ro a c e _ k (k + 1) _ ⟨h0, h1, h2, h3, h4, h5, h6⟩, rfl,
          by omega, by omega, hpe, ?_, ?_⟩
        · rw [show c - (k + 1) = c - k - 1 by omega, hdk1, ← hR2]
        · rw [htk, setDs_append, List.length_take, Nat.min_eq_left (by omega)]
          refine ⟨⟨splice QB qo (encodeLE 8 pe), by simp [Mem.upd, hqr, hp2],
            by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hQl,
            cell_splice_same _ _ _ _ hQl (Nat.lt_of_le_of_lt hpe (Nat.lt_of_lt_of_le he64 (by decide)))⟩,
            ⟨splice RB (ro + 48 + 8 * (a + k)) (encodeLE 8 V), by simp [Mem.upd], ?_⟩, ?_, ?_, ?_⟩
          · have := recAt_setD RB ro _ hRa (a + k) V (by omega) (by simpa using hV)
            rwa [show ro + 48 + 8 * (a + k) = ro + 48 + 8 * (a + k) from rfl] at this
          · refine ⟨splice (splice D 0 (encodeLE 8 0)) 0 (encodeLE 8 v), by simp [Mem.upd, Ne.symm hr7, hp1], ?_⟩
            rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hD1l]; omega
          · obtain ⟨⟨D1, e1, e1l⟩, ⟨B1, e2, e2l⟩⟩ := hp4
            exact ⟨⟨D1, by simp [Mem.upd, Ne.symm hr1, e1], e1l⟩, ⟨B1, by simp [Mem.upd, Ne.symm hr2, e2], e2l⟩⟩
          · intro b b1 b2 b3 b4 b5
            simp only [Mem.upd, b2, if_false]
            rw [hp3 b b3 b1 b4 b5]; simp only [Mem.upd, b3, if_false]; exact hfr b b1 b2 b3 b4 b5
      · simp [rMeasure, h6, upd_same]; omega
  · obtain ⟨hk', hq'⟩ := realsM_stop blk e q vs qf k (by rw [show c - k = 0 by omega] at hR; exact hR) hkv
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
      mc_simp [loopBody, Gen.tobj_core_reals_loop0, h5, h6, hk]
    · refine ⟨⟨h0, h1, h2, h3, h4, h5, hk' ▸ h6⟩, hsro, ?_⟩
      rw [hk', List.take_length] at hM; rw [hq']; exact hM

set_option maxHeartbeats 4000000 in
include hm hL in
/-- **`tobj_core_reals` refines `realsM`**: returns the count, leaves the cursor at
    the end of the last scanned number and the values in `r->d[a ..]`. -/
theorem reals_run (q0 : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) (hq0 : q0 ≤ e)
    (hac : a + c ≤ 8) (hd : vb ≠ qb ∧ vb ≠ rb ∧ vb ≠ 1007 ∧ vb ≠ 1001 ∧ vb ≠ 1002 ∧ qb ≠ rb ∧ qb ≠ 1007 ∧
      qb ≠ 1001 ∧ qb ≠ 1002 ∧ rb ≠ 1007 ∧ rb ≠ 1001 ∧ rb ≠ 1002 ∧ qb ≠ 4096 ∧ rb ≠ 4096)
    (hro : ro < 2 ^ 32) (hM : RMem m0 qb qo rb ro m0 q0 r0) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr rb ro, .int ⟨32, true⟩ a,
        .int ⟨32, true⟩ c], m0, false⟩ Gen.tobj_core_reals.body =
        .ok (.ret (some (.int ⟨32, true⟩ (realsM blk c q0 e).1.length)), s')) ∧
      RMem m0 qb qo rb ro s'.mem (realsM blk c q0 e).2 (setDs r0 a (realsM blk c q0 e).1) := by
  let L0 := frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr rb ro, .int ⟨32, true⟩ a,
        .int ⟨32, true⟩ c]
  have hinv : RInv blk m0 vb qb qo rb ro a c e r0 (realsM blk c q0 e).1 (realsM blk c q0 e).2
      ⟨L0.upd 6 (.int ⟨32, true⟩ 0), m0, false⟩ := by
    refine ⟨0, q0, ⟨?_, ?_, ?_, ?_, ?_, ?_, upd_same L0 6 _⟩, rfl, by omega, by omega, hq0, by simp, by simpa [setDs] using hM⟩
    all_goals simp [L0, -Obj.C.frameLocals_apply, mc]
  obtain ⟨K, s', hl, ⟨⟨_, _, _, _, _, _, h6⟩, _, hpost⟩⟩ := loop_meas (p := Gen.prog)
    (body := loopBody Gen.tobj_core_reals_loop0) _ _ (rMeasure c)
    (fun s hs => reals_step blk m0 vb hm hL qb qo rb ro a c e r0 _ _ he he64 hac hd hro s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n ⟨L0.upd 6 (.int ⟨32, true⟩ 0), m0, false⟩
      Gen.tobj_core_reals_loop0 = .ok (.normal, s') := hl
  refine ⟨K + 10, s', fun n hn => ?_, hpost⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 10 := ⟨n - K - 10, by omega⟩
  show execStmt Gen.prog (n + K + 10) ⟨L0, m0, false⟩ (.seq (.set 6 (.const (.int ⟨32, true⟩ 0)))
    (.seq Gen.tobj_core_reals_loop0 (.ret (some (.var 6))))) = _
  rw [show n + K + 10 = (n + K + 9) + 1 by omega, ex_seq]
  mc_simp [hl', h6]

end

end Obj.Core
