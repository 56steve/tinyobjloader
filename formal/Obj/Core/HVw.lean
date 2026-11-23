import Obj.Core.HJ
import Obj.Core.HTok
/-! `tobj_core_vw`: `vw <vertex> (<joint> <weight>)*`. -/
namespace Obj.Core
open Obj.C

/-- The joint/weight loop: (ok, state, records, pairs). Stops at the end or a `#`. -/
def vwLoop (blk : Block) (e q : Nat) (σ : CSt) (np : Nat) : Bool × CSt × List Rec × Nat :=
  if h : q < e ∧ bAt blk q ≠ 35 then
    if hj : (jwM blk q e σ).1 = true then
      let r := vwLoop blk e (skipM blk (jwM blk q e σ).2.1 e) (jwM blk q e σ).2.2.1 (np + 1)
      (r.1, r.2.1, (jwM blk q e σ).2.2.2 ++ r.2.2.1, r.2.2.2)
    else (false, σ, [], np)
  else (true, σ, [], np)
termination_by e - q
decreasing_by
  have := jwM_progress blk q e σ hj
  have := skipM_ge blk (jwM blk q e σ).2.1 e
  omega

theorem rec_fill3 (m : Mem) (rb : Nat) (R : Block) (hR : m rb = some R) (hRl : 112 ≤ R.length)
    (kind c x y : Nat) (hk : kind < 2 ^ 32) (hc : c < 2 ^ 32) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ∃ X1 X2 X3 X4,
      store (m.upd rb X1) (.int ⟨32, false⟩) (.ptr rb 4) (.int ⟨32, false⟩ c) = .ok (m.upd rb X2) ∧
      store (m.upd rb X2) (.int u64) (.ptr rb 24) (.int u64 x) = .ok (m.upd rb X3) ∧
      store (m.upd rb X3) (.int u64) (.ptr rb 32) (.int u64 y) = .ok (m.upd rb X4) ∧
      X1 = splice R 0 (encRec (recInit kind)) ∧
      X1.length = R.length ∧ X2.length = R.length ∧ X3.length = R.length ∧ X4.length = R.length ∧
      RecAt X4 0 { recInit kind with code := c, u0 := x, u1 := y } := by
  have hra0 := recAt_splice R 0 (recInit kind) hRl (recInit_wf kind hk)
  have hra1 := recAt_code _ 0 _ hra0 c hc
  have hra2 := recAt_u0 _ 0 _ hra1 x hx
  have hra3 := recAt_u1 _ 0 _ hra2 y hy
  simp only [Nat.zero_add] at hra1 hra2 hra3
  have l1 : (splice R 0 (encRec (recInit kind))).length = R.length := splice_length _ _ _ (by rw [encRec_length]; omega)
  generalize hX1 : splice R 0 (encRec (recInit kind)) = X1 at l1 hra1 hra2 hra3
  have l2 : (splice X1 4 (encodeLE 4 c)).length = R.length := by rw [splice_length' _ _ 4 _ (by omega), l1]
  generalize hX2 : splice X1 4 (encodeLE 4 c) = X2 at l2 hra2 hra3
  have l3 : (splice X2 24 (encodeLE 8 x)).length = R.length := by rw [splice_length' _ _ 8 _ (by omega), l2]
  generalize hX3 : splice X2 24 (encodeLE 8 x) = X3 at l3 hra3
  have l4 : (splice X3 32 (encodeLE 8 y)).length = R.length := by rw [splice_length' _ _ 8 _ (by omega), l3]
  refine ⟨X1, X2, X3, _, ?_, ?_, ?_, rfl, l1, l2, l3, l4, hra3⟩
  · rw [store_int_upd m rb 4 ⟨32, false⟩ c _ (by simp; omega), ← hX2]; rfl
  · rw [store_int_upd m rb 24 u64 x _ (by simp; omega), ← hX3]; rfl
  · rw [store_int_upd m rb 32 u64 y _ (by simp; omega)]; rfl

def vwRec (ng mag np : Nat) : Rec := { recInit 13 with code := ng, u0 := mag, u1 := np }

/-- Model of `tobj_core_vw`. -/
def vwM (blk : Block) (p e : Nat) (σ : CSt) : Bool × CSt × List Rec :=
  match scanIdxM blk p e with
  | none => (false, { σ with err := 4 }, [])
  | some (q1, ng, mag) =>
    let r := vwLoop blk e (skipM blk q1 e) σ 0
    if r.1 then (true, { r.2.1 with nrec := r.2.1.nrec + 1 }, r.2.2.1 ++ [vwRec ng mag r.2.2.2])
    else (false, { r.2.1 with err := 4 }, r.2.2.1)

theorem vwLoop_go (blk : Block) (e q : Nat) (σ : CSt) (np : Nat) (h : q < e ∧ bAt blk q ≠ 35)
    (hj : (jwM blk q e σ).1 = true) :
    vwLoop blk e q σ np =
      ((vwLoop blk e (skipM blk (jwM blk q e σ).2.1 e) (jwM blk q e σ).2.2.1 (np + 1)).1,
       (vwLoop blk e (skipM blk (jwM blk q e σ).2.1 e) (jwM blk q e σ).2.2.1 (np + 1)).2.1,
       (jwM blk q e σ).2.2.2 ++ (vwLoop blk e (skipM blk (jwM blk q e σ).2.1 e) (jwM blk q e σ).2.2.1 (np + 1)).2.2.1,
       (vwLoop blk e (skipM blk (jwM blk q e σ).2.1 e) (jwM blk q e σ).2.2.1 (np + 1)).2.2.2) := by
  rw [vwLoop, dif_pos h, dif_pos hj]

theorem vwLoop_fail (blk : Block) (e q : Nat) (σ : CSt) (np : Nat) (h : q < e ∧ bAt blk q ≠ 35)
    (hj : (jwM blk q e σ).1 = false) : vwLoop blk e q σ np = (false, σ, [], np) := by
  rw [vwLoop, dif_pos h, dif_neg (by simp [hj])]

theorem vwLoop_stop (blk : Block) (e q : Nat) (σ : CSt) (np : Nat) (h : ¬ (q < e ∧ bAt blk q ≠ 35)) :
    vwLoop blk e q σ np = (true, σ, [], np) := by
  rw [vwLoop, dif_neg h]

theorem jwM_state (blk : Block) (q e : Nat) (σ : CSt) :
    ((jwM blk q e σ).1 = true → (jwM blk q e σ).2.2.1 = { σ with nrec := σ.nrec + 1 } ∧ (jwM blk q e σ).2.2.2.length = 1) ∧
    ((jwM blk q e σ).1 = false → (jwM blk q e σ).2.2.1 = σ ∧ (jwM blk q e σ).2.2.2 = []) := by
  unfold jwM; dsimp only
  split <;> (try split) <;> simp

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block) (LV LA LL : Nat) (σ0 : CSt) (recs0 : List Rec)
  (e q0 ngv magv : Nat)

def vF : Bool × CSt × List Rec × Nat := vwLoop blk e q0 σ0 0

def VInv (s : State) : Prop := ∃ q σ' np dn rest,
  s.locals 0 = some (.ptr sb so) ∧ s.locals 2 = some (.int u64 e) ∧ s.locals 7 = some (.int ⟨32, false⟩ ngv) ∧
  s.locals 8 = some (.int u64 magv) ∧ s.locals 9 = some (.int u64 np) ∧ s.ro = false ∧ q ≤ e ∧
  (∃ QB, s.mem 1103 = some QB ∧ 8 ≤ QB.length ∧ Cell QB 0 8 q) ∧
  σ' = { σ0 with nrec := σ'.nrec } ∧ σ'.nrec + (e - q) ≤ σ0.nrec + (e - q0) ∧ np + (e - q) ≤ e - q0 ∧
  Env blk vb sb so lb lo LB LV LA LL s.mem σ' (recs0 ++ dn) ∧
  vwLoop blk e q σ' np = ((vF blk σ0 e q0).1, (vF blk σ0 e q0).2.1, rest, (vF blk σ0 e q0).2.2.2) ∧
  dn ++ rest = (vF blk σ0 e q0).2.2.1

def VPost (s : State) : Prop :=
  (vF blk σ0 e q0).1 = true ∧ s.locals 0 = some (.ptr sb so) ∧ s.locals 7 = some (.int ⟨32, false⟩ ngv) ∧
  s.locals 8 = some (.int u64 magv) ∧ s.locals 9 = some (.int u64 (vF blk σ0 e q0).2.2.2) ∧ s.ro = false ∧
  (vF blk σ0 e q0).2.2.2 ≤ e ∧
  (vF blk σ0 e q0).2.1 = { σ0 with nrec := (vF blk σ0 e q0).2.1.nrec } ∧ (vF blk σ0 e q0).2.1.nrec ≤ σ0.nrec + e ∧
  Env blk vb sb so lb lo LB LV LA LL s.mem (vF blk σ0 e q0).2.1 (recs0 ++ (vF blk σ0 e q0).2.2.1)

def VPostR (v : Option Val) (s : State) : Prop :=
  v = some (.int ⟨8, false⟩ 0) ∧ (vF blk σ0 e q0).1 = false ∧
  Env blk vb sb so lb lo LB LV LA LL s.mem { (vF blk σ0 e q0).2.1 with err := 4 } (recs0 ++ (vF blk σ0 e q0).2.2.1)

def vMeasure (s : State) : Nat :=
  match s.locals 9 with
  | some (.int _ np) => e + 1 - np
  | _ => 0
end

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block) (LV LA LL : Nat) (σ0 : CSt) (recs0 : List Rec)
  (e q0 ngv magv : Nat)

set_option maxHeartbeats 16000000 in
theorem vw_step (hd : EnvDis vb sb so lb lo σ0) (hb : Bnd σ0) (hroom : σ0.nrec + e + 2 < 2 ^ 60)
    (he : e ≤ blk.length) (he64 : e < 2 ^ 60) (hq0 : q0 ≤ e) (s : State)
    (hs : VInv blk vb sb so lb lo LB LV LA LL σ0 recs0 e q0 ngv magv s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_vw_loop0) = .ok (.brk, s')) ∧
        VPost blk vb sb so lb lo LB LV LA LL σ0 recs0 e q0 ngv magv s') ∨
      ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_vw_loop0) = .ok (.normal, s')) ∧
        VInv blk vb sb so lb lo LB LV LA LL σ0 recs0 e q0 ngv magv s' ∧ vMeasure e s' < vMeasure e s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_vw_loop0) = .ok (.ret v, s')) ∧
        VPostR blk vb sb so lb lo LB LV LA LL σ0 recs0 e q0 v s') := by
  obtain ⟨q, σ', np, dn, rest, h0, h2, h7, h8, h9, hro, hqe, ⟨QB, hQ, hQl, hQc⟩, hσ, hcnt, hnp, hE, hcm, hdn⟩ := hs
  have hd' := envDis_congr vb sb so lb lo σ0 σ' hd (by rw [hσ])
  have hm := hE.1
  obtain ⟨pa, _, lbuf, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ' _ hE hd'
  have lq := load_int_cell s.mem 1103 0 q u64 QB hQ (by simpa [IntTy.bytes] using hQc)
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  by_cases hc : q < e ∧ bAt blk q ≠ 35
  · have hqb := hc.1
    have lb8 := load_u8 s.mem vb q blk hm (by omega)
    have pb := ptrAddN_ptr s.mem vb 0 q blk hm (by omega)
    have hbq := bAt_lt blk q
    have hb' : Bnd σ' := bnd_nrec' σ0 σ' hb hσ (by omega)
    obtain ⟨Kj, sj, hexj, hEj, ⟨QBj, hQj, hQlj, hQcj⟩⟩ := jw_run blk vb sb so lb lo LB LV LA LL s.mem σ' _ hE hd' hb'
      (by omega) 1103 q e (by simp [synIds, SynSz]) (by decide) (by decide) (by decide) (by decide) QB hQ hQl hQc hqe he he64
    obtain ⟨hok1, hok2⟩ := jwM_state blk q e σ'
    cases hj : (jwM blk q e σ').1 with
    | false =>
      obtain ⟨hs1, hs2⟩ := hok2 hj
      rw [hs1, hs2] at hEj
      rw [vwLoop_fail blk e q σ' np hc hj] at hcm
      simp only [Prod.mk.injEq] at hcm
      obtain ⟨hF1, hF2, hr, _⟩ := hcm
      subst hr
      obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hEj
      obtain ⟨paj, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hEj hd'
      have hse := store_int_cell sj.mem sb (so + 92) 4 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
      simp only [IntTy.bytes] at hse
      have hEf := env_st blk vb sb so lb lo LB LV LA LL sj.mem σ' _ _ hEj hd' _ (stAt_err SB so σ' hst 4 (by decide))
        rfl rfl rfl rfl rfl
      refine ⟨Kj + 100, ⟨s.locals.upd 10 (.int ⟨8, false⟩ 0), sj.mem.upd sb (splice SB (so + 92) (encodeLE 4 4)), false⟩,
        Or.inr (Or.inr ⟨_, fun f hf => ?_, rfl, hF1.symm, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + Kj + 100 := ⟨f - Kj - 100, by omega⟩
        simp only [hj] at hexj
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_vw_loop0, h0, h2, lq, hc, pa, lbuf, pb, lb8, hexj, paj, hse]
      · rw [List.append_nil] at hdn hEf; rw [← hF2, ← hdn]; exact hEf
    | true =>
      obtain ⟨hs1, hs2⟩ := hok1 hj
      have hprog := jwM_progress blk q e σ' hj
      have hq'e : (jwM blk q e σ').2.1 ≤ e := by
        simp only [jwM]; split <;> (try split) <;> exact realsM_le blk 1 _ e (realsM_le blk 1 q e hqe)
      rw [hs1] at hEj
      have hd1 := envDis_congr vb sb so lb lo σ0 { σ' with nrec := σ'.nrec + 1 } hd (by rw [hσ])
      obtain ⟨paj, _, lbufj, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hEj hd1
      have hmj := hEj.1
      have lqj := load_int_cell sj.mem 1103 0 _ u64 QBj hQj (by simpa [IntTy.bytes] using hQcj)
      have hsk := skip_run blk sj.mem vb hmj (jwM blk q e σ').2.1 e true he (by omega) hq'e
      have hq'' := skipM_le blk (jwM blk q e σ').2.1 e hq'e
      have hq''g := skipM_ge blk (jwM blk q e σ').2.1 e
      have sq := store_int_cell sj.mem 1103 0 (skipM blk (jwM blk q e σ').2.1 e) u64 QBj hQj
        (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at sq
      have hlq : (splice QBj 0 (encodeLE 8 (skipM blk (jwM blk q e σ').2.1 e))).length = QBj.length :=
        splice_length' _ _ 8 _ (by omega)
      have hE2 := env_upd_syn blk vb sb so lb lo LB LV LA LL sj.mem _ _ hEj hd1 1103 (by simp [synIds, SynSz]) QBj _ hQj hlq
      rw [vwLoop_go blk e q σ' np hc hj, hs1] at hcm
      simp only [Prod.mk.injEq] at hcm
      obtain ⟨hF1, hF2, hF3, hF4⟩ := hcm
      refine ⟨Kj + e + 100, ⟨(s.locals.upd 10 (.int ⟨8, false⟩ 1)).upd 9 (.int u64 (np + 1)),
        sj.mem.upd 1103 (splice QBj 0 (encodeLE 8 (skipM blk (jwM blk q e σ').2.1 e))), false⟩,
        Or.inr (Or.inl ⟨fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + Kj + e + 100 := ⟨f - Kj - e - 100, by omega⟩
        simp only [hj] at hexj
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_vw_loop0, h0, h2, h9, lq, hc, pa, lbuf, pb, lb8, hexj, paj, lbufj, lqj, hsk, sq]
      · refine ⟨skipM blk (jwM blk q e σ').2.1 e, { σ' with nrec := σ'.nrec + 1 }, np + 1,
          dn ++ (jwM blk q e σ').2.2.2, (vwLoop blk e (skipM blk (jwM blk q e σ').2.1 e)
            { σ' with nrec := σ'.nrec + 1 } (np + 1)).2.2.1, ?_, ?_, ?_, ?_, ?_, rfl, hq'',
          ⟨splice QBj 0 (encodeLE 8 (skipM blk (jwM blk q e σ').2.1 e)), by simp [Mem.upd], by rw [hlq]; omega,
            cell_splice_same _ _ _ _ (by omega) (by omega)⟩,
          by rw [hσ], ?_, ?_, by rw [← List.append_assoc]; exact hE2, ?_, ?_⟩
        · mc_simp [h0]
        · mc_simp [h2]
        · mc_simp [h7]
        · mc_simp [h8]
        · mc_simp
        · simp; omega
        · omega
        · rw [← hF1, ← hF2, ← hF4]
        · rw [← hdn, ← hF3, List.append_assoc]
      · mc_simp [vMeasure, h9]
        omega
  · rw [vwLoop_stop blk e q σ' np hc] at hcm
    simp only [Prod.mk.injEq] at hcm
    obtain ⟨hF1, hF2, hr, hF4⟩ := hcm
    subst hr
    refine ⟨40, s, Or.inl ⟨fun f hf => ?_, hF1.symm, h0, h7, h8, by rw [h9, hF4], hro, by omega,
      by rw [← hF2]; exact hσ, by rw [← hF2]; omega, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ j, f = j + 40 := ⟨f - 40, by omega⟩
      rw [hs0]
      by_cases hqe' : q < e
      · have hbq : bAt blk q = 35 := by omega
        have lb8 := load_u8 s.mem vb q blk hm (by omega)
        have pb := ptrAddN_ptr s.mem vb 0 q blk hm (by omega)
        mc_simp [loopBody, Gen.tobj_core_vw_loop0, h0, h2, lq, hqe', pa, lbuf, pb, lb8, hbq]
      · mc_simp [loopBody, Gen.tobj_core_vw_loop0, h0, h2, lq, hqe']
    · rw [List.append_nil] at hdn; rw [← hF2, ← hdn]; exact hE
end

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem vw_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hroom : σ.nrec + e + 4 < 2 ^ 60) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_vw.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (vwM blk p e σ).1 then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (vwM blk p e σ).2.1 (recs ++ (vwM blk p e σ).2.2) := by
  have hE := h
  obtain ⟨hm, hL, _, _, _, _, _, _, _, hsyn⟩ := h
  have nv := fun x (hx : x ∈ synIds) => synIds_ne vb hd.1 x hx
  obtain ⟨pa, _, lbuf, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL m σ recs hE hd
  obtain ⟨B3, hB3, hB3l⟩ := scrOK_get _ _ hsyn 1103 8 (by simp [SynSz])
  obtain ⟨B4, hB4, hB4l⟩ := scrOK_get _ _ hsyn 1104 1 (by simp [SynSz])
  obtain ⟨B5, hB5, hB5l⟩ := scrOK_get _ _ hsyn 1105 112 (by simp [SynSz])
  have s3 := store_int_cell m 1103 0 p u64 B3 hB3 (by simp [IntTy.bytes]; omega)
  have s4 := store_int_cell (m.upd 1103 (splice B3 0 (encodeLE 8 p))) 1104 0 0 ⟨8, false⟩ B4
    (by simp [Mem.upd, hB4]) (by simp [IntTy.bytes]; omega)
  have s5 := store_int_cell ((m.upd 1103 (splice B3 0 (encodeLE 8 p))).upd 1104 (splice B4 0 (encodeLE 1 0)))
    1105 0 0 u64 B5 (by simp [Mem.upd, hB5]) (by simp [IntTy.bytes]; omega)
  simp only [IntTy.bytes] at s3 s4 s5
  generalize hM3 : (((m.upd 1103 (splice B3 0 (encodeLE 8 p))).upd 1104 (splice B4 0 (encodeLE 1 0))).upd 1105
    (splice B5 0 (encodeLE 8 0))) = M3 at s5
  have l3 : (splice B3 0 (encodeLE 8 p)).length = B3.length := splice_length' _ _ 8 _ (by omega)
  have l4 : (splice B4 0 (encodeLE 1 0)).length = B4.length := splice_length' _ _ 1 _ (by omega)
  have l5 : (splice B5 0 (encodeLE 8 0)).length = B5.length := splice_length' _ _ 8 _ (by omega)
  have hsh3 : Shape m M3 := by
    rw [← hM3]
    exact shape_trans (shape_trans (shape_upd _ _ _ _ hB3 l3) (shape_upd _ _ _ _ (by simp [Mem.upd, hB4]) l4))
      (shape_upd _ _ _ _ (by simp [Mem.upd, hB5]) l5)
  have hE3 := env_frame blk vb sb so lb lo LB LV LA LL m M3 σ recs hE hd (fun b hb' => by
      have h3 : b ≠ 1103 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h4 : b ≠ 1104 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h5 : b ≠ 1105 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      rw [← hM3]; simp [Mem.upd, h3, h4, h5]) hsh3
  obtain ⟨pa3, _, lbuf3, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL M3 σ recs hE3 hd
  have hq3 : M3 1103 = some (splice B3 0 (encodeLE 8 p)) := by rw [← hM3]; simp [Mem.upd]
  have hn3 : M3 1104 = some (splice B4 0 (encodeLE 1 0)) := by rw [← hM3]; simp [Mem.upd]
  have hm3 : M3 1105 = some (splice B5 0 (encodeLE 8 0)) := by rw [← hM3]; simp [Mem.upd]
  obtain ⟨K, hK3⟩ := scan_idx_run blk M3 vb (by rw [← hM3]; simp [Mem.upd, nv 1103 (by simp [synIds, SynSz]),
      nv 1104 (by simp [synIds, SynSz]), nv 1105 (by simp [synIds, SynSz]), hm])
    1103 0 p _ hq3 (cell_splice_same _ _ _ _ (by omega) (by omega)) 1104 0 _ hn3 (by omega) 1105 0 _ hm3 (by omega)
    ⟨nv 1103 (by simp [synIds, SynSz]), nv 1104 (by simp [synIds, SynSz]), nv 1105 (by simp [synIds, SynSz]),
      by decide, by decide, by decide⟩ e he (by omega) hp
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  cases hsi : scanIdxM blk p e with
  | none =>
    rw [hsi] at hK3
    obtain ⟨l, hex⟩ := hK3
    have : vwM blk p e σ = (false, { σ with err := 4 }, []) := by simp [vwM, hsi]
    rw [this]
    obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL M3 σ recs hE3
    have hse := store_int_cell M3 sb (so + 92) 4 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
    simp only [IntTy.bytes] at hse
    have hEf := env_st blk vb sb so lb lo LB LV LA LL M3 σ _ recs hE3 hd _ (stAt_err SB so σ hst 4 (by decide))
      rfl rfl rfl rfl rfl
    refine ⟨K + 100, ⟨L0.upd 6 (.int ⟨8, false⟩ 0), M3.upd sb (splice SB (so + 92) (encodeLE 4 4)), false⟩,
      fun n hn => ?_, by simpa using hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 100 := ⟨n - K - 100, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_vw, s3, s4, s5, pa3, lbuf3, hex, hse]
  | some x =>
    obtain ⟨q1, ng, mag⟩ := x
    rw [hsi] at hK3
    obtain ⟨l, hex⟩ := hK3
    obtain ⟨hng, hmag, hq1e⟩ := scanIdxM_bounds blk p e q1 ng mag hsi hp
    generalize hM4 : idxMem M3 1103 0 (splice B3 0 (encodeLE 8 p)) 1104 0 (splice B4 0 (encodeLE 1 0)) 1105 0
      (splice B5 0 (encodeLE 8 0)) q1 ng mag = M4 at hex
    have hE4 := env_frame blk vb sb so lb lo LB LV LA LL M3 M4 σ recs hE3 hd (fun b hb' => by
      have h3 : b ≠ 1103 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h4 : b ≠ 1104 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h5 : b ≠ 1105 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      rw [← hM4]; simp [idxMem, Mem.upd, h3, h4, h5]) (exec_shape Gen.prog _ _ _ _ _ (hex K (Nat.le_refl _)))
    obtain ⟨pa4, _, lbuf4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL M4 σ recs hE4 hd
    have hm4 := hE4.1
    have h43 : M4 1103 = some (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)) := by
      rw [← hM4]; simp [idxMem, Mem.upd]
    have hl3 : load M4 (.int u64) (.ptr 1103 0) = .ok (.int u64 q1) :=
      load_int_cell M4 1103 0 q1 u64 _ h43 (cell_splice_same _ _ _ _ (by rw [l3]; simp [IntTy.bytes]; omega)
        (by simp [IntTy.bytes]; omega))
    have hl4 : load M4 (.int ⟨8, false⟩) (.ptr 1104 0) = .ok (.int ⟨8, false⟩ ng) := by
      apply load_int_cell M4 1104 0 ng ⟨8, false⟩ (splice (splice B4 0 (encodeLE 1 0)) 0 (encodeLE 1 ng))
      · rw [← hM4]; simp [idxMem, Mem.upd]
      · exact cell_splice_same _ _ _ _ (by rw [l4]; simp [IntTy.bytes]; omega) (by simp [IntTy.bytes]; omega)
    have hl5 : load M4 (.int u64) (.ptr 1105 0) = .ok (.int u64 mag) := by
      apply load_int_cell M4 1105 0 mag u64 (splice (splice B5 0 (encodeLE 8 0)) 0 (encodeLE 8 mag))
      · rw [← hM4]; simp [idxMem, Mem.upd]
      · exact cell_splice_same _ _ _ _ (by rw [l5]; simp [IntTy.bytes]; omega) (by simp [IntTy.bytes]; omega)
    have hsk := skip_run blk M4 vb hm4 q1 e true he (by omega) hq1e
    have hq0 := skipM_le blk q1 e hq1e
    have sq := store_int_cell M4 1103 0 (skipM blk q1 e) u64 _ h43
      (by rw [splice_length' _ _ 8 _ (by omega), l3]; simp [IntTy.bytes]; omega)
    simp only [IntTy.bytes] at sq
    have hlq : (splice (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)) 0 (encodeLE 8 (skipM blk q1 e))).length
        = (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)).length := splice_length' _ _ 8 _ (by
          rw [splice_length' _ _ 8 _ (by omega), l3]; omega)
    have hE5 := env_upd_syn blk vb sb so lb lo LB LV LA LL M4 σ recs hE4 hd 1103 (by simp [synIds, SynSz]) _ _ h43 hlq
    have hlqv : (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)).length = B3.length := by
      rw [splice_length' _ _ 8 _ (by omega), l3]
    have hinv : VInv blk vb sb so lb lo LB LV LA LL σ recs e (skipM blk q1 e) ng mag
        ⟨(((L0.upd 6 (.int ⟨8, false⟩ 1)).upd 7 (.int ⟨32, false⟩ ng)).upd 8 (.int u64 mag)).upd 9 (.int u64 0),
          M4.upd 1103 (splice (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)) 0 (encodeLE 8 (skipM blk q1 e))),
          false⟩ := by
      refine ⟨skipM blk q1 e, σ, 0, [], (vF blk σ e (skipM blk q1 e)).2.2.1, ?_, ?_, ?_, ?_, ?_, rfl, hq0,
        ⟨splice (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)) 0 (encodeLE 8 (skipM blk q1 e)),
          by simp [Mem.upd], by rw [hlq, hlqv]; omega, cell_splice_same _ _ _ _ (by rw [hlqv]; omega) (by omega)⟩,
        rfl, Nat.le_refl _, by omega, by simpa using hE5, rfl, by simp⟩ <;> (subst hL0; mc_simp)
    obtain ⟨Kl, s', o, hl, hres⟩ := loop_meas_ret (p := Gen.prog) (body := loopBody Gen.tobj_core_vw_loop0)
      _ _ _ (vMeasure e) (fun s hs => vw_step blk vb sb so lb lo LB LV LA LL σ recs e (skipM blk q1 e) ng mag hd hb
        (by omega) he he64 hq0 s hs) _ hinv
    have hl' : ∀ n, Kl ≤ n → execStmt Gen.prog n ⟨(((L0.upd 6 (.int ⟨8, false⟩ 1)).upd 7 (.int ⟨32, false⟩ ng)).upd 8
        (.int u64 mag)).upd 9 (.int u64 0), M4.upd 1103 (splice (splice (splice B3 0 (encodeLE 8 p)) 0 (encodeLE 8 q1)) 0
        (encodeLE 8 (skipM blk q1 e))), false⟩ Gen.tobj_core_vw_loop0 = .ok (o, s') := hl
    rcases hres with ⟨rfl, hF1, h0', h7', h8', h9', hro', hnp, hFσ, hFn, hEF⟩ | ⟨v, rfl, rfl, hF1, hEF⟩
    · simp only [vF] at hF1 h9' hnp hFσ hFn hEF
      generalize hF : vwLoop blk e (skipM blk q1 e) σ 0 = F at hF1 h9' hnp hFσ hFn hEF
      have : vwM blk p e σ = (true, { F.2.1 with nrec := F.2.1.nrec + 1 }, F.2.2.1 ++ [vwRec ng mag F.2.2.2]) := by
        simp [vwM, hsi, hF, hF1]
      rw [this]
      have hdF := envDis_congr vb sb so lb lo σ F.2.1 hd (by rw [hFσ])
      have hbF : Bnd F.2.1 := bnd_nrec' σ F.2.1 hb hFσ (by omega)
      have hsynF := hEF.2.2.2.2.2.2.2.2.2
      obtain ⟨R, hR, hRl⟩ := scrOK_get _ _ hsynF 1111 112 (by simp [SynSz])
      obtain ⟨li, hi⟩ := rec_init_run s'.mem 1111 0 13 R hR (by omega) (by decide) (by decide)
      obtain ⟨X1, X2, X3, X4, st1, st2, st3, hX1, l1, l2, l3', l4', hra⟩ :=
        rec_fill3 s'.mem 1111 R hR hRl 13 ng mag F.2.2.2 (by decide) (by omega) (by omega) (by omega)
      rw [← hX1] at hi
      have g := fun X (hX : X.length = R.length) k (hk : k ≤ 112) => ptrAddN_upd s'.mem 1111 0 k X (by omega)
      have q2 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (s'.mem.upd 1111 X2) (.ptr 1111 24) z = .ok (.ptr 1111 (24 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_upd s'.mem 1111 24 z X2 (by omega) (by omega)]; congr 2; omega
      have q3 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (s'.mem.upd 1111 X3) (.ptr 1111 24) z = .ok (.ptr 1111 (24 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_upd s'.mem 1111 24 z X3 (by omega) (by omega)]; congr 2; omega
      obtain ⟨Ke, se, hexe, hEe, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ F.2.1 _
        (env_upd_syn blk vb sb so lb lo LB LV LA LL s'.mem F.2.1 _ hEF hdF 1111 (by simp [synIds, SynSz]) R X4 hR l4')
        hdF hbF 1111 (by simp [synIds, SynSz]) X4 (vwRec ng mag F.2.2.2) (by simp [Mem.upd]) hra
      refine ⟨K + Kl + Ke + e + 200, ⟨s'.locals, se.mem, false⟩, fun n hn => ?_, by simpa [List.append_assoc] using hEe⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K + Kl + Ke + e + 200 := ⟨n - K - Kl - Ke - e - 200, by omega⟩
      have hs' : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro']
      rw [hs'] at hl'
      subst hL0
      mc_simp [Gen.tobj_core_vw, s3, s4, s5, pa3, lbuf3, hex, pa4, lbuf4, hl3, hl4, hl5, hsk, sq, hl', h0', h7', h8',
        h9', hi, st1, st2, st3, g X1 l1, g X2 l2, g X3 l3', q2, q3, hexe]
    · simp only [vF] at hF1 hEF
      have : vwM blk p e σ = (false, { (vwLoop blk e (skipM blk q1 e) σ 0).2.1 with err := 4 },
          (vwLoop blk e (skipM blk q1 e) σ 0).2.2.1) := by simp [vwM, hsi, hF1]
      rw [this]
      refine ⟨K + Kl + e + 100, s', fun n hn => ?_, hEF⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K + Kl + e + 100 := ⟨n - K - Kl - e - 100, by omega⟩
      subst hL0
      mc_simp [Gen.tobj_core_vw, s3, s4, s5, pa3, lbuf3, hex, pa4, lbuf4, hl3, hl4, hl5, hsk, sq, hl']
end

end Obj.Core
