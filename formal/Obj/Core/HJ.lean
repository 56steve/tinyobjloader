import Obj.Core.HV
/-! The `vw` skin-weight extension: `tobj_core_jw` and `tobj_core_vw`. -/
namespace Obj.Core
open Obj.C

/-- `-1.0` as a binary64 bit pattern. -/
def NEGONE : Nat := F64.negBits 4607182418800017408
/-- `2147483647.0`. -/
def JMAX : Nat := 4746794007244308480

def f64Ge (a b : Nat) : Bool := !(f64IsNaN a || f64IsNaN b) && decide (f64Key a ≥ f64Key b)
def f64Gt (a b : Nat) : Bool := !(f64IsNaN a || f64IsNaN b) && decide (f64Key a > f64Key b)

/-- A joint value accepted by `jw` is a valid `trunc_int` argument. -/
theorem jw_exp_ok (x : Nat) (hx : x < 2 ^ 64) (h1 : f64Ge x 0 = true) (h2 : f64Gt x JMAX = false) :
    x / 4503599627370496 &&& 2047 ≤ 1053 := by
  have k0 : f64Key 0 = 0 := by simp [f64Key]
  have kJ : f64Key JMAX = 4746794007244308480 := by simp [f64Key, JMAX]
  have nJ : f64IsNaN JMAX = false := by simp [f64IsNaN, JMAX]
  have kx : f64Key x = if x / 2 ^ 63 % 2 = 1 then -((x % 2 ^ 63 : Nat) : Int) else ((x % 2 ^ 63 : Nat) : Int) := rfl
  simp only [f64Ge, Bool.and_eq_true, decide_eq_true_eq, k0] at h1
  obtain ⟨hn, h1⟩ := h1
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hn
  simp only [f64Gt, hn.1, nJ, Bool.or_false, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, kJ] at h2
  rw [kx] at h1 h2
  by_cases hs : x / 2 ^ 63 % 2 = 1
  · rw [if_pos hs] at h1
    have : x % 2 ^ 63 = 0 := by omega
    have hx' : x = 2 ^ 63 := by omega
    subst hx'; decide
  · rw [if_neg hs] at h2
    have : x / 4503599627370496 ≤ 1053 := by omega
    exact Nat.le_trans Nat.and_le_left this

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 4000000 in
/-- `env_reals` with the cursor in synthetic block `qb`. -/
theorem env_reals_q (LV LA LL : Nat) (M : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL M σ recs) (hd : EnvDis vb sb so lb lo σ) (r : Rec) (q a c e qb : Nat)
    (hqb : qb ∈ synIds) (hq3 : qb ≠ 1003) (hq7 : qb ≠ 1007) (hq1 : qb ≠ 1001) (hq2 : qb ≠ 1002)
    (hq : q ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) (hac : a + c ≤ 8)
    (RB : Block) (hR : M 1003 = some RB) (hra : RecAt RB 0 r)
    (QB : Block) (hQ : M qb = some QB) (hQl : 8 ≤ QB.length) (hQc : Cell QB 0 8 q) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .ptr qb 0, .int u64 e, .ptr 1003 0, .int ⟨32, true⟩ a,
        .int ⟨32, true⟩ c], M, false⟩ Gen.tobj_core_reals.body =
        .ok (.ret (some (.int ⟨32, true⟩ (realsM blk c q e).1.length)), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem σ recs ∧
      (∃ RB', s'.mem 1003 = some RB' ∧ RecAt RB' 0 (setDs r a (realsM blk c q e).1)) ∧
      (∃ QB', s'.mem qb = some QB' ∧ 8 ≤ QB'.length ∧ Cell QB' 0 8 (realsM blk c q e).2) := by
  have hE := h
  obtain ⟨hm, hL, _, _, _, _, _, _, _, hsyn⟩ := h
  have dv := hd.1
  have nv := fun x (hx : x ∈ synIds) => synIds_ne vb dv x hx
  obtain ⟨D7, hD7, hD7l⟩ := scrOK_get _ _ hsyn 1007 8 (by simp [SynSz])
  obtain ⟨D1, hD1, hD1l⟩ := scrOK_get _ _ hsyn 1001 8 (by simp [SynSz])
  obtain ⟨D2, hD2, hD2l⟩ := scrOK_get _ _ hsyn 1002 8 (by simp [SynSz])
  have h4 : qb ≠ 4096 := fun e => by rw [e] at hqb; simp [synIds, SynSz] at hqb
  obtain ⟨K, s', hex, ⟨QB', hQ', hQl', hQc'⟩, ⟨RB', hR', hra'⟩, _, _, hfr⟩ :=
    reals_run blk M vb hm hL qb 0 1003 0 a c e r q he he64 hq hac
      ⟨nv qb hqb, nv 1003 (by simp [synIds, SynSz]), nv 1007 (by simp [synIds, SynSz]),
       nv 1001 (by simp [synIds, SynSz]), nv 1002 (by simp [synIds, SynSz]), hq3, hq7, hq1, hq2,
       by decide, by decide, by decide, h4, by decide⟩ (by decide)
      ⟨⟨QB, hQ, hQl, hQc⟩, ⟨RB, hR, hra⟩, ⟨D7, hD7, hD7l⟩, ⟨⟨D1, hD1, hD1l⟩, ⟨D2, hD2, hD2l⟩⟩,
        fun _ _ _ _ _ _ => rfl⟩
  refine ⟨K, s', hex, env_frame blk vb sb so lb lo LB LV LA LL M s'.mem σ recs hE hd (fun b hb' => hfr b
      (fun e => hb' (e ▸ hqb)) (fun e => hb' (e ▸ by simp [synIds, SynSz]))
      (fun e => hb' (e ▸ by simp [synIds, SynSz])) (fun e => hb' (e ▸ by simp [synIds, SynSz]))
      (fun e => hb' (e ▸ by simp [synIds, SynSz]))) (exec_shape_of hex), ⟨RB', hR', hra'⟩, ⟨QB', hQ', hQl', hQc'⟩⟩
end

def jwRec0 : Rec := ((recInit 12).setD 0 NEGONE).setD 1 NEGONE

/-- Model of `tobj_core_jw`: (ok, new cursor, new state, records). -/
def jwM (blk : Block) (q e : Nat) (σ : CSt) : Bool × Nat × CSt × List Rec :=
  let r1 := realsM blk 1 q e
  let r2 := realsM blk 1 r1.2 e
  let R := setDs (setDs jwRec0 0 r1.1) 1 r2.1
  if f64Ge R.d0 0 = false then (false, r2.2, σ, [])
  else if f64Gt R.d0 JMAX = true then (false, r2.2, σ, [])
  else (true, r2.2, { σ with nrec := σ.nrec + 1 }, [{ R with i0 := truncBitsM R.d0 }])

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

theorem f64_ge' (a b : Nat) : binF64 .ge a b = .ok (boolVal (f64Ge a b)) := rfl
theorem f64_gt' (a b : Nat) : binF64 .gt a b = .ok (boolVal (f64Gt a b)) := rfl

theorem recAt_cell (blk : Block) (o : Nat) (r : Rec) (h : RecAt blk o r) (off k v : Nat) (hm : (off, k, v) ∈ r.fields) :
    Cell blk (o + off) k v := (h.2 _ hm).1 |> fun _ => (h.2 _ hm).2.1 |> fun _ => by
  have := h.2 _ hm; exact ⟨this.1, this.2.1, this.2.2⟩

set_option maxHeartbeats 16000000 in
theorem jw_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (hroom : σ.nrec + 1 < 2 ^ 60) (qb q e : Nat) (hqb : qb ∈ synIds) (hq3 : qb ≠ 1003) (hq7 : qb ≠ 1007)
    (hq1 : qb ≠ 1001) (hq2 : qb ≠ 1002)
    (QB : Block) (hQ : m qb = some QB) (hQl : 8 ≤ QB.length) (hQc : Cell QB 0 8 q)
    (hq : q ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .ptr qb 0, .int u64 e], m, false⟩ Gen.tobj_core_jw.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (jwM blk q e σ).1 then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (jwM blk q e σ).2.2.1 (recs ++ (jwM blk q e σ).2.2.2) ∧
      (∃ QB', s'.mem qb = some QB' ∧ 8 ≤ QB'.length ∧ Cell QB' 0 8 (jwM blk q e σ).2.1) := by
  have hE := h
  have hsyn := h.2.2.2.2.2.2.2.2.2
  have dav := hd.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R3, hR3, hR3l⟩ := scrOK_get _ _ hsyn 1003 112 (by simp [SynSz])
  obtain ⟨li, hi⟩ := rec_init_run m 1003 0 12 R3 hR3 (by omega) (by decide) (by decide)
  generalize hX1 : splice R3 0 (encRec (recInit 12)) = X1 at hi
  have hra1 : RecAt X1 0 (recInit 12) := hX1 ▸ recAt_splice R3 0 (recInit 12) hR3l (recInit_wf 12 (by decide))
  have hX1l : X1.length = R3.length := by rw [← hX1]; exact splice_length _ _ _ (by rw [encRec_length]; omega)
  have hN : NEGONE < 2 ^ 64 := by decide
  have p1 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1003 0 k X1 (by omega)
  have q1 : ∀ z : Int, 0 ≤ z → z ≤ 56 → ptrAdd (m.upd 1003 X1) (.ptr 1003 48) z = .ok (.ptr 1003 (48 + z.toNat)) :=
    fun z a b => by rw [ptrAdd_upd m 1003 48 z X1 (by omega) (by omega)]; congr 2; omega
  have st1 := store_f64_upd m 1003 48 NEGONE X1 (by omega)
  have hra2 := recAt_setD X1 0 _ hra1 0 NEGONE (by decide) hN
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero] at hra2
  have hX2l : (splice X1 48 (encodeLE 8 NEGONE)).length = R3.length := by rw [splice_length' _ _ 8 _ (by omega), hX1l]
  generalize hX2 : splice X1 48 (encodeLE 8 NEGONE) = X2 at st1 hra2 hX2l
  have p2 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1003 0 k X2 (by omega)
  have q2 : ∀ z : Int, 0 ≤ z → z ≤ 56 → ptrAdd (m.upd 1003 X2) (.ptr 1003 48) z = .ok (.ptr 1003 (48 + z.toNat)) :=
    fun z a b => by rw [ptrAdd_upd m 1003 48 z X2 (by omega) (by omega)]; congr 2; omega
  have st2 := store_f64_upd m 1003 56 NEGONE X2 (by omega)
  have hra3 := recAt_setD X2 0 _ hra2 1 NEGONE (by decide) hN
  simp only [Nat.zero_add, Nat.mul_one] at hra3
  have hX3l : (splice X2 56 (encodeLE 8 NEGONE)).length = R3.length := by rw [splice_length' _ _ 8 _ (by omega), hX2l]
  generalize hX3 : splice X2 56 (encodeLE 8 NEGONE) = X3 at st2 hra3 hX3l
  have hE3 := env_upd_syn blk vb sb so lb lo LB LV LA LL m σ recs hE hd 1003 (by simp [synIds, SynSz]) R3 X3 hR3 hX3l
  obtain ⟨pa3, _, lbuf3, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE3 hd
  obtain ⟨K1, s4, hex1, hE4, ⟨RB4, hR4, hra4⟩, ⟨QB4, hQ4, hQl4, hQc4⟩⟩ :=
    env_reals_q blk vb sb so lb lo LB LV LA LL _ σ recs hE3 hd jwRec0 q 0 1 e qb hqb hq3 hq7 hq1 hq2 hq he he64
      (by omega) X3 (by simp [Mem.upd]) hra3 QB (by simp [Mem.upd, hq3, hQ]) hQl hQc
  obtain ⟨pa4, _, lbuf4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd
  obtain ⟨K2, s5, hex2, hE5, ⟨RB5, hR5, hra5⟩, ⟨QB5, hQ5, hQl5, hQc5⟩⟩ :=
    env_reals_q blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd _ _ 1 1 e qb hqb hq3 hq7 hq1 hq2
      (realsM_le blk 1 q e hq) he he64 (by omega) RB4 hR4 hra4 QB4 hQ4 hQl4 hQc4
  obtain ⟨pa5, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd
  generalize hRR : setDs (setDs jwRec0 0 (realsM blk 1 q e).1) 1 (realsM blk 1 (realsM blk 1 q e).2 e).1 = R at hra5
  have hc48 := recAt_cell RB5 0 R hra5 48 8 R.d0 (by simp [Rec.fields])
  simp only [Nat.zero_add] at hc48
  have hd0 : R.d0 < 2 ^ 64 := by have := hc48.2.2; simpa using this
  have hRB5l := hra5.1
  have pp5 := fun k (hk : k ≤ 112) => ptrAddN_ptr s5.mem 1003 0 k RB5 hR5 (by omega)
  have qq5 : ∀ z : Int, 0 ≤ z → z ≤ 56 → ptrAdd s5.mem (.ptr 1003 48) z = .ok (.ptr 1003 (48 + z.toNat)) :=
    fun z a b => by rw [ptrAdd_ptr s5.mem 1003 48 z RB5 hR5 (by omega) (by omega)]; congr 2; omega
  have ld := load_f64_cell s5.mem 1003 48 R.d0 RB5 hR5 hc48
  have hjw : jwM blk q e σ = if f64Ge R.d0 0 = false then (false, (realsM blk 1 (realsM blk 1 q e).2 e).2, σ, [])
      else if f64Gt R.d0 JMAX = true then (false, (realsM blk 1 (realsM blk 1 q e).2 e).2, σ, [])
      else (true, (realsM blk 1 (realsM blk 1 q e).2 e).2, { σ with nrec := σ.nrec + 1 }, [{ R with i0 := truncBitsM R.d0 }]) := by
    simp only [jwM, hRR]
  rw [hjw]
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr sb so, .ptr qb 0, .int u64 e] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  by_cases hA : f64Ge R.d0 0 = false
  · simp only [hA, if_true]
    refine ⟨K1 + K2 + 200, ⟨(L0.upd 4 (.int ⟨32, true⟩ (realsM blk 1 q e).1.length)).upd 4
      (.int ⟨32, true⟩ (realsM blk 1 (realsM blk 1 q e).2 e).1.length), s5.mem, false⟩, fun n hn => ?_,
      by simpa using hE5, ⟨QB5, hQ5, hQl5, hQc5⟩⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + 200 := ⟨n - K1 - K2 - 200, by omega⟩
    subst hL0
    simp only [NEGONE] at st1 st2
    simp (config := {implicitDefEqProofs := false}) (disch := first | omega | (simp; done) | (simp; omega))
      [mc, -Obj.C.frameLocals_apply, -Obj.Core.f64_ge, f64_ge', Gen.tobj_core_jw, hi, p1, q1, st1, p2, q2, st2, pa3, lbuf3, hex1, pa4, lbuf4, hex2,
      pp5, qq5, ld, hA]
  · have hA' : f64Ge R.d0 0 = true := by simpa using hA
    simp only [hA, if_false]
    simp only [NEGONE] at st1 st2
    by_cases hB : f64Gt R.d0 JMAX = true
    · simp only [hB, if_true]
      refine ⟨K1 + K2 + 200, ⟨(L0.upd 4 (.int ⟨32, true⟩ (realsM blk 1 q e).1.length)).upd 4
        (.int ⟨32, true⟩ (realsM blk 1 (realsM blk 1 q e).2 e).1.length), s5.mem, false⟩, fun n hn => ?_,
        by simpa using hE5, ⟨QB5, hQ5, hQl5, hQc5⟩⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + 200 := ⟨n - K1 - K2 - 200, by omega⟩
      subst hL0
      simp only [JMAX] at hB
      simp (config := {implicitDefEqProofs := false}) (disch := first | omega | (simp; done) | (simp; omega))
        [mc, -Obj.C.frameLocals_apply, -Obj.Core.f64_ge, -Obj.Core.f64_gt, f64_ge', f64_gt', Gen.tobj_core_jw, hi, p1,
        q1, st1, p2, q2, st2, pa3, lbuf3, hex1, pa4, lbuf4, hex2, pp5, qq5, ld, hA', hB]
    · have hB' : f64Gt R.d0 JMAX = false := by simpa using hB
      simp only [hB', Bool.false_eq_true, if_false]
      have hsyn5 := hE5.2.2.2.2.2.2.2.2.2
      have hs8 : Scr8 s5.mem := ⟨scrOK_get _ _ hsyn5 1001 8 (by simp [SynSz]), scrOK_get _ _ hsyn5 1002 8 (by simp [SynSz])⟩
      obtain ⟨Kt, s6, hext, hfr6, _⟩ := trunc_int_run R.d0 s5.mem hd0 (jw_exp_ok R.d0 hd0 hA' hB') hs8
      have hE6 := env_frame blk vb sb so lb lo LB LV LA LL s5.mem s6.mem σ recs hE5 hd (fun b hb' => hfr6 b
        (fun e => hb' (e ▸ by simp [synIds, SynSz])) (fun e => hb' (e ▸ by simp [synIds, SynSz])))
        (exec_shape_of (s := ⟨frameLocals [0] [.f64 R.d0], s5.mem, false⟩) hext)
      have hR6 : s6.mem 1003 = some RB5 := by rw [hfr6 1003 (by decide) (by decide)]; exact hR5
      have hQ6 : s6.mem qb = some QB5 := by rw [hfr6 qb hq1 hq2]; exact hQ5
      have ht := truncBitsM_lt R.d0 (jw_exp_ok R.d0 hd0 hA' hB')
      have pp6 := fun k (hk : k ≤ 112) => ptrAddN_ptr s6.mem 1003 0 k RB5 hR6 (by omega)
      have qq6 : ∀ z : Int, 0 ≤ z → z ≤ 8 → ptrAdd s6.mem (.ptr 1003 8) z = .ok (.ptr 1003 (8 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_ptr s6.mem 1003 8 z RB5 hR6 (by omega) (by omega)]; congr 2; omega
      have sti := store_int_cell s6.mem 1003 8 (truncBitsM R.d0) ⟨32, true⟩ RB5 hR6 (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at sti
      have hra6 := recAt_i0 RB5 0 R hra5 (truncBitsM R.d0) (by omega)
      simp only [Nat.zero_add] at hra6
      have hl6 : (splice RB5 8 (encodeLE 4 (truncBitsM R.d0))).length = RB5.length := splice_length' _ _ 4 _ (by omega)
      have hE7 := env_upd_syn blk vb sb so lb lo LB LV LA LL s6.mem σ recs hE6 hd 1003 (by simp [synIds, SynSz]) RB5
        _ hR6 hl6
      obtain ⟨Ke, s7, hexe, hEe, hfr7⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE7 hd hb 1003
        (by simp [synIds, SynSz]) _ { R with i0 := truncBitsM R.d0 } (by simp [Mem.upd]) hra6
      have hQ7 : s7.mem qb = some QB5 := by
        rw [hfr7 qb (synIds_ne sb hd.2.1 qb hqb).symm (fun ob o ho => (dav ob o ho qb (by simp [hqb])).symm)]
        simp [Mem.upd, hq3, hQ6]
      refine ⟨K1 + K2 + Kt + Ke + 300, ⟨((L0.upd 4 (.int ⟨32, true⟩ (realsM blk 1 q e).1.length)).upd 4
        (.int ⟨32, true⟩ (realsM blk 1 (realsM blk 1 q e).2 e).1.length)).upd 5 (.int ⟨32, true⟩ (truncBitsM R.d0)),
        s7.mem, false⟩, fun n hn => ?_, hEe, ⟨QB5, hQ7, hQl5, hQc5⟩⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + Kt + Ke + 300 := ⟨n - K1 - K2 - Kt - Ke - 300, by omega⟩
      subst hL0
      have hB'' : f64Gt R.d0 4746794007244308480 = false := hB'
      simp (config := {implicitDefEqProofs := false}) (disch := first | omega | (simp; done) | (simp; omega))
        [mc, -Obj.C.frameLocals_apply, -Obj.Core.f64_ge, -Obj.Core.f64_gt, f64_ge', f64_gt', Gen.tobj_core_jw, hi, p1,
        q1, st1, p2, q2, st2, pa3, lbuf3, hex1, pa4, lbuf4, hex2, pp5, qq5, ld, hA', hB'', hext, pp6, qq6, sti, hexe]
end

/-! Progress: a successful scan moves the cursor. -/
theorem matchCiM_eq (blk L : Block) (p e o wn : Nat) (h : matchCiM blk L p e o wn ≠ 0) :
    matchCiM blk L p e o wn = p + wn := by
  unfold matchCiM at *; split at h
  · rename_i hc; rw [if_pos hc]
  · exact absurd rfl h

theorem nanEndM_gt (blk : Block) (p e : Nat) (h : nanEndM blk p e ≠ 0) : p < nanEndM blk p e := by
  unfold nanEndM at *
  split at h; · exact absurd rfl h
  split at h; · exact absurd rfl h
  rename_i h1 h2
  rw [if_neg h1, if_neg h2, matchCiM_eq _ _ _ _ _ _ h]; omega

theorem infEndM_gt (blk : Block) (p e : Nat) (h : infEndM blk p e ≠ 0) : p < infEndM blk p e := by
  unfold infEndM at *
  split at h; · exact absurd rfl h
  split at h; · exact absurd rfl h
  rename_i h1 h2
  rw [if_neg h1, if_neg h2]
  split at h
  · rename_i h3; rw [if_pos h3, matchCiM_eq _ _ _ _ _ _ h3]; omega
  · rename_i h3; rw [if_neg h3, matchCiM_eq _ _ _ _ _ _ h]; omega

theorem expEndM_ge (blk : Block) (d2 e : Nat) : d2 ≤ expEndM blk d2 e := by
  unfold expEndM; split; · omega
  split; · omega
  rename_i h1 _
  have := upTo_ge (fun x => isDg (bAt blk x)) (expStartM blk d2 e) e
  have : d2 < expStartM blk d2 e := by
    unfold expStartM at *; split at h1; · exact absurd rfl h1
    rename_i h0; rw [if_neg h0]; split at h1; · exact absurd rfl h1
    rename_i h3; rw [if_neg h3]; split <;> omega
  unfold digendM; omega

theorem scanNumM_gt (blk : Block) (p e pe v : Nat) (h : scanNumM blk p e = some (pe, v)) : p < pe := by
  unfold scanNumM at h
  simp only at h
  split at h
  · simp at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    have a1 := upTo_ge (fun x => isDg (bAt blk x)) p e
    have a2 : digendM blk p e ≤ fracStartM blk (digendM blk p e) e := by unfold fracStartM; split <;> (try split) <;> omega
    have a3 := upTo_ge (fun x => isDg (bAt blk x)) (fracStartM blk (digendM blk p e) e) e
    have a4 := expEndM_ge blk (digendM blk (fracStartM blk (digendM blk p e) e) e) e
    unfold digendM at *
    omega

theorem scanDM_gt (blk : Block) (p e pe v : Nat) (h : scanDM blk p e = some (pe, v)) : p < pe := by
  have h0 := skipM_ge blk p e
  unfold scanDM at h
  dsimp only at h
  split at h
  · simp at h
  have hq : skipM blk p e ≤ (if bAt blk (skipM blk p e) = 43 ∨ bAt blk (skipM blk p e) = 45 then skipM blk p e + 1
      else skipM blk p e) := by split <;> omega
  generalize (if bAt blk (skipM blk p e) = 43 ∨ bAt blk (skipM blk p e) = 45 then skipM blk p e + 1
      else skipM blk p e) = p1 at h hq
  generalize decide (bAt blk (skipM blk p e) = 45) = ng at h
  by_cases hn : nanEndM blk p1 e ≠ 0
  · rw [if_pos hn] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
    have := nanEndM_gt blk p1 e hn; omega
  rw [if_neg hn] at h
  by_cases hi : infEndM blk p1 e ≠ 0
  · rw [if_pos hi] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
    have := infEndM_gt blk p1 e hi; omega
  rw [if_neg hi] at h
  cases hs : scanNumM blk p1 e with
  | none => rw [hs] at h; simp at h
  | some x =>
    rw [hs] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; have := scanNumM_gt blk p1 e x.1 x.2 hs; omega

theorem realsM_ge (blk : Block) : ∀ c q e, q ≤ (realsM blk c q e).2
  | 0, q, e => by simp [realsM]
  | c + 1, q, e => by
    unfold realsM; split
    · exact Nat.le_refl _
    · rename_i pe v hs
      have := scanDM_gt blk q e pe v hs
      have := realsM_ge blk c pe e
      omega

theorem setD_d0 (r : Rec) (a v : Nat) (ha : 1 ≤ a) : (r.setD a v).d0 = r.d0 := by
  unfold Rec.setD; split <;> first | omega | rfl

theorem setDs_d0 (r : Rec) (a : Nat) (l : List Nat) (ha : 1 ≤ a) : (setDs r a l).d0 = r.d0 := by
  induction l generalizing r a with
  | nil => rfl
  | cons x xs ih => simp only [setDs]; rw [ih _ _ (by omega), setD_d0 _ _ _ ha]

theorem negone_not_ge : f64Ge NEGONE 0 = false := by decide

/-- A successful `jw` consumed input. -/
theorem jwM_progress (blk : Block) (q e : Nat) (σ : CSt) (h : (jwM blk q e σ).1 = true) : q < (jwM blk q e σ).2.1 := by
  have hq2 := realsM_ge blk 1 (realsM blk 1 q e).2 e
  unfold jwM at *
  dsimp only at *
  cases hs : scanDM blk q e with
  | none =>
    exfalso
    have h1 : realsM blk 1 q e = ([], q) := by simp [realsM, hs]
    rw [h1] at h
    simp only [setDs] at h
    have hd : (setDs jwRec0 1 (realsM blk 1 q e).1).d0 = NEGONE := by rw [setDs_d0 _ _ _ (by decide)]; rfl
    simp only [hd, negone_not_ge, if_true] at h
    simp at h
  | some x =>
    have : realsM blk 1 q e = ([x.2 % 256 ^ 8], x.1) := by simp [realsM, hs]
    have := scanDM_gt blk q e x.1 x.2 hs
    split at h <;> (try split at h) <;> simp_all <;> omega

end Obj.Core
