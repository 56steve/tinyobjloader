import Obj.Core.HTok
import Obj.Core.HEv
/-! `tobj_core_f`, `tobj_core_l`, `tobj_core_p`. -/
namespace Obj.Core
open Obj.C

theorem cast_u_to_u_mod (w w' a : Nat) :
    evalCast ⟨w', false⟩ (.int ⟨w, false⟩ a) = .ok (.int ⟨w', false⟩ (a % 2 ^ w')) := by
  simp [evalCast, IntTy.modulus]

/-- `rec_init(&r, kind); r.code = c; r.i[0] = a; r.u[0..2] = x, y, z` in block `rb`. -/
theorem rec_fill5 (m : Mem) (rb : Nat) (R : Block) (hR : m rb = some R) (hRl : 112 ≤ R.length)
    (kind c a x y z : Nat) (hk : kind < 2 ^ 32) (hc : c < 2 ^ 32) (ha : a < 2 ^ 32) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) (hz : z < 2 ^ 64) :
    ∃ X1 X2 X3 X4 X5 X6,
      store (m.upd rb X1) (.int ⟨32, false⟩) (.ptr rb 4) (.int ⟨32, false⟩ c) = .ok (m.upd rb X2) ∧
      store (m.upd rb X2) (.int ⟨32, true⟩) (.ptr rb 8) (.int ⟨32, true⟩ a) = .ok (m.upd rb X3) ∧
      store (m.upd rb X3) (.int u64) (.ptr rb 24) (.int u64 x) = .ok (m.upd rb X4) ∧
      store (m.upd rb X4) (.int u64) (.ptr rb 32) (.int u64 y) = .ok (m.upd rb X5) ∧
      store (m.upd rb X5) (.int u64) (.ptr rb 40) (.int u64 z) = .ok (m.upd rb X6) ∧
      X1 = splice R 0 (encRec (recInit kind)) ∧
      X1.length = R.length ∧ X2.length = R.length ∧ X3.length = R.length ∧ X4.length = R.length ∧
      X5.length = R.length ∧ X6.length = R.length ∧
      RecAt X6 0 { recInit kind with code := c, i0 := a, u0 := x, u1 := y, u2 := z } := by
  have hra0 := recAt_splice R 0 (recInit kind) hRl (recInit_wf kind hk)
  have hra1 := recAt_code _ 0 _ hra0 c hc
  have hra2 := recAt_i0 _ 0 _ hra1 a ha
  have hra3 := recAt_u0 _ 0 _ hra2 x hx
  have hra4 := recAt_u1 _ 0 _ hra3 y hy
  have hra5 := recAt_u2 _ 0 _ hra4 z hz
  simp only [Nat.zero_add] at hra1 hra2 hra3 hra4 hra5
  have l1 : (splice R 0 (encRec (recInit kind))).length = R.length := splice_length _ _ _ (by rw [encRec_length]; omega)
  generalize hX1 : splice R 0 (encRec (recInit kind)) = X1 at l1 hra1 hra2 hra3 hra4 hra5
  have l2 : (splice X1 4 (encodeLE 4 c)).length = R.length := by rw [splice_length' _ _ 4 _ (by omega), l1]
  generalize hX2 : splice X1 4 (encodeLE 4 c) = X2 at l2 hra2 hra3 hra4 hra5 ⊢
  have l3 : (splice X2 8 (encodeLE 4 a)).length = R.length := by rw [splice_length' _ _ 4 _ (by omega), l2]
  generalize hX3 : splice X2 8 (encodeLE 4 a) = X3 at l3 hra3 hra4 hra5 ⊢
  have l4 : (splice X3 24 (encodeLE 8 x)).length = R.length := by rw [splice_length' _ _ 8 _ (by omega), l3]
  generalize hX4 : splice X3 24 (encodeLE 8 x) = X4 at l4 hra4 hra5 ⊢
  have l5 : (splice X4 32 (encodeLE 8 y)).length = R.length := by rw [splice_length' _ _ 8 _ (by omega), l4]
  generalize hX5 : splice X4 32 (encodeLE 8 y) = X5 at l5 hra5 ⊢
  have l6 : (splice X5 40 (encodeLE 8 z)).length = R.length := by rw [splice_length' _ _ 8 _ (by omega), l5]
  refine ⟨X1, X2, X3, X4, X5, _, ?_, ?_, ?_, ?_, ?_, rfl, l1, l2, l3, l4, l5, l6, hra5⟩
  · rw [store_int_upd m rb 4 ⟨32, false⟩ c _ (by simp; omega), ← hX2]; rfl
  · rw [store_int_upd m rb 8 ⟨32, true⟩ a _ (by simp; omega), ← hX3]; rfl
  · rw [store_int_upd m rb 24 u64 x _ (by simp; omega), ← hX4]; rfl
  · rw [store_int_upd m rb 32 u64 y _ (by simp; omega), ← hX5]; rfl
  · rw [store_int_upd m rb 40 u64 z _ (by simp; omega)]; rfl

theorem with_nrec_eq (X σ : CSt) (Y : Nat) (h : X = { σ with nrec := X.nrec }) :
    { X with nrec := Y } = { σ with nrec := Y } := by
  cases X; cases σ
  simp only [CSt.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h1, h2, h3, h4, trivial, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem cornersM_props (blk : Block) (kind : Nat) (keep : Bool) :
    ∀ (ts : List (Nat × Nat)) (σ : CSt) (acc : Nat), acc ≤ 1 →
    (cornersM blk kind keep ts σ acc).2.1 = { σ with nrec := (cornersM blk kind keep ts σ acc).2.1.nrec } ∧
    (cornersM blk kind keep ts σ acc).2.1.nrec ≤ σ.nrec + 2 * ts.length ∧
    (cornersM blk kind keep ts σ acc).1 ≤ 1 ∧
    (cornersM blk kind keep ts σ acc).2.1.nrec = σ.nrec + (cornersM blk kind keep ts σ acc).2.2.length
  | [], σ, acc, h => by simp [cornersM, h]
  | (q, te) :: ts, σ, acc, h => by
    obtain ⟨e1, e2, e3, e4⟩ := crM_nrec blk q te σ kind keep
    obtain ⟨f1, f2, f3, f4⟩ := cornersM_props blk kind keep ts (crM blk q te σ kind keep).2.1
      (acc &&& (crM blk q te σ kind keep).1) (Nat.le_trans Nat.and_le_left h)
    simp only [cornersM, List.length_cons, List.length_append]
    exact ⟨f1.trans (with_nrec_eq _ _ _ e1), by omega, f3, by omega⟩

def fRec (n all : Nat) (σ : CSt) : Rec :=
  { recInit 5 with code := n % 2 ^ 32, i0 := all, u0 := σ.ev1, u1 := σ.sg, u2 := σ.line }

/-- Model of `tobj_core_f`. -/
def fM (blk : Block) (p e : Nat) (σ : CSt) (LA : Nat) : Bool × CSt × List Rec :=
  let ts := toks blk (skipM blk p e) e
  if LA < ts.length then (false, { σ with err := 7 }, []) else
  let c := cornersM blk 4 (decide (3 ≤ ts.length)) ts σ 1
  if ts.length < 3 then (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [warnRec 3 c.2.1.line])
  else (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [fRec ts.length c.1 c.2.1])

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem f_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hroom : σ.nrec + 2 * (e - p) + 4 < 2 ^ 60) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_f.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (fM blk p e σ LA).1 then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (fM blk p e σ LA).2.1 (recs ++ (fM blk p e σ LA).2.2) := by
  have hm := h.1
  obtain ⟨pa, plm, lbuf, llim, _, _, _, _, _, _, _, _, _, _, _, lLA, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL m σ recs h hd
  obtain ⟨Kn, sn, hexn, _, _⟩ := ntok_run blk m vb hm p e true hp he he64
  have hl0 := toks_len blk (skipM blk p e) e
  have hp0 := skipM_ge blk p e
  generalize hts : toks blk (skipM blk p e) e = ts at hexn hl0
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  by_cases hA : LA < ts.length
  · have hfm : fM blk p e σ LA = (false, { σ with err := 7 }, []) := by simp [fM, hts, hA]
    rw [hfm]
    obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL m σ recs h
    have hse := store_int_cell m sb (so + 92) 7 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
    simp only [IntTy.bytes] at hse
    have hEf := env_st blk vb sb so lb lo LB LV LA LL m σ _ recs h hd _ (stAt_err SB so σ hst 7 (by decide))
      rfl rfl rfl rfl rfl
    refine ⟨Kn + 200, ⟨L0.upd 3 (.int u64 ts.length), m.upd sb (splice SB (so + 92) (encodeLE 4 7)), false⟩,
      fun n hn => ?_, by simpa using hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kn + 200 := ⟨n - Kn - 200, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_f, pa, lbuf, hexn, plm, llim, lLA, hA, hse]
  · obtain ⟨Kc, sc, hexc, hEc⟩ := corners_run blk vb sb so lb lo LB LV LA LL σ recs 4 (decide (3 ≤ ts.length)) p e m
      h hd hb (by omega) hp he he64 (by decide)
    simp only [cF, hts] at hexc hEc
    obtain ⟨c1, c2, c3, c4⟩ := cornersM_props blk 4 (decide (3 ≤ ts.length)) ts σ 1 (by decide)
    generalize hC : cornersM blk 4 (decide (3 ≤ ts.length)) ts σ 1 = C at hexc hEc c1 c2 c3 c4
    have hdc := envDis_congr vb sb so lb lo σ C.2.1 hd (by rw [c1])
    have hbc : Bnd C.2.1 := bnd_nrec' σ C.2.1 hb c1 (by omega)
    by_cases h3 : ts.length < 3
    · have hfm : fM blk p e σ LA = (true, { C.2.1 with nrec := C.2.1.nrec + 1 }, C.2.2 ++ [warnRec 3 C.2.1.line]) := by
        simp only [fM, hts, hA, h3, if_false, if_true, hC]
      rw [hfm]
      have hk : decide (3 ≤ ts.length) = false := by simp; omega
      rw [hk] at hexc
      obtain ⟨Kw, sw, hexw, hEw, _⟩ := env_warn blk vb sb so lb lo LB LV LA LL sc.mem C.2.1 _ hEc hdc hbc 3 (by decide)
      refine ⟨Kn + Kc + Kw + 300, ⟨((L0.upd 3 (.int u64 ts.length)).upd 4 (.int ⟨8, false⟩ 0)).upd 5
        (.int ⟨32, false⟩ C.1), sw.mem, false⟩, fun n hn => ?_, by simpa [List.append_assoc] using hEw⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kn + Kc + Kw + 300 := ⟨n - Kn - Kc - Kw - 300, by omega⟩
      subst hL0
      simp only [Bool.false_eq_true, ↓reduceIte] at hexc
      mc_simp [Gen.tobj_core_f, pa, lbuf, hexn, plm, llim, lLA, hA, h3, hexc, hexw]
    · have hfm : fM blk p e σ LA = (true, { C.2.1 with nrec := C.2.1.nrec + 1 }, C.2.2 ++ [fRec ts.length C.1 C.2.1]) := by
        simp only [fM, hts, hA, h3, if_false, hC]
      rw [hfm]
      have hk : decide (3 ≤ ts.length) = true := by simp; omega
      rw [hk] at hexc
      have hsyn := hEc.2.2.2.2.2.2.2.2.2
      obtain ⟨R, hR, hRl⟩ := scrOK_get _ _ hsyn 1206 112 (by simp [SynSz])
      obtain ⟨li, hi⟩ := rec_init_run sc.mem 1206 0 5 R hR (by omega) (by decide) (by decide)
      have hbc' := hbc
      obtain ⟨_, _, b3, _, _, _, _, b8, b9, _⟩ := hbc'
      obtain ⟨X1, X2, X3, X4, X5, X6, s2, s3, s4, s5, s6, hX1, l1, l2, l3, l4, l5, l6, hra⟩ :=
        rec_fill5 sc.mem 1206 R hR hRl 5 (ts.length % 2 ^ 32) C.1 C.2.1.ev1 C.2.1.sg C.2.1.line (by decide)
          (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega) (by omega)
      rw [← hX1] at hi
      have hEx := fun X (hX : X.length = R.length) => env_upd_syn blk vb sb so lb lo LB LV LA LL sc.mem C.2.1 _ hEc hdc
        1206 (by simp [synIds, SynSz]) R X hR hX
      obtain ⟨pa3, _, _, _, _, _, _, _, _, _, _, lev3, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ (hEx X3 l3) hdc
      obtain ⟨pa4, _, _, _, _, _, _, _, _, _, _, _, lsg4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ (hEx X4 l4) hdc
      obtain ⟨pa5, _, _, _, _, _, _, _, _, _, lln5, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ (hEx X5 l5) hdc
      have g := fun X (hX : X.length = R.length) k (hk : k ≤ 112) => ptrAddN_upd sc.mem 1206 0 k X (by omega)
      have q2 : ∀ z : Int, 0 ≤ z → z ≤ 16 → ptrAdd (sc.mem.upd 1206 X2) (.ptr 1206 8) z = .ok (.ptr 1206 (8 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_upd sc.mem 1206 8 z X2 (by omega) (by omega)]; congr 2; omega
      have q3 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (sc.mem.upd 1206 X3) (.ptr 1206 24) z = .ok (.ptr 1206 (24 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_upd sc.mem 1206 24 z X3 (by omega) (by omega)]; congr 2; omega
      have q4 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (sc.mem.upd 1206 X4) (.ptr 1206 24) z = .ok (.ptr 1206 (24 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_upd sc.mem 1206 24 z X4 (by omega) (by omega)]; congr 2; omega
      have q5 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (sc.mem.upd 1206 X5) (.ptr 1206 24) z = .ok (.ptr 1206 (24 + z.toNat)) :=
        fun z a b => by rw [ptrAdd_upd sc.mem 1206 24 z X5 (by omega) (by omega)]; congr 2; omega
      obtain ⟨Ke, se, hexe, hEe, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ C.2.1 _ (hEx X6 l6) hdc hbc 1206
        (by simp [synIds, SynSz]) X6 (fRec ts.length C.1 C.2.1) (by simp [Mem.upd]) hra
      refine ⟨Kn + Kc + Ke + 400, ⟨((L0.upd 3 (.int u64 ts.length)).upd 4 (.int ⟨8, false⟩ 1)).upd 5
        (.int ⟨32, false⟩ C.1), se.mem, false⟩, fun n hn => ?_, by simpa [List.append_assoc] using hEe⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kn + Kc + Ke + 400 := ⟨n - Kn - Kc - Ke - 400, by omega⟩
      subst hL0
      simp only [↓reduceIte] at hexc
      have h3' : 3 ≤ ts.length := by omega
      mc_simp [Gen.tobj_core_f, pa, lbuf, hexn, plm, llim, lLA, hA, h3', hexc, hi, g X1 l1, g X2 l2, g X3 l3, g X4 l4,
        g X5 l5, q2, q3, q4, q5, s2, s3, s4, s5, s6, pa3, lev3, pa4, lsg4, pa5, lln5, hexe, cast_u_to_u_mod 64 32 ts.length]
end

def lRec (n : Nat) : Rec := { recInit 7 with code := n % 2 ^ 32 }

/-- Model of `tobj_core_l`. -/
def lM (blk : Block) (p e : Nat) (σ : CSt) (LA : Nat) : Bool × CSt × List Rec :=
  let ts := toks blk (skipM blk p e) e
  if LA < ts.length then (false, { σ with err := 7 }, []) else
  let c := cornersM blk 6 (decide (2 ≤ ts.length)) ts σ 1
  if ts.length < 2 then (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [warnRec 4 c.2.1.line])
  else (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [lRec ts.length])

/-- Model of `tobj_core_p`. -/
def pM (blk : Block) (p e : Nat) (σ : CSt) : CSt × List Rec :=
  let c := cornersM blk 8 true (toks blk (skipM blk p e) e) σ 1
  (c.2.1, c.2.2)

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem l_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hroom : σ.nrec + 2 * (e - p) + 4 < 2 ^ 60) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_l.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (lM blk p e σ LA).1 then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (lM blk p e σ LA).2.1 (recs ++ (lM blk p e σ LA).2.2) := by
  have hm := h.1
  obtain ⟨pa, plm, lbuf, llim, _, _, _, _, _, _, _, _, _, _, _, lLA, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL m σ recs h hd
  obtain ⟨Kn, sn, hexn, _, _⟩ := ntok_run blk m vb hm p e true hp he he64
  have hl0 := toks_len blk (skipM blk p e) e
  have hp0 := skipM_ge blk p e
  generalize hts : toks blk (skipM blk p e) e = ts at hexn hl0
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  by_cases hA : LA < ts.length
  · have hfm : lM blk p e σ LA = (false, { σ with err := 7 }, []) := by simp [lM, hts, hA]
    rw [hfm]
    obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL m σ recs h
    have hse := store_int_cell m sb (so + 92) 7 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
    simp only [IntTy.bytes] at hse
    have hEf := env_st blk vb sb so lb lo LB LV LA LL m σ _ recs h hd _ (stAt_err SB so σ hst 7 (by decide))
      rfl rfl rfl rfl rfl
    refine ⟨Kn + 200, ⟨L0.upd 3 (.int u64 ts.length), m.upd sb (splice SB (so + 92) (encodeLE 4 7)), false⟩,
      fun n hn => ?_, by simpa using hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kn + 200 := ⟨n - Kn - 200, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_l, pa, lbuf, hexn, plm, llim, lLA, hA, hse]
  · obtain ⟨Kc, sc, hexc, hEc⟩ := corners_run blk vb sb so lb lo LB LV LA LL σ recs 6 (decide (2 ≤ ts.length)) p e m
      h hd hb (by omega) hp he he64 (by decide)
    simp only [cF, hts] at hexc hEc
    obtain ⟨c1, c2, c3, c4⟩ := cornersM_props blk 6 (decide (2 ≤ ts.length)) ts σ 1 (by decide)
    generalize hC : cornersM blk 6 (decide (2 ≤ ts.length)) ts σ 1 = C at hexc hEc c1 c2 c3 c4
    have hdc := envDis_congr vb sb so lb lo σ C.2.1 hd (by rw [c1])
    have hbc : Bnd C.2.1 := bnd_nrec' σ C.2.1 hb c1 (by omega)
    by_cases h2 : ts.length < 2
    · have hfm : lM blk p e σ LA = (true, { C.2.1 with nrec := C.2.1.nrec + 1 }, C.2.2 ++ [warnRec 4 C.2.1.line]) := by
        simp only [lM, hts, hA, h2, if_false, if_true, hC]
      rw [hfm]
      have hk : decide (2 ≤ ts.length) = false := by simp; omega
      rw [hk] at hexc
      obtain ⟨Kw, sw, hexw, hEw, _⟩ := env_warn blk vb sb so lb lo LB LV LA LL sc.mem C.2.1 _ hEc hdc hbc 4 (by decide)
      refine ⟨Kn + Kc + Kw + 300, ⟨((L0.upd 3 (.int u64 ts.length)).upd 4 (.int ⟨8, false⟩ 0)).upd 5
        (.int ⟨32, false⟩ C.1), sw.mem, false⟩, fun n hn => ?_, by simpa [List.append_assoc] using hEw⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kn + Kc + Kw + 300 := ⟨n - Kn - Kc - Kw - 300, by omega⟩
      subst hL0
      simp only [Bool.false_eq_true, ↓reduceIte] at hexc
      mc_simp [Gen.tobj_core_l, pa, lbuf, hexn, plm, llim, lLA, hA, h2, hexc, hexw]
    · have hfm : lM blk p e σ LA = (true, { C.2.1 with nrec := C.2.1.nrec + 1 }, C.2.2 ++ [lRec ts.length]) := by
        simp only [lM, hts, hA, h2, if_false, hC]
      rw [hfm]
      have hk : decide (2 ≤ ts.length) = true := by simp; omega
      rw [hk] at hexc
      have hsyn := hEc.2.2.2.2.2.2.2.2.2
      obtain ⟨R, hR, hRl⟩ := scrOK_get _ _ hsyn 1206 112 (by simp [SynSz])
      obtain ⟨li, hi⟩ := rec_init_run sc.mem 1206 0 7 R hR (by omega) (by decide) (by decide)
      have hra0 := recAt_splice R 0 (recInit 7) hRl (recInit_wf 7 (by decide))
      have l1 : (splice R 0 (encRec (recInit 7))).length = R.length := splice_length _ _ _ (by rw [encRec_length]; omega)
      have hra1 := recAt_code _ 0 _ hra0 (ts.length % 2 ^ 32) (Nat.mod_lt _ (by decide))
      simp only [Nat.zero_add] at hra1
      have s2 := store_int_upd sc.mem 1206 4 ⟨32, false⟩ (ts.length % 2 ^ 32) (splice R 0 (encRec (recInit 7)))
        (by simp; omega)
      simp only [Nat.reduceDiv, mem_upd_upd] at s2
      have l2 : (splice (splice R 0 (encRec (recInit 7))) 4 (encodeLE 4 (ts.length % 2 ^ 32))).length = R.length := by
        rw [splice_length' _ _ 4 _ (by omega), l1]
      have g1 := fun k (hk : k ≤ 112) => ptrAddN_upd sc.mem 1206 0 k (splice R 0 (encRec (recInit 7))) (by omega)
      obtain ⟨Ke, se, hexe, hEe, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ C.2.1 _
        (env_upd_syn blk vb sb so lb lo LB LV LA LL sc.mem C.2.1 _ hEc hdc 1206 (by simp [synIds, SynSz]) R _ hR l2)
        hdc hbc 1206 (by simp [synIds, SynSz]) _ (lRec ts.length) (by simp [Mem.upd]) hra1
      refine ⟨Kn + Kc + Ke + 400, ⟨((L0.upd 3 (.int u64 ts.length)).upd 4 (.int ⟨8, false⟩ 1)).upd 5
        (.int ⟨32, false⟩ C.1), se.mem, false⟩, fun n hn => ?_, by simpa [List.append_assoc] using hEe⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kn + Kc + Ke + 400 := ⟨n - Kn - Kc - Ke - 400, by omega⟩
      subst hL0
      simp only [↓reduceIte] at hexc
      have h2' : 2 ≤ ts.length := by omega
      mc_simp [Gen.tobj_core_l, pa, lbuf, hexn, plm, llim, lLA, hA, h2', hexc, hi, g1, s2, hexe,
        cast_u_to_u_mod 64 32 ts.length]

set_option maxHeartbeats 4000000 in
theorem p_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hroom : σ.nrec + 2 * (e - p) + 4 < 2 ^ 60) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_p.body =
        .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (pM blk p e σ).1 (recs ++ (pM blk p e σ).2) := by
  obtain ⟨Kc, sc, hexc, hEc⟩ := corners_run blk vb sb so lb lo LB LV LA LL σ recs 8 true p e m
    h hd hb (by omega) hp he he64 (by decide)
  simp only [↓reduceIte] at hexc
  refine ⟨Kc + 20, ⟨(frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e]).upd 3
    (.int ⟨32, false⟩ (cF blk σ 8 true p e).1), sc.mem, false⟩, fun n hn => ?_, hEc⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + Kc + 20 := ⟨n - Kc - 20, by omega⟩
  mc_simp [Gen.tobj_core_p, hexc]
end

end Obj.Core
