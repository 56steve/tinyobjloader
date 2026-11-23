import Obj.Core.Env
/-! `tobj_core_event` (mtllib / usemtl / g / o names) and `tobj_core_seg`. -/
namespace Obj.Core
open Obj.C

def evRec (kind p e line : Nat) : Rec := { recInit 10 with code := kind, u0 := p, u1 := e - p, u2 := line }
def segRec (p e line : Nat) : Rec := { recInit 9 with code := 1, u0 := p, u1 := e - p, u2 := line }

def evSt (σ : CSt) (kind : Nat) : CSt :=
  let σ1 := { { σ with nrec := σ.nrec + 1 } with nev := σ.nev + 1 }
  if kind = 2 then { σ1 with ev1 := σ.nev + 1 } else σ1

/-- `rec_init(&r, kind); r.code = c; r.u[0] = p; r.u[1] = e - p; r.u[2] = st->line;` in block `rb`. -/
theorem rec_fill (m : Mem) (rb : Nat) (R : Block) (hR : m rb = some R) (hRl : 112 ≤ R.length)
    (kind c p e line : Nat) (hk : kind < 2 ^ 32) (hc : c < 2 ^ 32) (hp : p < 2 ^ 64) (hep : e - p < 2 ^ 64)
    (hl : line < 2 ^ 64) :
    ∃ X1 X2 X3 X4 X5,
      store (m.upd rb X1) (.int ⟨32, false⟩) (.ptr rb 4) (.int ⟨32, false⟩ c) = .ok (m.upd rb X2) ∧
      store (m.upd rb X2) (.int u64) (.ptr rb 24) (.int u64 p) = .ok (m.upd rb X3) ∧
      store (m.upd rb X3) (.int u64) (.ptr rb 32) (.int u64 (e - p)) = .ok (m.upd rb X4) ∧
      store (m.upd rb X4) (.int u64) (.ptr rb 40) (.int u64 line) = .ok (m.upd rb X5) ∧
      X1 = splice R 0 (encRec (recInit kind)) ∧
      X1.length = R.length ∧ X2.length = R.length ∧ X3.length = R.length ∧ X4.length = R.length ∧
      X5.length = R.length ∧
      RecAt X5 0 { recInit kind with code := c, u0 := p, u1 := e - p, u2 := line } := by
  have hra0 := recAt_splice R 0 (recInit kind) hRl (recInit_wf kind hk)
  have hra1 := recAt_code _ 0 _ hra0 c hc
  have hra2 := recAt_u0 _ 0 _ hra1 p hp
  have hra3 := recAt_u1 _ 0 _ hra2 (e - p) hep
  have hra4 := recAt_u2 _ 0 _ hra3 line hl
  simp only [Nat.zero_add] at hra1 hra2 hra3 hra4
  have l1 : (splice R 0 (encRec (recInit kind))).length = R.length := splice_length _ _ _ (by rw [encRec_length]; omega)
  have l2 : (splice (splice R 0 (encRec (recInit kind))) 4 (encodeLE 4 c)).length = R.length := by
    rw [splice_length' _ _ 4 _ (by omega), l1]
  have l3 : (splice (splice (splice R 0 (encRec (recInit kind))) 4 (encodeLE 4 c)) 24 (encodeLE 8 p)).length
      = R.length := by rw [splice_length' _ _ 8 _ (by omega), l2]
  have l4 : (splice (splice (splice (splice R 0 (encRec (recInit kind))) 4 (encodeLE 4 c)) 24 (encodeLE 8 p)) 32
      (encodeLE 8 (e - p))).length = R.length := by rw [splice_length' _ _ 8 _ (by omega), l3]
  have l5 : (splice (splice (splice (splice (splice R 0 (encRec (recInit kind))) 4 (encodeLE 4 c)) 24
      (encodeLE 8 p)) 32 (encodeLE 8 (e - p))) 40 (encodeLE 8 line)).length = R.length := by
    rw [splice_length' _ _ 8 _ (by omega), l4]
  refine ⟨_, _, _, _, _, ?_, ?_, ?_, ?_, rfl, l1, l2, l3, l4, l5, hra4⟩
  · rw [store_int_upd m rb 4 ⟨32, false⟩ c _ (by simp; omega)]; rfl
  · rw [store_int_upd m rb 24 u64 p _ (by rw [l2]; simp; omega)]; rfl
  · rw [store_int_upd m rb 32 u64 _ _ (by rw [l3]; simp; omega)]; rfl
  · rw [store_int_upd m rb 40 u64 _ _ (by rw [l4]; simp; omega)]; rfl

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem event_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (kind p e : Nat) (hk : kind < 2 ^ 32) (hp : p ≤ e) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3] [.ptr sb so, .int ⟨32, false⟩ kind, .int u64 p, .int u64 e], m, false⟩
        Gen.tobj_core_event.body = .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (evSt σ kind) (recs ++ [evRec kind p e σ.line]) := by
  have hsyn := h.2.2.2.2.2.2.2.2.2
  obtain ⟨R, hR, hRl⟩ := scrOK_get _ _ hsyn 1004 112 (by simp [SynSz])
  have hline : σ.line < 2 ^ 64 := by have := hb.2.2.1; omega
  obtain ⟨li, hi⟩ := rec_init_run m 1004 0 10 R hR (by omega) (by decide) (by decide)
  obtain ⟨X1, X2, X3, X4, X5, s2, s3, s4, s5, hX1, l1, l2, l3, l4, l5, hra⟩ :=
    rec_fill m 1004 R hR hRl 10 kind p e σ.line (by decide) hk (by omega) (by omega) hline
  rw [← hX1] at hi
  have m1 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1004 0 k X1 (by omega)
  have m2 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1004 0 k X2 (by omega)
  have m3 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1004 0 k X3 (by omega)
  have m4 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1004 0 k X4 (by omega)
  have q2 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (m.upd 1004 X2) (.ptr 1004 24) z = .ok (.ptr 1004 (24 + z.toNat)) :=
    fun z h0 h1 => by rw [ptrAdd_upd m 1004 24 z X2 (by omega) (by omega)]; congr 2; omega
  have q3 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (m.upd 1004 X3) (.ptr 1004 24) z = .ok (.ptr 1004 (24 + z.toNat)) :=
    fun z h0 h1 => by rw [ptrAdd_upd m 1004 24 z X3 (by omega) (by omega)]; congr 2; omega
  have q4 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (m.upd 1004 X4) (.ptr 1004 24) z = .ok (.ptr 1004 (24 + z.toNat)) :=
    fun z h0 h1 => by rw [ptrAdd_upd m 1004 24 z X4 (by omega) (by omega)]; congr 2; omega
  have hE4 := env_upd_syn blk vb sb so lb lo LB LV LA LL m σ recs h hd 1004 (by simp [synIds, SynSz]) R X4 hR l4
  obtain ⟨pa4, _, _, _, _, _, _, _, _, _, lline4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd
  have hE5 := env_upd_syn blk vb sb so lb lo LB LV LA LL m σ recs h hd 1004 (by simp [synIds, SynSz]) R X5 hR l5
  obtain ⟨K1, s6, hex1, hE6, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd hb 1004
    (by simp [synIds, SynSz]) X5 (evRec kind p e σ.line) (by simp [Mem.upd]) hra
  have hd6 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
  obtain ⟨pa6, _, _, _, _, _, _, _, _, lnev6, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE6 hd6
  obtain ⟨SB6, hSB6, hst6⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hE6
  have hnev : σ.nev + 1 < 2 ^ 64 := by have := hb.2.2.2.2.2.2.1; omega
  have hsn := store_int_cell s6.mem sb (so + 64) (σ.nev + 1) u64 SB6 hSB6 (by simp [IntTy.bytes]; have := hst6.1; omega)
  simp only [IntTy.bytes] at hsn
  have hst7 := stAt_nev SB6 so _ hst6 (σ.nev + 1) (by omega)
  have hE7 := env_st blk vb sb so lb lo LB LV LA LL s6.mem _ _ _ hE6 hd6 _ hst7 rfl rfl rfl rfl rfl
  have hd7 := envDis_congr vb sb so lb lo σ { { σ with nrec := σ.nrec + 1 } with nev := σ.nev + 1 } hd rfl
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3] [.ptr sb so, .int ⟨32, false⟩ kind, .int u64 p, .int u64 e] :=
    ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  by_cases h2 : kind = 2
  · subst h2
    obtain ⟨pa7, _, _, _, _, _, _, _, _, lnev7, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE7 hd7
    have hsl7 := hst7.1
    have hse := store_int_cell (s6.mem.upd sb (splice SB6 (so + 64) (encodeLE 8 (σ.nev + 1)))) sb (so + 80) (σ.nev + 1)
      u64 (splice SB6 (so + 64) (encodeLE 8 (σ.nev + 1))) (by simp [Mem.upd]) (by simp [IntTy.bytes]; omega)
    simp only [IntTy.bytes, mem_upd_upd] at hse
    have hEf := env_st blk vb sb so lb lo LB LV LA LL _ _ _ _ hE7 hd7 _
      (stAt_ev1 _ so _ hst7 (σ.nev + 1) (by omega)) rfl rfl rfl rfl rfl
    simp only [mem_upd_upd] at hEf
    have hev : evSt σ 2 = { { { σ with nrec := σ.nrec + 1 } with nev := σ.nev + 1 } with ev1 := σ.nev + 1 } := by
      simp [evSt]
    rw [hev]
    refine ⟨K1 + 200, ⟨L0, s6.mem.upd sb (splice (splice SB6 (so + 64) (encodeLE 8 (σ.nev + 1))) (so + 80)
      (encodeLE 8 (σ.nev + 1))), false⟩, fun n hn => ?_, hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + 200 := ⟨n - K1 - 200, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_event, hi, s2, s3, s4, s5, m1, m2, m3, m4, q2, q3, q4, pa4, lline4, hex1, pa6, lnev6, hsn, hp,
      pa7, lnev7, hse]
  · have hev : evSt σ kind = { { σ with nrec := σ.nrec + 1 } with nev := σ.nev + 1 } := by simp [evSt, h2]
    rw [hev]
    refine ⟨K1 + 200, ⟨L0, s6.mem.upd sb (splice SB6 (so + 64) (encodeLE 8 (σ.nev + 1))), false⟩, fun n hn => ?_, hE7⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + 200 := ⟨n - K1 - 200, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_event, hi, s2, s3, s4, s5, m1, m2, m3, m4, q2, q3, q4, pa4, lline4, hex1, pa6, lnev6, hsn, h2, hp]

set_option maxHeartbeats 16000000 in
theorem seg_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hp : p ≤ e) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩
        Gen.tobj_core_seg.body = .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem { σ with nrec := σ.nrec + 1 } (recs ++ [segRec p e σ.line]) := by
  have hsyn := h.2.2.2.2.2.2.2.2.2
  obtain ⟨R, hR, hRl⟩ := scrOK_get _ _ hsyn 1003 112 (by simp [SynSz])
  have hline : σ.line < 2 ^ 64 := by have := hb.2.2.1; omega
  obtain ⟨li, hi⟩ := rec_init_run m 1003 0 9 R hR (by omega) (by decide) (by decide)
  obtain ⟨X1, X2, X3, X4, X5, s2, s3, s4, s5, hX1, l1, l2, l3, l4, l5, hra⟩ :=
    rec_fill m 1003 R hR hRl 9 1 p e σ.line (by decide) (by decide) (by omega) (by omega) hline
  rw [← hX1] at hi
  have m1 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1003 0 k X1 (by omega)
  have m2 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1003 0 k X2 (by omega)
  have m3 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1003 0 k X3 (by omega)
  have m4 := fun k (hk : k ≤ 112) => ptrAddN_upd m 1003 0 k X4 (by omega)
  have q2 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (m.upd 1003 X2) (.ptr 1003 24) z = .ok (.ptr 1003 (24 + z.toNat)) :=
    fun z h0 h1 => by rw [ptrAdd_upd m 1003 24 z X2 (by omega) (by omega)]; congr 2; omega
  have q3 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (m.upd 1003 X3) (.ptr 1003 24) z = .ok (.ptr 1003 (24 + z.toNat)) :=
    fun z h0 h1 => by rw [ptrAdd_upd m 1003 24 z X3 (by omega) (by omega)]; congr 2; omega
  have q4 : ∀ z : Int, 0 ≤ z → z ≤ 80 → ptrAdd (m.upd 1003 X4) (.ptr 1003 24) z = .ok (.ptr 1003 (24 + z.toNat)) :=
    fun z h0 h1 => by rw [ptrAdd_upd m 1003 24 z X4 (by omega) (by omega)]; congr 2; omega
  have hE4 := env_upd_syn blk vb sb so lb lo LB LV LA LL m σ recs h hd 1003 (by simp [synIds, SynSz]) R X4 hR l4
  obtain ⟨pa4, _, _, _, _, _, _, _, _, _, lline4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd
  have hE5 := env_upd_syn blk vb sb so lb lo LB LV LA LL m σ recs h hd 1003 (by simp [synIds, SynSz]) R X5 hR l5
  obtain ⟨K1, s6, hex1, hE6, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd hb 1003
    (by simp [synIds, SynSz]) X5 (segRec p e σ.line) (by simp [Mem.upd]) hra
  refine ⟨K1 + 200, ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], s6.mem, false⟩, fun n hn => ?_, hE6⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + 200 := ⟨n - K1 - 200, by omega⟩
  mc_simp [Gen.tobj_core_seg, hi, s2, s3, s4, s5, m1, m2, m3, m4, q2, q3, q4, pa4, lline4, hex1, hp]
end

end Obj.Core
