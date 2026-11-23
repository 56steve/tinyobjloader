import Obj.Core.HV
/-! `tobj_core_vt` and `tobj_core_vn`. -/
namespace Obj.Core
open Obj.C

def vtRec (blk : Block) (p e : Nat) : Rec :=
  let r1 := realsM blk 2 p e
  let r2 := realsM blk 1 r1.2 e
  { setDs (setDs (recInit 2) 0 r1.1) 2 r2.1 with code := if r2.1.length = 1 then 1 else 0 }

def vnRec (blk : Block) (p e : Nat) : Rec :=
  let r1 := realsM blk 1 p e
  let r2 := realsM blk 1 r1.2 e
  let r3 := realsM blk 1 r2.2 e
  setDs (setDs (setDs (recInit 3) 0 r1.1) 1 r2.1) 2 r3.1

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem vt_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_vt.body =
        .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem { { σ with nrec := σ.nrec + 1 } with nvt := σ.nvt + 1 }
        (recs ++ [vtRec blk p e]) := by
  obtain ⟨X3, X4, ⟨li, hi⟩, hs4, hE2, hra2, hX4l, hX4c⟩ :=
    env_rinit blk vb sb so lb lo LB LV LA LL m σ recs h hd 2 p (by decide) (by omega)
  obtain ⟨pa2, _, lbuf2, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE2 hd
  obtain ⟨K1, s3, hex1, hE3, ⟨RB3, hR3, hra3⟩, ⟨QB3, hQ3, hQ3l, hQ3c⟩⟩ :=
    env_reals blk vb sb so lb lo LB LV LA LL _ σ recs hE2 hd (recInit 2) p 0 2 e hp he he64 (by omega)
      X3 (by simp [Mem.upd]) hra2 X4 (by simp [Mem.upd]) hX4l hX4c
  obtain ⟨pa3, _, lbuf3, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE3 hd
  obtain ⟨K2, s4, hex2, hE4, ⟨RB4, hR4, hra4⟩, _⟩ :=
    env_reals blk vb sb so lb lo LB LV LA LL _ σ recs hE3 hd _ _ 2 1 e (realsM_le blk 2 p e hp) he he64 (by omega)
      RB3 hR3 hra3 QB3 hQ3 hQ3l hQ3c
  obtain ⟨pa4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd
  have hRB4l := hra4.1
  have hpa4 := ptrAddN_ptr s4.mem 1003 0 4 RB4 hR4 (by omega)
  have hc : ∀ c, c < 2 ^ 32 → (if (realsM blk 1 (realsM blk 2 p e).2 e).1.length = 1 then 1 else 0) = c →
      ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_vt.body =
          .ok (.normal, s')) ∧
        Env blk vb sb so lb lo LB LV LA LL s'.mem { { σ with nrec := σ.nrec + 1 } with nvt := σ.nvt + 1 }
          (recs ++ [vtRec blk p e]) := by
    intro c hc hcv
    have hsc := store_int_cell s4.mem 1003 4 c ⟨32, false⟩ RB4 hR4 (by simp [IntTy.bytes]; omega)
    simp only [IntTy.bytes] at hsc
    have hE5 := env_frame blk vb sb so lb lo LB LV LA LL s4.mem (s4.mem.upd 1003 (splice RB4 4 (encodeLE 4 c)))
      σ recs hE4 hd (fun b hb' => by
        have : b ≠ 1003 := fun e => hb' (e ▸ by simp [synIds, SynSz])
        simp [Mem.upd, this]) (store_shape _ _ _ _ _ hsc)
    have hra5 := recAt_code RB4 0 _ hra4 c hc
    simp only [Nat.zero_add] at hra5
    have hvr : vtRec blk p e = { setDs (setDs (recInit 2) 0 (realsM blk 2 p e).1) 2
        (realsM blk 1 (realsM blk 2 p e).2 e).1 with code := c } := by
      simp only [vtRec]; rw [hcv]
    obtain ⟨K3, s5, hex3, hE6, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd hb 1003
      (by simp [synIds, SynSz]) (splice RB4 4 (encodeLE 4 c)) (vtRec blk p e) (by simp [Mem.upd]) (by rw [hvr]; exact hra5)
    have hd5 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
    obtain ⟨pa5, _, _, _, _, _, _, lnvt5, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE6 hd5
    obtain ⟨SB5, hSB5, hst5⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hE6
    have hsn := store_int_cell s5.mem sb (so + 48) (σ.nvt + 1) u64 SB5 hSB5
      (by simp [IntTy.bytes]; have := hst5.1; omega)
    simp only [IntTy.bytes] at hsn
    have hEf := env_st blk vb sb so lb lo LB LV LA LL s5.mem _ _ _ hE6 hd5 _
      (stAt_nvt SB5 so _ hst5 (σ.nvt + 1) (by have := hb.2.2.2.2.1; omega)) rfl rfl rfl rfl rfl
    refine ⟨K1 + K2 + K3 + 200, ⟨(((frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e]).upd 5
      (.int ⟨32, true⟩ (realsM blk 2 p e).1.length)).upd 6
      (.int ⟨32, true⟩ (realsM blk 1 (realsM blk 2 p e).2 e).1.length)),
      s5.mem.upd sb (splice SB5 (so + 48) (encodeLE 8 (σ.nvt + 1))), false⟩, fun n hn => ?_, hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + K3 + 200 := ⟨n - K1 - K2 - K3 - 200, by omega⟩
    have hnv : σ.nvt + 1 < 2 ^ 64 := by have := hb.2.2.2.2.1; omega
    have hl1 := realsM_len blk 2 p e
    have hl2 := realsM_len blk 1 (realsM blk 2 p e).2 e
    by_cases hw : (realsM blk 1 (realsM blk 2 p e).2 e).1.length = 1
    · have : c = 1 := by rw [← hcv, if_pos hw]
      subst this
      mc_simp [Gen.tobj_core_vt, hi, hs4, hex1, pa2, lbuf2, hex2, pa3, lbuf3, pa4, hpa4, hsc, hw, hex3, pa5, lnvt5, hsn]
    · have : c = 0 := by rw [← hcv, if_neg hw]
      subst this
      mc_simp [Gen.tobj_core_vt, hi, hs4, hex1, pa2, lbuf2, hex2, pa3, lbuf3, pa4, hpa4, hsc, hw, hex3, pa5, lnvt5, hsn]
  exact hc _ (by split <;> decide) rfl

set_option maxHeartbeats 16000000 in
theorem vn_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_vn.body =
        .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem { { σ with nrec := σ.nrec + 1 } with nvn := σ.nvn + 1 }
        (recs ++ [vnRec blk p e]) := by
  obtain ⟨X3, X4, ⟨li, hi⟩, hs4, hE2, hra2, hX4l, hX4c⟩ :=
    env_rinit blk vb sb so lb lo LB LV LA LL m σ recs h hd 3 p (by decide) (by omega)
  obtain ⟨pa2, _, lbuf2, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE2 hd
  obtain ⟨K1, s3, hex1, hE3, ⟨RB3, hR3, hra3⟩, ⟨QB3, hQ3, hQ3l, hQ3c⟩⟩ :=
    env_reals blk vb sb so lb lo LB LV LA LL _ σ recs hE2 hd (recInit 3) p 0 1 e hp he he64 (by omega)
      X3 (by simp [Mem.upd]) hra2 X4 (by simp [Mem.upd]) hX4l hX4c
  obtain ⟨pa3, _, lbuf3, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE3 hd
  have hq1 := realsM_le blk 1 p e hp
  obtain ⟨K2, s4, hex2, hE4, ⟨RB4, hR4, hra4⟩, ⟨QB4, hQ4, hQ4l, hQ4c⟩⟩ :=
    env_reals blk vb sb so lb lo LB LV LA LL _ σ recs hE3 hd _ _ 1 1 e hq1 he he64 (by omega)
      RB3 hR3 hra3 QB3 hQ3 hQ3l hQ3c
  obtain ⟨pa4, _, lbuf4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd
  have hq2 := realsM_le blk 1 _ e hq1
  obtain ⟨K3, s5, hex3, hE5, ⟨RB5, hR5, hra5⟩, _⟩ :=
    env_reals blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd _ _ 2 1 e hq2 he he64 (by omega)
      RB4 hR4 hra4 QB4 hQ4 hQ4l hQ4c
  obtain ⟨pa5, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd
  obtain ⟨K4, s6, hex4, hE6, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd hb 1003
    (by simp [synIds, SynSz]) RB5 (vnRec blk p e) hR5 hra5
  have hd6 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
  obtain ⟨pa6, _, _, _, _, _, _, _, lnvn6, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE6 hd6
  obtain ⟨SB6, hSB6, hst6⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hE6
  have hsn := store_int_cell s6.mem sb (so + 56) (σ.nvn + 1) u64 SB6 hSB6
    (by simp [IntTy.bytes]; have := hst6.1; omega)
  simp only [IntTy.bytes] at hsn
  have hEf := env_st blk vb sb so lb lo LB LV LA LL s6.mem _ _ _ hE6 hd6 _
    (stAt_nvn SB6 so _ hst6 (σ.nvn + 1) (by have := hb.2.2.2.2.2.1; omega)) rfl rfl rfl rfl rfl
  refine ⟨K1 + K2 + K3 + K4 + 200, ⟨((frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e]).upd 5
    (.int ⟨32, true⟩ (realsM blk 1 (realsM blk 1 (realsM blk 1 p e).2 e).2 e).1.length)),
    s6.mem.upd sb (splice SB6 (so + 56) (encodeLE 8 (σ.nvn + 1))), false⟩, fun n hn => ?_, hEf⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + K3 + K4 + 200 := ⟨n - K1 - K2 - K3 - K4 - 200, by omega⟩
  have hnv : σ.nvn + 1 < 2 ^ 64 := by have := hb.2.2.2.2.2.1; omega
  mc_simp [Gen.tobj_core_vn, hi, hs4, hex1, pa2, lbuf2, hex2, pa3, lbuf3, hex3, pa4, lbuf4, hex4, pa5, pa6, lnvn6, hsn]
end

end Obj.Core
