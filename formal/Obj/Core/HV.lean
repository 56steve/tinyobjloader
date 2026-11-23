import Obj.Core.Env
/-! The vertex handlers `tobj_core_v`, `tobj_core_vt`, `tobj_core_vn`. -/
namespace Obj.Core
open Obj.C

def vCode (n : Nat) : Nat := (if n = 4 then 1 else 0) ||| (if 6 ≤ n then 2 else 0)
def vRec (vs : List Nat) : Rec := { setDs (recInit 1) 0 vs with code := vCode vs.length }

/-- Model of `tobj_core_v`: (continue?, new state, records appended). -/
def vM (blk : Block) (p e : Nat) (σ : CSt) (LV : Nat) : Bool × CSt × List Rec :=
  let vs := (realsM blk 8 p e).1
  let w := if vs.length < 3 then [warnRec 1 σ.line] else []
  let σ1 := { σ with nrec := σ.nrec + w.length }
  if LV ≤ σ.nv then (false, { σ1 with err := 7 }, w)
  else (true, { { σ1 with nrec := σ1.nrec + 1 } with nv := σ.nv + 1 }, w ++ [vRec vs])

theorem vCode_lt (n : Nat) : vCode n < 2 ^ 32 := by
  unfold vCode; split <;> split <;> decide

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem v_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (hroom : σ.nrec + 2 < 2 ^ 60) (p e : Nat) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_v.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (vM blk p e σ LV).1 then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (vM blk p e σ LV).2.1 (recs ++ (vM blk p e σ LV).2.2) := by
  have hE := h
  obtain ⟨hm, hL, _, _, _, _, _, _, _, hsyn⟩ := h
  have hd' := hd
  obtain ⟨dv, ds, dl, dv4, ds4, dl4, dvs, dsl, dso, dlo, dvb, dlb, dav⟩ := hd'
  have nv := fun x (hx : x ∈ synIds) => synIds_ne vb dv x hx
  have ns := fun x (hx : x ∈ synIds) => synIds_ne sb ds x hx
  obtain ⟨R3, hR3, hR3l⟩ := scrOK_get _ _ hsyn 1003 112 (by simp [SynSz])
  obtain ⟨R4, hR4, hR4l⟩ := scrOK_get _ _ hsyn 1004 112 (by simp [SynSz])
  obtain ⟨D7, hD7, hD7l⟩ := scrOK_get _ _ hsyn 1007 8 (by simp [SynSz])
  obtain ⟨D1, hD1, hD1l⟩ := scrOK_get _ _ hsyn 1001 8 (by simp [SynSz])
  obtain ⟨D2, hD2, hD2l⟩ := scrOK_get _ _ hsyn 1002 8 (by simp [SynSz])
  -- rec_init(&r, V)
  obtain ⟨li, hi⟩ := rec_init_run m 1003 0 1 R3 hR3 (by omega) (by decide) (by decide)
  obtain ⟨X3, hX3⟩ : ∃ X, X = splice R3 0 (encRec (recInit 1)) := ⟨_, rfl⟩
  rw [← hX3] at hi
  have hra := recAt_splice R3 0 (recInit 1) hR3l (recInit_wf 1 (by decide))
  rw [← hX3] at hra
  have hX3l : X3.length = R3.length := by rw [hX3]; exact splice_length _ _ _ (by rw [encRec_length]; omega)
  -- q = p
  have hs4 := store_int_cell (m.upd 1003 X3) 1004 0 p u64 R4 (by simp [Mem.upd, hR4]) (by simp [IntTy.bytes]; omega)
  simp only [IntTy.bytes] at hs4
  obtain ⟨X4, hX4⟩ : ∃ X, X = splice R4 0 (encodeLE 8 p) := ⟨_, rfl⟩
  rw [← hX4] at hs4
  have hX4l : X4.length = R4.length := by rw [hX4]; exact splice_length _ _ _ (by simp; omega)
  have hsh2 : Shape m ((m.upd 1003 X3).upd 1004 X4) := shape_trans (exec_shape Gen.prog 100 _ _ _ _ (hi 100 (Nat.le_refl _)))
    (store_shape _ _ _ _ _ hs4)
  have hE2 : Env blk vb sb so lb lo LB LV LA LL ((m.upd 1003 X3).upd 1004 X4) σ recs :=
    env_frame blk vb sb so lb lo LB LV LA LL m ((m.upd 1003 X3).upd 1004 X4) σ recs hE hd (fun b hb' => by
      have h3 : b ≠ 1003 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h4 : b ≠ 1004 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      simp [Mem.upd, h3, h4]) hsh2
  obtain ⟨pa2, _, lbuf2, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE2 hd
  -- reals(st->buf, &q, end, &r, 0, 8)
  obtain ⟨K1, s3, hex1, hRM⟩ := reals_run blk ((m.upd 1003 X3).upd 1004 X4) vb (by simp [Mem.upd, nv 1003 (by simp [synIds, SynSz]),
      nv 1004 (by simp [synIds, SynSz]), hm]) (by simp [Mem.upd, hL]) 1004 0 1003 0 0 8 e (recInit 1) p he he64 hp
    (by omega) ⟨nv 1004 (by simp [synIds, SynSz]), nv 1003 (by simp [synIds, SynSz]), nv 1007 (by simp [synIds, SynSz]),
      nv 1001 (by simp [synIds, SynSz]), nv 1002 (by simp [synIds, SynSz]), by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide⟩ (by decide)
    ⟨⟨X4, by simp [Mem.upd], by omega, by rw [hX4]; exact cell_splice_same _ _ _ _ (by omega) (by omega)⟩,
      ⟨X3, by simp [Mem.upd], hra⟩, ⟨D7, by simp [Mem.upd, hD7], hD7l⟩,
      ⟨⟨D1, by simp [Mem.upd, hD1], hD1l⟩, ⟨D2, by simp [Mem.upd, hD2], hD2l⟩⟩, fun _ _ _ _ _ _ => rfl⟩
  obtain ⟨_, ⟨RB3, hRB3, hra3⟩, _, _, hfr3⟩ := hRM
  generalize hvs : (realsM blk 8 p e).1 = vs at hex1 hra3
  have hvl : vs.length ≤ 8 := hvs ▸ realsM_len blk 8 p e
  have hE3 : Env blk vb sb so lb lo LB LV LA LL s3.mem σ recs :=
    env_frame blk vb sb so lb lo LB LV LA LL ((m.upd 1003 X3).upd 1004 X4) s3.mem σ recs hE2 hd (fun b hb' => hfr3 b
      (fun e => hb' (e ▸ by simp [synIds, SynSz])) (fun e => hb' (e ▸ by simp [synIds, SynSz]))
      (fun e => hb' (e ▸ by simp [synIds, SynSz])) (fun e => hb' (e ▸ by simp [synIds, SynSz]))
      (fun e => hb' (e ▸ by simp [synIds, SynSz]))) (exec_shape_of hex1)
  obtain ⟨pa3, pl3, lbuf3, llim3, _, _, lnv3, _, _, _, _, _, _, _, lLV3, _, _⟩ :=
    env_loads blk vb sb so lb lo LB LV LA LL s3.mem σ recs hE3 hd
  obtain ⟨SB3, hSB3, hst3⟩ := env_stblock blk vb sb so lb lo LB LV LA LL s3.mem σ recs hE3
  by_cases hn3 : vs.length < 3
  · obtain ⟨Kw, s4, hexw, hE4, hfr4⟩ := env_warn blk vb sb so lb lo LB LV LA LL s3.mem σ recs hE3 hd hb 1 (by decide)
    have hd4 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
    have hb4 := bnd_nrec σ hb (by omega)
    have hR4 : s4.mem 1003 = some RB3 := by
      rw [hfr4 1003 (Ne.symm (ns 1003 (by simp [synIds, SynSz]))) (by decide)
        (fun ob o ho => (dav ob o ho 1003 (by simp [synIds, SynSz])).symm)]; exact hRB3
    obtain ⟨pa4, pl4, _, llim4, _, _, lnv4, _, _, _, _, _, _, _, lLV4, _, _⟩ :=
      env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE4 hd4
    obtain ⟨SB4, hSB4, hst4⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hE4
    have hL5 : ∃ L : Locals, L = (frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e]).upd 5
        (.int ⟨32, true⟩ vs.length) := ⟨_, rfl⟩
    obtain ⟨L5, hL5⟩ := hL5
    by_cases hlv : LV ≤ σ.nv
    · have hvm : vM blk p e σ LV = (false, { { σ with nrec := σ.nrec + 1 } with err := 7 }, [warnRec 1 σ.line]) := by
        simp only [vM, hvs, hn3, if_true, hlv, List.length_singleton]
      rw [hvm]
      have hse := store_int_cell s4.mem sb (so + 92) 7 ⟨32, false⟩ SB4 hSB4 (by simp [IntTy.bytes]; have := hst4.1; omega)
      simp only [IntTy.bytes] at hse
      have hEf := env_st blk vb sb so lb lo LB LV LA LL s4.mem _ _ _ hE4 hd4 _
          (stAt_err SB4 so _ hst4 7 (by decide)) rfl rfl rfl rfl rfl
      refine ⟨K1 + Kw + 200, ⟨L5, s4.mem.upd sb (splice SB4 (so + 92) (encodeLE 4 7)), false⟩, fun n hn => ?_, hEf⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + Kw + 200 := ⟨n - K1 - Kw - 200, by omega⟩
      subst hL5
      mc_simp [Gen.tobj_core_v, hi, hs4, hex1, pa2, lbuf2, hn3, hexw, pa4, pl4, llim4, lnv4, lLV4, hlv, hse]
    · have hvm : vM blk p e σ LV = (true, { { { σ with nrec := σ.nrec + 1 } with nrec := σ.nrec + 1 + 1 } with
          nv := σ.nv + 1 }, [warnRec 1 σ.line, vRec vs]) := by
        simp only [vM, hvs, hn3, if_true, hlv, if_false, List.length_singleton, List.singleton_append]
      rw [hvm]
      have hRB3l := hra3.1
      have hpa4 := ptrAddN_ptr s4.mem 1003 0 4 RB3 hR4 (by omega)
      have hsc := store_int_cell s4.mem 1003 4 0 ⟨32, false⟩ RB3 hR4 (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at hsc
      have hE5 := env_frame blk vb sb so lb lo LB LV LA LL s4.mem (s4.mem.upd 1003 (splice RB3 4 (encodeLE 4 0)))
        _ _ hE4 hd4 (fun b hb' => by
          have : b ≠ 1003 := fun e => hb' (e ▸ by simp [synIds, SynSz])
          simp [Mem.upd, this]) (store_shape _ _ _ _ _ hsc)
      have hra5 := recAt_code RB3 0 _ hra3 0 (by decide)
      simp only [Nat.zero_add] at hra5
      have hvr : vRec vs = { setDs (recInit 1) 0 vs with code := 0 } := by
        simp only [vRec]; congr 1; simp [vCode]; omega
      obtain ⟨K2, s5, hex2, hE6, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ _ _ hE5 hd4 hb4 1003
        (by simp [synIds, SynSz]) (splice RB3 4 (encodeLE 4 0)) (vRec vs) (by simp [Mem.upd]) (by rw [hvr]; exact hra5)
      have hd5 := envDis_congr vb sb so lb lo σ { { σ with nrec := σ.nrec + 1 } with nrec := σ.nrec + 1 + 1 } hd rfl
      obtain ⟨pa5, _, _, _, _, _, lnv5, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE6 hd5
      obtain ⟨SB5, hSB5, hst5⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hE6
      have hsn := store_int_cell s5.mem sb (so + 40) (σ.nv + 1) u64 SB5 hSB5
        (by simp [IntTy.bytes]; have := hst5.1; omega)
      simp only [IntTy.bytes] at hsn
      have hEf := env_st blk vb sb so lb lo LB LV LA LL s5.mem _ _ _ hE6 hd5 _
        (stAt_nv SB5 so _ hst5 (σ.nv + 1) (by have := hb.2.2.2.1; omega)) rfl rfl rfl rfl rfl
      rw [List.append_assoc] at hEf
      refine ⟨K1 + Kw + K2 + 200, ⟨L5, s5.mem.upd sb (splice SB5 (so + 40) (encodeLE 8 (σ.nv + 1))), false⟩,
        fun n hn => ?_, hEf⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + Kw + K2 + 200 := ⟨n - K1 - Kw - K2 - 200, by omega⟩
      have hnv : σ.nv + 1 < 2 ^ 64 := by have := hb.2.2.2.1; omega
      have h4 : vs.length ≠ 4 := by omega
      have h6 : ¬ 6 ≤ vs.length := by omega
      subst hL5
      mc_simp [Gen.tobj_core_v, hi, hs4, hex1, pa2, lbuf2, hn3, hexw, pa4, pl4, llim4, lnv4, lLV4, hlv, hpa4, hsc,
        h4, h6, hex2, pa5, lnv5, hsn]
  · by_cases hlv : LV ≤ σ.nv
    · have hvm : vM blk p e σ LV = (false, { σ with err := 7 }, []) := by
        simp only [vM, hvs, hn3, if_false, hlv, if_true, List.length_nil, Nat.add_zero]
      rw [hvm]
      have hse := store_int_cell s3.mem sb (so + 92) 7 ⟨32, false⟩ SB3 hSB3 (by simp [IntTy.bytes]; have := hst3.1; omega)
      simp only [IntTy.bytes] at hse
      have hEf := env_st blk vb sb so lb lo LB LV LA LL s3.mem σ _ recs hE3 hd _
          (stAt_err SB3 so σ hst3 7 (by decide)) rfl rfl rfl rfl rfl
      rw [← List.append_nil recs] at hEf
      refine ⟨K1 + 200, ⟨(frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e]).upd 5
        (.int ⟨32, true⟩ vs.length), s3.mem.upd sb (splice SB3 (so + 92) (encodeLE 4 7)), false⟩, fun n hn => ?_, hEf⟩
      · obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + 200 := ⟨n - K1 - 200, by omega⟩
        mc_simp [Gen.tobj_core_v, hi, hs4, hex1, pa2, lbuf2, pa3, pl3, lbuf3, llim3, lnv3, lLV3, hse, hn3, hlv]
        done
    · have hRB3l := hra3.1
      have hpa4 := ptrAddN_ptr s3.mem 1003 0 4 RB3 hRB3 (by omega)
      have hsc : ∀ v, v < 2 ^ 32 → store s3.mem (.int ⟨32, false⟩) (.ptr 1003 (0 + 4)) (.int ⟨32, false⟩ v) =
          .ok (s3.mem.upd 1003 (splice RB3 4 (encodeLE 4 v))) := fun v hv => by
        have := store_int_cell s3.mem 1003 4 v ⟨32, false⟩ RB3 hRB3 (by simp [IntTy.bytes]; omega)
        simpa [IntTy.bytes] using this
      have hvm : vM blk p e σ LV = (true, { { σ with nrec := σ.nrec + 1 } with nv := σ.nv + 1 }, [vRec vs]) := by
        simp only [vM, hvs, hn3, if_false, hlv, List.length_nil, Nat.add_zero, List.nil_append]
      rw [hvm]
      have hD : ∀ c, c = vCode vs.length → ∃ K2 s5 SB5, (∀ n, K2 ≤ n → execStmt Gen.prog n
          ⟨frameLocals [0, 1] [.ptr sb so, .ptr 1003 0], s3.mem.upd 1003 (splice RB3 4 (encodeLE 4 c)), false⟩
          Gen.tobj_core_emit.body = .ok (.normal, s5)) ∧
          Env blk vb sb so lb lo LB LV LA LL s5.mem { σ with nrec := σ.nrec + 1 } (recs ++ [vRec vs]) ∧
          s5.mem sb = some SB5 ∧ StAt SB5 so { σ with nrec := σ.nrec + 1 } := by
        intro c hc
        have hE5 := env_frame blk vb sb so lb lo LB LV LA LL s3.mem (s3.mem.upd 1003 (splice RB3 4 (encodeLE 4 c)))
          σ recs hE3 hd (fun b hb' => by
            have : b ≠ 1003 := fun e => hb' (e ▸ by simp [synIds, SynSz])
            simp [Mem.upd, this]) (store_shape _ _ _ _ _ (hsc c (hc ▸ vCode_lt _)))
        have hra5 := recAt_code RB3 0 _ hra3 c (hc ▸ vCode_lt _)
        simp only [Nat.zero_add] at hra5
        obtain ⟨K2, s5, hex2, hE6, _⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE5 hd hb 1003
          (by simp [synIds, SynSz]) (splice RB3 4 (encodeLE 4 c)) (vRec vs) (by simp [Mem.upd])
          (by rw [hc] at hra5 ⊢; exact hra5)
        obtain ⟨SB5, hSB5, hst5⟩ := env_stblock blk vb sb so lb lo LB LV LA LL _ _ _ hE6
        exact ⟨K2, s5, SB5, hex2, hE6, hSB5, hst5⟩
      have fin : ∀ c, c = vCode vs.length → (vs.length = 4 ∧ 6 ≤ vs.length → False) →
          ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
            ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_v.body =
            .ok (.ret (some (.int ⟨8, false⟩ 1)), s')) ∧
          Env blk vb sb so lb lo LB LV LA LL s'.mem { { σ with nrec := σ.nrec + 1 } with nv := σ.nv + 1 }
            (recs ++ [vRec vs]) := by
        intro c hc _
        obtain ⟨K2, s5, SB5, hex2, hE6, hSB5, hst5⟩ := hD c hc
        have hd5 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
        obtain ⟨pa5, _, _, _, _, _, lnv5, _⟩ :=
          env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE6 hd5
        have hsn := store_int_cell s5.mem sb (so + 40) (σ.nv + 1) u64 SB5 hSB5
          (by simp [IntTy.bytes]; have := hst5.1; omega)
        simp only [IntTy.bytes] at hsn
        have hEf := env_st blk vb sb so lb lo LB LV LA LL s5.mem _ _ _ hE6 hd5 _
          (stAt_nv SB5 so _ hst5 (σ.nv + 1) (by have := hb.2.2.2.1; omega)) rfl rfl rfl rfl rfl
        refine ⟨K1 + K2 + 200, ⟨(frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e]).upd 5
          (.int ⟨32, true⟩ vs.length), s5.mem.upd sb (splice SB5 (so + 40) (encodeLE 8 (σ.nv + 1))), false⟩,
          fun n hn => ?_, hEf⟩
        obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + 200 := ⟨n - K1 - K2 - 200, by omega⟩
        have hnv : σ.nv + 1 < 2 ^ 64 := by have := hb.2.2.2.1; omega
        by_cases h4 : vs.length = 4
        · have hc1 : c = 1 := by rw [hc]; simp [vCode, h4]
          subst hc1
          mc_simp [Gen.tobj_core_v, hi, hs4, hex1, pa2, lbuf2, pa3, pl3, lbuf3, llim3, lnv3, lLV3, hn3, hlv, hpa4,
            hsc, h4, hex2, pa5, lnv5, hsn]
        · by_cases h6 : 6 ≤ vs.length
          · have hc1 : c = 2 := by rw [hc]; simp [vCode, h4, h6]
            subst hc1
            mc_simp [Gen.tobj_core_v, hi, hs4, hex1, pa2, lbuf2, pa3, pl3, lbuf3, llim3, lnv3, lLV3, hn3, hlv, hpa4,
              hsc, h4, h6, hex2, pa5, lnv5, hsn]
          · have hc1 : c = 0 := by rw [hc]; simp [vCode, h4, h6]
            subst hc1
            mc_simp [Gen.tobj_core_v, hi, hs4, hex1, pa2, lbuf2, pa3, pl3, lbuf3, llim3, lnv3, lLV3, hn3, hlv, hpa4,
              hsc, h4, h6, hex2, pa5, lnv5, hsn]
      have := fin (vCode vs.length) rfl (by omega)
      simpa using this
end

theorem realsM_le (blk : Block) : ∀ c q e, q ≤ e → (realsM blk c q e).2 ≤ e
  | 0, q, e, h => by simp [realsM]; exact h
  | c + 1, q, e, h => by
    unfold realsM; split
    · exact h
    · rename_i pe v hs
      exact realsM_le blk c pe e (scanDM_le blk q e h pe v hs)

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 4000000 in
/-- `rec_init(&r, kind); q = p;` at the start of a vertex handler. -/
theorem env_rinit (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (kind p : Nat)
    (hk : kind < 2 ^ 32) (hp : p < 2 ^ 64) :
    ∃ X3 X4, (∃ l, ∀ n, 100 ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1] [.ptr 1003 0, .int ⟨32, false⟩ kind], m, false⟩ Gen.tobj_core_rec_init.body =
      .ok (.normal, ⟨l, m.upd 1003 X3, false⟩)) ∧
      store (m.upd 1003 X3) (.int u64) (.ptr 1004 0) (.int u64 p) = .ok ((m.upd 1003 X3).upd 1004 X4) ∧
      Env blk vb sb so lb lo LB LV LA LL ((m.upd 1003 X3).upd 1004 X4) σ recs ∧
      RecAt X3 0 (recInit kind) ∧ 8 ≤ X4.length ∧ Cell X4 0 8 p := by
  have hsyn := h.2.2.2.2.2.2.2.2.2
  obtain ⟨R3, hR3, hR3l⟩ := scrOK_get _ _ hsyn 1003 112 (by simp [SynSz])
  obtain ⟨R4, hR4, hR4l⟩ := scrOK_get _ _ hsyn 1004 112 (by simp [SynSz])
  obtain ⟨li, hi⟩ := rec_init_run m 1003 0 kind R3 hR3 (by omega) hk (by decide)
  have hs4 := store_int_cell (m.upd 1003 (splice R3 0 (encRec (recInit kind)))) 1004 0 p u64 R4
    (by simp [Mem.upd, hR4]) (by simp [IntTy.bytes]; omega)
  simp only [IntTy.bytes] at hs4
  refine ⟨_, _, ⟨li, hi⟩, hs4, env_frame blk vb sb so lb lo LB LV LA LL m _ σ recs h hd (fun b hb' => by
      have h3 : b ≠ 1003 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h4 : b ≠ 1004 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      simp [Mem.upd, h3, h4]) (shape_trans (exec_shape Gen.prog 100 _ _ _ _ (hi 100 (Nat.le_refl _)))
      (store_shape _ _ _ _ _ hs4)), recAt_splice R3 0 (recInit kind) hR3l (recInit_wf kind hk),
    by rw [splice_length _ _ _ (by simp; omega)]; omega, cell_splice_same _ _ _ _ (by omega) (by simpa using hp)⟩

set_option maxHeartbeats 4000000 in
/-- One `tobj_core_reals(st->buf, &q, end, &r, a, c)` call inside a vertex handler. -/
theorem env_reals (LV LA LL : Nat) (M : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL M σ recs) (hd : EnvDis vb sb so lb lo σ) (r : Rec) (q a c e : Nat)
    (hq : q ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) (hac : a + c ≤ 8)
    (RB : Block) (hR : M 1003 = some RB) (hra : RecAt RB 0 r)
    (QB : Block) (hQ : M 1004 = some QB) (hQl : 8 ≤ QB.length) (hQc : Cell QB 0 8 q) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .ptr 1004 0, .int u64 e, .ptr 1003 0, .int ⟨32, true⟩ a,
        .int ⟨32, true⟩ c], M, false⟩ Gen.tobj_core_reals.body =
        .ok (.ret (some (.int ⟨32, true⟩ (realsM blk c q e).1.length)), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem σ recs ∧
      (∃ RB', s'.mem 1003 = some RB' ∧ RecAt RB' 0 (setDs r a (realsM blk c q e).1)) ∧
      (∃ QB', s'.mem 1004 = some QB' ∧ 8 ≤ QB'.length ∧ Cell QB' 0 8 (realsM blk c q e).2) := by
  have hE := h
  obtain ⟨hm, hL, _, _, _, _, _, _, _, hsyn⟩ := h
  have dv := hd.1
  have nv := fun x (hx : x ∈ synIds) => synIds_ne vb dv x hx
  obtain ⟨D7, hD7, hD7l⟩ := scrOK_get _ _ hsyn 1007 8 (by simp [SynSz])
  obtain ⟨D1, hD1, hD1l⟩ := scrOK_get _ _ hsyn 1001 8 (by simp [SynSz])
  obtain ⟨D2, hD2, hD2l⟩ := scrOK_get _ _ hsyn 1002 8 (by simp [SynSz])
  obtain ⟨K, s', hex, ⟨QB', hQ', hQl', hQc'⟩, ⟨RB', hR', hra'⟩, _, _, hfr⟩ :=
    reals_run blk M vb hm hL 1004 0 1003 0 a c e r q he he64 hq hac
      ⟨nv 1004 (by simp [synIds, SynSz]), nv 1003 (by simp [synIds, SynSz]), nv 1007 (by simp [synIds, SynSz]),
       nv 1001 (by simp [synIds, SynSz]), nv 1002 (by simp [synIds, SynSz]), by decide, by decide, by decide,
       by decide, by decide, by decide, by decide, by decide, by decide⟩ (by decide)
      ⟨⟨QB, hQ, hQl, hQc⟩, ⟨RB, hR, hra⟩, ⟨D7, hD7, hD7l⟩, ⟨⟨D1, hD1, hD1l⟩, ⟨D2, hD2, hD2l⟩⟩,
        fun _ _ _ _ _ _ => rfl⟩
  refine ⟨K, s', hex, env_frame blk vb sb so lb lo LB LV LA LL M s'.mem σ recs hE hd (fun b hb' => hfr b
      (fun e => hb' (e ▸ by simp [synIds, SynSz])) (fun e => hb' (e ▸ by simp [synIds, SynSz]))
      (fun e => hb' (e ▸ by simp [synIds, SynSz])) (fun e => hb' (e ▸ by simp [synIds, SynSz]))
      (fun e => hb' (e ▸ by simp [synIds, SynSz]))) (exec_shape_of hex), ⟨RB', hR', hra'⟩, ⟨QB', hQ', hQl', hQc'⟩⟩
end

end Obj.Core
