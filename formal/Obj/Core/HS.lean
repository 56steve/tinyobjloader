import Obj.Core.Env
/-! `tobj_core_s`: smoothing group. -/
namespace Obj.Core
open Obj.C

def sSt (blk : Block) (σ : CSt) (p e : Nat) : CSt :=
  let q := skipM blk p e
  if e ≤ q then σ else
  let te := tokendM blk q e
  if kwM blk Gen.literals q te 17 3 then { σ with sg := 0 } else
  { σ with sg := match scanIdxM blk q te with | some (_, 0, mag) => mag | _ => 0 }

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem s_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ)
    (p e : Nat) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s' o, (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_s.body = .ok (o, s')) ∧
      (o = .normal ∨ o = .ret none) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (sSt blk σ p e) recs := by
  have hE := h
  obtain ⟨hm, hL, _, _, _, _, _, _, _, hsyn⟩ := h
  obtain ⟨pa, _, lbuf, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL m σ recs hE hd
  have hsk := skip_run blk m vb hm p e true he (by omega) hp
  have hq := skipM_le blk p e hp
  generalize hQ : skipM blk p e = q at hsk hq
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  by_cases hA : e ≤ q
  · have : sSt blk σ p e = σ := by simp [sSt, hQ, hA]
    rw [this]
    refine ⟨e + 100, ⟨L0.upd 3 (.int u64 q), m, false⟩, .ret none, fun n hn => ?_, Or.inr rfl, hE⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_s, pa, lbuf, hsk, hA]
  have htk := tokend_run blk m vb hm q e true he (by omega) hq
  have hte := upTo_le (fun x => !isSp (bAt blk x)) q e hq
  have hte' := upTo_ge (fun x => !isSp (bAt blk x)) q e
  generalize hT : tokendM blk q e = te at htk
  have hte1 : te ≤ e := by rw [← hT]; exact hte
  have hte2 : q ≤ te := by rw [← hT]; exact hte'
  obtain ⟨lk, hkw⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 17 3 true hte2 (by omega) (by omega)
    (by simp [literals_len]) (by decide)
  by_cases hK : kwM blk Gen.literals q te 17 3 = true
  · have : sSt blk σ p e = { σ with sg := 0 } := by simp [sSt, hQ, hA, hT, hK]
    rw [this]
    obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL m σ recs hE
    have hse := store_int_cell m sb (so + 88) 0 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
    simp only [IntTy.bytes] at hse
    have hEf := env_st blk vb sb so lb lo LB LV LA LL m σ _ recs hE hd _ (stAt_sg SB so σ hst 0 (by decide))
      rfl rfl rfl rfl rfl
    refine ⟨e + 200, ⟨(L0.upd 3 (.int u64 q)).upd 4 (.int u64 te), m.upd sb (splice SB (so + 88) (encodeLE 4 0)),
      false⟩, .ret none, fun n hn => ?_, Or.inr rfl, hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 200 := ⟨n - e - 200, by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_s, pa, lbuf, hsk, hA, htk, hkw, hK, hse]
  · have hK' : kwM blk Gen.literals q te 17 3 = false := by simpa using hK
    have nv := fun x (hx : x ∈ synIds) => synIds_ne vb hd.1 x hx
    obtain ⟨B5, hB5, hB5l⟩ := scrOK_get _ _ hsyn 1005 8 (by simp [SynSz])
    obtain ⟨B6, hB6, hB6l⟩ := scrOK_get _ _ hsyn 1006 1 (by simp [SynSz])
    obtain ⟨B7, hB7, hB7l⟩ := scrOK_get _ _ hsyn 1007 8 (by simp [SynSz])
    have s5 := store_int_cell m 1005 0 q u64 B5 hB5 (by simp [IntTy.bytes]; omega)
    have s6 := store_int_cell (m.upd 1005 (splice B5 0 (encodeLE 8 q))) 1006 0 0 ⟨8, false⟩ B6
      (by simp [Mem.upd, hB6]) (by simp [IntTy.bytes]; omega)
    have s7 := store_int_cell ((m.upd 1005 (splice B5 0 (encodeLE 8 q))).upd 1006 (splice B6 0 (encodeLE 1 0)))
      1007 0 0 u64 B7 (by simp [Mem.upd, hB7]) (by simp [IntTy.bytes]; omega)
    simp only [IntTy.bytes] at s5 s6 s7
    generalize hM3 : (((m.upd 1005 (splice B5 0 (encodeLE 8 q))).upd 1006 (splice B6 0 (encodeLE 1 0))).upd 1007
      (splice B7 0 (encodeLE 8 0))) = M3 at s7
    have l5 : (splice B5 0 (encodeLE 8 q)).length = B5.length := splice_length' _ _ 8 _ (by omega)
    have l6 : (splice B6 0 (encodeLE 1 0)).length = B6.length := splice_length' _ _ 1 _ (by omega)
    have l7 : (splice B7 0 (encodeLE 8 0)).length = B7.length := splice_length' _ _ 8 _ (by omega)
    have hsh3 : Shape m M3 := by
      rw [← hM3]
      exact shape_trans (shape_trans (shape_upd _ _ _ _ hB5 l5) (shape_upd _ _ _ _ (by simp [Mem.upd, hB6]) l6))
        (shape_upd _ _ _ _ (by simp [Mem.upd, hB7]) l7)
    have hE3 := env_frame blk vb sb so lb lo LB LV LA LL m M3 σ recs hE hd (fun b hb' => by
      have h5 : b ≠ 1005 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h6 : b ≠ 1006 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      have h7 : b ≠ 1007 := fun e => hb' (e ▸ by simp [synIds, SynSz])
      rw [← hM3]; simp [Mem.upd, h5, h6, h7]) hsh3
    obtain ⟨pa3, _, lbuf3, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL M3 σ recs hE3 hd
    have hq3 : M3 1005 = some (splice B5 0 (encodeLE 8 q)) := by rw [← hM3]; simp [Mem.upd]
    have hn3 : M3 1006 = some (splice B6 0 (encodeLE 1 0)) := by rw [← hM3]; simp [Mem.upd]
    have hm3 : M3 1007 = some (splice B7 0 (encodeLE 8 0)) := by rw [← hM3]; simp [Mem.upd]
    obtain ⟨K, hK3⟩ := scan_idx_run blk M3 vb (by rw [← hM3]; simp [Mem.upd, nv 1005 (by simp [synIds, SynSz]),
        nv 1006 (by simp [synIds, SynSz]), nv 1007 (by simp [synIds, SynSz]), hm])
      1005 0 q _ hq3 (cell_splice_same _ _ _ _ (by omega) (by omega)) 1006 0 _ hn3 (by omega) 1007 0 _ hm3 (by omega)
      ⟨nv 1005 (by simp [synIds, SynSz]), nv 1006 (by simp [synIds, SynSz]), nv 1007 (by simp [synIds, SynSz]),
        by decide, by decide, by decide⟩ te (by omega) (by omega) hte2
    obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL M3 σ recs hE3
    cases hsi : scanIdxM blk q te with
    | none =>
      rw [hsi] at hK3
      obtain ⟨l, hex⟩ := hK3
      have : sSt blk σ p e = { σ with sg := 0 } := by simp [sSt, hQ, hA, hT, hK', hsi]
      rw [this]
      have hse := store_int_cell M3 sb (so + 88) 0 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
      simp only [IntTy.bytes] at hse
      have hEf := env_st blk vb sb so lb lo LB LV LA LL M3 σ _ recs hE3 hd _ (stAt_sg SB so σ hst 0 (by decide))
        rfl rfl rfl rfl rfl
      refine ⟨K + e + 300, ⟨((L0.upd 3 (.int u64 q)).upd 4 (.int u64 te)).upd 8 (.int ⟨8, false⟩ 0),
        M3.upd sb (splice SB (so + 88) (encodeLE 4 0)), false⟩, .normal, fun n hn => ?_, Or.inl rfl, hEf⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 300 := ⟨n - K - e - 300, by omega⟩
      subst hL0
      mc_simp [Gen.tobj_core_s, pa, lbuf, hsk, hA, htk, hkw, hK', s5, s6, s7, pa3, lbuf3, hex, hse]
    | some x =>
      obtain ⟨q', neg, mag⟩ := x
      rw [hsi] at hK3
      obtain ⟨l, hex⟩ := hK3
      obtain ⟨hng, hmag, _⟩ := scanIdxM_bounds blk q te q' neg mag hsi hte2
      generalize hM4 : idxMem M3 1005 0 (splice B5 0 (encodeLE 8 q)) 1006 0 (splice B6 0 (encodeLE 1 0)) 1007 0
        (splice B7 0 (encodeLE 8 0)) q' neg mag = M4 at hex
      have hE4 := env_frame blk vb sb so lb lo LB LV LA LL M3 M4 σ recs hE3 hd (fun b hb' => by
        have h5 : b ≠ 1005 := fun e => hb' (e ▸ by simp [synIds, SynSz])
        have h6 : b ≠ 1006 := fun e => hb' (e ▸ by simp [synIds, SynSz])
        have h7 : b ≠ 1007 := fun e => hb' (e ▸ by simp [synIds, SynSz])
        rw [← hM4]; simp [idxMem, Mem.upd, h5, h6, h7]) (by
          have := exec_shape Gen.prog _ _ _ _ _ (hex (K) (Nat.le_refl _)); exact this)
      obtain ⟨pa4, _, lbuf4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL M4 σ recs hE4 hd
      have hl6 : load M4 (.int ⟨8, false⟩) (.ptr 1006 0) = .ok (.int ⟨8, false⟩ neg) := by
        apply load_int_cell M4 1006 0 neg ⟨8, false⟩ (splice (splice B6 0 (encodeLE 1 0)) 0 (encodeLE 1 neg))
        · rw [← hM4]; simp [idxMem, Mem.upd]
        · exact cell_splice_same _ _ _ _ (by rw [l6]; simp [IntTy.bytes]; omega) (by simp [IntTy.bytes]; omega)
      have hl7 : load M4 (.int u64) (.ptr 1007 0) = .ok (.int u64 mag) := by
        apply load_int_cell M4 1007 0 mag u64 (splice (splice B7 0 (encodeLE 8 0)) 0 (encodeLE 8 mag))
        · rw [← hM4]; simp [idxMem, Mem.upd]
        · exact cell_splice_same _ _ _ _ (by rw [l7]; simp [IntTy.bytes]; omega) (by simp [IntTy.bytes]; omega)
      obtain ⟨SB4, hSB4, hst4⟩ := env_stblock blk vb sb so lb lo LB LV LA LL M4 σ recs hE4
      have hsg : ∀ v, v < 2 ^ 32 → sSt blk σ p e = { σ with sg := v } →
          ∃ K s' o, (∀ n, K ≤ n → execStmt Gen.prog n
            ⟨L0, m, false⟩ Gen.tobj_core_s.body = .ok (o, s')) ∧
          (o = .normal ∨ o = .ret none) ∧ Env blk vb sb so lb lo LB LV LA LL s'.mem (sSt blk σ p e) recs := by
        intro v hv hs
        rw [hs]
        have hse := store_int_cell M4 sb (so + 88) v ⟨32, false⟩ SB4 hSB4 (by simp [IntTy.bytes]; have := hst4.1; omega)
        simp only [IntTy.bytes] at hse
        have hEf := env_st blk vb sb so lb lo LB LV LA LL M4 σ _ recs hE4 hd _ (stAt_sg SB4 so σ hst4 v hv)
          rfl rfl rfl rfl rfl
        refine ⟨K + e + 300, ⟨((L0.upd 3 (.int u64 q)).upd 4 (.int u64 te)).upd 8 (.int ⟨8, false⟩ 1),
          M4.upd sb (splice SB4 (so + 88) (encodeLE 4 v)), false⟩, .normal, fun n hn => ?_, Or.inl rfl, hEf⟩
        obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 300 := ⟨n - K - e - 300, by omega⟩
        subst hL0
        by_cases h0 : neg = 0
        · subst h0
          have : v = mag := by simp [sSt, hQ, hA, hT, hK', hsi] at hs; omega
          subst this
          mc_simp [Gen.tobj_core_s, pa, lbuf, hsk, hA, htk, hkw, hK', s5, s6, s7, pa3, lbuf3, hex, pa4, hl6, hl7, hse]
        · have h1 : neg = 1 := by omega
          subst h1
          have : v = 0 := by simp [sSt, hQ, hA, hT, hK', hsi] at hs; omega
          subst this
          mc_simp [Gen.tobj_core_s, pa, lbuf, hsk, hA, htk, hkw, hK', s5, s6, s7, pa3, lbuf3, hex, pa4, hl6, hl7, hse]
      subst hL0
      by_cases h0 : neg = 0
      · subst h0
        exact hsg mag (by omega) (by simp [sSt, hQ, hA, hT, hK', hsi])
      · exact hsg 0 (by decide) (by
          simp only [sSt, hQ, hA, hT, hK', hsi, if_false]
          split <;> simp_all)
end

end Obj.Core
