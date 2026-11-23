import Obj.C.Proofs.ObjMatchCiLemmas
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_match_ci` — one loop iteration

Four outcomes: the word byte is NUL (the body takes `brk`), the scan
continues (body normal, `i` incremented), the end pointer is reached, or the
lowercased byte mismatches (both return `false`). -/

theorem mci_step (t : State) (b wb : Nat) (blk wblk : Block) (po eo i : Nat)
    (hmb : t.mem b = some blk) (hmw : t.mem wb = some wblk)
    (h1 : t.locals 1 = some (.ptr b eo)) (h2 : t.locals 2 = some (.ptr wb 0))
    (h3 : t.locals 3 = some (.ptr b po)) (h4 : t.locals 4 = some (.int u64 i))
    (hro : t.ro = false) (hiw : i < wblk.length) (hwblk64 : wblk.length < 18446744073709551616)
    (hieo : po + i ≤ eo) (heolen : eo ≤ blk.length) :
    (ExS Gen.prog t mciBody .brk t ∧ (wblk.getD i 0).toNat = 0)
  ∨ (∃ s', ExS Gen.prog t mciBody .normal s' ∧
        s'.locals 4 = some (.int u64 (i + 1)) ∧ s'.mem = t.mem ∧
        s'.locals 1 = t.locals 1 ∧ s'.locals 2 = t.locals 2 ∧
        s'.locals 3 = t.locals 3 ∧ s'.locals 0 = t.locals 0 ∧ s'.ro = false ∧
        (wblk.getD i 0).toNat ≠ 0 ∧ po + i < eo ∧
        matchCiFrom blk wblk po eo i = matchCiFrom blk wblk po eo (i + 1))
  ∨ (∃ t', ExS Gen.prog t mciBody (.ret (some (.int ⟨8, false⟩ 0))) t'
        ∧ t'.mem = t.mem ∧ eo ≤ po + i ∧ (wblk.getD i 0).toNat ≠ 0)
  ∨ (∃ t', ExS Gen.prog t mciBody (.ret (some (.int ⟨8, false⟩ 0))) t'
        ∧ t'.mem = t.mem ∧ (wblk.getD i 0).toNat ≠ 0 ∧ ¬ eo ≤ po + i
        ∧ lowerN (blk.getD (po + i) 0).toNat ≠ (wblk.getD i 0).toNat) := by
  have hwEv := mcWord_ev t wb wblk i h2 h4 hmw hiw
  have hgetW : wblk.getD i 0 = wblk[i]'hiw := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]; rfl
  have hwlt : (wblk[i]'hiw).toNat < 256 := UInt8.toNat_lt _
  by_cases hw0 : (wblk[i]'hiw).toNat = 0
  · have hgd : (wblk.getD i 0).toNat = 0 := by rw [hgetW, hw0]
    have hfv : truthy (.int ⟨8, true⟩ (wblk[i]'hiw).toNat) = .ok false := by
      simp [truthy, hw0]
    have hbody : ExS Gen.prog t mciBody .brk t := by
      rw [mciBody]
      exact ExS.ite (p := Gen.prog) (s := t) hwEv (bc := false) hfv ExS.brk
    exact Or.inl ⟨hbody, hgd⟩
  · have hwordne : (wblk.getD i 0).toNat ≠ 0 := by rw [hgetW]; exact hw0
    have hfvT : truthy (.int ⟨8, true⟩ (wblk[i]'hiw).toNat) = .ok true := by
      simp [truthy, hw0]
    have hend := mcEnd_ev t b blk po eo i h3 h4 h1 hmb (by omega)
    by_cases hge : eo ≤ po + i
    · have hendT : truthy (boolVal (decide (eo ≤ po + i))) = .ok true := by
        simp [truthy, boolVal, hge]
      have hendIte : ExS Gen.prog t (.ite mcEnd mcRetFalse .skip)
          (.ret (some (.int ⟨8, false⟩ 0))) t :=
        ExS.ite (p := Gen.prog) (s := t) hend (bc := true) hendT (ret_false_u8 t)
      have hinner : ExS Gen.prog t mcInner (.ret (some (.int ⟨8, false⟩ 0))) t := by
        rw [mcInner]; exact ExS.seq_ret hendIte
      have hbody : ExS Gen.prog t mciBody (.ret (some (.int ⟨8, false⟩ 0))) t := by
        rw [mciBody]
        exact ExS.ite (p := Gen.prog) (s := t) hwEv (bc := true) hfvT hinner
      exact Or.inr (Or.inr (Or.inl ⟨t, hbody, rfl, hge, hwordne⟩))
    · have hlt : po + i < eo := by omega
      have hpbyteEv := mcPByte_ev t b blk po i h3 h4 hmb (by omega)
      have hc256 : (blk[po + i]'(by omega)).toNat < 256 := UInt8.toNat_lt _
      have hgetP : blk.getD (po + i) 0 = blk[po + i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      let s5a : State := { t with locals := t.locals.upd 5 (.int ⟨8, true⟩ (blk[po + i]'(by omega)).toNat) }
      have hsetP : ExS Gen.prog t (.set 5 mcPByte) .normal s5a := ExS.set hpbyteEv
      have h5a : s5a.locals 5 = some (.int ⟨8, true⟩ (blk[po + i]'(by omega)).toNat) := by
        simp [s5a, Locals.upd]
      obtain ⟨s5, hlowIte, h5', hmem5, hro5, hframe5⟩ :=
        mcLower_ite_exs s5a (blk[po + i]'(by omega)).toNat h5a hc256
      have h2' : s5.locals 2 = some (.ptr wb 0) := by
        rw [hframe5 2 (by omega)]; simp [s5a, Locals.upd, h2]
      have h4' : s5.locals 4 = some (.int u64 i) := by
        rw [hframe5 4 (by omega)]; simp [s5a, Locals.upd, h4]
      have hmw5 : s5.mem wb = some wblk := by rw [hmem5]; exact hmw
      have hwEv5 := mcWord_ev s5 wb wblk i h2' h4' hmw5 hiw
      have hlowNlt : lowerN (blk[po + i]'(by omega)).toNat < 256 :=
        lowerN_lt_256 hc256
      have hcmpEv := mcCmp_ev s5 (lowerN (blk[po + i]'(by omega)).toNat)
        (wblk[i]'hiw).toNat h5' hlowNlt hwEv5 hwlt
      by_cases heq : lowerN (blk[po + i]'(by omega)).toNat = (wblk[i]'hiw).toNat
      · -- continue
        have hcmpF : truthy (boolVal (decide (lowerN (blk[po + i]'(by omega)).toNat
            ≠ (wblk[i]'hiw).toNat))) = .ok false := by
          simp [truthy, boolVal, heq]
        have hcmpIte : ExS Gen.prog s5 (.ite mcCmp mcRetFalse .skip) .normal s5 :=
          ExS.ite (p := Gen.prog) (s := s5) hcmpEv (bc := false) hcmpF
            (ExS.skip (p := Gen.prog) (s := s5))
        have hinc : ExS Gen.prog s5 mcInc .normal
            { s5 with locals := s5.locals.upd 4 (.int u64 (i + 1)) } :=
          ExS.set (u64_inc_eval s5 4 i (by omega) h4')
        let send : State := { s5 with locals := s5.locals.upd 4 (.int u64 (i + 1)) }
        have hendF : ExS Gen.prog t (.ite mcEnd mcRetFalse .skip) .normal t := by
          have hf : truthy (boolVal (decide (eo ≤ po + i))) = .ok false := by
            simp [truthy, boolVal, hge]
          exact ExS.ite (p := Gen.prog) (s := t) hend (bc := false) hf
            (ExS.skip (p := Gen.prog) (s := t))
        have hinner : ExS Gen.prog t mcInner .normal send := by
          rw [mcInner]
          exact ExS.seq hendF (ExS.seq hsetP (ExS.seq hlowIte (ExS.seq hcmpIte hinc)))
        have hbody : ExS Gen.prog t mciBody .normal send := by
          rw [mciBody]
          exact ExS.ite (p := Gen.prog) (s := t) hwEv (bc := true) hfvT hinner
        -- model continuation
        have hcont : matchCiFrom blk wblk po eo i = matchCiFrom blk wblk po eo (i + 1) := by
          apply matchCiFrom_cont hwordne hge
          rw [hgetP, hgetW]; exact heq
        refine Or.inr (Or.inl ⟨send, hbody, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hwordne, (by omega), hcont⟩)
        · simp [send, Locals.upd]
        · simp [send, hmem5, s5a]
        · simp only [send, Locals.upd]
          rw [hframe5 1 (by omega)]
          simp [s5a, Locals.upd]
        · simp only [send, Locals.upd]
          rw [hframe5 2 (by omega)]
          simp [s5a, Locals.upd, h2]
        · simp only [send, Locals.upd]
          rw [hframe5 3 (by omega)]
          simp [s5a, Locals.upd, h3]
        · simp only [send, Locals.upd]
          rw [hframe5 0 (by omega)]
          simp [s5a, Locals.upd]
        · have hrf : s5.ro = false := hro5.trans (by simp [s5a, hro])
          simpa [send] using hrf
      · -- mismatch
        have hcmpT : truthy (boolVal (decide (lowerN (blk[po + i]'(by omega)).toNat
            ≠ (wblk[i]'hiw).toNat))) = .ok true := by
          simp [truthy, boolVal, heq]
        have hcmpIte : ExS Gen.prog s5 (.ite mcCmp mcRetFalse .skip)
            (.ret (some (.int ⟨8, false⟩ 0))) s5 :=
          ExS.ite (p := Gen.prog) (s := s5) hcmpEv (bc := true) hcmpT (ret_false_u8 s5)
        have hendF : ExS Gen.prog t (.ite mcEnd mcRetFalse .skip) .normal t := by
          have hf : truthy (boolVal (decide (eo ≤ po + i))) = .ok false := by
            simp [truthy, boolVal, hge]
          exact ExS.ite (p := Gen.prog) (s := t) hend (bc := false) hf
            (ExS.skip (p := Gen.prog) (s := t))
        have hinner : ExS Gen.prog t mcInner (.ret (some (.int ⟨8, false⟩ 0))) s5 := by
          rw [mcInner]
          exact ExS.seq hendF (ExS.seq hsetP (ExS.seq hlowIte (ExS.seq_ret hcmpIte)))
        have hbody : ExS Gen.prog t mciBody (.ret (some (.int ⟨8, false⟩ 0))) s5 := by
          rw [mciBody]
          exact ExS.ite (p := Gen.prog) (s := t) hwEv (bc := true) hfvT hinner
        refine Or.inr (Or.inr (Or.inr ⟨s5, hbody, by rw [hmem5], hwordne, hge, ?_⟩))
        rw [hgetP, hgetW]
        exact heq

theorem mci_loop (m : Mem) (b wb : Nat) (blk wblk : Block) (po eo : Nat)
    (hmb : m b = some blk) (hmw : m wb = some wblk)
    (heolen : eo ≤ blk.length) (hpoeo : po ≤ eo)
    (hwnul : ∃ z, z < wblk.length ∧ (wblk.getD z 0).toNat = 0)
    (hwblk64 : wblk.length < 18446744073709551616) :
    ∀ k i (t : State), t.mem = m → t.ro = false →
      t.locals 1 = some (.ptr b eo) → t.locals 2 = some (.ptr wb 0) →
      t.locals 3 = some (.ptr b po) → t.locals 4 = some (.int u64 i) →
      po + i ≤ eo → i < wblk.length →
      (∀ j, j < i → (wblk.getD j 0).toNat ≠ 0) → wblk.length - i = k →
      matchCiFrom blk wblk po eo 0 = matchCiFrom blk wblk po eo i →
      (∃ j, ∃ t', ExS Gen.prog t (.loop mciBody .skip) .normal t' ∧ t'.mem = m ∧ t'.ro = false ∧
        t'.locals 1 = t.locals 1 ∧ t'.locals 2 = t.locals 2 ∧ t'.locals 3 = t.locals 3 ∧
        t'.locals 4 = some (.int u64 j) ∧ t'.locals 0 = t.locals 0 ∧ po + j ≤ eo ∧
        matchCiFrom blk wblk po eo 0 = some j)
      ∨ (∃ t', ExS Gen.prog t (.loop mciBody .skip) (.ret (some (.int ⟨8, false⟩ 0))) t' ∧
        t'.mem = m ∧ matchCiFrom blk wblk po eo 0 = none) := by
  intro k
  induction k with
  | zero =>
    intro i t htm hro t1 t2 t3 t4 hieo hiw hnz hk heq
    exfalso; omega
  | succ k ih =>
    intro i t htm hro t1 t2 t3 t4 hieo hiw hnz hk heq
    rcases mci_step t b wb blk wblk po eo i (by rw [htm]; exact hmb) (by rw [htm]; exact hmw)
      t1 t2 t3 t4 hro hiw hwblk64 hieo heolen with
      ⟨hbody, hgd⟩ | ⟨s', hbody, h4', hmem', h1', h2', h3', h0', hro', hwordne, hlt, hcont⟩
      | ⟨t', hbody, tmem, hge, hwordne⟩ | ⟨t', hbody, tmem, hwordne, hge, hmiss⟩
    · have hm : matchCiFrom blk wblk po eo 0 = some i := by
        rw [heq]; exact matchCiFrom_nul hgd
      exact Or.inl ⟨i, t, ExS.loop_brk hbody, htm, hro, rfl, rfl, rfl, t4, rfl, hieo, hm⟩
    · have ht1 : s'.locals 1 = some (.ptr b eo) := by rw [h1']; exact t1
      have ht2 : s'.locals 2 = some (.ptr wb 0) := by rw [h2']; exact t2
      have ht3 : s'.locals 3 = some (.ptr b po) := by rw [h3']; exact t3
      have ht0 : s'.locals 0 = t.locals 0 := by rw [h0']
      have hiw' : i + 1 < wblk.length := by
        by_contra hge'
        obtain ⟨z, hz, hz0⟩ := hwnul
        by_cases hzi : z < i
        · exact hnz z hzi hz0
        · have hze : z = i := by omega
          subst hze; exact hwordne hz0
      have hnz' : ∀ j, j < i + 1 → (wblk.getD j 0).toNat ≠ 0 := by
        intro j hj
        by_cases hji : j < i
        · exact hnz j hji
        · have hje : j = i := by omega
          subst hje; exact hwordne
      have hieo' : po + (i + 1) ≤ eo := by omega
      have hk' : wblk.length - (i + 1) = k := by omega
      have heq' : matchCiFrom blk wblk po eo 0 = matchCiFrom blk wblk po eo (i + 1) :=
        heq.trans hcont
      rcases ih (i + 1) s' (by rw [hmem', htm]) hro' ht1 ht2 ht3 h4' hieo' hiw' hnz' hk' heq' with
        ⟨j2, s2, hloopN, hm2, hr2, hl1, hl2, hl3, hl4, hl0, hjeo, hmres⟩ | ⟨s2, hloopR, hmem2, hnone⟩
      · exact Or.inl ⟨j2, s2, ExS.loop_next hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := s')) hloopN,
          hm2, hr2, hl1.trans (ht1.trans t1.symm), hl2.trans (ht2.trans t2.symm),
          hl3.trans (ht3.trans t3.symm), hl4, hl0.trans ht0, hjeo, hmres⟩
      · exact Or.inr ⟨s2, ExS.loop_next hbody (Or.inl rfl) (ExS.skip (p := Gen.prog) (s := s')) hloopR,
          hmem2, hnone⟩
    · have hm : matchCiFrom blk wblk po eo 0 = none := by
        rw [heq]; exact matchCiFrom_end hwordne hge
      exact Or.inr ⟨t', ExS.loop_ret hbody, tmem.trans htm, hm⟩
    · have hm : matchCiFrom blk wblk po eo 0 = none := by
        rw [heq]; exact matchCiFrom_miss hwordne hge hmiss
      exact Or.inr ⟨t', ExS.loop_ret hbody, tmem.trans htm, hm⟩

theorem tobj_match_ci_some (m : Mem) (pcb wb b : Nat) (pcell wblk blk : Block)
    (po eo k : Nat)
    (hm : m pcb = some pcell)
    (hcell : (pcell.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr b po)))
    (hpcell : 8 ≤ pcell.length)
    (hb32 : b < 4294967295) (hpo32 : po < 4294967296)
    (hmb : m b = some blk) (hmw : m wb = some wblk)
    (hlenE : eo ≤ blk.length) (hpoeo : po ≤ eo)
    (hwnul : ∃ z, z < wblk.length ∧ (wblk.getD z 0).toNat = 0)
    (hwblk64 : wblk.length < 18446744073709551616)
    (hres : matchCiFrom blk wblk po eo 0 = some k) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_match_ci.params [.ptr pcb 0, .ptr b eo, .ptr wb 0], m, false⟩
      Gen.tobj_match_ci.body (.ret (some (.int ⟨8, false⟩ 1))) s' ∧
      s'.mem pcb = some (splice pcell 0 (encodeLE 8 (ptrPack (.ptr b (po + k))))) ∧
      (∀ x, x ≠ pcb → s'.mem x = m x) := by
  let s0 : State := ⟨frameLocals Gen.tobj_match_ci.params [.ptr pcb 0, .ptr b eo, .ptr wb 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr pcb 0) := by
    simp [s0, frameLocals, Gen.tobj_match_ci, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr b eo) := by
    simp [s0, frameLocals, Gen.tobj_match_ci, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_match_ci, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hload := load_ptr_at_drop m pcb 0 pcell b po hm hb32 hpo32 hpcell hcell
  let s3 : State := { s0 with locals := s0.locals.upd 3 (.ptr b po) }
  have hset3 : ExS Gen.prog s0 (.set 3 (.load .ptr (.var 0))) .normal s3 :=
    ExS.set (EvE.load (EvE.var l0) hload)
  let s4 : State := { s3 with locals := s3.locals.upd 4 (.int u64 0) }
  have hset4 : ExS Gen.prog s3 (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal s4 :=
    ExS.set (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))
  have hwnz0 : 0 < wblk.length := by obtain ⟨z, hz, _⟩ := hwnul; omega
  rcases mci_loop m b wb blk wblk po eo hmb hmw hlenE hpoeo hwnul hwblk64
      (wblk.length - 0) 0 s4 rfl rfl
      (by simpa [s4, s3, s0, Locals.upd] using l1)
      (by simpa [s4, s3, s0, Locals.upd] using l2)
      (by simp [s4, s3, s0, Locals.upd])
      (by simp [s4, s3, s0, Locals.upd])
      (by omega) hwnz0 (fun j hj => by omega) rfl rfl with
    ⟨j, t', hloopN, hmem', hro', hl1, hl2, hl3, hl4, hl0, hjeo, hmres⟩
    | ⟨tB, hloopR, hmemB, hnone⟩
  · have hjk : j = k := (Option.some.inj (hres.symm.trans hmres)).symm
    have hl4k : t'.locals 4 = some (.int u64 k) := by rw [hjk] at hl4; exact hl4
    have hjeok : po + k ≤ eo := by rw [hjk] at hjeo; exact hjeo
    have hloc0 : t'.locals 0 = some (.ptr pcb 0) := by
      rw [hl0]
      show ((s0.locals.upd 3 (.ptr b po)).upd 4 (.int u64 0)) 0 = some (.ptr pcb 0)
      simpa [Locals.upd] using l0
    have hidx : EvE Gen.prog t' (.index (.var 3) (.var 4) 1) (.ptr b (po + k)) :=
      mcSpringIdx t' b blk po k hl3 hl4k (by rw [hmem']; exact hmb) (by omega)
    obtain ⟨sS, hstore, hmemS, hroS, hlocS⟩ :=
      store_ptrv_exs t' (.var 0) (.index (.var 3) (.var 4) 1) pcb 0 (.ptr b (po + k)) pcell
        (EvE.var hloc0) hidx (by rw [hmem']; exact hm) (by omega) (by rw [hro'])
    have hret : EvE Gen.prog sS mcRetTrue (.int ⟨8, false⟩ 1) := by
      rw [mcRetTrue]
      exact EvE.cond (EvE.const _) (bc := true) (by rfl) (EvE.const _)
    have htail : ExS Gen.prog t'
        (.seq (.store .ptr (.var 0) (.index (.var 3) (.var 4) 1)) (.ret (some mcRetTrue)))
        (.ret (some (.int ⟨8, false⟩ 1))) sS :=
      ExS.seq hstore (ExS.ret hret)
    refine ⟨sS, ?_, ?_, ?_⟩
    · rw [mc_body_eq]
      exact ExS.seq hset3 (ExS.seq hset4 (ExS.seq hloopN htail))
    · rw [hmemS, hmem']
      simp [splice]
    · intro x hx
      rw [hmemS, hmem']
      simp [Mem.upd, hx]
  · rw [hres] at hnone
    nomatch hnone

theorem tobj_match_ci_none (m : Mem) (pcb wb b : Nat) (pcell wblk blk : Block)
    (po eo : Nat)
    (hm : m pcb = some pcell)
    (hcell : (pcell.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr b po)))
    (hpcell : 8 ≤ pcell.length)
    (hb32 : b < 4294967295) (hpo32 : po < 4294967296)
    (hmb : m b = some blk) (hmw : m wb = some wblk)
    (hlenE : eo ≤ blk.length) (hpoeo : po ≤ eo)
    (hwnul : ∃ z, z < wblk.length ∧ (wblk.getD z 0).toNat = 0)
    (hwblk64 : wblk.length < 18446744073709551616)
    (hres : matchCiFrom blk wblk po eo 0 = none) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_match_ci.params [.ptr pcb 0, .ptr b eo, .ptr wb 0], m, false⟩
      Gen.tobj_match_ci.body (.ret (some (.int ⟨8, false⟩ 0))) s' ∧
      s'.mem = m := by
  let s0 : State := ⟨frameLocals Gen.tobj_match_ci.params [.ptr pcb 0, .ptr b eo, .ptr wb 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr pcb 0) := by
    simp [s0, frameLocals, Gen.tobj_match_ci, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr b eo) := by
    simp [s0, frameLocals, Gen.tobj_match_ci, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_match_ci, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hload := load_ptr_at_drop m pcb 0 pcell b po hm hb32 hpo32 hpcell hcell
  let s3 : State := { s0 with locals := s0.locals.upd 3 (.ptr b po) }
  have hset3 : ExS Gen.prog s0 (.set 3 (.load .ptr (.var 0))) .normal s3 :=
    ExS.set (EvE.load (EvE.var l0) hload)
  let s4 : State := { s3 with locals := s3.locals.upd 4 (.int u64 0) }
  have hset4 : ExS Gen.prog s3 (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal s4 :=
    ExS.set (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))
  have hwnz0 : 0 < wblk.length := by obtain ⟨z, hz, _⟩ := hwnul; omega
  rcases mci_loop m b wb blk wblk po eo hmb hmw hlenE hpoeo hwnul hwblk64
      (wblk.length - 0) 0 s4 rfl rfl
      (by simpa [s4, s3, s0, Locals.upd] using l1)
      (by simpa [s4, s3, s0, Locals.upd] using l2)
      (by simp [s4, s3, s0, Locals.upd])
      (by simp [s4, s3, s0, Locals.upd])
      (by omega) hwnz0 (fun j hj => by omega) rfl rfl with
    ⟨j, t', hloopN, hmem', hro', hl1, hl2, hl3, hl4, hl0, hjeo, hmres⟩
    | ⟨tB, hloopR, hmemB, hnone⟩
  · rw [hres] at hmres
    nomatch hmres
  · refine ⟨tB, ?_, ?_⟩
    · rw [mc_body_eq]
      exact ExS.seq hset3 (ExS.seq hset4 (ExS.seq_ret hloopR))
    · exact hmemB

end Obj.C.Proofs
