import Mathlib.Tactic
import Obj.C.Proofs.ObjBnDouble
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Representation-level forms of the small bignum helpers -/

theorem tobj_bn_zero_rep (mm : Mem) (ab : Nat) (blk : Block) (hm : mm ab = some blk)
    (hlen : 260 ≤ blk.length) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_bn_zero.params [.ptr ab 0], mm, false⟩
      Gen.tobj_bn_zero.body .normal s' ∧ (∃ b', s'.mem ab = some b' ∧ BnRep b' 0) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  obtain ⟨s', hrun, ⟨b', hm', hl', hc, hn⟩, hfr, _⟩ := tobj_bn_zero_refines mm ab blk hm hlen
  refine ⟨s', hrun, ⟨b', hm', by omega, fun _ => 0, 1, hc, fun _ _ => by show 0 < bnB; decide, hn,
    ⟨le_refl _, Or.inl rfl⟩, by omega, by simp [bnValF]⟩, hfr⟩

theorem tobj_bn_trim_rep (mm : Mem) (ab : Nat) (blk : Block) (V : Nat) (hm : mm ab = some blk)
    (hrep : BnRep blk V) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_bn_trim.params [.ptr ab 0], mm, false⟩
      Gen.tobj_bn_trim.body .normal s' ∧ (∃ b', s'.mem ab = some b' ∧ BnRep b' V) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := hrep
  obtain ⟨s', hrun, ⟨b', hm', hl', hc', hn'⟩, hfr⟩ :=
    tobj_bn_trim_refines mm ab blk L n hm hlen hL hLb hcnt hN.1 hn
  exact ⟨s', hrun, ⟨b', hm', by omega, L, _, hc', hLb, hn', bnTrim_norm L n hN.1,
    le_trans (bnTrimLen_le L n) hn, by rw [bnTrim_value, hv]⟩, hfr⟩

theorem bnAdd1_norm (L : Nat → Nat) (n : Nat) (hN : BnNorm L n)
    (hfit : bnFirstNotMax L 0 n < n ∨ n < 64) :
    BnNorm (bnAdd1Cells L n) (bnAdd1Count L n) := by
  obtain ⟨hn1, htop⟩ := hN
  have hjn : bnFirstNotMax L 0 n ≤ n := by simpa using bnFirstNotMax_le L n 0
  unfold bnAdd1Count
  by_cases hj : bnFirstNotMax L 0 n < n
  · simp only [hj, if_true]
    refine ⟨hn1, ?_⟩
    rcases htop with h | h
    · exact Or.inl h
    · right
      unfold bnAdd1Cells
      by_cases he : n - 1 = bnFirstNotMax L 0 n
      · simp [← he, hj, show n - 1 < n from by omega]
      · have : ¬ n - 1 < bnFirstNotMax L 0 n := by omega
        simp [this, he, h]
  · have hjeq : bnFirstNotMax L 0 n = n := by omega
    have hn : n < 64 := by rcases hfit with h | h <;> omega
    simp only [hj, if_false, hn, if_true]
    refine ⟨by omega, Or.inr ?_⟩
    simp [bnAdd1Cells, hjeq, hn]

theorem tobj_bn_add1_rep (mm : Mem) (ab : Nat) (blk : Block) (V : Nat) (hm : mm ab = some blk)
    (hrep : BnRep blk V) (hfit : V + 1 < bnB ^ 64) :
    ∃ s' o, ExS Gen.prog ⟨frameLocals Gen.tobj_bn_add1.params [.ptr ab 0], mm, false⟩
      Gen.tobj_bn_add1.body o s' ∧ (o = .normal ∨ o = .ret none) ∧
      (∃ b', s'.mem ab = some b' ∧ BnRep b' (V + 1)) ∧ (∀ x, x ≠ ab → s'.mem x = mm x) := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := hrep
  obtain ⟨s', o, hrun, ho, ⟨b', hm', hl', hc', hn'⟩, hfr⟩ :=
    tobj_bn_add1_refines mm ab blk L n hm hlen hL hLb hcnt hn
  have hjn : bnFirstNotMax L 0 n ≤ n := by simpa using bnFirstNotMax_le L n 0
  have hf : bnFirstNotMax L 0 n < n ∨ n < 64 := by
    by_contra hc
    push_neg at hc
    have hn64 : n = 64 := by omega
    have hmax : ∀ x, x < n → L x = bnMaxLimb := fun x hx =>
      bnFirstNotMax_below L n 0 x (Nat.zero_le _) (by omega)
    have := bnValF_max n
    rw [← bnValF_congr L (fun _ => bnMaxLimb) n hmax, hv, hn64] at this
    omega
  refine ⟨s', o, hrun, ho, ⟨b', hm', by omega, bnAdd1Cells L n, bnAdd1Count L n, hc', ?_, hn',
    bnAdd1_norm L n hN hf, ?_, by rw [bnAdd1_value L n hf, hv]⟩, hfr⟩
  · intro x hx
    have hj := bnFirstNotMax_le L n 0
    unfold bnAdd1Cells
    by_cases h1 : x < bnFirstNotMax L 0 n
    · rw [if_pos h1]; show 0 < bnB; decide
    · rw [if_neg h1]
      by_cases h2 : x = bnFirstNotMax L 0 n
      · rw [if_pos h2]
        by_cases h3 : bnFirstNotMax L 0 n < n
        · rw [if_pos h3]
          have h4 := bnFirstNotMax_at L n 0 (by simpa using h3)
          have h5 := hLb (bnFirstNotMax L 0 n) (by omega)
          unfold bnMaxLimb at h4; show _ < 4294967296; unfold bnB at h5; omega
        · rw [if_neg h3]; split
          · show 1 < bnB; decide
          · exact hLb _ (by omega)
      · rw [if_neg h2]; exact hLb x hx
  · unfold bnAdd1Count; split
    · omega
    · split <;> omega

/-- For normalized values, `VB ≤ VA` forces `nb ≤ na`. -/
theorem bnNorm_count_le (LA LB : Nat → Nat) (na nb : Nat) (hNA : BnNorm LA na) (hNB : BnNorm LB nb)
    (hA : ∀ i, i < 64 → LA i < bnB) (ha : na ≤ 64)
    (hle : bnValF LB nb ≤ bnValF LA na) : nb ≤ na := by
  by_contra h
  have h1 := bnValF_lt LA na (fun i hi => hA i (by omega))
  have h2 := bnNorm_lower LB nb hNB (by have := hNA.1; omega)
  have h3 : bnB ^ na ≤ bnB ^ (nb - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem tobj_bn_sub_rep (mm : Mem) (ab bb : Nat) (blkA blkB : Block) (VA VB : Nat) (hne : ab ≠ bb)
    (hmA : mm ab = some blkA) (hmB : mm bb = some blkB) (hA : BnRep blkA VA) (hB : BnRep blkB VB)
    (hle : VB ≤ VA) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_bn_sub.params [.ptr ab 0, .ptr bb 0], mm, false⟩
      Gen.tobj_bn_sub.body .normal s' ∧ (∃ b', s'.mem ab = some b' ∧ BnRep b' (VA - VB)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  obtain ⟨hla, LA, na, hLA, hLAb, hnA, hNA, hna, hvA⟩ := hA
  obtain ⟨hlb, LB, nb, hLB, hLBb, hnB, hNB, hnb, hvB⟩ := hB
  have hnbna := bnNorm_count_le LA LB na nb hNA hNB hLAb hna (by rw [hvA, hvB]; exact hle)
  obtain ⟨s', hrun, ⟨b', hm', hl', hc', hn'⟩, hfr⟩ :=
    tobj_bn_sub_refines mm ab bb blkA blkB LA LB na nb hne hmA hmB hla hlb hLA hLB hLAb hLBb hnA hnB
      hNA.1 hna hnb
  have hCb : ∀ x, x < 64 → bsCellsAt LA LB nb na x < bnB := by
    intro x hx
    unfold bsCellsAt; split
    · apply bsDiff_lt _ _ _ _ (hLAb x hx)
      unfold bsB; split
      · exact hLBb x hx
      · decide
    · exact hLAb x hx
  refine ⟨s', hrun, ⟨b', hm', by omega, _, _, hc', hCb, hn', bnTrim_norm _ _ hNA.1,
    le_trans (bnTrimLen_le _ _) hna, ?_⟩, hfr⟩
  rw [bnTrim_value, bnSub_value LA LB na nb hnbna (fun x hx => hLAb x (by omega))
    (fun x hx => hLBb x (by omega)) (by rw [hvA, hvB]; exact hle), hvA, hvB]

/-! #### The full doubling statement: loop, then append the carry -/

def dbAppend (pe : Expr) (cc : Nat) : Stmt :=
  .ite (.bin .ne (some ⟨32, false⟩) (.var cc) (.const (.int ⟨32, false⟩ 0)))
    (.seq (.ite (.bin .ge (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field pe 256)) (.const (.int ⟨32, true⟩ 64)))
        (.seq (.call none 60 [(.var 0)]) (.seq (.call none 62 [(.var 1), (.var 2)]) (.ret none))) .skip)
      (.seq (.store (.int ⟨32, false⟩) (.index (.field pe 0) (.load (.int ⟨32, true⟩) (.field pe 256)) 4) (.var cc))
        (.store (.int ⟨32, true⟩) (.field pe 256) (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field pe 256))) (.const (.int ⟨32, true⟩ 1))))))) .skip

def dbFinal (L : Nat → Nat) (c0 n : Nat) (x : Nat) : Nat :=
  if x = n ∧ dbCarry L c0 n ≠ 0 then dbCarry L c0 n else dbCells L c0 n x

def dbCount (L : Nat → Nat) (c0 n : Nat) : Nat := if dbCarry L c0 n ≠ 0 then n + 1 else n

theorem dbFinal_value (L : Nat → Nat) (c0 n : Nat) :
    bnValF (dbFinal L c0 n) (dbCount L c0 n) = 2 * bnValF L n + c0 := by
  have hv := dbCarry_value L c0 n
  have hcon : ∀ i, i < n → dbFinal L c0 n i = dbCells L c0 n i := by
    intro i hi; simp [dbFinal, show i ≠ n from by omega]
  unfold dbCount
  split
  · rename_i h
    simp only [bnValF]
    rw [bnValF_congr _ _ n hcon]
    have : dbFinal L c0 n n = dbCarry L c0 n := by simp [dbFinal, h]
    rw [this]; omega
  · rename_i h
    rw [bnValF_congr _ _ n hcon]
    have h0 : dbCarry L c0 n = 0 := by simpa using h
    rw [h0] at hv; simpa using hv

theorem dbFinal_norm (L : Nat → Nat) (c0 n : Nat) (hN : BnNorm L n) :
    BnNorm (dbFinal L c0 n) (dbCount L c0 n) := by
  obtain ⟨hn1, htop⟩ := hN
  unfold dbCount
  split
  · rename_i h
    exact ⟨by omega, Or.inr (by simp [dbFinal, h])⟩
  · rename_i h
    refine ⟨hn1, ?_⟩
    rcases htop with h1 | h1
    · exact Or.inl h1
    · right
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 ⊢
      have h0 : dbCarry L c0 (k + 1) = 0 := by simpa using h
      have hcell : dbFinal L c0 (k + 1) k = (2 * L k + dbCarry L c0 k) % 4294967296 := by
        simp [dbFinal, dbCells]
      rw [hcell]
      have hdiv : (2 * L k + dbCarry L c0 k) / 4294967296 = 0 := by simpa [dbCarry] using h0
      have hlt : 2 * L k + dbCarry L c0 k < 4294967296 := by
        by_contra hge
        have : 1 ≤ (2 * L k + dbCarry L c0 k) / 4294967296 :=
          (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        omega
      rw [Nat.mod_eq_of_lt hlt]; omega

theorem dbFinal_bound (L : Nat → Nat) (c0 n : Nat) (hc0 : c0 ≤ 1)
    (hL : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64) : ∀ x, x < 64 → dbFinal L c0 n x < bnB := by
  intro x hx
  have hc := dbCarry_le L c0 hc0 hL n hn
  unfold dbFinal dbCells
  split
  · show _ < 4294967296; omega
  · split
    · exact Nat.mod_lt _ (by decide)
    · exact hL x hx

theorem db_full (pe : Expr) (jj nv cc : Nat) (hjn : jj ≠ nv) (hjc : jj ≠ cc) (hnc : nv ≠ cc)
    (hj0 : jj ≠ 0) (hn0 : nv ≠ 0) (hc0' : cc ≠ 0) (hj1 : jj ≠ 1) (hn1 : nv ≠ 1) (hc1' : cc ≠ 1)
    (hj2 : jj ≠ 2) (hn2 : nv ≠ 2) (hc2' : cc ≠ 2)
    (s : State) (ab : Nat) (blk : Block) (V c0 : Nat)
    (hpe : PeOK pe ab jj nv cc) (hpeE : EvE Gen.prog s pe (.ptr ab 0)) (hro : s.ro = false)
    (hm : s.mem ab = some blk) (hrep : BnRep blk V) (hc0 : c0 ≤ 1)
    (lc : s.locals cc = some (.int ⟨32, false⟩ c0)) (hfit : 2 * V + c0 < bnB ^ 64) :
    ∃ s', ExS Gen.prog s (.seq (.seq (.set jj (.const (.int ⟨32, true⟩ 0))) (.loop (dbBody pe jj nv cc) (dbStep jj)))
        (dbAppend pe cc)) .normal s' ∧
      (∃ b', s'.mem ab = some b' ∧ BnRep b' (2 * V + c0)) ∧
      (∀ i, i ≠ jj → i ≠ nv → i ≠ cc → s'.locals i = s.locals i) ∧ s'.ro = false ∧
      EvE Gen.prog s' pe (.ptr ab 0) ∧ (∀ x, x ≠ ab → s'.mem x = s.mem x) := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn64, hv⟩ := hrep
  let s1 : State := { s with locals := s.locals.upd jj (.int ⟨32, true⟩ 0) }
  have hS1 : ExS Gen.prog s (.set jj (.const (.int ⟨32, true⟩ 0))) .normal s1 := ExS.set (EvE.const _)
  have hloc1 : ∀ i, i ≠ jj → i ≠ nv → i ≠ cc → s1.locals i = s.locals i := by
    intro i h1 _ _; simp [s1, Locals.upd, h1]
  have hinv : DbInv pe jj nv cc s.mem ab blk L c0 n s n s1 := by
    refine ⟨le_refl _, peOK_eval pe ab jj nv cc hpe s s1 hpeE hloc1, by simp [s1, Locals.upd], ?_, hro,
      hloc1, ⟨blk, hm, rfl, ?_, hcnt⟩, fun _ _ => rfl⟩
    · simp [s1, Locals.upd, Ne.symm hjc, dbCarry, lc]
    · intro x hx; simpa [dbCells] using hL x hx
  obtain ⟨sl, hl, hq⟩ := db_loop pe jj nv cc hjn hjc hnc s.mem ab blk L c0 n hpe hlen hn64 hc0 hLb s s1 hinv
  obtain ⟨_, hpeL, _, lcl, hrol, hlol, ⟨bl, hml, hll, hcl, hnl⟩, hfrl⟩ := hq
  simp only [Nat.sub_zero] at lcl hcl
  have hbl : 260 ≤ bl.length := by omega
  have hc := dbCarry_le L c0 hc0 hLb n hn64
  have hne := EvE.bin (p := Gen.prog) (EvE.var lcl) (EvE.const (.int ⟨32, false⟩ 0)) (ne_u32 (dbCarry L c0 n) 0)
  have hval := dbFinal_value L c0 n
  have hrepF : ∀ b', b'.length = blk.length → BnCells b' (dbFinal L c0 n) 64 → BnCount b' (dbCount L c0 n) →
      BnRep b' (2 * V + c0) := by
    intro b' hl' hc' hn'
    refine ⟨by omega, _, _, hc', dbFinal_bound L c0 n hc0 hLb hn64, hn', dbFinal_norm L c0 n hN, ?_, ?_⟩
    · unfold dbCount; split
      · rename_i h
        by_contra hgt
        have hn : n = 64 := by omega
        have := dbCarry_value L c0 n
        rw [hn] at this hv
        have : bnB ^ 64 ≤ dbCarry L c0 64 * bnB ^ 64 :=
          Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rw [← hn]; exact h))
        omega
      · omega
    · rw [hval, hv]
  by_cases hc0z : dbCarry L c0 n = 0
  · rw [show decide (dbCarry L c0 n ≠ 0) = false from by simpa using hc0z] at hne
    have hApp : ExS Gen.prog sl (dbAppend pe cc) .normal sl := by
      unfold dbAppend; exact ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip
    have hcF : BnCells bl (dbFinal L c0 n) 64 := by
      intro x hx; rw [hcl x hx]; simp [dbFinal, hc0z]
    have hnF : BnCount bl (dbCount L c0 n) := by simpa [dbCount, hc0z] using hnl
    exact ⟨sl, ExS.seq (ExS.seq hS1 hl) hApp, ⟨bl, hml, hrepF bl hll hcF hnF⟩,
      fun i a b c => (hlol i a b c), hrol, hpeL, hfrl⟩
  · rw [show decide (dbCarry L c0 n ≠ 0) = true from by simpa using hc0z] at hne
    have hn : n < 64 := by
      by_contra hge
      have hn' : n = 64 := by omega
      have := dbCarry_value L c0 n
      rw [hn'] at this hv
      have : bnB ^ 64 ≤ dbCarry L c0 64 * bnB ^ 64 :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rw [← hn']; exact hc0z))
      omega
    have hnE : EvE Gen.prog sl (.load (.int ⟨32, true⟩) (.field pe 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at sl pe ab 256 bl hpeL hml (by omega))
        (load_i32_at sl.mem ab 256 bl n hml (by omega) hnl (by omega))
    have hge := EvE.bin (p := Gen.prog) hnE (EvE.const (.int ⟨32, true⟩ 64)) (i32_ge_val n 64 (by omega) (by omega))
    rw [show decide (n ≥ 64) = false from by simpa using hn] at hge
    have hidx := bn_limb_index_p sl pe ab bl n _ hpeL hml hbl hn hnE
    have hst := store_int sl.mem ab (4 * n) bl hml ⟨32, false⟩ (dbCarry L c0 n) (by simp [IntTy.bytes]; omega)
    let b1 := splice bl (4 * n) (encodeLE 4 (dbCarry L c0 n))
    let t1 : State := { sl with mem := sl.mem.upd ab b1 }
    have hT1 : ExS Gen.prog sl (.store (.int ⟨32, false⟩) (.index (.field pe 0)
        (.load (.int ⟨32, true⟩) (.field pe 256)) 4) (.var cc)) .normal t1 :=
      ExS.store hidx (EvE.var lcl) hrol (by simpa [IntTy.bytes] using hst)
    have hb1l : 260 ≤ b1.length := by
      show 260 ≤ (splice bl (4 * n) (encodeLE 4 (dbCarry L c0 n))).length
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    have hm1 : t1.mem ab = some b1 := Mem.upd_same _ _ _
    have hn1 : BnCount b1 n := by
      show ((splice bl (4 * n) (encodeLE 4 (dbCarry L c0 n))).drop 256).take 4 = _
      rw [bnCount_write_limb bl n _ hn hbl]; exact hnl
    have hpe1 : EvE Gen.prog t1 pe (.ptr ab 0) := peOK_eval pe ab jj nv cc hpe sl t1 hpeL (fun _ _ _ _ => rfl)
    have hnE1 : EvE Gen.prog t1 (.load (.int ⟨32, true⟩) (.field pe 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at t1 pe ab 256 b1 hpe1 hm1 (by omega))
        (load_i32_at t1.mem ab 256 b1 n hm1 (by omega) hn1 (by omega))
    have hval1 : EvE Gen.prog t1 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field pe 256))) (.const (.int ⟨32, true⟩ 1))))
        (.int ⟨32, true⟩ (n + 1)) :=
      EvE.cast (EvE.bin (EvE.cast hnE1 (bnCast_i32_i32 n (by omega))) (EvE.const _)
        (i32_add1_val n (by omega))) (bnCast_i32_i32 (n + 1) (by omega))
    have hst2 := store_int t1.mem ab 256 b1 hm1 ⟨32, true⟩ (n + 1) (by simp [IntTy.bytes]; omega)
    let b2 := splice b1 256 (encodeLE 4 (n + 1))
    have hT2 : ExS Gen.prog t1 (.store (.int ⟨32, true⟩) (.field pe 256) (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field pe 256)))
          (.const (.int ⟨32, true⟩ 1))))) .normal { t1 with mem := t1.mem.upd ab b2 } :=
      ExS.store (fa_at t1 pe ab 256 b1 hpe1 hm1 (by omega)) hval1 hrol (by simpa [IntTy.bytes] using hst2)
    have hApp : ExS Gen.prog sl (dbAppend pe cc) .normal { t1 with mem := t1.mem.upd ab b2 } := by
      unfold dbAppend
      exact ExS.ite hne (bc := true) (truthy_boolVal true)
        (ExS.seq (ExS.ite hge (bc := false) (truthy_boolVal false) ExS.skip) (ExS.seq hT1 hT2))
    refine ⟨{ t1 with mem := t1.mem.upd ab b2 }, ExS.seq (ExS.seq hS1 hl) hApp,
      ⟨b2, Mem.upd_same _ _ _, hrepF b2 ?_ ?_ ?_⟩, fun i a b c => hlol i a b c, hrol,
      peOK_eval pe ab jj nv cc hpe sl _ hpeL (fun _ _ _ _ => rfl), ?_⟩
    · show (splice b1 256 (encodeLE 4 (n + 1))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
      show (splice bl (4 * n) (encodeLE 4 (dbCarry L c0 n))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hll
    · intro x hx
      show bnLimbBytes (splice b1 256 (encodeLE 4 (n + 1))) x = _
      rw [bnLimb_write_count b1 x _ hx hb1l]
      show bnLimbBytes (splice bl (4 * n) (encodeLE 4 (dbCarry L c0 n))) x = _
      by_cases hxn : x = n
      · subst hxn
        rw [bnLimb_write_same bl x _ (by omega)]
        simp [dbFinal, hc0z]
      · rw [bnLimb_write_other bl n x _ (by omega) hxn, hcl x hx]
        simp [dbFinal, hxn]
    · simpa [dbCount, hc0z] using bnCount_write_same b1 (n + 1) hb1l
    · intro x hx
      show (t1.mem.upd ab b2) x = _
      rw [Mem.upd_ne _ _ hx]
      show (sl.mem.upd ab b1) x = _
      rw [Mem.upd_ne _ _ hx]; exact hfrl x hx

end Obj.C.Proofs
