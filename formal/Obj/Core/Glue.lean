import Obj.Core.TessBatch
/-!
# Verified glue: parse records → tessellator inputs

`tobj_core_face_input` and `tobj_core_point_input_{f,d}` copy the parser's
record stream into the arrays `tobj_tess_faces_*` reads. Values are stated as
the loads read them (`field % 256^k`), so no well-formedness of the records is
needed.
-/
namespace Obj.Core
open Obj.C

/-- A record field read back from its encoding. -/
theorem encRec_field (r : Rec) (f : Nat × Nat × Nat) (hf : f ∈ r.fields) :
    ((encRec r).drop f.1).take f.2.1 = encodeLE f.2.1 (f.2.2 % 256 ^ f.2.1) := by
  rw [encodeLE_mod_pow]
  simp only [Rec.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [encRec, Rec.fields, List.drop_append, List.take_append, encodeLE_length,
      List.drop_of_length_le, List.take_of_length_le]

/-- A field of record `j` of a record array, as a cell. -/
theorem rec_cell (RB : Block) (j : Nat) (r : Rec) (hR : (RB.drop (112 * j)).take 112 = encRec r)
    (hl : 112 * j + 112 ≤ RB.length) (f : Nat × Nat × Nat) (hf : f ∈ r.fields) (hfk : f.1 + f.2.1 ≤ 112) :
    Cell RB (112 * j + f.1) f.2.1 (f.2.2 % 256 ^ f.2.1) := by
  refine ⟨by omega, ?_, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have h1 := encRec_field r f hf
  rw [← hR, List.drop_take, List.take_take, List.drop_drop] at h1
  rw [← h1]; congr 1
  all_goals omega

/-! ## `tobj_core_face_input` -/

/-- Progress of the face-input copy: counters and the byte writes made so far. -/
structure GS where
  ic : Nat
  jf : Nat
  cw : List (Nat × Block)
  aw : List (Nat × Block)
  pw : List (Nat × Block)

def gStep (g : GS) (r : Rec) : GS :=
  if r.kind % 2 ^ 32 = 4 then
    { g with ic := g.ic + 1,
             cw := g.cw ++ [((3 * g.ic + 0) * 4, encodeLE 4 (r.i0 % 2 ^ 32)),
                            ((3 * g.ic + 1) * 4, encodeLE 4 (r.i1 % 2 ^ 32)),
                            ((3 * g.ic + 2) * 4, encodeLE 4 (r.i2 % 2 ^ 32))] }
  else if r.kind % 2 ^ 32 = 5 then
    { g with jf := g.jf + 1,
             aw := g.aw ++ [(g.jf * 4, encodeLE 4 (r.code % 2 ^ 32))],
             pw := g.pw ++ [(g.jf, encodeLE 1 (if r.i0 % 2 ^ 32 ≠ 0 then 1 else 0))] }
  else g

def gInit : GS := ⟨0, 0, [], [], []⟩
def gRun (rs : List Rec) : GS := rs.foldl gStep gInit

theorem gRun_snoc (rs : List Rec) (r : Rec) : gRun (rs ++ [r]) = gStep (gRun rs) r := by
  simp [gRun, List.foldl_append]

theorem gStep_ic_le (g : GS) (r : Rec) : g.ic ≤ (gStep g r).ic := by
  unfold gStep; split
  · simp
  · split <;> simp
theorem gStep_jf_le (g : GS) (r : Rec) : g.jf ≤ (gStep g r).jf := by
  unfold gStep; split
  · simp
  · split <;> simp

theorem gRun_take_le (rs : List Rec) : ∀ k, k ≤ rs.length →
    (gRun (rs.take k)).ic ≤ (gRun rs).ic ∧ (gRun (rs.take k)).jf ≤ (gRun rs).jf := by
  intro k hk
  induction rs using List.reverseRecOn generalizing k with
  | nil => simp at hk; subst hk; simp
  | append_singleton rs r ih =>
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · rw [List.take_append_of_le_length (by omega), gRun_snoc]
      obtain ⟨a, b⟩ := ih k (by omega)
      exact ⟨a.trans (gStep_ic_le _ _), b.trans (gStep_jf_le _ _)⟩
    · rw [List.take_of_length_le (by simp)]; exact ⟨le_refl _, le_refl _⟩

theorem gRun_bounds (rs : List Rec) :
    (∀ w ∈ (gRun rs).cw, w.1 + w.2.length ≤ 12 * (gRun rs).ic) ∧
    (∀ w ∈ (gRun rs).aw, w.1 + w.2.length ≤ 4 * (gRun rs).jf) ∧
    (∀ w ∈ (gRun rs).pw, w.1 + w.2.length ≤ (gRun rs).jf) := by
  induction rs using List.reverseRecOn with
  | nil => simp [gRun, gInit]
  | append_singleton rs r ih =>
    obtain ⟨hc, ha, hp⟩ := ih
    rw [gRun_snoc]
    unfold gStep
    split
    · refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
        rcases hw with hw | rfl | rfl | rfl
        · have := hc w hw; simp only; omega
        all_goals simp [encodeLE_length]; omega
      · exact ha w hw
      · exact hp w hw
    · split
      · refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
        · exact hc w hw
        · simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · have := ha w hw; simp only; omega
          · simp [encodeLE_length]; omega
        · simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · have := hp w hw; simp only; omega
          · simp [encodeLE_length]
      · exact ⟨hc, ha, hp⟩

section
variable (m : Mem) (rb cb ab qb : Nat) (RB C A Q : Block) (rs : List Rec)

/-- Loop invariant of `tobj_core_face_input` after `k` records. -/
def FIInv (s : State) : Prop := ∃ k, k ≤ rs.length ∧
  s.locals 0 = some (.ptr rb 0) ∧ s.locals 1 = some (.int u64 rs.length) ∧
  s.locals 2 = some (.ptr cb 0) ∧ s.locals 3 = some (.ptr ab 0) ∧ s.locals 4 = some (.ptr qb 0) ∧
  s.locals 5 = some (.int u64 (gRun (rs.take k)).ic) ∧ s.locals 6 = some (.int u64 (gRun (rs.take k)).jf) ∧
  s.locals 7 = some (.int u64 k) ∧ s.ro = false ∧
  s.mem = ((m.upd cb (spliceB C (gRun (rs.take k)).cw)).upd ab (spliceB A (gRun (rs.take k)).aw)).upd qb
    (spliceB Q (gRun (rs.take k)).pw)

def FIPost (s : State) : Prop :=
  s.mem = ((m.upd cb (spliceB C (gRun rs).cw)).upd ab (spliceB A (gRun rs).aw)).upd qb (spliceB Q (gRun rs).pw)

def fiMeasure (n : Nat) (s : State) : Nat :=
  match s.locals 7 with
  | some (.int _ k) => n - k
  | _ => 0
end

theorem gStep_ic (g : GS) (r : Rec) : (gStep g r).ic ≤ g.ic + 1 ∧ (gStep g r).jf ≤ g.jf + 1 := by
  unfold gStep; split
  · simp
  · split <;> simp

theorem gRun_le_len (rs : List Rec) : (gRun rs).ic ≤ rs.length ∧ (gRun rs).jf ≤ rs.length := by
  induction rs using List.reverseRecOn with
  | nil => simp [gRun, gInit]
  | append_singleton rs r ih =>
    rw [gRun_snoc]; have := gStep_ic (gRun rs) r; simp only [List.length_append, List.length_singleton]; omega

/-- Reordering updates of distinct blocks. -/
theorem upd_reorder3 (m : Mem) (cb ab qb : Nat) (X Y Z W : Block) (hca : cb ≠ ab) (hcq : cb ≠ qb) :
    (((m.upd cb X).upd ab Y).upd qb Z).upd cb W = ((m.upd cb W).upd ab Y).upd qb Z := by
  funext b; simp only [Mem.upd]
  by_cases h1 : b = cb
  · subst h1; simp [hca, hcq]
  · simp [h1]

theorem ne_i32_zero (v : Nat) (hv : v < 2 ^ 32) :
    binInt .ne ⟨32, true⟩ (.int ⟨32, true⟩ v) (.int ⟨32, true⟩ 0) = .ok (boolVal (decide (v ≠ 0))) := by
  unfold binInt intOf IntTy.toInt
  simp only [IntTy.modulus]
  by_cases h0 : v = 0
  · subst h0; simp [boolVal]
  · by_cases h31 : 2 ^ 31 ≤ v
    · simp [h0, boolVal, h31]; omega
    · simp [h0, boolVal, h31]; omega

section
variable (m : Mem) (rb cb ab qb : Nat) (RB C A Q : Block) (rs : List Rec)

set_option maxHeartbeats 32000000 in
theorem fi_step (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hC : m cb = some C) (hA : m ab = some A) (hQ : m qb = some Q)
    (hCl : 12 * (gRun rs).ic ≤ C.length) (hAl : 4 * (gRun rs).jf ≤ A.length) (hQl : (gRun rs).jf ≤ Q.length)
    (hd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb) (hn : rs.length < 2 ^ 40)
    (s : State) (hs : FIInv m rb cb ab qb C A Q rs s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_face_input_loop0) = .ok (.brk, s')) ∧
        FIPost m cb ab qb C A Q rs s') ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_face_input_loop0) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep Gen.tobj_core_face_input_loop0) = .ok (.normal, s')) ∧
        FIInv m rb cb ab qb C A Q rs s' ∧ fiMeasure rs.length s' < fiMeasure rs.length s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_face_input_loop0) = .ok (.ret v, s')) ∧
        False) := by
  obtain ⟨k, hk, h0, h1, h2, h3, h4, h5, h6, h7, hro, hmem⟩ := hs
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnl64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  have hk64 : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  by_cases hkn : k < rs.length
  · 
    have hMR : s.mem rb = some RB := by
      rw [hmem, Mem.upd_ne _ _ hd.2.2, Mem.upd_ne _ _ hd.2.1, Mem.upd_ne _ _ hd.1, hR]
    have hkl : 112 * k + 112 ≤ RB.length := by
      have : 112 * (k + 1) ≤ 112 * rs.length := Nat.mul_le_mul_left _ (by omega)
      omega
    have pR : ptrAddN s.mem (.ptr rb 0) (k * 112) = .ok (.ptr rb (k * 112)) := by
      rw [ptrAddN_ptr _ rb 0 _ RB hMR (by omega)]; simp
    have pR0 : ptrAddN s.mem (.ptr rb (k * 112)) 0 = .ok (.ptr rb (k * 112)) := by
      rw [ptrAddN_ptr _ rb _ _ RB hMR (by omega)]; simp
    have cK := rec_cell RB k rs[k] (hrec k hkn) hkl (0, 4, rs[k].kind) (by simp [Rec.fields]) (by norm_num)
    have lK : load s.mem (.int ⟨32, false⟩) (.ptr rb (k * 112)) = .ok (.int ⟨32, false⟩ (rs[k].kind % 2 ^ 32)) := by
      have cK' : Cell RB (k * 112) 4 (rs[k].kind % 2 ^ 32) := by simpa [Nat.mul_comm] using cK
      exact load_int_cell s.mem rb _ _ ⟨32, false⟩ RB hMR cK'
    -- record field loads, on any memory that keeps the record block
    have lI : ∀ (M : Mem), M rb = some RB → ∀ j, j < 3 →
        load M (.int ⟨32, true⟩) (.ptr rb (k * 112 + 8 + 4 * j)) =
          .ok (.int ⟨32, true⟩ ((if j = 0 then rs[k].i0 else if j = 1 then rs[k].i1 else rs[k].i2) % 2 ^ 32)) := by
      intro M hM j hj
      have hf : (8 + 4 * j, 4, if j = 0 then rs[k].i0 else if j = 1 then rs[k].i1 else rs[k].i2) ∈ rs[k].fields := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp [Rec.fields]
      have c := rec_cell RB k rs[k] (hrec k hkn) hkl _ hf (by simp; omega)
      have c' : Cell RB (k * 112 + 8 + 4 * j) 4
          ((if j = 0 then rs[k].i0 else if j = 1 then rs[k].i1 else rs[k].i2) % 2 ^ 32) := by
        have e : 112 * k + (8 + 4 * j) = k * 112 + 8 + 4 * j := by ring
        simpa [e] using c
      exact load_int_cell M rb _ _ ⟨32, true⟩ RB hM c'
    have pI : ∀ (M : Mem), M rb = some RB → ∀ j : Nat, j < 3 →
        ptrAdd M (.ptr rb (k * 112 + 8)) ((j : Int) * 4) = .ok (.ptr rb (k * 112 + 8 + 4 * j)) := by
      intro M hM j hj
      rw [ptrAdd_ptr M rb _ _ RB hM (by omega) (by push_cast; omega)]
      congr 2; omega
    have pA : ∀ (M : Mem), M rb = some RB →
        ptrAdd M (.ptr rb (k * 112 + 8)) 0 = .ok (.ptr rb (k * 112 + 8)) ∧
        ptrAdd M (.ptr rb (k * 112 + 8)) 4 = .ok (.ptr rb (k * 112 + 12)) ∧
        ptrAdd M (.ptr rb (k * 112 + 8)) 8 = .ok (.ptr rb (k * 112 + 16)) := by
      intro M hM
      have h0 := pI M hM 0 (by omega); have h1 := pI M hM 1 (by omega); have h2 := pI M hM 2 (by omega)
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, mul_zero, add_zero] at h0 h1
      norm_num at h2
      exact ⟨h0, by simpa using h1, by simpa using h2⟩
    have lA : ∀ (M : Mem), M rb = some RB →
        load M (.int ⟨32, true⟩) (.ptr rb (k * 112 + 8)) = .ok (.int ⟨32, true⟩ (rs[k].i0 % 2 ^ 32)) ∧
        load M (.int ⟨32, true⟩) (.ptr rb (k * 112 + 12)) = .ok (.int ⟨32, true⟩ (rs[k].i1 % 2 ^ 32)) ∧
        load M (.int ⟨32, true⟩) (.ptr rb (k * 112 + 16)) = .ok (.int ⟨32, true⟩ (rs[k].i2 % 2 ^ 32)) := by
      intro M hM
      have h0 := lI M hM 0 (by omega); have h1 := lI M hM 1 (by omega); have h2 := lI M hM 2 (by omega)
      simp only [if_true, if_false, show (1:Nat) ≠ 0 by decide, show (2:Nat) ≠ 0 by decide,
        show (2:Nat) ≠ 1 by decide, mul_zero, add_zero] at h0 h1 h2
      exact ⟨h0, by simpa using h1, by simpa using h2⟩

    -- the output blocks now
    set g := gRun (rs.take k) with hg
    have hgb := gRun_bounds (rs.take k)
    have hle := gRun_take_le rs k hk
    have hlen := gRun_le_len rs
    have hnext : gRun (rs.take (k + 1)) = gStep g rs[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkn, Option.toList_some, gRun_snoc]
    have hle1 := gRun_take_le rs (k + 1) (by omega)
    rw [hnext] at hle1
    have hCcl : (spliceB C g.cw).length = C.length := spliceB_len C g.cw (fun w hw => by have := hgb.1 w hw; omega)
    have hMC : s.mem cb = some (spliceB C g.cw) := by
      rw [hmem, Mem.upd_ne _ _ hd2.2.1, Mem.upd_ne _ _ hd2.1, Mem.upd_same]
    by_cases hK4 : rs[k].kind % 4294967296 = 4
    · have hst : gStep g rs[k] = ⟨g.ic + 1, g.jf,
          g.cw ++ [((3 * g.ic + 0) * 4, encodeLE 4 (rs[k].i0 % 2 ^ 32)),
                   ((3 * g.ic + 1) * 4, encodeLE 4 (rs[k].i1 % 2 ^ 32)),
                   ((3 * g.ic + 2) * 4, encodeLE 4 (rs[k].i2 % 2 ^ 32))], g.aw, g.pw⟩ := by
        unfold gStep; rw [if_pos (by simpa using hK4)]
      rw [hst] at hle1
      simp only at hle1
      have hic3 : 3 * g.ic % 18446744073709551616 = 3 * g.ic := Nat.mod_eq_of_lt (by omega)
      have hic31 : (3 * g.ic + 1) % 18446744073709551616 = 3 * g.ic + 1 := Nat.mod_eq_of_lt (by omega)
      have hic32 : (3 * g.ic + 2) % 18446744073709551616 = 3 * g.ic + 2 := Nat.mod_eq_of_lt (by omega)
      have hic1 : (g.ic + 1) % 18446744073709551616 = g.ic + 1 := Nat.mod_eq_of_lt (by omega)
      have hk1 : (k + 1) % 18446744073709551616 = k + 1 := Nat.mod_eq_of_lt (by omega)
      have hB : 12 * (g.ic + 1) ≤ C.length := by omega
      obtain ⟨X1, hX1, hl1⟩ : ∃ X, X = splice (spliceB C g.cw) (3 * g.ic * 4) (encodeLE 4 (rs[k].i0 % 2 ^ 32)) ∧
          X.length = C.length := ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega), hCcl]⟩
      obtain ⟨X2, hX2, hl2⟩ : ∃ X, X = splice X1 ((3 * g.ic + 1) * 4) (encodeLE 4 (rs[k].i1 % 2 ^ 32)) ∧
          X.length = C.length := ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega), hl1]⟩
      obtain ⟨X3, hX3, hl3⟩ : ∃ X, X = splice X2 ((3 * g.ic + 2) * 4) (encodeLE 4 (rs[k].i2 % 2 ^ 32)) ∧
          X.length = C.length := ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega), hl2]⟩
      have pC0 : ptrAddN s.mem (.ptr cb 0) (3 * g.ic * 4) = .ok (.ptr cb (3 * g.ic * 4)) := by
        rw [ptrAddN_ptr _ cb 0 _ _ hMC (by omega)]; simp
      have sC0 : store s.mem (.int ⟨32, true⟩) (.ptr cb (3 * g.ic * 4)) (.int ⟨32, true⟩ (rs[k].i0 % 4294967296)) =
          .ok (s.mem.upd cb X1) := by
        rw [hX1]; exact store_int_cell _ cb _ _ ⟨32, true⟩ _ hMC (by simp [IntTy.bytes]; omega)
      have pC1 : ptrAddN (s.mem.upd cb X1) (.ptr cb 0) ((3 * g.ic + 1) * 4) = .ok (.ptr cb ((3 * g.ic + 1) * 4)) := by
        rw [ptrAddN_upd _ cb 0 _ X1 (by omega)]; simp
      have sC1 : store (s.mem.upd cb X1) (.int ⟨32, true⟩) (.ptr cb ((3 * g.ic + 1) * 4))
          (.int ⟨32, true⟩ (rs[k].i1 % 4294967296)) = .ok (s.mem.upd cb X2) := by
        rw [hX2]; exact store_int_upd _ cb _ ⟨32, true⟩ _ X1 (by simp; omega)
      have pC2 : ptrAddN (s.mem.upd cb X2) (.ptr cb 0) ((3 * g.ic + 2) * 4) = .ok (.ptr cb ((3 * g.ic + 2) * 4)) := by
        rw [ptrAddN_upd _ cb 0 _ X2 (by omega)]; simp
      have sC2 : store (s.mem.upd cb X2) (.int ⟨32, true⟩) (.ptr cb ((3 * g.ic + 2) * 4))
          (.int ⟨32, true⟩ (rs[k].i2 % 4294967296)) = .ok (s.mem.upd cb X3) := by
        rw [hX3]; exact store_int_upd _ cb _ ⟨32, true⟩ _ X2 (by simp; omega)
      have hMR1 : (s.mem.upd cb X1) rb = some RB := by rw [Mem.upd_ne _ _ hd.1, hMR]
      have hMR2 : (s.mem.upd cb X2) rb = some RB := by rw [Mem.upd_ne _ _ hd.1, hMR]
      refine ⟨60, ⟨((s.locals.upd 8 (.int ⟨32, false⟩ 4)).upd 5 (.int u64 (g.ic + 1))).upd 7 (.int u64 (k + 1)),
        s.mem.upd cb X3, false⟩, Or.inr (Or.inl ⟨⟨(s.locals.upd 8 (.int ⟨32, false⟩ 4)).upd 5 (.int u64 (g.ic + 1)),
        s.mem.upd cb X3, false⟩, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_face_input_loop0, h0, h1, h2, h3, h4, h5, h6, h7, hk64, hnl64, hkn, pR, pR0,
          lK, hK4, (pA s.mem hMR).1, (pA _ hMR1).2.1, (pA _ hMR2).2.2, (lA s.mem hMR).1, (lA _ hMR1).2.1,
          (lA _ hMR2).2.2, hic3, hic31, hic32, hic1, pC0, sC0, pC1, sC1, pC2, sC2]
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
        mc_simp [loopStep, Gen.tobj_core_face_input_loop0, h7, hk1]
      · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], by mc_simp [h3], by mc_simp [h4],
          ?_, ?_, by mc_simp, rfl, ?_⟩
        · rw [hnext, hst]; mc_simp
        · rw [hnext, hst]; mc_simp [h6]
        · show s.mem.upd cb X3 = _
          rw [hnext, hst, hmem, upd_reorder3 m cb ab qb _ _ _ X3 hd2.1 hd2.2.1]
          congr 2
          simp only
          rw [spliceB_append, hX3, hX2, hX1]; simp [spliceB]
      · mc_simp [fiMeasure, h7]; omega
    · by_cases hK5 : rs[k].kind % 4294967296 = 5
      · have pR4 : ptrAddN s.mem (.ptr rb (k * 112)) 4 = .ok (.ptr rb (k * 112 + 4)) := by
          rw [ptrAddN_ptr _ rb _ _ RB hMR (by omega)]
        have cC := rec_cell RB k rs[k] (hrec k hkn) hkl (4, 4, rs[k].code) (by simp [Rec.fields]) (by norm_num)
        have lC : load s.mem (.int ⟨32, false⟩) (.ptr rb (k * 112 + 4)) = .ok (.int ⟨32, false⟩ (rs[k].code % 2 ^ 32)) := by
          have cC' : Cell RB (k * 112 + 4) 4 (rs[k].code % 2 ^ 32) := by simpa [Nat.mul_comm] using cC
          exact load_int_cell s.mem rb _ _ ⟨32, false⟩ RB hMR cC'
        have hAcl : (spliceB A g.aw).length = A.length := spliceB_len A g.aw (fun w hw => by have := hgb.2.1 w hw; omega)
        have hQcl : (spliceB Q g.pw).length = Q.length := spliceB_len Q g.pw (fun w hw => by have := hgb.2.2 w hw; omega)
        have hst : gStep g rs[k] = ⟨g.ic, g.jf + 1, g.cw, g.aw ++ [(g.jf * 4, encodeLE 4 (rs[k].code % 2 ^ 32))],
            g.pw ++ [(g.jf, encodeLE 1 (if rs[k].i0 % 2 ^ 32 ≠ 0 then 1 else 0))]⟩ := by
          unfold gStep; rw [if_neg (by simpa using hK4), if_pos (by simpa using hK5)]
        rw [hst] at hle1; simp only at hle1
        have hMA : s.mem ab = some (spliceB A g.aw) := by rw [hmem, Mem.upd_ne _ _ hd2.2.2, Mem.upd_same]
        have hMQ : s.mem qb = some (spliceB Q g.pw) := by rw [hmem, Mem.upd_same]
        obtain ⟨Y1, hY1, hlY⟩ : ∃ Y, Y = splice (spliceB A g.aw) (g.jf * 4) (encodeLE 4 (rs[k].code % 2 ^ 32)) ∧
            Y.length = A.length := ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega), hAcl]⟩
        have pA0 : ptrAddN s.mem (.ptr ab 0) (g.jf * 4) = .ok (.ptr ab (g.jf * 4)) := by
          rw [ptrAddN_ptr _ ab 0 _ _ hMA (by omega)]; simp
        have sA0 : store s.mem (.int ⟨32, false⟩) (.ptr ab (g.jf * 4)) (.int ⟨32, false⟩ (rs[k].code % 4294967296)) =
            .ok (s.mem.upd ab Y1) := by
          rw [hY1]; exact store_int_cell _ ab _ _ ⟨32, false⟩ _ hMA (by simp [IntTy.bytes]; omega)
        have hM1R : (s.mem.upd ab Y1) rb = some RB := by rw [Mem.upd_ne _ _ hd.2.1, hMR]
        have hM1Q : (s.mem.upd ab Y1) qb = some (spliceB Q g.pw) := by rw [Mem.upd_ne _ _ (Ne.symm hd2.2.2), hMQ]
        have pQ0 : ptrAddN (s.mem.upd ab Y1) (.ptr qb 0) g.jf = .ok (.ptr qb g.jf) := by
          rw [ptrAddN_ptr _ qb 0 _ _ hM1Q (by omega)]; simp
        have pR' : ptrAddN (s.mem.upd ab Y1) (.ptr rb 0) (k * 112) = .ok (.ptr rb (k * 112)) := by
          rw [ptrAddN_ptr _ rb 0 _ RB hM1R (by omega)]; simp
        have pR8 : ptrAddN (s.mem.upd ab Y1) (.ptr rb (k * 112)) 8 = .ok (.ptr rb (k * 112 + 8)) := by
          rw [ptrAddN_ptr _ rb _ _ RB hM1R (by omega)]
        have hne := ne_i32_zero (rs[k].i0 % 4294967296) (Nat.mod_lt _ (by decide))
        have hjf1 : (g.jf + 1) % 18446744073709551616 = g.jf + 1 := Nat.mod_eq_of_lt (by omega)
        have hk1 : (k + 1) % 18446744073709551616 = k + 1 := Nat.mod_eq_of_lt (by omega)
        generalize hw : (if rs[k].i0 % 2 ^ 32 ≠ 0 then 1 else 0) = w at hst
        have hw1 : w < 256 := by rw [← hw]; split <;> omega
        obtain ⟨Z1, hZ1, hlZ⟩ : ∃ Z, Z = splice (spliceB Q g.pw) g.jf (encodeLE 1 w) ∧ Z.length = Q.length :=
          ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega), hQcl]⟩
        have sQ0 : store (s.mem.upd ab Y1) (.int ⟨8, false⟩) (.ptr qb g.jf) (.int ⟨8, false⟩ w) =
            .ok ((s.mem.upd ab Y1).upd qb Z1) := by
          rw [hZ1]; exact store_int_cell _ qb _ _ ⟨8, false⟩ _ hM1Q (by simp [IntTy.bytes]; omega)
        have hcase : (if rs[k].i0 % 4294967296 ≠ 0 then 1 else 0) = w := by rw [← hw]; rfl
        refine ⟨60, ⟨((s.locals.upd 8 (.int ⟨32, false⟩ 5)).upd 6 (.int u64 (g.jf + 1))).upd 7 (.int u64 (k + 1)),
          (s.mem.upd ab Y1).upd qb Z1, false⟩, Or.inr (Or.inl ⟨⟨(s.locals.upd 8 (.int ⟨32, false⟩ 5)).upd 6
          (.int u64 (g.jf + 1)), (s.mem.upd ab Y1).upd qb Z1, false⟩, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
          rw [hs0]
          by_cases hz : rs[k].i0 % 4294967296 = 0
          · have hw0 : w = 0 := by rw [← hcase, if_neg (by simpa using hz)]
            subst hw0
            mc_simp [loopBody, Gen.tobj_core_face_input_loop0, h0, h1, h2, h3, h4, h5, h6, h7, hk64, hnl64, hkn, pR, pR0,
              lK, hK4, hK5, pR4, lC, pA0, sA0, pQ0, pR', pR8, (pA _ hM1R).1, (lA _ hM1R).1, hne, hz, sQ0, hjf1]
          · have hw0 : w = 1 := by rw [← hcase, if_pos hz]
            subst hw0
            mc_simp [loopBody, Gen.tobj_core_face_input_loop0, h0, h1, h2, h3, h4, h5, h6, h7, hk64, hnl64, hkn, pR, pR0,
              lK, hK4, hK5, pR4, lC, pA0, sA0, pQ0, pR', pR8, (pA _ hM1R).1, (lA _ hM1R).1, hne, hz, sQ0, hjf1]
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
          mc_simp [loopStep, Gen.tobj_core_face_input_loop0, h7, hk1]
        · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], by mc_simp [h3], by mc_simp [h4],
            ?_, ?_, by mc_simp, rfl, ?_⟩
          · rw [hnext, hst]; mc_simp [h5]
          · rw [hnext, hst]; mc_simp
          · show (s.mem.upd ab Y1).upd qb Z1 = _
            rw [hnext, hst, hmem]
            funext b; simp only [Mem.upd]
            by_cases e1 : b = qb
            · subst e1; simp [hZ1, spliceB_append, spliceB]
            · by_cases e2 : b = ab
              · subst e2; simp [e1, hY1, spliceB_append, spliceB]
              · simp [e1, e2]
        · mc_simp [fiMeasure, h7]; omega
      · have hst : gStep g rs[k] = g := by
          unfold gStep; rw [if_neg (by simpa using hK4), if_neg (by simpa using hK5)]
        have hk1 : (k + 1) % 18446744073709551616 = k + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨40, ⟨(s.locals.upd 8 (.int ⟨32, false⟩ (rs[k].kind % 4294967296))).upd 7 (.int u64 (k + 1)),
          s.mem, false⟩, Or.inr (Or.inl ⟨⟨s.locals.upd 8 (.int ⟨32, false⟩ (rs[k].kind % 4294967296)), s.mem, false⟩,
          fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
          rw [hs0]
          mc_simp [loopBody, Gen.tobj_core_face_input_loop0, h1, h7, hk64, hnl64, hkn, pR, pR0, lK, hK4, hK5, h0]
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
          mc_simp [loopStep, Gen.tobj_core_face_input_loop0, h7, hk1]
        · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], by mc_simp [h3], by mc_simp [h4],
            ?_, ?_, by mc_simp, rfl, ?_⟩
          · rw [hnext, hst]; mc_simp [h5]
          · rw [hnext, hst]; mc_simp [h6]
          · show s.mem = _; rw [hnext, hst, hmem]
        · mc_simp [fiMeasure, h7]; omega
  · have hke : k = rs.length := by omega
    subst hke
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ i, f = i + 20 := ⟨f - 20, by omega⟩
      rw [hs0]
      mc_simp [loopBody, Gen.tobj_core_face_input_loop0, h1, h7, hnl64]
    · show s.mem = _
      rw [hmem, List.take_length]
end

section
variable (m : Mem) (rb cb ab qb : Nat) (RB C A Q : Block) (rs : List Rec)

set_option maxHeartbeats 16000000 in
/-- **`tobj_core_face_input`**: the corner / arity / posok arrays receive exactly the writes of
`gRun rs` (the record stream's face corners and faces, in order). -/
theorem face_input_run (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hC : m cb = some C) (hA : m ab = some A) (hQ : m qb = some Q)
    (hCl : 12 * (gRun rs).ic ≤ C.length) (hAl : 4 * (gRun rs).jf ≤ A.length) (hQl : (gRun rs).jf ≤ Q.length)
    (hd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb) (hn : rs.length < 2 ^ 40) :
    ∃ K s', (∀ j, K ≤ j → execStmt Gen.prog j
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0], m, false⟩
        Gen.tobj_core_face_input.body = .ok (.normal, s')) ∧
      s'.mem = ((m.upd cb (spliceB C (gRun rs).cw)).upd ab (spliceB A (gRun rs).aw)).upd qb
        (spliceB Q (gRun rs).pw) := by
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4] [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0,
      .ptr qb 0] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : FIInv m rb cb ab qb C A Q rs
      ⟨((L0.upd 5 (.int u64 0)).upd 6 (.int u64 0)).upd 7 (.int u64 0), m, false⟩ := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    all_goals try (subst hL0; mc_simp [gRun, gInit])
    show m = _
    simp only [List.take_zero, gRun, List.foldl_nil, gInit, spliceB]
    funext b; simp only [Mem.upd]
    by_cases e1 : b = qb
    · subst e1; simp [hQ]
    · by_cases e2 : b = ab
      · subst e2; simp [e1, hA]
      · by_cases e3 : b = cb
        · subst e3; simp [e1, e2, hC]
        · simp [e1, e2, e3]
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody Gen.tobj_core_face_input_loop0)
    (step := loopStep Gen.tobj_core_face_input_loop0) _ (FIPost m cb ab qb C A Q rs) (fun _ _ => False)
    (fiMeasure rs.length)
    (fun s hs => fi_step m rb cb ab qb RB C A Q rs hR hRl hrec hC hA hQ hCl hAl hQl hd hd2 hn s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n
      ⟨((L0.upd 5 (.int u64 0)).upd 6 (.int u64 0)).upd 7 (.int u64 0), m, false⟩
      Gen.tobj_core_face_input_loop0 = .ok (o, s') := hl
  rcases hres with ⟨rfl, hpost⟩ | ⟨v, -, hF⟩
  · refine ⟨K + 10, s', fun j hj => ?_, hpost⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 10 := ⟨j - (K + 10), by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_face_input, hl']
  · exact hF.elim
end

/-! ## `tobj_core_point_input_{f,d}` -/

theorem store_f32_cell (m : Mem) (b o v : Nat) (blk : Block) (hm : m b = some blk) (h : o + 4 ≤ blk.length) :
    store m .f32 (.ptr b o) (.f64 v) = .ok (m.upd b (splice blk o (encodeLE 4 (F32.ofF64 v)))) := by
  unfold store
  exact writeBytes_eq m b o blk hm _ (by simp; omega)

/-- Point-copy progress: points written and the byte writes, for element width `W` and cell encoding `enc`. -/
def pStep (W : Nat) (enc : Nat → Block) (g : Nat × List (Nat × Block)) (r : Rec) : Nat × List (Nat × Block) :=
  if r.kind % 2 ^ 32 = 1 then
    (g.1 + 1, g.2 ++ [((3 * g.1 + 0) * W, enc (r.d0 % 2 ^ 64)), ((3 * g.1 + 1) * W, enc (r.d1 % 2 ^ 64)),
      ((3 * g.1 + 2) * W, enc (r.d2 % 2 ^ 64))])
  else g

def pRun (W : Nat) (enc : Nat → Block) (rs : List Rec) : Nat × List (Nat × Block) := rs.foldl (pStep W enc) (0, [])

/-- f32 cells: the narrowed double. -/
def encF (v : Nat) : Block := encodeLE 4 (F32.ofF64 v)
def encD (v : Nat) : Block := encodeLE 8 v

theorem pRun_snoc (W : Nat) (enc : Nat → Block) (rs : List Rec) (r : Rec) :
    pRun W enc (rs ++ [r]) = pStep W enc (pRun W enc rs) r := by simp [pRun, List.foldl_append]

theorem pRun_bounds (W : Nat) (enc : Nat → Block) (henc : ∀ v, (enc v).length = W) (rs : List Rec) :
    (∀ w ∈ (pRun W enc rs).2, w.1 + w.2.length ≤ 3 * W * (pRun W enc rs).1) ∧ (pRun W enc rs).1 ≤ rs.length := by
  induction rs using List.reverseRecOn with
  | nil => simp [pRun]
  | append_singleton rs r ih =>
    obtain ⟨hb, hl⟩ := ih
    rw [pRun_snoc]; unfold pStep
    split
    · refine ⟨fun w hw => ?_, by simp; omega⟩
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hw
      rcases hw with hw | rfl | rfl | rfl
      · have := hb w hw; simp only; nlinarith
      all_goals simp only [henc]; nlinarith
    · exact ⟨hb, by simp; omega⟩

theorem pRun_take_le (W : Nat) (enc : Nat → Block) (rs : List Rec) (k : Nat) (hk : k ≤ rs.length) :
    (pRun W enc (rs.take k)).1 ≤ (pRun W enc rs).1 := by
  induction rs using List.reverseRecOn generalizing k with
  | nil => simp at hk; subst hk; simp
  | append_singleton rs r ih =>
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · rw [List.take_append_of_le_length (by omega), pRun_snoc]
      refine (ih k (by omega)).trans ?_
      unfold pStep; split <;> simp
    · rw [List.take_of_length_le (by simp)]

section
variable (m : Mem) (rb pb : Nat) (RB P : Block) (rs : List Rec)

def PIInv_f (s : State) : Prop := ∃ k, k ≤ rs.length ∧
  s.locals 0 = some (.ptr rb 0) ∧ s.locals 1 = some (.int u64 rs.length) ∧ s.locals 2 = some (.ptr pb 0) ∧
  s.locals 3 = some (.int u64 (pRun 4 encF (rs.take k)).1) ∧ s.locals 4 = some (.int u64 k) ∧ s.ro = false ∧
  s.mem = m.upd pb (spliceB P (pRun 4 encF (rs.take k)).2)

def piMeasure (n : Nat) (s : State) : Nat :=
  match s.locals 4 with
  | some (.int _ k) => n - k
  | _ => 0

set_option maxHeartbeats 32000000 in
theorem pi_step_f (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hP : m pb = some P) (hPl : 3 * 4 * (pRun 4 encF rs).1 ≤ P.length)
    (hd : rb ≠ pb) (hn : rs.length < 2 ^ 40)
    (s : State) (hs : PIInv_f m rb pb P rs s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_point_input_f_loop0) = .ok (.brk, s')) ∧
        s'.mem = m.upd pb (spliceB P (pRun 4 encF rs).2)) ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_point_input_f_loop0) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep Gen.tobj_core_point_input_f_loop0) = .ok (.normal, s')) ∧
        PIInv_f m rb pb P rs s' ∧ piMeasure rs.length s' < piMeasure rs.length s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_point_input_f_loop0) = .ok (.ret v, s')) ∧
        False) := by
  obtain ⟨k, hk, h0, h1, h2, h3, h4, hro, hmem⟩ := hs
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnl64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  have hk64 : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  have henc : ∀ v, (encF v).length = 4 := fun v => by simp [encF, encodeLE_length]
  by_cases hkn : k < rs.length
  · have hMR : s.mem rb = some RB := by rw [hmem, Mem.upd_ne _ _ hd, hR]
    have hkl : 112 * k + 112 ≤ RB.length := by
      have : 112 * (k + 1) ≤ 112 * rs.length := Nat.mul_le_mul_left _ (by omega)
      omega
    have pR : ∀ M : Mem, M rb = some RB → ptrAddN M (.ptr rb 0) (k * 112) = .ok (.ptr rb (k * 112)) := by
      intro M hM; rw [ptrAddN_ptr _ rb 0 _ RB hM (by omega)]; simp
    have pR0 : ∀ M : Mem, M rb = some RB → ptrAddN M (.ptr rb (k * 112)) 0 = .ok (.ptr rb (k * 112)) := by
      intro M hM; rw [ptrAddN_ptr _ rb _ _ RB hM (by omega)]; simp
    have pR48 : ∀ M : Mem, M rb = some RB → ptrAddN M (.ptr rb (k * 112)) 48 = .ok (.ptr rb (k * 112 + 48)) := by
      intro M hM; rw [ptrAddN_ptr _ rb _ _ RB hM (by omega)]
    have cK := rec_cell RB k rs[k] (hrec k hkn) hkl (0, 4, rs[k].kind) (by simp [Rec.fields]) (by norm_num)
    have lK : load s.mem (.int ⟨32, false⟩) (.ptr rb (k * 112)) = .ok (.int ⟨32, false⟩ (rs[k].kind % 2 ^ 32)) := by
      have cK' : Cell RB (k * 112) 4 (rs[k].kind % 2 ^ 32) := by simpa [Nat.mul_comm] using cK
      exact load_int_cell s.mem rb _ _ ⟨32, false⟩ RB hMR cK'
    have pD : ∀ M : Mem, M rb = some RB →
        ptrAdd M (.ptr rb (k * 112 + 48)) 0 = .ok (.ptr rb (k * 112 + 48)) ∧
        ptrAdd M (.ptr rb (k * 112 + 48)) 8 = .ok (.ptr rb (k * 112 + 56)) ∧
        ptrAdd M (.ptr rb (k * 112 + 48)) 16 = .ok (.ptr rb (k * 112 + 64)) := by
      intro M hM
      refine ⟨?_, ?_, ?_⟩ <;> (rw [ptrAdd_ptr M rb _ _ RB hM (by omega) (by push_cast; omega)]; congr 2)
    have lD : ∀ M : Mem, M rb = some RB →
        load M .f64 (.ptr rb (k * 112 + 48)) = .ok (.f64 (rs[k].d0 % 18446744073709551616)) ∧
        load M .f64 (.ptr rb (k * 112 + 56)) = .ok (.f64 (rs[k].d1 % 18446744073709551616)) ∧
        load M .f64 (.ptr rb (k * 112 + 64)) = .ok (.f64 (rs[k].d2 % 18446744073709551616)) := by
      intro M hM
      have c0 := rec_cell RB k rs[k] (hrec k hkn) hkl (48, 8, rs[k].d0) (by simp [Rec.fields]) (by norm_num)
      have c1 := rec_cell RB k rs[k] (hrec k hkn) hkl (56, 8, rs[k].d1) (by simp [Rec.fields]) (by norm_num)
      have c2 := rec_cell RB k rs[k] (hrec k hkn) hkl (64, 8, rs[k].d2) (by simp [Rec.fields]) (by norm_num)
      refine ⟨load_f64_cell M rb _ _ RB hM (by simpa [Nat.mul_comm] using c0),
        load_f64_cell M rb _ _ RB hM (by simpa [Nat.mul_comm] using c1),
        load_f64_cell M rb _ _ RB hM (by simpa [Nat.mul_comm] using c2)⟩
    set g := pRun 4 encF (rs.take k) with hg
    have hgb := pRun_bounds 4 encF henc (rs.take k)
    rw [← hg] at hgb
    have hnext : pRun 4 encF (rs.take (k + 1)) = pStep 4 encF g rs[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkn, Option.toList_some, pRun_snoc]
    have hle1 := pRun_take_le 4 encF rs (k + 1) (by omega)
    rw [hnext] at hle1
    have hlen := (pRun_bounds 4 encF henc rs).2
    have hgle : g.1 ≤ (pRun 4 encF rs).1 := pRun_take_le 4 encF rs k hk
    have hPcl : (spliceB P g.2).length = P.length := spliceB_len P g.2 (fun w hw => by
      have h1 := hgb.1 w hw; omega)
    have hMP : s.mem pb = some (spliceB P g.2) := by rw [hmem, Mem.upd_same]
    have hk1 : (k + 1) % 18446744073709551616 = k + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hK1 : rs[k].kind % 4294967296 = 1
    · have hst : pStep 4 encF g rs[k] = (g.1 + 1, g.2 ++ [((3 * g.1 + 0) * 4, encF (rs[k].d0 % 2 ^ 64)),
          ((3 * g.1 + 1) * 4, encF (rs[k].d1 % 2 ^ 64)), ((3 * g.1 + 2) * 4, encF (rs[k].d2 % 2 ^ 64))]) := by
        unfold pStep; rw [if_pos (by simpa using hK1)]
      rw [hst] at hle1; simp only at hle1
      have hg1 : g.1 ≤ k := (pRun_bounds 4 encF henc (rs.take k)).2.trans (by simp)
      have hB : 3 * 4 * (g.1 + 1) ≤ P.length := by
        have : 3 * 4 * (g.1 + 1) ≤ 3 * 4 * (pRun 4 encF rs).1 := Nat.mul_le_mul_left _ hle1
        omega
      have hi3 : 3 * g.1 % 18446744073709551616 = 3 * g.1 := Nat.mod_eq_of_lt (by omega)
      have hi31 : (3 * g.1 + 1) % 18446744073709551616 = 3 * g.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hi32 : (3 * g.1 + 2) % 18446744073709551616 = 3 * g.1 + 2 := Nat.mod_eq_of_lt (by omega)
      have hiv1 : (g.1 + 1) % 18446744073709551616 = g.1 + 1 := Nat.mod_eq_of_lt (by omega)
      obtain ⟨X1, hX1, hl1⟩ : ∃ X, X = splice (spliceB P g.2) (3 * g.1 * 4) (encF (rs[k].d0 % 2 ^ 64)) ∧
          X.length = P.length := ⟨_, rfl, by rw [splice_length _ _ _ (by rw [henc, hPcl]; omega), hPcl]⟩
      obtain ⟨X2, hX2, hl2⟩ : ∃ X, X = splice X1 ((3 * g.1 + 1) * 4) (encF (rs[k].d1 % 2 ^ 64)) ∧
          X.length = P.length := ⟨_, rfl, by rw [splice_length _ _ _ (by rw [henc, hl1]; nlinarith), hl1]⟩
      obtain ⟨X3, hX3, hl3⟩ : ∃ X, X = splice X2 ((3 * g.1 + 2) * 4) (encF (rs[k].d2 % 2 ^ 64)) ∧
          X.length = P.length := ⟨_, rfl, by rw [splice_length _ _ _ (by rw [henc, hl2]; nlinarith), hl2]⟩
      have p0 : ptrAddN s.mem (.ptr pb 0) (3 * g.1 * 4) = .ok (.ptr pb (3 * g.1 * 4)) := by
        rw [ptrAddN_ptr _ pb 0 _ _ hMP (by nlinarith)]; simp
      have s0 : store s.mem .f32 (.ptr pb (3 * g.1 * 4)) (.f64 (rs[k].d0 % 18446744073709551616)) = .ok (s.mem.upd pb X1) := by
        rw [hX1]; exact store_f32_cell _ pb _ _ _ hMP (by nlinarith)
      have hM1 : (s.mem.upd pb X1) pb = some X1 := Mem.upd_same _ _ _
      have p1 : ptrAddN (s.mem.upd pb X1) (.ptr pb 0) ((3 * g.1 + 1) * 4) = .ok (.ptr pb ((3 * g.1 + 1) * 4)) := by
        rw [ptrAddN_ptr _ pb 0 _ _ hM1 (by nlinarith)]; simp
      have s1 : store (s.mem.upd pb X1) .f32 (.ptr pb ((3 * g.1 + 1) * 4)) (.f64 (rs[k].d1 % 18446744073709551616)) =
          .ok (s.mem.upd pb X2) := by
        rw [hX2, store_f32_cell _ pb _ _ _ hM1 (by nlinarith)]; rw [Mem.upd_upd]; rfl
      have hM2 : (s.mem.upd pb X2) pb = some X2 := Mem.upd_same _ _ _
      have p2 : ptrAddN (s.mem.upd pb X2) (.ptr pb 0) ((3 * g.1 + 2) * 4) = .ok (.ptr pb ((3 * g.1 + 2) * 4)) := by
        rw [ptrAddN_ptr _ pb 0 _ _ hM2 (by nlinarith)]; simp
      have s2 : store (s.mem.upd pb X2) .f32 (.ptr pb ((3 * g.1 + 2) * 4)) (.f64 (rs[k].d2 % 18446744073709551616)) =
          .ok (s.mem.upd pb X3) := by
        rw [hX3, store_f32_cell _ pb _ _ _ hM2 (by nlinarith)]; rw [Mem.upd_upd]; rfl
      have hMR1 : (s.mem.upd pb X1) rb = some RB := by rw [Mem.upd_ne _ _ hd, hMR]
      have hMR2 : (s.mem.upd pb X2) rb = some RB := by rw [Mem.upd_ne _ _ hd, hMR]
      refine ⟨60, ⟨((s.locals.upd 3 (.int u64 (g.1 + 1))).upd 4 (.int u64 (k + 1))), s.mem.upd pb X3, false⟩,
        Or.inr (Or.inl ⟨⟨s.locals.upd 3 (.int u64 (g.1 + 1)), s.mem.upd pb X3, false⟩, fun f hf => ?_,
        fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_point_input_f_loop0, h0, h1, h2, h3, h4, hk64, hnl64, hkn, pR s.mem hMR,
          pR0 s.mem hMR, lK, hK1, pR48 s.mem hMR, (pD s.mem hMR).1, (lD s.mem hMR).1, hi3, p0, s0,
          pR _ hMR1, pR0 _ hMR1, pR48 _ hMR1, (pD _ hMR1).2.1, (lD _ hMR1).2.1, hi31, p1, s1,
          pR _ hMR2, pR0 _ hMR2, pR48 _ hMR2, (pD _ hMR2).2.2, (lD _ hMR2).2.2, hi32, p2, s2, hiv1]
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
        mc_simp [loopStep, Gen.tobj_core_point_input_f_loop0, h4, hk1]
      · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], ?_, by mc_simp, rfl, ?_⟩
        · rw [hnext, hst]; mc_simp
        · show s.mem.upd pb X3 = _
          rw [hnext, hst, hmem, Mem.upd_upd, spliceB_append, hX3, hX2, hX1]; simp [spliceB]
      · mc_simp [piMeasure, h4]; omega
    · have hst : pStep 4 encF g rs[k] = g := by unfold pStep; rw [if_neg (by simpa using hK1)]
      refine ⟨40, ⟨s.locals.upd 4 (.int u64 (k + 1)), s.mem, false⟩, Or.inr (Or.inl ⟨⟨s.locals, s.mem, false⟩,
        fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_point_input_f_loop0, h0, h1, h4, hk64, hnl64, hkn, pR s.mem hMR,
          pR0 s.mem hMR, lK, hK1]
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
        mc_simp [loopStep, Gen.tobj_core_point_input_f_loop0, h4, hk1]
      · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], ?_, by mc_simp, rfl, ?_⟩
        · rw [hnext, hst]; mc_simp [h3]
        · show s.mem = _; rw [hnext, hst, hmem]
      · mc_simp [piMeasure, h4]; omega
  · have hke : k = rs.length := by omega
    subst hke
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ i, f = i + 20 := ⟨f - 20, by omega⟩
      rw [hs0]
      mc_simp [loopBody, Gen.tobj_core_point_input_f_loop0, h1, h4, hnl64]
    · rw [hmem, List.take_of_length_le (le_refl _)]

set_option maxHeartbeats 16000000 in
/-- **`tobj_core_point_input_f`**: the point array receives the first three coordinates of every
`v` record, in order (narrowed to binary32). -/
theorem point_input_run_f (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hP : m pb = some P) (hPl : 3 * 4 * (pRun 4 encF rs).1 ≤ P.length)
    (hd : rb ≠ pb) (hn : rs.length < 2 ^ 40) :
    ∃ K s', (∀ j, K ≤ j → execStmt Gen.prog j
      ⟨frameLocals [0, 1, 2] [.ptr rb 0, .int u64 rs.length, .ptr pb 0], m, false⟩
        Gen.tobj_core_point_input_f.body = .ok (.normal, s')) ∧
      s'.mem = m.upd pb (spliceB P (pRun 4 encF rs).2) := by
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr rb 0, .int u64 rs.length, .ptr pb 0] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : PIInv_f m rb pb P rs ⟨(L0.upd 3 (.int u64 0)).upd 4 (.int u64 0), m, false⟩ := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    all_goals try (subst hL0; mc_simp [pRun])
    show m = _
    simp only [List.take_zero, pRun, List.foldl_nil, spliceB]
    funext x; by_cases hx : x = pb
    · subst hx; simp [hP]
    · simp [Mem.upd, hx]
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody Gen.tobj_core_point_input_f_loop0)
    (step := loopStep Gen.tobj_core_point_input_f_loop0) _ (fun s' => s'.mem = m.upd pb (spliceB P (pRun 4 encF rs).2))
    (fun _ _ => False) (piMeasure rs.length)
    (fun s hs => pi_step_f m rb pb RB P rs hR hRl hrec hP hPl hd hn s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n ⟨(L0.upd 3 (.int u64 0)).upd 4 (.int u64 0), m, false⟩
      Gen.tobj_core_point_input_f_loop0 = .ok (o, s') := hl
  rcases hres with ⟨rfl, hpost⟩ | ⟨v, -, hF⟩
  · refine ⟨K + 10, s', fun j hj => ?_, hpost⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 10 := ⟨j - (K + 10), by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_point_input_f, hl']
  · exact hF.elim
end

section
variable (m : Mem) (rb pb : Nat) (RB P : Block) (rs : List Rec)

def PIInv_d (s : State) : Prop := ∃ k, k ≤ rs.length ∧
  s.locals 0 = some (.ptr rb 0) ∧ s.locals 1 = some (.int u64 rs.length) ∧ s.locals 2 = some (.ptr pb 0) ∧
  s.locals 3 = some (.int u64 (pRun 8 encD (rs.take k)).1) ∧ s.locals 4 = some (.int u64 k) ∧ s.ro = false ∧
  s.mem = m.upd pb (spliceB P (pRun 8 encD (rs.take k)).2)


set_option maxHeartbeats 32000000 in
theorem pi_step_d (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hP : m pb = some P) (hPl : 3 * 8 * (pRun 8 encD rs).1 ≤ P.length)
    (hd : rb ≠ pb) (hn : rs.length < 2 ^ 40)
    (s : State) (hs : PIInv_d m rb pb P rs s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_point_input_d_loop0) = .ok (.brk, s')) ∧
        s'.mem = m.upd pb (spliceB P (pRun 8 encD rs).2)) ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_point_input_d_loop0) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep Gen.tobj_core_point_input_d_loop0) = .ok (.normal, s')) ∧
        PIInv_d m rb pb P rs s' ∧ piMeasure rs.length s' < piMeasure rs.length s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_point_input_d_loop0) = .ok (.ret v, s')) ∧
        False) := by
  obtain ⟨k, hk, h0, h1, h2, h3, h4, hro, hmem⟩ := hs
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnl64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  have hk64 : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  have henc : ∀ v, (encD v).length = 8 := fun v => by simp [encD, encodeLE_length]
  by_cases hkn : k < rs.length
  · have hMR : s.mem rb = some RB := by rw [hmem, Mem.upd_ne _ _ hd, hR]
    have hkl : 112 * k + 112 ≤ RB.length := by
      have : 112 * (k + 1) ≤ 112 * rs.length := Nat.mul_le_mul_left _ (by omega)
      omega
    have pR : ∀ M : Mem, M rb = some RB → ptrAddN M (.ptr rb 0) (k * 112) = .ok (.ptr rb (k * 112)) := by
      intro M hM; rw [ptrAddN_ptr _ rb 0 _ RB hM (by omega)]; simp
    have pR0 : ∀ M : Mem, M rb = some RB → ptrAddN M (.ptr rb (k * 112)) 0 = .ok (.ptr rb (k * 112)) := by
      intro M hM; rw [ptrAddN_ptr _ rb _ _ RB hM (by omega)]; simp
    have pR48 : ∀ M : Mem, M rb = some RB → ptrAddN M (.ptr rb (k * 112)) 48 = .ok (.ptr rb (k * 112 + 48)) := by
      intro M hM; rw [ptrAddN_ptr _ rb _ _ RB hM (by omega)]
    have cK := rec_cell RB k rs[k] (hrec k hkn) hkl (0, 4, rs[k].kind) (by simp [Rec.fields]) (by norm_num)
    have lK : load s.mem (.int ⟨32, false⟩) (.ptr rb (k * 112)) = .ok (.int ⟨32, false⟩ (rs[k].kind % 2 ^ 32)) := by
      have cK' : Cell RB (k * 112) 4 (rs[k].kind % 2 ^ 32) := by simpa [Nat.mul_comm] using cK
      exact load_int_cell s.mem rb _ _ ⟨32, false⟩ RB hMR cK'
    have pD : ∀ M : Mem, M rb = some RB →
        ptrAdd M (.ptr rb (k * 112 + 48)) 0 = .ok (.ptr rb (k * 112 + 48)) ∧
        ptrAdd M (.ptr rb (k * 112 + 48)) 8 = .ok (.ptr rb (k * 112 + 56)) ∧
        ptrAdd M (.ptr rb (k * 112 + 48)) 16 = .ok (.ptr rb (k * 112 + 64)) := by
      intro M hM
      refine ⟨?_, ?_, ?_⟩ <;> (rw [ptrAdd_ptr M rb _ _ RB hM (by omega) (by push_cast; omega)]; congr 2)
    have lD : ∀ M : Mem, M rb = some RB →
        load M .f64 (.ptr rb (k * 112 + 48)) = .ok (.f64 (rs[k].d0 % 18446744073709551616)) ∧
        load M .f64 (.ptr rb (k * 112 + 56)) = .ok (.f64 (rs[k].d1 % 18446744073709551616)) ∧
        load M .f64 (.ptr rb (k * 112 + 64)) = .ok (.f64 (rs[k].d2 % 18446744073709551616)) := by
      intro M hM
      have c0 := rec_cell RB k rs[k] (hrec k hkn) hkl (48, 8, rs[k].d0) (by simp [Rec.fields]) (by norm_num)
      have c1 := rec_cell RB k rs[k] (hrec k hkn) hkl (56, 8, rs[k].d1) (by simp [Rec.fields]) (by norm_num)
      have c2 := rec_cell RB k rs[k] (hrec k hkn) hkl (64, 8, rs[k].d2) (by simp [Rec.fields]) (by norm_num)
      refine ⟨load_f64_cell M rb _ _ RB hM (by simpa [Nat.mul_comm] using c0),
        load_f64_cell M rb _ _ RB hM (by simpa [Nat.mul_comm] using c1),
        load_f64_cell M rb _ _ RB hM (by simpa [Nat.mul_comm] using c2)⟩
    set g := pRun 8 encD (rs.take k) with hg
    have hgb := pRun_bounds 8 encD henc (rs.take k)
    rw [← hg] at hgb
    have hnext : pRun 8 encD (rs.take (k + 1)) = pStep 8 encD g rs[k] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkn, Option.toList_some, pRun_snoc]
    have hle1 := pRun_take_le 8 encD rs (k + 1) (by omega)
    rw [hnext] at hle1
    have hlen := (pRun_bounds 8 encD henc rs).2
    have hgle : g.1 ≤ (pRun 8 encD rs).1 := pRun_take_le 8 encD rs k hk
    have hPcl : (spliceB P g.2).length = P.length := spliceB_len P g.2 (fun w hw => by
      have h1 := hgb.1 w hw; omega)
    have hMP : s.mem pb = some (spliceB P g.2) := by rw [hmem, Mem.upd_same]
    have hk1 : (k + 1) % 18446744073709551616 = k + 1 := Nat.mod_eq_of_lt (by omega)
    by_cases hK1 : rs[k].kind % 4294967296 = 1
    · have hst : pStep 8 encD g rs[k] = (g.1 + 1, g.2 ++ [((3 * g.1 + 0) * 8, encD (rs[k].d0 % 2 ^ 64)),
          ((3 * g.1 + 1) * 8, encD (rs[k].d1 % 2 ^ 64)), ((3 * g.1 + 2) * 8, encD (rs[k].d2 % 2 ^ 64))]) := by
        unfold pStep; rw [if_pos (by simpa using hK1)]
      rw [hst] at hle1; simp only at hle1
      have hg1 : g.1 ≤ k := (pRun_bounds 8 encD henc (rs.take k)).2.trans (by simp)
      have hB : 3 * 8 * (g.1 + 1) ≤ P.length := by
        have : 3 * 8 * (g.1 + 1) ≤ 3 * 8 * (pRun 8 encD rs).1 := Nat.mul_le_mul_left _ hle1
        omega
      have hi3 : 3 * g.1 % 18446744073709551616 = 3 * g.1 := Nat.mod_eq_of_lt (by omega)
      have hi31 : (3 * g.1 + 1) % 18446744073709551616 = 3 * g.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hi32 : (3 * g.1 + 2) % 18446744073709551616 = 3 * g.1 + 2 := Nat.mod_eq_of_lt (by omega)
      have hiv1 : (g.1 + 1) % 18446744073709551616 = g.1 + 1 := Nat.mod_eq_of_lt (by omega)
      obtain ⟨X1, hX1, hl1⟩ : ∃ X, X = splice (spliceB P g.2) (3 * g.1 * 8) (encD (rs[k].d0 % 2 ^ 64)) ∧
          X.length = P.length := ⟨_, rfl, by rw [splice_length _ _ _ (by rw [henc, hPcl]; omega), hPcl]⟩
      obtain ⟨X2, hX2, hl2⟩ : ∃ X, X = splice X1 ((3 * g.1 + 1) * 8) (encD (rs[k].d1 % 2 ^ 64)) ∧
          X.length = P.length := ⟨_, rfl, by rw [splice_length _ _ _ (by rw [henc, hl1]; nlinarith), hl1]⟩
      obtain ⟨X3, hX3, hl3⟩ : ∃ X, X = splice X2 ((3 * g.1 + 2) * 8) (encD (rs[k].d2 % 2 ^ 64)) ∧
          X.length = P.length := ⟨_, rfl, by rw [splice_length _ _ _ (by rw [henc, hl2]; nlinarith), hl2]⟩
      have p0 : ptrAddN s.mem (.ptr pb 0) (3 * g.1 * 8) = .ok (.ptr pb (3 * g.1 * 8)) := by
        rw [ptrAddN_ptr _ pb 0 _ _ hMP (by nlinarith)]; simp
      have s0 : store s.mem .f64 (.ptr pb (3 * g.1 * 8)) (.f64 (rs[k].d0 % 18446744073709551616)) = .ok (s.mem.upd pb X1) := by
        rw [hX1]; exact store_f64_cell _ pb _ _ _ hMP (by nlinarith)
      have hM1 : (s.mem.upd pb X1) pb = some X1 := Mem.upd_same _ _ _
      have p1 : ptrAddN (s.mem.upd pb X1) (.ptr pb 0) ((3 * g.1 + 1) * 8) = .ok (.ptr pb ((3 * g.1 + 1) * 8)) := by
        rw [ptrAddN_ptr _ pb 0 _ _ hM1 (by nlinarith)]; simp
      have s1 : store (s.mem.upd pb X1) .f64 (.ptr pb ((3 * g.1 + 1) * 8)) (.f64 (rs[k].d1 % 18446744073709551616)) =
          .ok (s.mem.upd pb X2) := by
        rw [hX2, store_f64_cell _ pb _ _ _ hM1 (by nlinarith)]; rw [Mem.upd_upd]; rfl
      have hM2 : (s.mem.upd pb X2) pb = some X2 := Mem.upd_same _ _ _
      have p2 : ptrAddN (s.mem.upd pb X2) (.ptr pb 0) ((3 * g.1 + 2) * 8) = .ok (.ptr pb ((3 * g.1 + 2) * 8)) := by
        rw [ptrAddN_ptr _ pb 0 _ _ hM2 (by nlinarith)]; simp
      have s2 : store (s.mem.upd pb X2) .f64 (.ptr pb ((3 * g.1 + 2) * 8)) (.f64 (rs[k].d2 % 18446744073709551616)) =
          .ok (s.mem.upd pb X3) := by
        rw [hX3, store_f64_cell _ pb _ _ _ hM2 (by nlinarith)]; rw [Mem.upd_upd]; rfl
      have hMR1 : (s.mem.upd pb X1) rb = some RB := by rw [Mem.upd_ne _ _ hd, hMR]
      have hMR2 : (s.mem.upd pb X2) rb = some RB := by rw [Mem.upd_ne _ _ hd, hMR]
      refine ⟨60, ⟨((s.locals.upd 3 (.int u64 (g.1 + 1))).upd 4 (.int u64 (k + 1))), s.mem.upd pb X3, false⟩,
        Or.inr (Or.inl ⟨⟨s.locals.upd 3 (.int u64 (g.1 + 1)), s.mem.upd pb X3, false⟩, fun f hf => ?_,
        fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_point_input_d_loop0, h0, h1, h2, h3, h4, hk64, hnl64, hkn, pR s.mem hMR,
          pR0 s.mem hMR, lK, hK1, pR48 s.mem hMR, (pD s.mem hMR).1, (lD s.mem hMR).1, hi3, p0, s0,
          pR _ hMR1, pR0 _ hMR1, pR48 _ hMR1, (pD _ hMR1).2.1, (lD _ hMR1).2.1, hi31, p1, s1,
          pR _ hMR2, pR0 _ hMR2, pR48 _ hMR2, (pD _ hMR2).2.2, (lD _ hMR2).2.2, hi32, p2, s2, hiv1]
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 60 := ⟨f - 60, by omega⟩
        mc_simp [loopStep, Gen.tobj_core_point_input_d_loop0, h4, hk1]
      · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], ?_, by mc_simp, rfl, ?_⟩
        · rw [hnext, hst]; mc_simp
        · show s.mem.upd pb X3 = _
          rw [hnext, hst, hmem, Mem.upd_upd, spliceB_append, hX3, hX2, hX1]; simp [spliceB]
      · mc_simp [piMeasure, h4]; omega
    · have hst : pStep 8 encD g rs[k] = g := by unfold pStep; rw [if_neg (by simpa using hK1)]
      refine ⟨40, ⟨s.locals.upd 4 (.int u64 (k + 1)), s.mem, false⟩, Or.inr (Or.inl ⟨⟨s.locals, s.mem, false⟩,
        fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
        rw [hs0]
        mc_simp [loopBody, Gen.tobj_core_point_input_d_loop0, h0, h1, h4, hk64, hnl64, hkn, pR s.mem hMR,
          pR0 s.mem hMR, lK, hK1]
      · obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
        mc_simp [loopStep, Gen.tobj_core_point_input_d_loop0, h4, hk1]
      · refine ⟨k + 1, by omega, by mc_simp [h0], by mc_simp [h1], by mc_simp [h2], ?_, by mc_simp, rfl, ?_⟩
        · rw [hnext, hst]; mc_simp [h3]
        · show s.mem = _; rw [hnext, hst, hmem]
      · mc_simp [piMeasure, h4]; omega
  · have hke : k = rs.length := by omega
    subst hke
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ i, f = i + 20 := ⟨f - 20, by omega⟩
      rw [hs0]
      mc_simp [loopBody, Gen.tobj_core_point_input_d_loop0, h1, h4, hnl64]
    · rw [hmem, List.take_of_length_le (le_refl _)]

set_option maxHeartbeats 16000000 in
/-- **`tobj_core_point_input_d`**: the point array receives the first three coordinates of every
`v` record, in order (as binary64). -/
theorem point_input_run_d (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hP : m pb = some P) (hPl : 3 * 8 * (pRun 8 encD rs).1 ≤ P.length)
    (hd : rb ≠ pb) (hn : rs.length < 2 ^ 40) :
    ∃ K s', (∀ j, K ≤ j → execStmt Gen.prog j
      ⟨frameLocals [0, 1, 2] [.ptr rb 0, .int u64 rs.length, .ptr pb 0], m, false⟩
        Gen.tobj_core_point_input_d.body = .ok (.normal, s')) ∧
      s'.mem = m.upd pb (spliceB P (pRun 8 encD rs).2) := by
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr rb 0, .int u64 rs.length, .ptr pb 0] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : PIInv_d m rb pb P rs ⟨(L0.upd 3 (.int u64 0)).upd 4 (.int u64 0), m, false⟩ := by
    refine ⟨0, by omega, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
    all_goals try (subst hL0; mc_simp [pRun])
    show m = _
    simp only [List.take_zero, pRun, List.foldl_nil, spliceB]
    funext x; by_cases hx : x = pb
    · subst hx; simp [hP]
    · simp [Mem.upd, hx]
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody Gen.tobj_core_point_input_d_loop0)
    (step := loopStep Gen.tobj_core_point_input_d_loop0) _ (fun s' => s'.mem = m.upd pb (spliceB P (pRun 8 encD rs).2))
    (fun _ _ => False) (piMeasure rs.length)
    (fun s hs => pi_step_d m rb pb RB P rs hR hRl hrec hP hPl hd hn s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n ⟨(L0.upd 3 (.int u64 0)).upd 4 (.int u64 0), m, false⟩
      Gen.tobj_core_point_input_d_loop0 = .ok (o, s') := hl
  rcases hres with ⟨rfl, hpost⟩ | ⟨v, -, hF⟩
  · refine ⟨K + 10, s', fun j hj => ?_, hpost⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 10 := ⟨j - (K + 10), by omega⟩
    subst hL0
    mc_simp [Gen.tobj_core_point_input_d, hl']
  · exact hF.elim
end

end Obj.Core
