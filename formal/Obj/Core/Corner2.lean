import Obj.Core.Corner
/-! `tobj_core_corner_part`, `tobj_core_corner_tail`, `tobj_core_corner`. -/
namespace Obj.Core
open Obj.C

/-- Scratch cells `(block, size)` exist with at least that size. -/
def ScrOK (S : List (Nat × Nat)) (m : Mem) : Prop :=
  ∀ bk ∈ S, ∃ blk, m bk.1 = some blk ∧ bk.2 ≤ blk.length

/-- `tobj_core_corner_part` model: (cursor after the field, stored representation if any). -/
def cornerPartM (blk : Block) (q e num : Nat) : Nat × Option Nat :=
  if e ≤ q then (q, none) else if bAt blk q = 47 then (q, none) else
  match scanIdxM blk q e with
  | none => (q, none)
  | some (r, neg, mag) => (r, some (fixM neg mag num).2)

def partScr : List (Nat × Nat) := [(1005, 8), (1006, 1), (1007, 8)]

theorem scanIdxM_bounds (blk : Block) (q e r neg mag : Nat) (h : scanIdxM blk q e = some (r, neg, mag))
    (hq : q ≤ e) : neg ≤ 1 ∧ mag ≤ 2147483647 ∧ r ≤ e := by
  unfold scanIdxM at h
  simp only at h
  have hsk := skipM_le blk q e hq
  by_cases h1 : e ≤ skipM blk q e
  · simp [h1] at h
  · rw [if_neg h1] at h
    have hp1 : (if bAt blk (skipM blk q e) = 43 ∨ bAt blk (skipM blk q e) = 45 then skipM blk q e + 1
        else skipM blk q e) ≤ e := by split <;> omega
    generalize (if bAt blk (skipM blk q e) = 43 ∨ bAt blk (skipM blk q e) = 45 then skipM blk q e + 1
        else skipM blk q e) = p1 at h hp1
    by_cases h2 : digendM blk p1 e = p1
    · simp [h2] at h
    · rw [if_neg h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by split <;> omega, digvalSat_le _ _ _, digendM_le _ _ _ hp1⟩

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)
  (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk) (hoo : oo + 4 ≤ oblk.length)
  (hdis : vb ≠ ob ∧ vb ≠ 1005 ∧ vb ≠ 1006 ∧ vb ≠ 1007 ∧ ob ≠ 1005 ∧ ob ≠ 1006 ∧ ob ≠ 1007)

set_option maxHeartbeats 4000000 in
include hm ho hoo hdis in
/-- **`tobj_core_corner_part` refines `cornerPartM`**; `dst` is the 4-byte cell `ob:oo`. -/
theorem corner_part_run (q e num : Nat) (hs : ScrOK partScr m) (hq : q ≤ e) (he : e ≤ blk.length)
    (he64 : e < 2 ^ 63) (hnum : num < 2 ^ 64) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 q, .int u64 e, .int u64 num, .ptr ob oo], m, false⟩
      Gen.tobj_core_corner_part.body = .ok (.ret (some (.int u64 (cornerPartM blk q e num).1)), s')) ∧
      s'.mem ob = some (match (cornerPartM blk q e num).2 with
        | none => oblk | some r => splice oblk oo (encodeLE 4 r)) ∧
      (∀ b, b ≠ ob → b ≠ 1005 → b ≠ 1006 → b ≠ 1007 → s'.mem b = m b) ∧ ScrOK partScr s'.mem := by
  obtain ⟨hvo, hv5, hv6, hv7, ho5, ho6, ho7⟩ := hdis
  by_cases h1 : e ≤ q
  · refine ⟨60, ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 q, .int u64 e, .int u64 num, .ptr ob oo], m, false⟩,
      ?_, ?_, fun b _ _ _ _ => rfl, hs⟩
    · apply fuel60; intro j; mc_simp [Gen.tobj_core_corner_part, cornerPartM, h1]
    · simp [cornerPartM, h1, ho]
  have hc := bAt_lt blk q
  have hl := load_u8 m vb q blk hm (by omega)
  by_cases h2 : bAt blk q = 47
  · refine ⟨60, ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 q, .int u64 e, .int u64 num, .ptr ob oo], m, false⟩,
      ?_, ?_, fun b _ _ _ _ => rfl, hs⟩
    · apply fuel60; intro j; mc_simp [Gen.tobj_core_corner_part, cornerPartM, h1, h2, hl]
    · simp [cornerPartM, h1, h2, ho]
  obtain ⟨⟨B5, hB5, hB5l⟩, ⟨B6, hB6, hB6l⟩, ⟨B7, hB7, hB7l⟩⟩ :
      (∃ b, m 1005 = some b ∧ 8 ≤ b.length) ∧ (∃ b, m 1006 = some b ∧ 1 ≤ b.length) ∧
      (∃ b, m 1007 = some b ∧ 8 ≤ b.length) :=
    ⟨hs (1005, 8) (by simp [partScr]), hs (1006, 1) (by simp [partScr]), hs (1007, 8) (by simp [partScr])⟩
  -- the three scratch stores
  let M1 := m.upd 1005 (splice B5 0 (encodeLE 8 q))
  let M2 := M1.upd 1006 (splice B6 0 (encodeLE 1 0))
  let M3 := M2.upd 1007 (splice B7 0 (encodeLE 8 0))
  have hs1 : store m (.int ⟨64, false⟩) (.ptr 1005 0) (.int ⟨64, false⟩ q) = .ok M1 :=
    store_int_cell m 1005 0 q ⟨64, false⟩ B5 hB5 (by simpa [IntTy.bytes] using hB5l)
  have hs2 : store M1 (.int ⟨8, false⟩) (.ptr 1006 0) (.int ⟨8, false⟩ 0) = .ok M2 :=
    store_int_cell M1 1006 0 0 ⟨8, false⟩ B6 (by simp [M1, Mem.upd, hB6]) (by simpa [IntTy.bytes] using hB6l)
  have hs3 : store M2 (.int ⟨64, false⟩) (.ptr 1007 0) (.int ⟨64, false⟩ 0) = .ok M3 :=
    store_int_cell M2 1007 0 0 ⟨64, false⟩ B7 (by simp [M2, M1, Mem.upd, hB7]) (by simpa [IntTy.bytes] using hB7l)
  have hM3v : M3 vb = some blk := by simp [M3, M2, M1, Mem.upd, hv5, hv6, hv7, hm]
  have hM3o : M3 ob = some oblk := by simp [M3, M2, M1, Mem.upd, ho5, ho6, ho7, ho]
  have hM3a : M3 1005 = some (splice B5 0 (encodeLE 8 q)) := by simp [M3, M2, M1, Mem.upd]
  have hM3b : M3 1006 = some (splice B6 0 (encodeLE 1 0)) := by simp [M3, M2, M1, Mem.upd]
  have hM3c : M3 1007 = some (splice B7 0 (encodeLE 8 0)) := by simp [M3, M2, M1, Mem.upd]
  have hcq := cell_splice_same B5 0 8 q (by omega) (by simpa using (show q < 2 ^ 64 by omega))
  obtain ⟨K, hK⟩ := scan_idx_run blk M3 vb hM3v 1005 0 q _ hM3a hcq 1006 0 _ hM3b
    (by rw [splice_length' B6 0 1 0 (by omega)]; omega) 1007 0 _ hM3c
    (by rw [splice_length' B7 0 8 0 (by omega)]; omega) ⟨hv5, hv6, hv7, by decide, by decide, by decide⟩
    e he he64 hq
  cases hS : scanIdxM blk q e with
  | none =>
    rw [hS] at hK
    obtain ⟨l, hl'⟩ := hK
    refine ⟨K + 60, ⟨(frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 q, .int u64 e, .int u64 num, .ptr ob oo]).upd 8
      (.int ⟨8, false⟩ 0), M3, false⟩, ?_, ?_, ?_, ?_⟩
    · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 60 := ⟨n - K - 60, by omega⟩
      mc_simp [Gen.tobj_core_corner_part, cornerPartM, h1, h2, hl, hS, hs1, hs2, hs3, hl']
    · simp [cornerPartM, h1, h2, hS, hM3o]
    · intro b b1 b2 b3 b4; simp [M3, M2, M1, Mem.upd, b2, b3, b4]
    · intro bk hbk; simp [partScr] at hbk
      rcases hbk with rfl | rfl | rfl
      · exact ⟨_, hM3a, by rw [splice_length' B5 0 8 q (by omega)]; exact hB5l⟩
      · exact ⟨_, hM3b, by rw [splice_length' B6 0 1 0 (by omega)]; exact hB6l⟩
      · exact ⟨_, hM3c, by rw [splice_length' B7 0 8 0 (by omega)]; exact hB7l⟩
  | some rnm =>
    obtain ⟨r, neg, mag⟩ := rnm
    obtain ⟨hneg1, hmag, hre⟩ := scanIdxM_bounds blk q e r neg mag hS hq
    rw [hS] at hK
    obtain ⟨l, hl'⟩ := hK
    simp only [idxMem] at hl'
    let M4 := ((M3.upd 1006 (splice (splice B6 0 (encodeLE 1 0)) 0 (encodeLE 1 neg))).upd 1007
      (splice (splice B7 0 (encodeLE 8 0)) 0 (encodeLE 8 mag))).upd 1005
      (splice (splice B5 0 (encodeLE 8 q)) 0 (encodeLE 8 r))
    have hM4o : M4 ob = some oblk := by simp [M4, Mem.upd, ho5, ho6, ho7, hM3o]
    have hl6 := load_int_cell M4 1006 0 neg ⟨8, false⟩ (splice (splice B6 0 (encodeLE 1 0)) 0 (encodeLE 1 neg)) (by simp [M4, Mem.upd])
      (cell_splice_same _ 0 1 neg (by rw [splice_length' B6 0 1 0 (by omega)]; omega) (by simp; omega))
    have hl7 := load_int_cell M4 1007 0 mag ⟨64, false⟩ (splice (splice B7 0 (encodeLE 8 0)) 0 (encodeLE 8 mag)) (by simp [M4, Mem.upd])
      (cell_splice_same _ 0 8 mag (by rw [splice_length' B7 0 8 0 (by omega)]; omega) (by simp; omega))
    obtain ⟨lf, hf⟩ := fix_index_run neg mag num M4 ob oo oblk hM4o hoo (by omega) (by omega) hnum
    let M5 := M4.upd ob (splice oblk oo (encodeLE 4 (fixM neg mag num).2))
    have hl5 := load_int_cell M5 1005 0 r ⟨64, false⟩ (splice (splice B5 0 (encodeLE 8 q)) 0 (encodeLE 8 r)) (by simp [M5, M4, Mem.upd, Ne.symm ho5])
      (cell_splice_same _ 0 8 r (by rw [splice_length' B5 0 8 q (by omega)]; omega) (by simp; omega))
    try simp only [IntTy.bytes] at hl6 hl7 hl5
    have hP : cornerPartM blk q e num = (r, some (fixM neg mag num).2) := by
      simp [cornerPartM, h1, h2, hS]
    rw [hP]
    refine ⟨K + 200, ?_⟩
    apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 200 := ⟨n - K - 200, by omega⟩
      simp only [M5, M4] at hl6 hl7 hl5 hf
      mc_simp [Gen.tobj_core_corner_part, h1, h2, hl, hs1, hs2, hs3, hl', hl6, hl7, hf, hl5]
      rfl
    · simp [Mem.upd]
    · intro b b1 b2 b3 b4; simp [M5, M4, M3, M2, M1, Mem.upd, b1, b2, b3, b4]
    · intro bk hbk; simp [partScr] at hbk
      rcases hbk with rfl | rfl | rfl
      · exact ⟨splice (splice B5 0 (encodeLE 8 q)) 0 (encodeLE 8 r), by simp [Mem.upd, Ne.symm ho5], by
          rw [splice_length' _ 0 8 r (by rw [splice_length' B5 0 8 q (by omega)]; omega),
            splice_length' B5 0 8 q (by omega)]; exact hB5l⟩
      · exact ⟨splice (splice B6 0 (encodeLE 1 0)) 0 (encodeLE 1 neg), by simp [Mem.upd, Ne.symm ho6], by
          rw [splice_length' _ 0 1 neg (by rw [splice_length' B6 0 1 0 (by omega)]; omega),
            splice_length' B6 0 1 0 (by omega)]; exact hB6l⟩
      · exact ⟨splice (splice B7 0 (encodeLE 8 0)) 0 (encodeLE 8 mag), by simp [Mem.upd, Ne.symm ho7], by
          rw [splice_length' _ 0 8 mag (by rw [splice_length' B7 0 8 0 (by omega)]; omega),
            splice_length' B7 0 8 0 (by omega)]; exact hB7l⟩
end

/-- Apply an optional 4-byte store. -/
def applyOpt (blk : Block) (o : Nat) : Option Nat → Block
  | none => blk
  | some r => splice blk o (encodeLE 4 r)

theorem applyOpt_length (blk : Block) (o : Nat) (r : Option Nat) (h : o + 4 ≤ blk.length) :
    (applyOpt blk o r).length = blk.length := by
  cases r <;> simp [applyOpt, splice_length' blk o 4 _ h]

/-- `tobj_core_corner_tail` model: (stored texcoord, stored normal). -/
def cornerTailM (blk : Block) (q e numvt numvn : Nat) : Option Nat × Option Nat :=
  if e ≤ q then (none, none) else if bAt blk q ≠ 47 then (none, none) else
  let r1 := cornerPartM blk (q + 1) e numvt
  if e ≤ r1.1 then (r1.2, none) else if bAt blk r1.1 ≠ 47 then (r1.2, none) else
  (r1.2, (cornerPartM blk (r1.1 + 1) e numvn).2)

theorem cornerPartM_le (blk : Block) (q e num : Nat) (h : q ≤ e) : (cornerPartM blk q e num).1 ≤ e := by
  unfold cornerPartM
  split; · simpa
  split; · simpa
  split
  · simpa
  · rename_i r neg mag hS; exact (scanIdxM_bounds blk q e r neg mag hS h).2.2

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)
  (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk) (hoo : oo + 12 ≤ oblk.length)
  (hdis : vb ≠ ob ∧ vb ≠ 1005 ∧ vb ≠ 1006 ∧ vb ≠ 1007 ∧ ob ≠ 1005 ∧ ob ≠ 1006 ∧ ob ≠ 1007)

set_option maxHeartbeats 4000000 in
include hm ho hoo hdis in
/-- **`tobj_core_corner_tail` refines `cornerTailM`** (`out` = the 12-byte `tobj_index` at `ob:oo`). -/
theorem corner_tail_run (q e numvt numvn : Nat) (hs : ScrOK partScr m) (hq : q ≤ e) (he : e ≤ blk.length)
    (he64 : e < 2 ^ 63) (h1 : numvt < 2 ^ 64) (h2 : numvn < 2 ^ 64) :
    ∃ K o s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .int u64 q, .int u64 e, .int u64 numvt, .int u64 numvn,
        .ptr ob oo], m, false⟩ Gen.tobj_core_corner_tail.body = .ok (o, s')) ∧ (o = .normal ∨ o = .ret none) ∧
      s'.mem ob = some (applyOpt (applyOpt oblk (oo + 8) (cornerTailM blk q e numvt numvn).1) (oo + 4)
        (cornerTailM blk q e numvt numvn).2) ∧
      (∀ b, b ≠ ob → b ≠ 1005 → b ≠ 1006 → b ≠ 1007 → s'.mem b = m b) ∧ ScrOK partScr s'.mem := by
  have hdis' := hdis
  obtain ⟨hvo, hv5, hv6, hv7, ho5, ho6, ho7⟩ := hdis
  let s0 : State := ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr vb 0, .int u64 q, .int u64 e, .int u64 numvt,
    .int u64 numvn, .ptr ob oo], m, false⟩
  by_cases c1 : e ≤ q
  · refine ⟨60, .ret none, s0, ?_, Or.inr rfl, by simp [cornerTailM, c1, applyOpt, s0, ho], fun b _ _ _ _ => rfl, hs⟩
    apply fuel60; intro j; mc_simp [Gen.tobj_core_corner_tail, c1, s0]
  have hc := bAt_lt blk q
  have hl := load_u8 m vb q blk hm (by omega)
  by_cases c2 : bAt blk q ≠ 47
  · refine ⟨60, .ret none, s0, ?_, Or.inr rfl, by simp [cornerTailM, c1, c2, applyOpt, s0, ho], fun b _ _ _ _ => rfl, hs⟩
    apply fuel60; intro j; mc_simp [Gen.tobj_core_corner_tail, c1, c2, hl, s0]
  have c2' : bAt blk q = 47 := by omega
  -- first part (texcoord, field +8)
  obtain ⟨K1, s1, he1, ho1', hf1, hs1⟩ := corner_part_run blk m vb hm ob (oo + 8) oblk ho (by omega) hdis'
    (q + 1) e numvt hs (by omega) he he64 h1
  have hmatch : ∀ (bk : Block) (o : Nat) (r : Option Nat),
      (match r with | none => bk | some r => splice bk o (encodeLE 4 r)) = applyOpt bk o r := by
    intro bk o r; cases r <;> rfl
  rw [hmatch] at ho1'
  have hq1 := cornerPartM_le blk (q + 1) e numvt (by omega)
  generalize hR1 : cornerPartM blk (q + 1) e numvt = R1 at he1 ho1' hq1
  have hfo1 := ptrAddN_ptr m ob oo 8 oblk ho (by omega)
  have hs1v : s1.mem vb = some blk := by rw [hf1 vb hvo hv5 hv6 hv7]; exact hm
  by_cases d1 : e ≤ R1.1
  · refine ⟨K1 + 60, .ret none, ⟨(s0.locals).upd 6 (.int u64 R1.1), s1.mem, false⟩, ?_, Or.inr rfl, ?_, hf1, hs1⟩
    · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + 60 := ⟨n - K1 - 60, by omega⟩
      mc_simp [Gen.tobj_core_corner_tail, c1, c2', hl, s0, he1, hfo1, d1]
    · simp only [cornerTailM, c1, c2, ite_false, hR1, d1, ite_true]; exact ho1'
  have hc1 := bAt_lt blk R1.1
  have hl1 := load_u8 s1.mem vb R1.1 blk hs1v (by omega)
  by_cases d2 : bAt blk R1.1 ≠ 47
  · refine ⟨K1 + 60, .ret none, ⟨(s0.locals).upd 6 (.int u64 R1.1), s1.mem, false⟩, ?_, Or.inr rfl, ?_, hf1, hs1⟩
    · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + 60 := ⟨n - K1 - 60, by omega⟩
      mc_simp [Gen.tobj_core_corner_tail, c1, c2', hl, s0, he1, hfo1, d1, d2, hl1]
    · simp only [cornerTailM, c1, c2, ite_false, hR1, d1, if_pos d2]; exact ho1'
  have d2' : bAt blk R1.1 = 47 := by omega
  obtain ⟨K2, s2, he2, ho2', hf2, hs2⟩ := corner_part_run blk s1.mem vb hs1v ob (oo + 4) _ ho1'
    (by rw [applyOpt_length _ _ _ (by omega)]; omega) hdis' (R1.1 + 1) e numvn hs1 (by omega) he he64 h2
  rw [hmatch] at ho2'
  have hfo2 := ptrAddN_ptr s1.mem ob oo 4 _ ho1' (by rw [applyOpt_length _ _ _ (by omega)]; omega)
  refine ⟨K1 + K2 + 100, .normal, ⟨((s0.locals).upd 6 (.int u64 R1.1)).upd 7
    (.int u64 (cornerPartM blk (R1.1 + 1) e numvn).1), s2.mem, false⟩, ?_, Or.inl rfl, ?_, ?_, hs2⟩
  · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + 100 := ⟨n - K1 - K2 - 100, by omega⟩
    mc_simp [Gen.tobj_core_corner_tail, c1, c2', hl, s0, he1, hfo1, d1, d2', hl1, he2, hfo2]
  · simp only [cornerTailM, c1, c2, ite_false, hR1, d1, d2]
    exact ho2'
  · intro b b1 b2 b3 b4; rw [hf2 b b1 b2 b3 b4, hf1 b b1 b2 b3 b4]
end

end Obj.Core
