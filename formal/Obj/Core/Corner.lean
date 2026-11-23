import Obj.Core.ScanDbl
/-!
# Verified core: index scanning and corners

`tobj_core_scan_idx`, `tobj_core_fix_index`, `tobj_core_corner_part`,
`tobj_core_corner_tail`, `tobj_core_corner`.
-/
namespace Obj.Core
open Obj.C

/-- `tobj_core_fix_index` model: (resolved?, stored i32 representation). -/
def fixM (neg mag n : Nat) : Bool × Nat :=
  if mag = 0 then (false, 4294967295) else
  if neg = 0 then (true, (mag - 1) % 2 ^ 32) else
  if n < mag then (false, 4294967295) else (true, (n - mag) % 2 ^ 32)

set_option maxHeartbeats 2000000 in
/-- **`tobj_core_fix_index` refines `fixM`** (`*out` is the 4-byte cell `ob:oo`). -/
theorem fix_index_run (neg mag n : Nat) (m : Mem) (ob oo : Nat) (oblk : Block) (ho : m ob = some oblk)
    (hoo : oo + 4 ≤ oblk.length) (hneg : neg < 256) (hmag : mag < 2 ^ 64) (hn : n < 2 ^ 64) :
    ∃ l, ∀ k, 60 ≤ k → execStmt Gen.prog k
      ⟨frameLocals [0, 1, 2, 3] [.int ⟨8, false⟩ neg, .int u64 mag, .int u64 n, .ptr ob oo], m, false⟩
      Gen.tobj_core_fix_index.body =
      .ok (.ret (some (.int ⟨8, false⟩ (if (fixM neg mag n).1 then 1 else 0))),
        ⟨l, m.upd ob (splice oblk oo (encodeLE 4 (fixM neg mag n).2)), false⟩) := by
  have hst := fun V => store_int_cell m ob oo V ⟨32, true⟩ oblk ho (by simpa [IntTy.bytes] using hoo)
  simp only [IntTy.bytes] at hst
  by_cases h0 : mag = 0
  · mc_fin [Gen.tobj_core_fix_index, fixM, h0, hst]
  by_cases h1 : neg = 0
  · mc_fin [Gen.tobj_core_fix_index, fixM, h0, h1, hst, Nat.one_le_iff_ne_zero.mpr h0]
  by_cases h2 : n < mag
  · mc_fin [Gen.tobj_core_fix_index, fixM, h0, h1, h2, hst]
  · have h2' : mag ≤ n := by omega
    mc_fin [Gen.tobj_core_fix_index, fixM, h0, h1, h2, h2', hst]

/-- `tobj_core_scan_idx` model: (cursor after the digits, sign flag, magnitude). -/
def scanIdxM (blk : Block) (p0 e : Nat) : Option (Nat × Nat × Nat) :=
  let p := skipM blk p0 e
  if e ≤ p then none else
  let c := bAt blk p
  let p1 := if c = 43 ∨ c = 45 then p + 1 else p
  let q := digendM blk p1 e
  if q = p1 then none else some (q, if c = 45 then 1 else 0, digvalSatM blk p1 q)

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)
  (qb qo p00 : Nat) (qblk : Block) (hq : m qb = some qblk) (hcq : Cell qblk qo 8 p00)
  (nb no : Nat) (nblk : Block) (hn : m nb = some nblk) (hno : no + 1 ≤ nblk.length)
  (mb mo : Nat) (mblk : Block) (hmb : m mb = some mblk) (hmo : mo + 8 ≤ mblk.length)
  (hdis : vb ≠ qb ∧ vb ≠ nb ∧ vb ≠ mb ∧ qb ≠ nb ∧ qb ≠ mb ∧ nb ≠ mb)

/-- Memory after a successful `scan_idx`. -/
def idxMem (q neg mag : Nat) : Mem :=
  ((m.upd nb (splice nblk no (encodeLE 1 neg))).upd mb (splice mblk mo (encodeLE 8 mag))).upd qb
    (splice qblk qo (encodeLE 8 q))

set_option maxHeartbeats 4000000 in
include hm hq hcq hn hno hmb hmo hdis in
/-- **`tobj_core_scan_idx` refines `scanIdxM`.** -/
theorem scan_idx_run (e : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 63) (hpe : p00 ≤ e) :
    ∃ K, match scanIdxM blk p00 e with
    | none => ∃ l, ∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr nb no, .ptr mb mo], m, false⟩
        Gen.tobj_core_scan_idx.body = .ok (.ret (some (.int ⟨8, false⟩ 0)), ⟨l, m, false⟩)
    | some (q, neg, mag) => ∃ l, ∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .ptr qb qo, .int u64 e, .ptr nb no, .ptr mb mo], m, false⟩
        Gen.tobj_core_scan_idx.body = .ok (.ret (some (.int ⟨8, false⟩ 1)),
          ⟨l, idxMem m qb qo qblk nb no nblk mb mo mblk q neg mag, false⟩) := by
  obtain ⟨hvq, hvn, hvm, hqn, hqm, hnm⟩ := hdis
  have hld := load_int_cell m qb qo p00 ⟨64, false⟩ qblk hq hcq
  have hsk := skip_run blk m vb hm p00 e true he (by omega) hpe
  have hple := skipM_le blk p00 e hpe
  generalize hP : skipM blk p00 e = p at hsk hple
  refine ⟨3 * e + 400, ?_⟩
  by_cases hA : e ≤ p
  · have hM : scanIdxM blk p00 e = none := by simp only [scanIdxM, hP]; rw [if_pos hA]
    rw [hM]
    apply Exists.intro; intro n hn'
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
    mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA]
    rfl
  have hc := bAt_lt blk p
  have hl := load_u8 m vb p blk hm (by omega)
  by_cases h45 : bAt blk p = 45
  · have h43' : bAt blk p = 43 ∨ bAt blk p = 45 := Or.inr h45
    have hp1e : p + 1 ≤ e := by omega
    have hde := digend_run blk m vb hm (p + 1) e true he (by omega) hp1e
    have hqle := digendM_le blk (p + 1) e hp1e
    have hqge := digendM_ge blk (p + 1) e
    generalize hQ : digendM blk (p + 1) e = q at hde hqle hqge
    by_cases hB : q = p + 1
    · have hM : scanIdxM blk p00 e = none := by
        simp only [scanIdxM, hP, if_neg hA, h45, h43']; simp [hQ, hB]
      rw [hM]
      apply Exists.intro; intro n hn'
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
      mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA, hl, h45, h43', hde, hB]
      rfl
    · have hdig : ∀ x, (p + 1) ≤ x → x < q → isDg (bAt blk x) = true := by
        intro x a b; rw [← hQ] at b; exact upTo_all _ _ _ x a b
      obtain ⟨l7, hdv⟩ := digval_sat_run blk m vb hm (p + 1) q true hqge (by omega) (by omega) hdig
      have hvle := digvalSat_le blk (p + 1) q
      generalize hV : digvalSatM blk (p + 1) q = v at hdv hvle
      have hM : scanIdxM blk p00 e = some (q, 1, v) := by
        simp only [scanIdxM, hP, if_neg hA, h45, h43']; simp [hQ, hB, hV]
      rw [hM]
      have hst1 : store m (.int ⟨8, false⟩) (.ptr nb no) (.int ⟨8, false⟩ 1) =
          .ok (m.upd nb (splice nblk no (encodeLE 1 1))) :=
        store_int_cell m nb no _ ⟨8, false⟩ nblk hn (by simpa [IntTy.bytes] using hno)
      have hm2 : (m.upd nb (splice nblk no (encodeLE 1 1))) mb = some mblk := by
        simp [Mem.upd, Ne.symm hnm, hmb]
      have hst2 : store (m.upd nb (splice nblk no (encodeLE 1 1))) (.int ⟨64, false⟩) (.ptr mb mo)
          (.int ⟨64, false⟩ v) = .ok ((m.upd nb (splice nblk no (encodeLE 1 1))).upd mb
            (splice mblk mo (encodeLE 8 v))) :=
        store_int_cell _ mb mo _ ⟨64, false⟩ mblk hm2 (by simpa [IntTy.bytes] using hmo)
      have hm3 : ((m.upd nb (splice nblk no (encodeLE 1 1))).upd mb (splice mblk mo (encodeLE 8 v))) qb =
          some qblk := by simp [Mem.upd, hqn, hqm, hq]
      have hst3 := store_int_cell _ qb qo q ⟨64, false⟩ qblk hm3 (by have := hcq.1; simpa [IntTy.bytes] using this)
      simp only [IntTy.bytes] at hst3
      apply Exists.intro; intro n hn'
      obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
      mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA, hl, h45, h43', hde, hB, hdv, hst1, hst2, hst3, idxMem]
      rfl
  · by_cases h43 : bAt blk p = 43
    · have h43' : bAt blk p = 43 ∨ bAt blk p = 45 := Or.inl h43
      have hp1e : p + 1 ≤ e := by omega
      have hde := digend_run blk m vb hm (p + 1) e true he (by omega) hp1e
      have hqle := digendM_le blk (p + 1) e hp1e
      have hqge := digendM_ge blk (p + 1) e
      generalize hQ : digendM blk (p + 1) e = q at hde hqle hqge
      by_cases hB : q = p + 1
      · have hM : scanIdxM blk p00 e = none := by
          simp only [scanIdxM, hP, if_neg hA, h45, h43, h43']; simp [hQ, hB]
        rw [hM]
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
        mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA, hl, h45, h43, h43', hde, hB]
        rfl
      · have hdig : ∀ x, (p + 1) ≤ x → x < q → isDg (bAt blk x) = true := by
          intro x a b; rw [← hQ] at b; exact upTo_all _ _ _ x a b
        obtain ⟨l7, hdv⟩ := digval_sat_run blk m vb hm (p + 1) q true hqge (by omega) (by omega) hdig
        have hvle := digvalSat_le blk (p + 1) q
        generalize hV : digvalSatM blk (p + 1) q = v at hdv hvle
        have hM : scanIdxM blk p00 e = some (q, 0, v) := by
          simp only [scanIdxM, hP, if_neg hA, h45, h43, h43']; simp [hQ, hB, hV]
        rw [hM]
        have hst1 : store m (.int ⟨8, false⟩) (.ptr nb no) (.int ⟨8, false⟩ 0) =
            .ok (m.upd nb (splice nblk no (encodeLE 1 0))) :=
          store_int_cell m nb no _ ⟨8, false⟩ nblk hn (by simpa [IntTy.bytes] using hno)
        have hm2 : (m.upd nb (splice nblk no (encodeLE 1 0))) mb = some mblk := by
          simp [Mem.upd, Ne.symm hnm, hmb]
        have hst2 : store (m.upd nb (splice nblk no (encodeLE 1 0))) (.int ⟨64, false⟩) (.ptr mb mo)
            (.int ⟨64, false⟩ v) = .ok ((m.upd nb (splice nblk no (encodeLE 1 0))).upd mb
              (splice mblk mo (encodeLE 8 v))) :=
          store_int_cell _ mb mo _ ⟨64, false⟩ mblk hm2 (by simpa [IntTy.bytes] using hmo)
        have hm3 : ((m.upd nb (splice nblk no (encodeLE 1 0))).upd mb (splice mblk mo (encodeLE 8 v))) qb =
            some qblk := by simp [Mem.upd, hqn, hqm, hq]
        have hst3 := store_int_cell _ qb qo q ⟨64, false⟩ qblk hm3 (by have := hcq.1; simpa [IntTy.bytes] using this)
        simp only [IntTy.bytes] at hst3
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
        mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA, hl, h45, h43, h43', hde, hB, hdv, hst1, hst2, hst3, idxMem]
        rfl
    · have h43' : ¬ (bAt blk p = 43 ∨ bAt blk p = 45) := by omega
      have hp1e : p ≤ e := by omega
      have hde := digend_run blk m vb hm (p) e true he (by omega) hp1e
      have hqle := digendM_le blk (p) e hp1e
      have hqge := digendM_ge blk (p) e
      generalize hQ : digendM blk (p) e = q at hde hqle hqge
      by_cases hB : q = p
      · have hM : scanIdxM blk p00 e = none := by
          simp only [scanIdxM, hP, if_neg hA, h45, h43, h43']; simp [hQ, hB]
        rw [hM]
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
        mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA, hl, h45, h43, h43', hde, hB]
        rfl
      · have hdig : ∀ x, (p) ≤ x → x < q → isDg (bAt blk x) = true := by
          intro x a b; rw [← hQ] at b; exact upTo_all _ _ _ x a b
        obtain ⟨l7, hdv⟩ := digval_sat_run blk m vb hm (p) q true hqge (by omega) (by omega) hdig
        have hvle := digvalSat_le blk (p) q
        generalize hV : digvalSatM blk (p) q = v at hdv hvle
        have hM : scanIdxM blk p00 e = some (q, 0, v) := by
          simp only [scanIdxM, hP, if_neg hA, h45, h43, h43']; simp [hQ, hB, hV]
        rw [hM]
        have hst1 : store m (.int ⟨8, false⟩) (.ptr nb no) (.int ⟨8, false⟩ 0) =
            .ok (m.upd nb (splice nblk no (encodeLE 1 0))) :=
          store_int_cell m nb no _ ⟨8, false⟩ nblk hn (by simpa [IntTy.bytes] using hno)
        have hm2 : (m.upd nb (splice nblk no (encodeLE 1 0))) mb = some mblk := by
          simp [Mem.upd, Ne.symm hnm, hmb]
        have hst2 : store (m.upd nb (splice nblk no (encodeLE 1 0))) (.int ⟨64, false⟩) (.ptr mb mo)
            (.int ⟨64, false⟩ v) = .ok ((m.upd nb (splice nblk no (encodeLE 1 0))).upd mb
              (splice mblk mo (encodeLE 8 v))) :=
          store_int_cell _ mb mo _ ⟨64, false⟩ mblk hm2 (by simpa [IntTy.bytes] using hmo)
        have hm3 : ((m.upd nb (splice nblk no (encodeLE 1 0))).upd mb (splice mblk mo (encodeLE 8 v))) qb =
            some qblk := by simp [Mem.upd, hqn, hqm, hq]
        have hst3 := store_int_cell _ qb qo q ⟨64, false⟩ qblk hm3 (by have := hcq.1; simpa [IntTy.bytes] using this)
        simp only [IntTy.bytes] at hst3
        apply Exists.intro; intro n hn'
        obtain ⟨n, rfl⟩ : ∃ j, n = j + 3 * e + 400 := ⟨n - 3 * e - 400, by omega⟩
        mc_simp [Gen.tobj_core_scan_idx, hld, hsk, hA, hl, h45, h43, h43', hde, hB, hdv, hst1, hst2, hst3, idxMem]
        rfl
end

end Obj.Core
