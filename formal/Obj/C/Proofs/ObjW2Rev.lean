import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Pop
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Reversal and trailing-zero trim of the digit buffer `ds` (block 10004) -/

/-- `ds[i] = f i` for `i < nd`. -/
def DsF (db : Block) (f : Nat → Nat) (nd : Nat) : Prop := ∀ i, i < nd → db[i]? = some ((f i).toUInt8)

def revF (f : Nat → Nat) (nd r : Nat) (i : Nat) : Nat :=
  if i < r ∨ nd - r ≤ i then f (nd - 1 - i) else f i

theorem load_ds (m : Mem) (db : Block) (f : Nat → Nat) (nd i : Nat) (hm : m 10004 = some db)
    (hds : DsF db f nd) (hi : i < nd) (hf : f i < 256) (hl : nd ≤ db.length) :
    load m (.int ⟨8, false⟩) (.ptr 10004 i) = .ok (.int ⟨8, false⟩ (f i)) := by
  have hil : i < db.length := by omega
  rw [load_u8_at m 10004 i db hm hil]
  have h := hds i hi
  rw [List.getElem?_eq_getElem hil] at h
  have h' : db[i] = (f i).toUInt8 := Option.some.inj h
  rw [h']
  simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hf]

theorem i32_div2_val (a : Nat) (ha : a < 2147483648) :
    evalBin .div (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 2) =
      .ok (.int ⟨32, true⟩ (a / 2)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind, show ¬ 2147483648 ≤ a from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2
  omega

def revBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 12) (.bin .div (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 2))))
    (.seq (.set 13 (.load (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) (.var 12) 1)))
      (.seq (.store (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) (.var 12) 1)
          (.load (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0))
            (.bin .sub (some ⟨32, true⟩) (.bin .sub (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 1))) (.var 12)) 1)))
        (.store (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0))
          (.bin .sub (some ⟨32, true⟩) (.bin .sub (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 1))) (.var 12)) 1)
          (.var 13))))
    .brk

def incStep (c : Nat) : Stmt :=
  .set c (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var c)) (.const (.int ⟨32, true⟩ 1))))

theorem w2_loop2_ast : Gen.tobj_w2_emit_loop2 = .loop revBody (incStep 12) := rfl

theorem incStep_exs (s : State) (c i : Nat) (hi : i + 1 < 2147483648)
    (h : s.locals c = some (.int ⟨32, true⟩ i)) :
    ExS Gen.prog s (incStep c) .normal { s with locals := s.locals.upd c (.int ⟨32, true⟩ (i + 1)) } := by
  unfold incStep
  exact ExS.set (EvE.cast (EvE.bin (EvE.cast (EvE.var h) (bnCast_i32_i32 i (by omega))) (EvE.const _)
    (i32_add1_val i (by omega))) (bnCast_i32_i32 (i + 1) (by omega)))

def RevInv (mm : Mem) (f : Nat → Nat) (nd : Nat) (s0 : State) (k : Nat) (s : State) : Prop :=
  k ≤ nd / 2 ∧ s.locals 12 = some (.int ⟨32, true⟩ (nd / 2 - k)) ∧ s.ro = false ∧
  (∀ i, i ≠ 12 → i ≠ 13 → s.locals i = s0.locals i) ∧
  (∃ db, s.mem 10004 = some db ∧ 19 ≤ db.length ∧ DsF db (revF f nd (nd / 2 - k)) nd) ∧
  ∀ x, x ≠ 10004 → s.mem x = mm x

theorem rev_loop (mm : Mem) (f : Nat → Nat) (nd : Nat) (hnd : nd ≤ 17) (hf : ∀ i, f i < 10)
    (s0 s1 : State) (l5 : s0.locals 5 = some (.int ⟨32, true⟩ nd))
    (hinv : RevInv mm f nd s0 (nd / 2) s1) :
    ∃ sf, ExS Gen.prog s1 (.loop revBody (incStep 12)) .normal sf ∧ RevInv mm f nd s0 0 sf := by
  have hstep : ∀ k s, RevInv mm f nd s0 (k + 1) s → ∃ t1 t2,
      ExS Gen.prog s revBody .normal t1 ∧ ExS Gen.prog t1 (incStep 12) .normal t2 ∧
        RevInv mm f nd s0 k t2 := by
    intro k s hs
    obtain ⟨hk, l12, hro, hlo, ⟨db, hmd, hdl, hds⟩, hfr⟩ := hs
    set r := nd / 2 - (k + 1) with hr
    have hrn : r < nd / 2 := by omega
    set q := nd - 1 - r with hq
    have l5s : s.locals 5 = some (.int ⟨32, true⟩ nd) := by rw [hlo 5 (by decide) (by decide)]; exact l5
    have hdivE := EvE.bin (p := Gen.prog) (EvE.var l5s) (EvE.const (.int ⟨32, true⟩ 2)) (i32_div2_val nd (by omega))
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l12) hdivE (i32_lt_val r (nd / 2) (by omega) (by omega))
    rw [show decide (r < nd / 2) = true from by simpa using hrn] at hlt
    have hfb : ∀ i, revF f nd r i < 256 := by
      intro i; have h1 := hf (nd - 1 - i); have h2 := hf i; unfold revF; split <;> omega
    -- tmp = ds[r]
    have hiR := idx_byte_i32 s 10004 db r _ hmd (by omega) (by omega) (EvE.var l12)
    have hldR := EvE.load hiR (load_ds s.mem db _ nd r hmd hds (by omega) (hfb r) (by omega))
    let s1 : State := { s with locals := s.locals.upd 13 (.int ⟨8, false⟩ (revF f nd r r)) }
    -- ds[r] = ds[q]
    have l5_1 : s1.locals 5 = some (.int ⟨32, true⟩ nd) := by simpa [s1, Locals.upd] using l5s
    have l12_1 : s1.locals 12 = some (.int ⟨32, true⟩ r) := by simpa [s1, Locals.upd] using l12
    have hqE : ∀ t : State, t.locals 5 = some (.int ⟨32, true⟩ nd) → t.locals 12 = some (.int ⟨32, true⟩ r) →
        EvE Gen.prog t (.bin .sub (some ⟨32, true⟩) (.bin .sub (some ⟨32, true⟩) (.var 5)
          (.const (.int ⟨32, true⟩ 1))) (.var 12)) (.int ⟨32, true⟩ q) := by
      intro t h5 h12
      exact EvE.bin (EvE.bin (EvE.var h5) (EvE.const _) (i32_sub_val nd 1 (by omega) (by omega) (by omega)))
        (EvE.var h12) (i32_sub_val (nd - 1) r (by omega) (by omega) (by omega))
    have hiQ1 := idx_byte_i32 s1 10004 db q _ hmd (by omega) (by omega) (hqE s1 l5_1 l12_1)
    have hldQ := EvE.load hiQ1 (load_ds s1.mem db _ nd q hmd hds (by omega) (hfb q) (by omega))
    have hiR1 := idx_byte_i32 s1 10004 db r _ hmd (by omega) (by omega) (EvE.var l12_1)
    have hst1 := store_int s1.mem 10004 r db hmd ⟨8, false⟩ (revF f nd r q) (by simp [IntTy.bytes]; omega)
    let db2 := splice db r (encodeLE 1 (revF f nd r q))
    let s2 : State := { s1 with mem := s1.mem.upd 10004 db2 }
    have hS2 := ExS.store (p := Gen.prog) (s := s1) (ty := .int ⟨8, false⟩) hiR1 hldQ hro
      (by simpa [IntTy.bytes] using hst1)
    have hm2 : s2.mem 10004 = some db2 := (Mem.upd_same _ _ _ : (s1.mem.upd 10004 db2) 10004 = some db2)
    have hl2 : db2.length = db.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
    -- ds[q] = tmp
    have hiQ2 := idx_byte_i32 s2 10004 db2 q _ hm2 (by omega) (by omega) (hqE s2 l5_1 l12_1)
    have l13 : s2.locals 13 = some (.int ⟨8, false⟩ (revF f nd r r)) := by simp [s2, s1, Locals.upd]
    have hst2 := store_int s2.mem 10004 q db2 hm2 ⟨8, false⟩ (revF f nd r r) (by simp [IntTy.bytes]; omega)
    let db3 := splice db2 q (encodeLE 1 (revF f nd r r))
    let s3 : State := { s2 with mem := s2.mem.upd 10004 db3 }
    have hS3 := ExS.store (p := Gen.prog) (s := s2) (ty := .int ⟨8, false⟩) hiQ2 (EvE.var l13) hro
      (by simpa [IntTy.bytes] using hst2)
    have hbody : ExS Gen.prog s revBody .normal s3 := by
      unfold revBody
      exact ExS.ite hlt (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hldR) (ExS.seq hS2 hS3))
    have l12_3 : s3.locals 12 = some (.int ⟨32, true⟩ r) := l12_1
    refine ⟨s3, _, hbody, incStep_exs s3 12 r (by omega) l12_3, by omega, ?_, hro, ?_, ⟨db3, ?_, ?_, ?_⟩, ?_⟩
    · simp [Locals.upd]; omega
    · intro i h12 h13
      simp only [Locals.upd, h12, if_false]
      show s1.locals i = _; simp [s1, Locals.upd, h13]; exact hlo i h12 h13
    · exact (Mem.upd_same _ _ _ : (s2.mem.upd 10004 db3) 10004 = some db3)
    · show 19 ≤ (splice db2 q (encodeLE 1 (revF f nd r r))).length
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hl2]; exact hdl
    · intro i hi
      have hr1 : nd / 2 - k = r + 1 := by omega
      rw [hr1]
      have hrq : r < q := by omega
      have v1 : revF f nd r q = f q := by unfold revF; rw [if_neg (by omega)]
      have v2 : revF f nd (r + 1) r = f q := by unfold revF; rw [if_pos (Or.inl (by omega))]
      have v3 : revF f nd r r = f r := by unfold revF; rw [if_neg (by omega)]
      have v4 : revF f nd (r + 1) q = f r := by
        unfold revF; rw [if_pos (Or.inr (by omega))]; congr 1; omega
      show (splice (splice db r (encodeLE 1 (revF f nd r q))) q (encodeLE 1 (revF f nd r r)))[i]? = _
      rw [splice_getElem? _ _ _ (by rw [encodeLE_length, hl2]; omega),
        splice_getElem? _ _ _ (by rw [encodeLE_length]; omega)]
      simp only [encodeLE_length]
      by_cases h1 : i < q
      · rw [if_pos h1]
        by_cases h2 : i < r
        · rw [if_pos h2, hds i hi]
          congr 2; unfold revF; rw [if_pos (Or.inl h2), if_pos (Or.inl (by omega))]
        · by_cases h3 : i < r + 1
          · rw [if_neg h2, if_pos h3]
            have hir : i = r := by omega
            rw [hir, Nat.sub_self, v2]
            simp only [encodeLE, List.getElem?_cons_zero, v1]
            congr 1
            simp only [Nat.toUInt8]
            rw [Nat.mod_eq_of_lt (by have := hf q; omega)]
          · rw [if_neg h2, if_neg (by omega), hds i hi]
            congr 2; unfold revF
            rw [if_neg (by omega), if_neg (by omega)]
      · by_cases h4 : i < q + 1
        · rw [if_neg h1, if_pos h4]
          have hiq : i = q := by omega
          rw [hiq, Nat.sub_self, v4]
          simp only [encodeLE, List.getElem?_cons_zero, v3]
          congr 1
          simp only [Nat.toUInt8]
          rw [Nat.mod_eq_of_lt (by have := hf r; omega)]
        · rw [if_neg h1, if_neg h4]
          rw [if_neg (by omega), if_neg (by omega), hds i hi]
          congr 2; unfold revF
          rw [if_pos (Or.inr (by omega)), if_pos (Or.inr (by omega))]
    · intro x hx
      show (s2.mem.upd 10004 db3) x = _
      rw [Mem.upd_ne _ _ hx]; show (s1.mem.upd 10004 db2) x = _; rw [Mem.upd_ne _ _ hx]; exact hfr x hx
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := RevInv mm f nd s0) (Q := RevInv mm f nd s0 0)
    (n := nd / 2) (s := s1) hinv hstep (by
      intro s hs
      have l5s : s.locals 5 = some (.int ⟨32, true⟩ nd) := by rw [hs.2.2.2.1 5 (by decide) (by decide)]; exact l5
      have hdivE := EvE.bin (p := Gen.prog) (EvE.var l5s) (EvE.const (.int ⟨32, true⟩ 2)) (i32_div2_val nd (by omega))
      have hlt := EvE.bin (p := Gen.prog) (EvE.var hs.2.1) hdivE (i32_lt_val (nd / 2 - 0) (nd / 2) (by omega) (by omega))
      rw [show decide (nd / 2 - 0 < nd / 2) = false from by simp] at hlt
      exact ⟨s, by unfold revBody; exact ExS.ite hlt (bc := false) (truthy_boolVal false) ExS.brk, hs⟩)

/-- After the full reversal, `ds[i]` is the `i`-th digit from the top. -/
theorem revF_full (f : Nat → Nat) (nd i : Nat) (hi : i < nd) : revF f nd (nd / 2) i = f (nd - 1 - i) := by
  unfold revF
  by_cases h : i < nd / 2 ∨ nd - nd / 2 ≤ i
  · rw [if_pos h]
  · rw [if_neg h]; congr 1; omega

end Obj.C.Proofs
