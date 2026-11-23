import Mathlib.Tactic
import Obj.C.Proofs.ObjW2EmitMain
import Obj.C.Proofs.ObjBnDparts
import Obj.C.Proofs.ObjBnDecExp
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_fmt_real_bits` (fid 79): the formatter entry point

Statics: the writer `w` (1103), the parts `p` (1104), `digits` (1105), `k10` (1106),
`dexp` (1107). -/

/-- **The bytes `tobj_fmt_real_bits` prints** for the bit pattern `bits`, given the
    decimal exponent `K` of a finite nonzero value. -/
def fmtOut (bits : Nat) (K : Int) : List Nat :=
  let d := dpOf bits
  if d.nan ≠ 0 ∨ d.inf ≠ 0 ∨ d.z ≠ 0 then [48] else
    emitModel (d.neg ≠ 0) (rdQ (roundHalfUp (rdNS d.m d.e K) (rdDS d.e K)))
      (rdE K (roundHalfUp (rdNS d.m d.e K) (rdDS d.e K)))

theorem dpOf_flags (bits : Nat) (hb : bits < 18446744073709551616) :
    (dpOf bits).neg ≤ 1 ∧ (dpOf bits).nan ≤ 1 ∧ (dpOf bits).inf ≤ 1 ∧ (dpOf bits).z ≤ 1 := by
  have : bits / 2 ^ 63 ≤ 1 := by omega
  simp only [dpOf]
  split_ifs <;> simp <;> omega

theorem dpOf_finite (bits : Nat) (h : (dpOf bits).nan = 0 ∧ (dpOf bits).inf = 0 ∧ (dpOf bits).z = 0) :
    1 ≤ (dpOf bits).m ∧ (dpOf bits).m < 2 ^ 53 ∧ -1074 ≤ (dpOf bits).e ∧ (dpOf bits).e ≤ 971 := by
  have hfr : bits % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have hex : (bits / 2 ^ 52) % 2048 < 2048 := Nat.mod_lt _ (by norm_num)
  have h52 : (2 : Nat) ^ 53 = 2 * 2 ^ 52 := by rw [pow_succ]; ring
  generalize hF : bits % 2 ^ 52 = fr at hfr
  generalize hE : (bits / 2 ^ 52) % 2048 = ex at hex
  have hd : dpOf bits = (if ex = 2047 then
      (if fr ≠ 0 then ⟨bits / 2 ^ 63, 0, -1074, 0, 1, 0⟩ else ⟨bits / 2 ^ 63, 0, -1074, 0, 0, 1⟩)
    else if ex = 0 then
      (if fr = 0 then ⟨bits / 2 ^ 63, 0, -1074, 1, 0, 0⟩ else ⟨bits / 2 ^ 63, fr, -1074, 0, 0, 0⟩)
    else ⟨bits / 2 ^ 63, fr + 2 ^ 52, (ex : Int) - 1075, 0, 0, 0⟩) := by
    rw [← hF, ← hE]; rfl
  rw [hd] at h ⊢
  by_cases h1 : ex = 2047
  · rw [if_pos h1] at h; by_cases h2 : fr ≠ 0
    · rw [if_pos h2] at h; exact absurd h.1 (by simp)
    · rw [if_neg h2] at h; exact absurd h.2.1 (by simp)
  · rw [if_neg h1] at h ⊢
    by_cases h3 : ex = 0
    · rw [if_pos h3] at h ⊢
      by_cases h4 : fr = 0
      · rw [if_pos h4] at h; exact absurd h.2.2 (by simp)
      · rw [if_neg h4]
        exact ⟨by show 1 ≤ fr; omega, by show fr < 2 ^ 53; omega, by show (-1074 : Int) ≤ -1074; omega,
          by show (-1074 : Int) ≤ 971; omega⟩
    · rw [if_neg h3]
      exact ⟨by show 1 ≤ fr + 2 ^ 52; omega, by show fr + 2 ^ 52 < 2 ^ 53; omega,
        by show (-1074 : Int) ≤ (ex : Int) - 1075; omega, by show (ex : Int) - 1075 ≤ 971; omega⟩

theorem rdQ_lt (q : Nat) (h : q ≤ 10 ^ 17) : rdQ q < 10 ^ 17 := by
  unfold rdQ; split
  · assumption
  · have : q = 10 ^ 17 := by omega
    subst this; norm_num

theorem rdE_range (K : Int) (q : Nat) : K - 16 ≤ rdE K q ∧ rdE K q ≤ K - 15 := by
  unfold rdE; split <;> omega

/-- The writer after `w.buf = buf; w.cap = cap; w.len = 0`. -/
theorem w2_init (m : Mem) (wblk : Block) (hm : m 1103 = some wblk) (hl : 24 ≤ wblk.length)
    (bufv : Val) (cap : Nat) (hcap : cap < 18446744073709551616) (blk0 : Block)
    (hbuf : bufv = .null ∨ ∃ bb, bufv = .ptr bb 0 ∧ bb ≠ 1103 ∧ bb < 4294967295 ∧ cap ≤ blk0.length ∧
      m bb = some blk0) (s : State) (hs : s.mem = m) (hro : s.ro = false)
    (l0 : s.locals 0 = some bufv) (l1 : s.locals 1 = some (.int ⟨64, false⟩ cap)) :
    ∃ m', ExS Gen.prog s (.seq (.store .ptr (.field (.const (.ptr 1103 0)) 0) (.var 0))
        (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 8) (.var 1))
          (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 16)
            (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))))) .normal { s with mem := m' } ∧
      W2 m' 1103 bufv cap blk0 [] ∧ ∀ x, x ≠ 1103 → m' x = m x := by
  subst hs
  let w1 := splice wblk 0 (encodeLE 8 (ptrPack bufv))
  let w2 := splice w1 8 (encodeLE 8 cap)
  let w3 := splice w2 16 (encodeLE 8 0)
  have hl1 : w1.length = wblk.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hl2 : w2.length = wblk.length := by
    show (splice w1 8 _).length = _; rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hl1]
  have hl3 : w3.length = wblk.length := by
    show (splice w2 16 _).length = _; rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hl2]
  have hf0 : EvE Gen.prog s (.field (.const (.ptr 1103 0)) 0) (.ptr 1103 0) := fa_at s _ 1103 0 wblk (EvE.const _) hm (by omega)
  have hst1 : C.store s.mem .ptr (.ptr 1103 0) bufv = .ok (s.mem.upd 1103 w1) := by
    simp only [C.store]
    cases bufv <;> exact writeBytes_eq s.mem 1103 0 wblk hm _ (by rw [encodeLE_length]; omega)
  have e1 := ExS.store (p := Gen.prog) (ty := .ptr) hf0 (EvE.var l0) hro hst1
  let t1 : State := { s with mem := s.mem.upd 1103 w1 }
  have hm1 : t1.mem 1103 = some w1 := (Mem.upd_same _ _ _ : (s.mem.upd 1103 w1) 1103 = some w1)
  have hst2 := store_int t1.mem 1103 8 w1 hm1 ⟨64, false⟩ cap (by simp [IntTy.bytes]; omega)
  have e2 := ExS.store (p := Gen.prog) (s := t1) (ty := .int ⟨64, false⟩)
    (fa_at t1 _ 1103 8 w1 (EvE.const _) hm1 (by omega)) (EvE.var l1) hro (by simpa [IntTy.bytes] using hst2)
  let t2 : State := { t1 with mem := t1.mem.upd 1103 w2 }
  have hm2 : t2.mem 1103 = some w2 := (Mem.upd_same _ _ _ : (t1.mem.upd 1103 w2) 1103 = some w2)
  have hst3 := store_int t2.mem 1103 16 w2 hm2 ⟨64, false⟩ 0 (by simp [IntTy.bytes]; omega)
  have hc0 : EvE Gen.prog t2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (by simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus])
  have e3 := ExS.store (p := Gen.prog) (s := t2) (ty := .int ⟨64, false⟩)
    (fa_at t2 _ 1103 16 w2 (EvE.const _) hm2 (by omega)) hc0 hro (by simpa [IntTy.bytes] using hst3)
  refine ⟨t2.mem.upd 1103 w3, ExS.seq e1 (ExS.seq e2 e3), ⟨⟨w3, Mem.upd_same _ _ _, by omega, ?_, ?_, ?_⟩, hcap, ?_⟩, ?_⟩
  · show ((splice w2 16 (encodeLE 8 0)).drop 0).take 8 = _
    rw [field_other w2 16 (encodeLE 8 0) 0 8 (by rw [encodeLE_length, hl2]; omega) (Or.inl (by omega))]
    show ((splice w1 8 (encodeLE 8 cap)).drop 0).take 8 = _
    rw [field_other w1 8 (encodeLE 8 cap) 0 8 (by rw [encodeLE_length, hl1]; omega) (Or.inl (by omega))]
    have := field_same wblk 0 (encodeLE 8 (ptrPack bufv)) (by rw [encodeLE_length]; omega)
    rw [encodeLE_length] at this; exact this
  · show ((splice w2 16 (encodeLE 8 0)).drop 8).take 8 = _
    rw [field_other w2 16 (encodeLE 8 0) 8 8 (by rw [encodeLE_length, hl2]; omega) (Or.inl (by omega))]
    have := field_same w1 8 (encodeLE 8 cap) (by rw [encodeLE_length, hl1]; omega)
    rw [encodeLE_length] at this; exact this
  · show ((splice w2 16 (encodeLE 8 0)).drop 16).take 8 = _
    have := field_same w2 16 (encodeLE 8 0) (by rw [encodeLE_length, hl2]; omega)
    rw [encodeLE_length] at this; rw [this]; rfl
  · rcases hbuf with h | ⟨bb, rfl, hb1, hb2, hb3, hb4⟩
    · exact Or.inl h
    · refine Or.inr ⟨bb, rfl, hb1, hb2, hb3, ?_⟩
      show (t2.mem.upd 1103 w3) bb = _
      rw [Mem.upd_ne _ _ hb1]; show (t1.mem.upd 1103 w2) bb = _
      rw [Mem.upd_ne _ _ hb1]; show (s.mem.upd 1103 w1) bb = _
      rw [Mem.upd_ne _ _ hb1, hb4]; simp [bytesOf, splice_nil]
  · intro x hx
    show (t2.mem.upd 1103 w3) x = _
    rw [Mem.upd_ne _ _ hx]; show (t1.mem.upd 1103 w2) x = _
    rw [Mem.upd_ne _ _ hx]; show (s.mem.upd 1103 w1) x = _
    rw [Mem.upd_ne _ _ hx]

def ZB : Stmt := .call none 77 [(.const (.ptr 1103 0)), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))]
def RETL : Stmt := .ret (some (.load (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 16)))

theorem fmt_body : Gen.tobj_fmt_real_bits.body =
    .seq (.store .ptr (.field (.const (.ptr 1103 0)) 0) (.var 0))
      (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 8) (.var 1))
        (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 16) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.call none 72 [(.var 2), (.const (.ptr 1104 0))])
            (.seq (.ite (.lor (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 24))
                (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 28))) (.seq ZB RETL) .skip)
              (.seq (.ite (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 20)) (.seq ZB RETL) .skip)
                (.seq (.call (some 8) 75 [(.const (.ptr 1104 0)), (.const (.ptr 1106 0))])
                  (.seq (.ite (.var 8) (.call (some 8) 76 [(.const (.ptr 1104 0)), (.load (.int ⟨32, true⟩) (.const (.ptr 1106 0))),
                      (.const (.ptr 1105 0)), (.const (.ptr 1107 0))]) .skip)
                    (.seq (.ite (.un .lnot ⟨32, true⟩ (.var 8)) (.seq ZB RETL) .skip)
                      (.seq (.call none 78 [(.const (.ptr 1103 0)), (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 0)),
                          (.const (.ptr 1105 0)), (.load (.int ⟨32, true⟩) (.const (.ptr 1107 0)))])
                        RETL))))))))) := rfl

theorem runOut_len' (G : Nat → List Nat) (hG : ∀ i, (G i).length ≤ 2) (lo i : Nat) :
    (runOut G lo i).length ≤ 2 * i := by
  by_cases h : lo ≤ i
  · have := runOut_len G hG lo i h; omega
  · simp [runOut, show i - lo = 0 from by omega]

theorem expOut_len (x : Nat) (hx : x < 1000) : (expOut x).length ≤ 3 := by
  unfold expOut; rw [List.length_reverse, expP_length, expL_length]
  have := nDig_le 3 x (by norm_num; omega); split <;> omega

/-- The printed text is short (at most a few dozen bytes). -/
theorem emitModel_len (neg : Bool) (D : Nat) (dexp : Int) (hD : D < 10 ^ 17) (he : -400 ≤ dexp ∧ dexp ≤ 400) :
    (emitModel neg D dexp).length ≤ 200 := by
  unfold emitModel
  by_cases hD0 : D = 0
  · rw [if_pos hD0]; simp
  rw [if_neg hD0]
  have hnd := nDig_le 17 D hD
  set g := msd D (nDig D)
  set n := trimN g (nDig D)
  have htr : n ≤ 17 := by
    have := (trimN_pos g (nDig D) (by rw [nDig_pos D hD0]; omega)).2; omega
  set e : Int := dexp + ((nDig D - 1 : Nat) : Int) with he'
  have h2 : ∀ a b, (runOut (gD g) a b).length ≤ 2 * b := fun a b => runOut_len' _ (fun _ => by simp [gD]) a b
  have h3 : ∀ a b, (runOut zG a b).length ≤ 2 * b := fun a b => runOut_len' _ (fun _ => by simp [zG]) a b
  have key : (tailM g n e).length ≤ 150 := by
    unfold tailM
    by_cases hp : -4 ≤ e ∧ e < 17
    · rw [if_pos hp]
      by_cases hn : e < 0
      · rw [if_pos hn]; unfold plainNeg; simp only [List.length_append]
        have := h3 0 ((-e).toNat - 1); have := h2 0 n
        simp only [List.length_cons, List.length_nil]; omega
      · rw [if_neg hn]; unfold plainPos; simp only [List.length_append]
        have := runOut_len' _ (g6_len g n e.toNat) 0 n
        have := h3 n (max n (e.toNat + 1))
        omega
    · rw [if_neg hp]; unfold sciT; simp only [List.length_append]
      have := expOut_len e.natAbs (by omega)
      have h4 : (if 1 < n then 46 :: runOut (gD g) 1 n else []).length ≤ 1 + 2 * 17 := by
        split
        · simp only [List.length_cons]; have := h2 1 n; omega
        · simp
      have h5 : (if e < 0 then [45] else [43]).length = 1 := by split <;> simp
      simp only [List.length_cons, List.length_nil] at h4 h5 ⊢; omega
  have hs : (if neg = true then [45] else ([] : List Nat)).length ≤ 1 := by split <;> simp
  rw [List.length_append]; omega

/-- Blocks the formatter owns (bignum statics, its own statics, the emitter's arrays). -/
def FmtStatic (b : Nat) : Prop := (1002 ≤ b ∧ b ≤ 1014) ∨ (1103 ≤ b ∧ b ≤ 1107) ∨ b = 10004 ∨ b = 10020

theorem zb_ret (s : State) (bufv : Val) (cap : Nat) (blk0 : Block) (hro : s.ro = false)
    (hW : W2 s.mem 1103 bufv cap blk0 []) :
    ∃ m', ExS Gen.prog s (.seq ZB RETL) (.ret (some (.int ⟨64, false⟩ 1))) { s with mem := m' } ∧
      W2 m' 1103 bufv cap blk0 [48] ∧ W2Fr 1103 bufv s.mem m' := by
  obtain ⟨m', hc, hW', hfr⟩ := w2_byte_call s _ _ 1103 bufv cap blk0 [] 48 (EvE.const _)
    (chr_const_eval s 48 (by norm_num)) hro hW (by norm_num)
  have hW2 := hW'
  obtain ⟨⟨wblk, hmw, hlw, _, _, hb16⟩, _⟩ := hW2
  have hld : EvE Gen.prog { s with mem := m' } (.load (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 16))
      (.int ⟨64, false⟩ 1) :=
    EvE.load (fa_at _ _ 1103 16 wblk (EvE.const _) hmw (by omega))
      (load_u64_w2 m' 1103 16 wblk 1 hmw (by omega) (by simpa using hb16) (by norm_num))
  exact ⟨m', ExS.seq hc (by unfold RETL; exact ExS.ret hld), by simpa using hW', hfr⟩

/-- **`tobj_fmt_real_bits` refines `fmtOut`** (snprintf contract): it returns the
    full length of `fmtOut bits K`, writes its first `cap` bytes to `buf`, and `K` is
    the decimal exponent of the value when it is finite and nonzero. -/
theorem tobj_fmt_real_bits_rep (mm : Mem) (bufv : Val) (cap : Nat) (blk0 : Block) (bits : Nat)
    (hbits : bits < 18446744073709551616) (hcap : cap < 18446744073709551616)
    (hbuf : bufv = .null ∨ ∃ bb, bufv = .ptr bb 0 ∧ bb < 4294967295 ∧ cap ≤ blk0.length ∧
      mm bb = some blk0 ∧ ¬ FmtStatic bb)
    (hbn : ∀ b, 1002 ≤ b ∧ b ≤ 1014 → ∃ blk, mm b = some blk ∧ 260 ≤ blk.length)
    (h03 : ∃ blk, mm 1103 = some blk ∧ 24 ≤ blk.length) (h04 : ∃ blk, mm 1104 = some blk ∧ 32 ≤ blk.length)
    (h05 : ∃ blk, mm 1105 = some blk ∧ 260 ≤ blk.length) (h06 : ∃ blk, mm 1106 = some blk ∧ 4 ≤ blk.length)
    (h07 : ∃ blk, mm 1107 = some blk ∧ 4 ≤ blk.length) (h4 : ∃ blk, mm 10004 = some blk ∧ 19 ≤ blk.length)
    (h20 : ∃ blk, mm 10020 = some blk ∧ 8 ≤ blk.length) :
    ∃ s' K, ExS Gen.prog ⟨frameLocals Gen.tobj_fmt_real_bits.params [bufv, .int ⟨64, false⟩ cap,
        .int ⟨64, false⟩ bits], mm, false⟩ Gen.tobj_fmt_real_bits.body
        (.ret (some (.int ⟨64, false⟩ (fmtOut bits K).length))) s' ∧
      W2 s'.mem 1103 bufv cap blk0 (fmtOut bits K) ∧
      ((dpOf bits).nan = 0 → (dpOf bits).inf = 0 → (dpOf bits).z = 0 →
        0 ≤ cmpPow10Spec (dpOf bits).m (dpOf bits).e K ∧ cmpPow10Spec (dpOf bits).m (dpOf bits).e (K + 1) < 0 ∧
        -324 ≤ K ∧ K ≤ 308) ∧
      (∀ y, ¬ FmtStatic y → (∀ bb, bufv = .ptr bb 0 → y ≠ bb) → s'.mem y = mm y) := by
  obtain ⟨b03, hm03, hl03⟩ := h03
  obtain ⟨b04, hm04, hl04⟩ := h04
  let s0 : State := ⟨frameLocals Gen.tobj_fmt_real_bits.params [bufv, .int ⟨64, false⟩ cap,
    .int ⟨64, false⟩ bits], mm, false⟩
  have l0 : s0.locals 0 = some bufv := by
    simp [s0, frameLocals, Gen.tobj_fmt_real_bits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ cap) := by
    simp [s0, frameLocals, Gen.tobj_fmt_real_bits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int ⟨64, false⟩ bits) := by
    simp [s0, frameLocals, Gen.tobj_fmt_real_bits, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hbb : ∀ bb, bufv = .ptr bb 0 → ¬ FmtStatic bb := by
    intro bb hb; rcases hbuf with h | ⟨bb', h1, _, _, _, h5⟩
    · rw [h] at hb; cases hb
    · rw [h1] at hb; cases hb; exact h5
  have hbk : ∀ b, b = 1008 ∨ b = 10004 ∨ b = 10020 → BlkOK 1103 bufv b := by
    intro b hb
    refine ⟨by rcases hb with rfl | rfl | rfl <;> decide, fun bb h e => hbb bb h ?_⟩
    subst e; unfold FmtStatic; rcases hb with rfl | rfl | rfl <;> simp
  have hnb : ∀ y bb, bufv = .ptr bb 0 → FmtStatic y → y ≠ bb := by
    intro y bb hb hy e; subst e; exact hbb y hb hy
  -- writer setup
  obtain ⟨m1, hS, hW1, hfr1⟩ := w2_init mm b03 hm03 hl03 bufv cap hcap blk0 (by
      rcases hbuf with h | ⟨bb, h1, h2, h3, h4', h5⟩
      · exact Or.inl h
      · exact Or.inr ⟨bb, h1, fun e => h5 (by subst e; unfold FmtStatic; omega), h2, h3, h4'⟩)
    s0 rfl rfl l0 l1
  obtain ⟨tA, hA1, hA'⟩ := dm_seq_inv hS
  obtain ⟨tB, hA2, hA3⟩ := dm_seq_inv hA'
  let s1 : State := { s0 with mem := m1 }
  -- dparts_of_bits(bits, &p)
  have hm04' : s1.mem 1104 = some b04 := by show m1 1104 = _; rw [hfr1 1104 (by decide)]; exact hm04
  obtain ⟨sD, oD, hrD, hoD, ⟨bP, hmP, hlP, hcP⟩, hfrD⟩ := tobj_dparts_of_bits_refines s1.mem 1104 b04 bits hm04' hl04 hbits
  have hcD : ExS Gen.prog s1 (.call none 72 [(.var 2), (.const (.ptr 1104 0))]) .normal { s1 with mem := sD.mem } :=
    bn_call_void_or (EvArgs.cons (EvE.var l2) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrD hoD
  let s2 : State := { s1 with mem := sD.mem }
  have hW2 : W2 s2.mem 1103 bufv cap blk0 [] :=
    w2_congr _ _ 1103 bufv cap blk0 [] hW1 (hfrD 1103 (by decide))
      (fun bb hb => hfrD bb (fun e => hbb bb hb (by subst e; unfold FmtStatic; omega)))
  obtain ⟨hneg1, hnan1, hinf1, hz1⟩ := dpOf_flags bits hbits
  set d := dpOf bits with hd
  obtain ⟨cneg, cm, ce, cz, cnan, cinf⟩ := hcP
  have ld : ∀ (o v : Nat), (bP.drop o).take 4 = encodeLE 4 v → v < 4294967296 → o + 4 ≤ 32 →
      EvE Gen.prog s2 (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) o)) (.int ⟨32, true⟩ v) :=
    fun o v h hv ho => EvE.load (fa_at s2 _ 1104 o bP (EvE.const _) hmP (by omega))
      (load_i32_at s2.mem 1104 o bP v hmP (by omega) h hv)
  have hfr2 : ∀ y, y ≠ 1103 → y ≠ 1104 → s2.mem y = mm y := by
    intro y a b; show sD.mem y = _; rw [hfrD y b]; exact hfr1 y a
  have hpre : ∀ T o t', ExS Gen.prog s2 T o t' → ExS Gen.prog s0 (.seq (.store .ptr (.field (.const (.ptr 1103 0)) 0) (.var 0))
      (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 8) (.var 1))
        (.seq (.store (.int ⟨64, false⟩) (.field (.const (.ptr 1103 0)) 16) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.call none 72 [(.var 2), (.const (.ptr 1104 0))]) T)))) o t' := by
    intro T o t' h
    exact ExS.seq hA1 (ExS.seq hA2 (ExS.seq hA3 (ExS.seq hcD h)))
  rw [fmt_body]
  -- NaN / Inf
  by_cases hni : d.nan ≠ 0 ∨ d.inf ≠ 0
  · have hlor : EvE Gen.prog s2 (.lor (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 24))
        (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 28))) (boolVal true) := by
      by_cases h1 : d.nan ≠ 0
      · exact EvE.lor_true (ld 24 _ cnan (by omega) (by norm_num)) (by simp [truthy, h1])
      · have h2 : d.inf ≠ 0 := by tauto
        exact EvE.lor_false (ld 24 _ cnan (by omega) (by norm_num)) (by simp [truthy]; omega)
          (ld 28 _ cinf (by omega) (by norm_num)) (by simp [truthy, h2])
    obtain ⟨m', hz, hW', hfr'⟩ := zb_ret s2 bufv cap blk0 rfl hW2
    have hout : fmtOut bits 0 = [48] := by simp only [fmtOut, ← hd]; rw [if_pos (by tauto)]
    refine ⟨{ s2 with mem := m' }, 0, ?_, ?_, ?_, ?_⟩
    · rw [hout]; exact hpre _ _ _ (ExS.seq_ret (ExS.ite hlor (bc := true) (truthy_boolVal true) hz))
    · rw [hout]; exact hW'
    · intro h1 h2 _; exfalso; tauto
    · intro y hy hb
      show m' y = _
      rw [hfr' y (fun e => hy (by subst e; unfold FmtStatic; omega)) hb,
        hfr2 y (fun e => hy (by subst e; unfold FmtStatic; omega)) (fun e => hy (by subst e; unfold FmtStatic; omega))]
  push_neg at hni
  have hlor : EvE Gen.prog s2 (.lor (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 24))
      (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 28))) (boolVal false) :=
    EvE.lor_false (ld 24 _ cnan (by omega) (by norm_num)) (by simp [truthy, hni.1])
      (ld 28 _ cinf (by omega) (by norm_num)) (by simp [truthy, hni.2])
  -- zero
  by_cases hz0 : d.z ≠ 0
  · obtain ⟨m', hzr, hW', hfr'⟩ := zb_ret s2 bufv cap blk0 rfl hW2
    have hout : fmtOut bits 0 = [48] := by simp only [fmtOut, ← hd]; rw [if_pos (Or.inr (Or.inr hz0))]
    refine ⟨{ s2 with mem := m' }, 0, ?_, ?_, ?_, ?_⟩
    · rw [hout]; exact hpre _ _ _ (ExS.seq (ExS.ite hlor (bc := false) (truthy_boolVal false) ExS.skip)
        (ExS.seq_ret (ExS.ite (ld 20 _ cz (by omega) (by norm_num)) (bc := true) (by simp [truthy, hz0]) hzr)))
    · rw [hout]; exact hW'
    · intro _ _ h3; exfalso; exact hz0 h3
    · intro y hy hb
      show m' y = _
      rw [hfr' y (fun e => hy (by subst e; unfold FmtStatic; omega)) hb,
        hfr2 y (fun e => hy (by subst e; unfold FmtStatic; omega)) (fun e => hy (by subst e; unfold FmtStatic; omega))]
  push_neg at hz0
  have hfs : FmtStatic 1004 := by unfold FmtStatic; omega
  obtain ⟨hm1', hm53', he1', he2'⟩ := dpOf_finite bits ⟨hni.1, hni.2, hz0⟩
  obtain ⟨b06, hm06, hl06⟩ := h06
  obtain ⟨b05, hm05, hl05⟩ := h05
  obtain ⟨b07, hm07, hl07⟩ := h07
  obtain ⟨db, hm4, hdl⟩ := h4
  obtain ⟨tb, hm20, htl⟩ := h20
  have hblk2 : ∀ b, b = 1002 ∨ b = 1003 ∨ b = 1004 ∨ b = 1005 → ∃ blk, s2.mem b = some blk ∧ 260 ≤ blk.length := by
    intro b hb
    obtain ⟨blk, h, hl⟩ := hbn b (by omega)
    exact ⟨blk, by rw [hfr2 b (by omega) (by omega)]; exact h, hl⟩
  -- k10 = dec_exp(&p)
  obtain ⟨sE, K, hrE, hK1, hK2, hK3, hK4, hmE, hfrE, hblkE⟩ :=
    tobj_dec_exp_rep s2.mem 1104 1106 bP b06 d hmP (by omega) ⟨cneg, cm, ce, cz, cnan, cinf⟩ hm1' hm53'
      ⟨he1', he2'⟩ (by rw [hfr2 1106 (by decide) (by decide)]; exact hm06) hl06 (by decide) (by decide) (by decide) hblk2
  have hcE : ExS Gen.prog s2 (.call (some 8) 75 [(.const (.ptr 1104 0)), (.const (.ptr 1106 0))]) .normal
      { s2 with mem := sE.mem, locals := s2.locals.upd 8 (.int ⟨32, true⟩ 1) } :=
    ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil)) rfl rfl hrE
  let s3 : State := { s2 with mem := sE.mem, locals := s2.locals.upd 8 (.int ⟨32, true⟩ 1) }
  have l8 : s3.locals 8 = some (.int ⟨32, true⟩ 1) := by simp [s3, Locals.upd]
  have hfr3 : ∀ y, y ≠ 1106 → y ≠ 1002 → y ≠ 1003 → y ≠ 1004 → y ≠ 1005 → s3.mem y = s2.mem y := hfrE
  have hmP3 : s3.mem 1104 = some bP := by rw [hfr3 1104 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hmP
  have hl6E : (splice b06 0 (encodeLE 4 (w32 K))).length = b06.length := splice_length _ _ _ (by rw [encodeLE_length]; omega)
  have hkE : EvE Gen.prog s3 (.load (.int ⟨32, true⟩) (.const (.ptr 1106 0))) (.int ⟨32, true⟩ (w32 K)) := by
    refine EvE.load (EvE.const _) (load_i32_at s3.mem 1106 0 _ (w32 K) hmE (by omega) ?_ (by unfold w32 IntTy.wrap; simp [IntTy.modulus]; omega))
    have := field_same b06 0 (encodeLE 4 (w32 K)) (by rw [encodeLE_length]; omega)
    rw [encodeLE_length] at this; exact this
  -- round_digits(&p, k10, &digits, &dexp)
  have hst3 : ∀ b, RdStatic b → ∃ blk, s3.mem b = some blk ∧ 260 ≤ blk.length := by
    intro b hb
    unfold RdStatic at hb
    by_cases h45 : b = 1004 ∨ b = 1005
    · exact hblkE b (by omega)
    · obtain ⟨blk, h, hl⟩ := hbn b (by omega)
      exact ⟨blk, by rw [hfr3 b (by omega) (by omega) (by omega) (by omega) (by omega), hfr2 b (by omega) (by omega)]; exact h, hl⟩
  have hm05' : s3.mem 1105 = some b05 := by
    rw [hfr3 1105 (by decide) (by decide) (by decide) (by decide) (by decide), hfr2 1105 (by decide) (by decide)]; exact hm05
  have hm07' : s3.mem 1107 = some b07 := by
    rw [hfr3 1107 (by decide) (by decide) (by decide) (by decide) (by decide), hfr2 1107 (by decide) (by decide)]; exact hm07
  obtain ⟨sR, hrR, ⟨gR, hmgR, hrgR⟩, hmxR, hfrR⟩ :=
    tobj_round_digits_rep s3.mem 1104 1105 1107 bP b05 b07 d K hmP3 (by omega) ⟨cneg, cm, ce, cz, cnan, cinf⟩
      hm1' hm53' ⟨he1', he2'⟩ hK1 hK2 ⟨hK3, hK4⟩ hm05' hl05 hm07' hl07 hst3
      (fun b hb => by unfold RdStatic at hb; refine ⟨?_, ?_, ?_⟩ <;> omega) (by decide)
  have hcR : ExS Gen.prog s3 (.ite (.var 8) (.call (some 8) 76 [(.const (.ptr 1104 0)), (.load (.int ⟨32, true⟩) (.const (.ptr 1106 0))),
      (.const (.ptr 1105 0)), (.const (.ptr 1107 0))]) .skip) .normal
      { s3 with mem := sR.mem, locals := s3.locals.upd 8 (.int ⟨32, true⟩ 1) } :=
    ExS.ite (EvE.var l8) (bc := true) (by simp [truthy])
      (ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons hkE (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil))))
        rfl rfl hrR)
  let s4 : State := { s3 with mem := sR.mem, locals := s3.locals.upd 8 (.int ⟨32, true⟩ 1) }
  have l8_4 : s4.locals 8 = some (.int ⟨32, true⟩ 1) := by simp [s4, Locals.upd]
  have hnot : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.var 8)) (boolVal false) :=
    EvE.un (v := boolVal false) (EvE.var l8_4) (by simp [evalUn, truthy, boolVal])
  -- emit
  set Q1 := roundHalfUp (rdNS d.m d.e K) (rdDS d.e K) with hQ1
  obtain ⟨hw1, hw2⟩ := rd_window d.m d.e K hK1 hK2
  obtain ⟨hq1, hq2⟩ := rd_q1_window _ _ (rdDS_pos d.e K) hw1 hw2
  have hfr4 : ∀ y, ¬ FmtStatic y → s4.mem y = mm y := by
    intro y hy
    unfold FmtStatic at hy
    show sR.mem y = _
    rw [hfrR y (by omega) (by omega) (by unfold RdStatic; omega), hfr3 y (by omega) (by omega) (by omega) (by omega) (by omega),
      hfr2 y (by omega) (by omega)]
  have hW4 : W2 s4.mem 1103 bufv cap blk0 [] := by
    refine w2_congr _ _ 1103 bufv cap blk0 [] hW2 ?_ ?_
    · show sR.mem 1103 = _
      rw [hfrR 1103 (by decide) (by decide) (by unfold RdStatic; omega), hfr3 1103 (by decide) (by decide) (by decide) (by decide) (by decide)]
    · intro bb hb
      have := hbb bb hb
      unfold FmtStatic at this
      show sR.mem bb = _
      rw [hfrR bb (by omega) (by omega) (by unfold RdStatic; omega), hfr3 bb (by omega) (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨b8, hm8, hl8⟩ := hbn 1008 (by norm_num)
  have hm8_3 : s3.mem 1008 = some b8 := by
    rw [hfr3 1008 (by decide) (by decide) (by decide) (by decide) (by decide), hfr2 1008 (by decide) (by decide)]; exact hm8
  obtain ⟨b8', hm8', hl8'⟩ := ExS.block_len hcR 1008 b8 hm8_3
  have hkeep : ∀ y, y ≠ 1002 → y ≠ 1003 → y ≠ 1004 → y ≠ 1005 → y ≠ 1104 → y ≠ 1103 → ¬ RdStatic y →
      y ≠ 1105 → y ≠ 1106 → y ≠ 1107 → s4.mem y = mm y := by
    intro y a b c d' e f g h i j
    show sR.mem y = _
    rw [hfrR y h j g, hfr3 y i a b c d', hfr2 y f e]
  have hm4_4 : s4.mem 10004 = some db := by
    rw [hkeep 10004 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold RdStatic; omega)
      (by decide) (by decide) (by decide)]; exact hm4
  have hm20_4 : s4.mem 10020 = some tb := by
    rw [hkeep 10020 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold RdStatic; omega)
      (by decide) (by decide) (by decide)]; exact hm20
  have hmP4 : s4.mem 1104 = some bP := by
    show sR.mem 1104 = _; rw [hfrR 1104 (by decide) (by decide) (by unfold RdStatic; omega)]; exact hmP3
  have hnegE : EvE Gen.prog s4 (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 0)) (.int ⟨32, true⟩ d.neg) :=
    EvE.load (fa_at s4 _ 1104 0 bP (EvE.const _) hmP4 (by omega)) (load_i32_at s4.mem 1104 0 bP d.neg hmP4 (by omega) cneg (by omega))
  have hdxE : EvE Gen.prog s4 (.load (.int ⟨32, true⟩) (.const (.ptr 1107 0))) (.int ⟨32, true⟩ (w32 (rdE K Q1))) := by
    refine EvE.load (EvE.const _) (load_i32_at s4.mem 1107 0 _ _ hmxR (by rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; omega)
      ?_ (by unfold w32 IntTy.wrap; simp [IntTy.modulus]; omega))
    have := field_same b07 0 (encodeLE 4 (w32 (rdE K Q1))) (by rw [encodeLE_length]; omega)
    rw [encodeLE_length] at this; exact this
  obtain ⟨hE1, hE2⟩ := rdE_range K Q1
  obtain ⟨sW, oW, hrW, hoW, hWW, hfrW⟩ :=
    tobj_w2_emit_rep s4.mem 1103 bufv cap blk0 [] d.neg 1105 gR (rdQ Q1) (rdE K Q1) hW4 (by norm_num) hmgR hrgR
      (rdQ_lt Q1 hq2) ⟨by omega, by omega⟩ b8' hm8' (by omega) (by decide) db hm4_4 hdl tb hm20_4 htl
      (hbk 1008 (Or.inl rfl)) (hbk 10004 (Or.inr (Or.inl rfl))) (hbk 10020 (Or.inr (Or.inr rfl)))
  have hcW : ExS Gen.prog s4 (.call none 78 [(.const (.ptr 1103 0)), (.load (.int ⟨32, true⟩) (.field (.const (.ptr 1104 0)) 0)),
      (.const (.ptr 1105 0)), (.load (.int ⟨32, true⟩) (.const (.ptr 1107 0)))]) .normal { s4 with mem := sW.mem } :=
    bn_call_void_or (EvArgs.cons (EvE.const _) (EvArgs.cons hnegE (EvArgs.cons (EvE.const _) (EvArgs.cons hdxE EvArgs.nil))))
      rfl rfl hrW hoW
  have hout : fmtOut bits K = emitModel (d.neg ≠ 0) (rdQ Q1) (rdE K Q1) := by
    simp only [fmtOut, ← hd]
    rw [if_neg (by omega)]
  simp only [List.nil_append] at hWW
  have hWW2 := hWW
  obtain ⟨⟨wblk, hmw, hlw, _, _, hb16⟩, _⟩ := hWW2
  have hlenE : (emitModel (d.neg ≠ 0) (rdQ Q1) (rdE K Q1)).length < 18446744073709551616 := by
    have := emitModel_len (d.neg ≠ 0) (rdQ Q1) (rdE K Q1) (rdQ_lt Q1 hq2) ⟨by omega, by omega⟩; omega
  have hret : ExS Gen.prog { s4 with mem := sW.mem } RETL
      (.ret (some (.int ⟨64, false⟩ (emitModel (d.neg ≠ 0) (rdQ Q1) (rdE K Q1)).length))) { s4 with mem := sW.mem } := by
    unfold RETL
    exact ExS.ret (EvE.load (fa_at _ _ 1103 16 wblk (EvE.const _) hmw (by omega))
      (load_u64_w2 sW.mem 1103 16 wblk _ hmw (by omega) hb16 hlenE))
  refine ⟨{ s4 with mem := sW.mem }, K, ?_, ?_, fun _ _ _ => ⟨hK1, hK2, hK3, hK4⟩, ?_⟩
  · rw [hout]
    exact hpre _ _ _ (ExS.seq (ExS.ite hlor (bc := false) (truthy_boolVal false) ExS.skip)
      (ExS.seq (ExS.ite (ld 20 _ cz (by omega) (by norm_num)) (bc := false) (by simp [truthy, hz0]) ExS.skip)
        (ExS.seq hcE (ExS.seq hcR (ExS.seq (ExS.ite hnot (bc := false) (truthy_boolVal false) ExS.skip)
          (ExS.seq hcW hret))))))
  · rw [hout]; exact hWW
  · intro y hy hb
    unfold FmtStatic at hy
    show sW.mem y = _
    rw [hfrW y (by omega) hb (by omega) (by omega) (by omega)]
    exact hfr4 y (by unfold FmtStatic; omega)

end Obj.C.Proofs
