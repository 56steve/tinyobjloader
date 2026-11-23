import Obj.Core.CrScan
import Obj.Core.TessBatch
import Obj.C.Proofs.ObjBnDivmod
/-!
# M2b: MiniC refinement of `tobj_parse_real_bits` and its bignum helpers
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

set_option maxHeartbeats 4000000 in
theorem tobj_bn_low64_run (mm : Mem) (ab : Nat) (blk : Block) (V : Nat) (r : Bool) (hm : mm ab = some blk)
    (hrep : BnRep blk V) :
    ∃ K s', ∀ j, K ≤ j → execStmt Gen.prog j ⟨frameLocals [0] [.ptr ab 0], mm, r⟩ Gen.tobj_bn_low64.body =
      .ok (.ret (some (.int ⟨64, false⟩ (V % 2 ^ 64))), s') := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := hrep
  have c0 : Cell blk 0 4 (L 0) := ⟨by omega, by have := hL 0 (by omega); simpa [bnLimbBytes] using this,
    by have := hLb 0 (by omega); simpa [bnB] using this⟩
  have c1 : Cell blk 4 4 (L 1) := ⟨by omega, by have := hL 1 (by omega); simpa [bnLimbBytes] using this,
    by have := hLb 1 (by omega); simpa [bnB] using this⟩
  have cn : Cell blk 256 4 n := ⟨by omega, hcnt, by omega⟩
  have q0 : ptrAdd mm (.ptr ab 0) 0 = .ok (.ptr ab 0) := by rw [ptrAdd_ptr mm ab 0 0 blk hm (by omega) (by omega)]; rfl
  have q4 : ptrAdd mm (.ptr ab 0) 4 = .ok (.ptr ab 4) := by rw [ptrAdd_ptr mm ab 0 4 blk hm (by omega) (by push_cast; omega)]; rfl
  have n0 : ptrAddN mm (.ptr ab 0) 0 = .ok (.ptr ab 0) := by rw [ptrAddN_ptr mm ab 0 0 blk hm (by omega)]
  have n256 : ptrAddN mm (.ptr ab 0) 256 = .ok (.ptr ab 256) := by rw [ptrAddN_ptr mm ab 0 256 blk hm (by omega)]
  have hl0 : L 0 < 4294967296 := by have := hLb 0 (by omega); simpa [bnB] using this
  have hl1 : L 1 < 4294967296 := by have := hLb 1 (by omega); simpa [bnB] using this
  have hn31 : n < 2147483648 := by omega
  by_cases h1 : 1 < n
  · refine ⟨20, ⟨((frameLocals [0] [.ptr ab 0]).upd 1 (.int ⟨64, false⟩ (L 0))).upd 2 (.int ⟨64, false⟩ (L 1)), mm, r⟩,
      fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 20 := ⟨j - 20, by omega⟩
    have hor : L 0 ||| L 1 * 4294967296 = V % 2 ^ 64 := by
      have e1 : L 1 * 4294967296 = L 1 <<< 32 := by rw [Nat.shiftLeft_eq]
      rw [e1, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hl0), ← e1, ← hv]
      have : ∀ k, 2 ≤ k → bnValF L k % 2 ^ 64 = bnValF L 2 % 2 ^ 64 := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : k < k + 1 + 0 + 1)) with h | h
          · rcases Nat.lt_or_eq_of_le (show 2 ≤ k + 1 from hk) with h' | h'
            · rw [bnValF, Nat.add_mod, ih (by omega)]
              have : L k * bnB ^ k % 2 ^ 64 = 0 := by
                apply Nat.mod_eq_zero_of_dvd
                exact Dvd.dvd.mul_left (by
                  rw [show k = 2 + (k - 2) by omega, pow_add]; exact Dvd.dvd.mul_right (by norm_num [bnB]) _) _
              rw [this]; simp
            · rw [← h']
          · omega
      rw [this n (by omega)]
      have e2 : bnValF L 2 = L 0 + L 1 * 4294967296 := by simp [bnValF, bnB]
      rw [e2, Nat.mod_eq_of_lt (show L 0 + L 1 * 4294967296 < 2 ^ 64 by omega)]; ring
    mc_simp [Gen.tobj_bn_low64, q0, q4, n0, n256, load_int_cell mm ab 0 _ ⟨32, false⟩ blk hm c0,
      load_int_cell mm ab 4 _ ⟨32, false⟩ blk hm c1, load_int_cell mm ab 256 _ ⟨32, true⟩ blk hm cn, hl0, hl1, h1, hor]
  · have hn1 : n = 1 := by have := hN.1; omega
    refine ⟨20, ⟨((frameLocals [0] [.ptr ab 0]).upd 1 (.int ⟨64, false⟩ (L 0))).upd 2 (.int ⟨64, false⟩ 0), mm, r⟩,
      fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 20 := ⟨j - 20, by omega⟩
    have hV : V % 18446744073709551616 = L 0 := by
      rw [← hv, hn1]; simp only [bnValF, pow_zero, mul_one, zero_add]; exact Nat.mod_eq_of_lt (by omega)
    mc_simp [Gen.tobj_bn_low64, q0, q4, n0, n256, load_int_cell mm ab 0 _ ⟨32, false⟩ blk hm c0,
      load_int_cell mm ab 4 _ ⟨32, false⟩ blk hm c1, load_int_cell mm ab 256 _ ⟨32, true⟩ blk hm cn, hl0, hl1, h1, hV]

/-! ## `tobj_bn_bitlen` -/

def blBit (v : Nat) : Expr :=
  .bin .band (some ⟨32, false⟩) (.bin .shr (some ⟨32, false⟩)
    (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
      (.bin .div (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32))) 4))
    (.bin .mod (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32)))) (.const (.int ⟨32, false⟩ 1))

def blL0 : Stmt :=
  .ite (.land (.bin .ge (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 0)))
      (.bin .eq (some ⟨32, false⟩) (blBit 1) (.const (.int ⟨32, false⟩ 0))))
    (.set 1 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 1))
      (.const (.int ⟨32, true⟩ 1))))) .brk

theorem blL0_ast : Gen.tobj_bn_bitlen_loop0 = .loop blL0 .skip := rfl

/-- `(a->d[i/32] >> (i%32)) & 1` for local `v` holding `i`. -/
theorem bit_eval0 (s : State) (ab : Nat) (blk : Block) (L : Nat → Nat) (n i : Nat) (v : Nat)
    (h2 : s.locals 0 = some (.ptr ab 0)) (hm : s.mem ab = some blk) (hlen : 260 ≤ blk.length)
    (hL : BnCells blk L 64) (hLb : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64) (hi : i < 32 * n)
    (hv : s.locals v = some (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.bin .band (some ⟨32, false⟩) (.bin .shr (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
          (.bin .div (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32))) 4))
        (.bin .mod (some ⟨32, true⟩) (.var v) (.const (.int ⟨32, true⟩ 32)))) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ ((bnValF L n / 2 ^ i) % 2)) := by
  have hq : i / 32 < 64 := by omega
  have hdiv := EvE.bin (p := Gen.prog) (EvE.var hv) (EvE.const (.int ⟨32, true⟩ 32)) (i32_div32_val i (by omega))
  have hmod := EvE.bin (p := Gen.prog) (EvE.var hv) (EvE.const (.int ⟨32, true⟩ 32)) (i32_mod32_val i (by omega))
  have hidx := bn_limb_index_e s 0 ab blk (i / 32) _ h2 hm hlen hq hdiv
  have hld := EvE.load hidx (load_u32_at s.mem ab (4 * (i / 32)) blk (L (i / 32)) hm (by omega)
    (hL _ hq) (hLb _ hq))
  have hsh := EvE.bin hld hmod (evalBin_shr_u32 (L (i / 32)) (i % 32) (Nat.mod_lt _ (by norm_num)) (hLb _ hq))
  have hb := EvE.bin hsh (EvE.const (.int ⟨32, false⟩ 1)) (evalBin_band_u32 _ 1)
  rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, and_mask, pow_one,
    bnBit L n i (fun x hx => hLb x (by omega)) hi] at hb
  exact hb


/-- The top-bit scan ends at some `T'` with `a / 2^T' = 0`. -/
theorem bl_loop0 (ab : Nat) (blk : Block) (L : Nat → Nat) (n : Nat)
    (hL : BnCells blk L 64) (hLb : ∀ x, x < 64 → L x < bnB) (hn : n ≤ 64) (hlen : 260 ≤ blk.length) :
    ∀ T s, T ≤ 32 * n → bnValF L n / 2 ^ T = 0 → s.locals 0 = some (.ptr ab 0) →
      s.mem ab = some blk → s.locals 1 = some (.int ⟨32, true⟩ (bcIdx T)) →
      ∃ s' T', ExS Gen.prog s (.loop blL0 .skip) .normal s' ∧ T' ≤ T ∧ bnValF L n / 2 ^ T' = 0 ∧
        (T' = 0 ∨ (bnValF L n / 2 ^ (T' - 1)) % 2 = 1) ∧
        s'.locals 1 = some (.int ⟨32, true⟩ (bcIdx T')) ∧ s'.mem = s.mem ∧ s'.ro = s.ro ∧
        (∀ i, i ≠ 1 → s'.locals i = s.locals i) := by
  intro T
  induction T with
  | zero =>
    intro s _ h0 l2 hm l5
    have hge := EvE.bin (p := Gen.prog) (EvE.var l5) (EvE.const (.int ⟨32, true⟩ 0)) (bcIdx_ge0 0 (by omega))
    simp only [ne_eq, not_true_eq_false, decide_false] at hge
    have hb : ExS Gen.prog s blL0 .brk s := by
      unfold blL0
      exact ExS.ite (EvE.land_false hge (truthy_boolVal false)) (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, 0, ExS.loop_brk hb, le_refl _, h0, Or.inl rfl, l5, rfl, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro s hk h0 l2 hm l5
    have hge := EvE.bin (p := Gen.prog) (EvE.var l5) (EvE.const (.int ⟨32, true⟩ 0)) (bcIdx_ge0 (k + 1) (by omega))
    rw [show decide (k + 1 ≠ 0) = true from by simp] at hge
    have l5' : s.locals 1 = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using l5
    have hbit := bit_eval0 s ab blk L n k 1 l2 hm hlen hL hLb hn (by omega) l5'
    have heq := EvE.bin (p := Gen.prog) hbit (EvE.const (.int ⟨32, false⟩ 0))
      (eq_u32 ((bnValF L n / 2 ^ k) % 2) 0)
    have hsplit : bnValF L n / 2 ^ k = 2 * (bnValF L n / 2 ^ (k + 1)) + (bnValF L n / 2 ^ k) % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
    by_cases hb0 : (bnValF L n / 2 ^ k) % 2 = 0
    · rw [show decide ((bnValF L n / 2 ^ k) % 2 = 0) = true from by simpa using hb0] at heq
      have hland := EvE.land_true hge (truthy_boolVal true) heq (truthy_boolVal true)
      let s1 : State := { s with locals := s.locals.upd 1 (.int ⟨32, true⟩ (bcIdx k)) }
      have hb : ExS Gen.prog s blL0 .normal s1 := by
        unfold blL0
        exact ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.set (bcIdx_dec_eval s 1 k (by omega) l5))
      obtain ⟨s', T', hl, hT', h0', hex', l5'', hm', hro', hlo'⟩ := ih s1 (by omega) (by omega)
        (by simpa [s1, Locals.upd] using l2) hm (by simp [s1, Locals.upd])
      refine ⟨s', T', ExS.loop_next hb (Or.inl rfl) ExS.skip hl, by omega, h0', hex', l5'', hm', hro', ?_⟩
      intro i hi; rw [hlo' i hi]; simp [s1, Locals.upd, hi]
    · rw [show decide ((bnValF L n / 2 ^ k) % 2 = 0) = false from by simpa using hb0] at heq
      have hland := EvE.land_true hge (truthy_boolVal true) heq (truthy_boolVal false)
      have hb : ExS Gen.prog s blL0 .brk s := by
        unfold blL0; exact ExS.ite hland (bc := false) (truthy_boolVal false) ExS.brk
      exact ⟨s, k + 1, ExS.loop_brk hb, le_refl _, h0, Or.inr (by simp only [Nat.add_sub_cancel]; omega), l5, rfl, rfl, fun _ _ => rfl⟩


theorem bitlen_of_scan (V T : Nat) (h0 : V / 2 ^ T = 0) (h1 : T = 0 ∨ (V / 2 ^ (T - 1)) % 2 = 1) :
    T = bitlen V := by
  have hlt : V < 2 ^ T := by
    by_contra h; push_neg at h; have := Nat.div_pos h (Nat.pow_pos (by norm_num : 0 < 2)); omega
  rcases h1 with rfl | h1
  · have : V = 0 := by simpa using hlt
    simp [bitlen, this]
  · have hT : T ≠ 0 := by
      rintro rfl
      have : V = 0 := by simpa using hlt
      subst this; simp at h1
    have hge : 2 ^ (T - 1) ≤ V := by
      by_contra h; push_neg at h; rw [Nat.div_eq_of_lt h] at h1; simp at h1
    have hV : V ≠ 0 := by have := Nat.pow_pos (n := T - 1) (show 0 < 2 by norm_num); omega
    unfold bitlen; rw [if_neg hV]
    have : Nat.log2 V = T - 1 := by
      rw [Nat.log2_eq_iff hV]; refine ⟨hge, ?_⟩; rw [show T - 1 + 1 = T by omega]; exact hlt
    omega

theorem i32_bcIdx_inc (T : Nat) (hT : T < 2147483647) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ (bcIdx T)) (.int ⟨32, true⟩ 1) = .ok (.int ⟨32, true⟩ T) := by
  unfold bcIdx
  by_cases h : T = 0
  · subst h
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
      IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind]
  · rw [if_neg h]
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap,
      IntTy.modulus, IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind,
      show ¬ 2147483648 ≤ T - 1 from by omega]
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2; omega

/-- **`tobj_bn_bitlen`** returns the bit length of the represented value. -/
theorem tobj_bn_bitlen_rep (mm : Mem) (ab : Nat) (blk : Block) (V : Nat) (r : Bool) (hm : mm ab = some blk)
    (hrep : BnRep blk V) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0] [.ptr ab 0], mm, r⟩ Gen.tobj_bn_bitlen.body
      (.ret (some (.int ⟨32, true⟩ (bitlen V)))) s' := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := hrep
  let s0 : State := ⟨frameLocals [0] [.ptr ab 0], mm, r⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by simp [s0, frameLocals]
  have hnE : EvE Gen.prog s0 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
    EvE.load (fa_at s0 (.var 0) ab 256 blk (EvE.var l0) hm (by omega))
      (load_i32_at s0.mem ab 256 blk n hm (by omega) hcnt (by omega))
  have hmul := EvE.bin (p := Gen.prog) hnE (EvE.const (.int ⟨32, true⟩ 32)) (i32_mul32_val n hn)
  have hsub := EvE.bin (p := Gen.prog) hmul (EvE.const (.int ⟨32, true⟩ 1))
    (i32_dec_idx_gen (32 * n + 1) (by omega) (by omega))
  simp only [Nat.add_sub_cancel] at hsub
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int ⟨32, true⟩ (bcIdx (32 * n))) }
  have hS1 : ExS Gen.prog s0 (.set 1 (.bin .sub (some ⟨32, true⟩) (.bin .mul (some ⟨32, true⟩)
      (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.const (.int ⟨32, true⟩ 32)))
      (.const (.int ⟨32, true⟩ 1)))) .normal s1 := ExS.set hsub
  have hVlt : V < bnB ^ n := by rw [← hv]; exact bnValF_lt L n (fun x hx => hLb x (by omega))
  have hzero : V / 2 ^ (32 * n) = 0 := by apply Nat.div_eq_of_lt; rw [pow_mul]; exact hVlt
  obtain ⟨s2, T', hloop, hT', hT0, hex, l12, hm2, hro2, hlo2⟩ :=
    bl_loop0 ab blk L n hL hLb hn hlen (32 * n) s1 (le_refl _) (by rw [hv]; exact hzero)
      (by simpa [s1, Locals.upd] using l0) hm (by simp [s1, Locals.upd])
  rw [hv] at hT0 hex
  have hret : EvE Gen.prog s2 (.bin .add (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨32, true⟩ T') := EvE.bin (EvE.var l12) (EvE.const _) (i32_bcIdx_inc T' (by omega))
  rw [bitlen_of_scan V T' hT0 hex] at hret
  refine ⟨s2, ?_⟩
  show ExS Gen.prog s0 Gen.tobj_bn_bitlen.body _ s2
  simp only [Gen.tobj_bn_bitlen]
  exact ExS.seq hS1 (ExS.seq (by rw [blL0_ast]; exact hloop) (ExS.ret hret))

/-! ## `tobj_cr_quot` -/

/-- Fuel form of an `ExS` fact. -/
theorem exs_fuel {p : Prog} {s : State} {st : Stmt} {o : Outcome} {s' : State} (h : ExS p s st o s') :
    ∃ K, ∀ f, K ≤ f → execStmt p f s st = .ok (o, s') := h

theorem bn_isZero_rep (blk : Block) (V : Nat) (h : BnRep blk V) :
    ∃ n d0, (blk.drop 256).take 4 = encodeLE 4 n ∧ (blk.drop 0).take 4 = encodeLE 4 d0 ∧ n < 2147483648 ∧
      d0 < 4294967296 ∧ bnIsZero n d0 = decide (V = 0) := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn, hv⟩ := h
  refine ⟨n, L 0, hcnt, by have := hL 0 (by omega); simpa [bnLimbBytes] using this, by omega,
    by have := hLb 0 (by omega); simpa [bnB] using this, ?_⟩
  obtain ⟨hn1, htop⟩ := hN
  unfold bnIsZero
  by_cases h1 : n = 1
  · subst h1; rw [← hv]; simp [bnValF]
  · have htop' : L (n - 1) ≠ 0 := by rcases htop with h | h <;> [exact absurd h h1; exact h]
    have hge : L (n - 1) * bnB ^ (n - 1) ≤ V := by
      rw [← hv, show n = (n - 1) + 1 by omega, bnValF]; simp only [Nat.add_sub_cancel]; omega
    have : 0 < V := lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero htop') (Nat.pow_pos (by decide))) hge
    simp [h1]; omega

set_option maxHeartbeats 16000000 in
/-- **`tobj_cr_quot` (s ≥ 0)**: `*q = ⌊N·2^k / D⌋ mod 2^64`, `*sticky = (remainder ≠ 0)`, returns 1. -/
theorem tobj_cr_quot_pos (mm : Mem) (nb dbk qb qo sb so : Nat) (NB DB B5 B6 B7 B8 B4 QB SB : Block) (VN VD k : Nat)
    (hNB : mm nb = some NB) (hDB : mm dbk = some DB) (h5 : mm 1005 = some B5) (h6 : mm 1006 = some B6)
    (h7 : mm 1007 = some B7) (h8 : mm 1008 = some B8) (h4 : mm 1004 = some B4)
    (hl5 : 260 ≤ B5.length) (hl6 : 260 ≤ B6.length) (hl7 : 260 ≤ B7.length) (hl8 : 260 ≤ B8.length)
    (hl4 : 260 ≤ B4.length) (hQ : mm qb = some QB) (hQl : qo + 8 ≤ QB.length) (hS : mm sb = some SB)
    (hSl : so + 4 ≤ SB.length)
    (hrN : BnRep NB VN) (hrD : BnRep DB VD) (hD1 : 1 ≤ VD) (hk : k < 1984)
    (hfitA : VN * 2 ^ k < bnB ^ 63) (hfitB : VD < bnB ^ 63)
    (hdn : nb ≠ 1005 ∧ nb ≠ 1006 ∧ nb ≠ 1007 ∧ nb ≠ 1008 ∧ nb ≠ 1004)
    (hdd : dbk ≠ 1005 ∧ dbk ≠ 1006 ∧ dbk ≠ 1007 ∧ dbk ≠ 1008 ∧ dbk ≠ 1004)
    (hdq : qb ≠ 1005 ∧ qb ≠ 1006 ∧ qb ≠ 1007 ∧ qb ≠ 1008 ∧ qb ≠ 1004)
    (hds : sb ≠ 1005 ∧ sb ≠ 1006 ∧ sb ≠ 1007 ∧ sb ≠ 1008 ∧ sb ≠ 1004) (hqs : qb ≠ sb) :
    ∃ K s', (∀ j, K ≤ j → execStmt Gen.prog j
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr nb 0, .ptr dbk 0, .int ⟨32, true⟩ k, .ptr qb qo, .ptr sb so], mm, false⟩
      Gen.tobj_cr_quot.body = .ok (.ret (some (.int ⟨32, true⟩ 1)), s')) ∧
      s'.mem qb = some (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64))) ∧
      s'.mem sb = some (splice SB so (encodeLE 4 (if VN * 2 ^ k % VD = 0 then 0 else 1))) ∧
      (∀ x, x ≠ qb → x ≠ sb → x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → s'.mem x = mm x) := by
  obtain ⟨sc1, hc1, ⟨b51, hb51, hr51⟩, hf1⟩ := tobj_bn_copy_rep mm 1005 nb B5 NB VN (Ne.symm hdn.1) h5 hNB hl5 hrN
  obtain ⟨K1, hK1⟩ := exs_fuel hc1
  simp only [params_tobj_bn_copy] at hK1
  have hDB1 : sc1.mem dbk = some DB := by rw [hf1 _ hdd.1, hDB]
  have h61 : sc1.mem 1006 = some B6 := by rw [hf1 _ (by decide), h6]
  obtain ⟨sc2, hc2, ⟨b62, hb62, hr62⟩, hf2⟩ := tobj_bn_copy_rep sc1.mem 1006 dbk B6 DB VD (Ne.symm hdd.2.1) h61 hDB1 hl6 hrD
  obtain ⟨K2, hK2⟩ := exs_fuel hc2
  simp only [params_tobj_bn_copy] at hK2
  have hb52 : sc2.mem 1005 = some b51 := by rw [hf2 _ (by decide), hb51]
  have hk32 : k < 2147483648 := by omega
  obtain ⟨sc3, hc3, ⟨b53, hb53, -, hr53⟩, hf3⟩ := tobj_bn_shl_rep sc2.mem 1005 b51 VN k hb52 hr51 hk hfitA
  obtain ⟨K3, hK3⟩ := exs_fuel hc3
  simp only [params_tobj_bn_shl] at hK3
  have hb63 : sc3.mem 1006 = some b62 := by rw [hf3 _ (by decide), hb62]
  have h73 : sc3.mem 1007 = some B7 := by rw [hf3 _ (by decide), hf2 _ (by decide), hf1 _ (by decide), h7]
  have h83 : sc3.mem 1008 = some B8 := by rw [hf3 _ (by decide), hf2 _ (by decide), hf1 _ (by decide), h8]
  have h43 : sc3.mem 1004 = some B4 := by rw [hf3 _ (by decide), hf2 _ (by decide), hf1 _ (by decide), h4]
  obtain ⟨sc4, o4, hc4, ho4, ⟨bq, hbq, hrq⟩, ⟨br, hbr, hrr⟩, hf4⟩ := tobj_bn_divmod_rep sc3.mem 1007 1008 1005 1006
    B7 B8 b53 b62 B4 (VN * 2 ^ k) VD (by decide) h73 h83 hb53 hb63 h43 hl7 hl8 hl4 hr53 hr62 hD1 hfitB
  obtain ⟨K4, hK4⟩ := exs_fuel hc4
  simp only [params_tobj_bn_divmod] at hK4
  -- the frame down to sc4
  have fr4 : ∀ x, x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → sc4.mem x = mm x := by
    intro x a5 a6 a7 a8 a4; rw [hf4 _ a7 a8 a4, hf3 _ a5, hf2 _ a6, hf1 _ a5]
  have hQ4 : sc4.mem qb = some QB := by rw [fr4 _ hdq.1 hdq.2.1 hdq.2.2.1 hdq.2.2.2.1 hdq.2.2.2.2, hQ]
  have hS4 : sc4.mem sb = some SB := by rw [fr4 _ hds.1 hds.2.1 hds.2.2.1 hds.2.2.2.1 hds.2.2.2.2, hS]
  -- low64 of the quotient (expression call, read-only)
  obtain ⟨K5, s5, hK5⟩ := tobj_bn_low64_run sc4.mem 1007 bq _ true hbq hrq
  have hq64 : store sc4.mem (.int ⟨64, false⟩) (.ptr qb qo) (.int ⟨64, false⟩ ((VN * 2 ^ k / VD) % 2 ^ 64)) =
      .ok (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64)))) :=
    store_int_cell _ qb _ _ ⟨64, false⟩ QB hQ4 (by simp [IntTy.bytes]; omega)
  -- is_zero of the remainder, on the memory after the q store
  have hbr5 : (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64)))) 1008 = some br := by
    rw [Mem.upd_ne _ _ (Ne.symm hdq.2.2.2.1), hbr]
  obtain ⟨nz, d0, hnz, hd0, hnz31, hd032, hiz⟩ := bn_isZero_rep br _ hrr
  have hz := tobj_bn_is_zero_refines _ 1008 nz d0 br true hbr5 (by obtain ⟨h, _⟩ := hrr; exact h) (by omega) hnz31
    hd032 hnz hd0
  obtain ⟨K6, hK6⟩ := exs_fuel hz
  simp only [params_tobj_bn_is_zero] at hK6
  have hS5 : (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64)))) sb = some SB := by
    rw [Mem.upd_ne _ _ (Ne.symm hqs), hS4]
  have hst : store (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64)))) (.int ⟨32, true⟩)
      (.ptr sb so) (.int ⟨32, true⟩ (if VN * 2 ^ k % VD = 0 then 0 else 1)) =
      .ok ((sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64)))).upd sb
        (splice SB so (encodeLE 4 (if VN * 2 ^ k % VD = 0 then 0 else 1)))) :=
    store_int_cell _ sb _ _ ⟨32, true⟩ SB hS5 (by simp [IntTy.bytes]; omega)
  rw [hiz] at hK6
  refine ⟨K1 + K2 + K3 + K4 + K5 + K6 + 60,
    ⟨(frameLocals [0, 1, 2, 3, 4] [.ptr nb 0, .ptr dbk 0, .int ⟨32, true⟩ k, .ptr qb qo, .ptr sb so]).upd 9
      (.int ⟨32, true⟩ 1),
     (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN * 2 ^ k / VD) % 2 ^ 64)))).upd sb
        (splice SB so (encodeLE 4 (if VN * 2 ^ k % VD = 0 then 0 else 1))), false⟩,
    fun j hj => ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + K1 + K2 + K3 + K4 + K5 + K6 + 60 := ⟨j - (K1 + K2 + K3 + K4 + K5 + K6 + 60), by omega⟩
    have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [e64] at hq64 hst hK6 ⊢
    rcases ho4 with rfl | rfl
    all_goals
      mc_simp [Gen.tobj_cr_quot, hK1, hK2, hK3, hK4, hK5, hq64]
      rw [hK6 _ (by omega)]
      by_cases h0 : VN * 2 ^ k % VD = 0 <;> simp [h0, boolVal, truthy, Res.bind] <;> simp [h0] at hst <;>
        simp [hst, Res.bind]
  · show ((sc4.mem.upd qb _).upd sb _) qb = _
    rw [Mem.upd_ne _ _ hqs, Mem.upd_same]
  · show ((sc4.mem.upd qb _).upd sb _) sb = _
    rw [Mem.upd_same]
  · intro x hxq hxs a5 a6 a7 a8 a4
    show ((sc4.mem.upd qb _).upd sb _) x = _
    rw [Mem.upd_ne _ _ hxs, Mem.upd_ne _ _ hxq, fr4 x a5 a6 a7 a8 a4]


theorem binInt_ge0_neg (k : Nat) (hk1 : 1 ≤ k) (hk : k < 1984) :
    binInt .ge ⟨32, true⟩ (.int ⟨32, true⟩ (4294967296 - k)) (.int ⟨32, true⟩ 0) = .ok (boolVal false) := by
  simp [binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind, show 2147483648 ≤ 4294967296 - k from by omega]
  rw [show decide (4294967296 ≤ 4294967296 - k) = false from by simp; omega]

theorem evalUn_neg_neg (k : Nat) (hk1 : 1 ≤ k) (hk : k < 1984) :
    evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ (4294967296 - k)) = .ok (.int ⟨32, true⟩ k) := by
  simp [evalUn, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, Res.bind, show 2147483648 ≤ 4294967296 - k from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2; omega

set_option maxHeartbeats 16000000 in
/-- **`tobj_cr_quot` (s < 0)**: with `s = -k`, `*q = ⌊N / (D·2^k)⌋ mod 2^64`, `*sticky = (remainder ≠ 0)`, returns 1. -/
theorem tobj_cr_quot_neg (mm : Mem) (nb dbk qb qo sb so : Nat) (NB DB B5 B6 B7 B8 B4 QB SB : Block) (VN VD k : Nat)
    (hNB : mm nb = some NB) (hDB : mm dbk = some DB) (h5 : mm 1005 = some B5) (h6 : mm 1006 = some B6)
    (h7 : mm 1007 = some B7) (h8 : mm 1008 = some B8) (h4 : mm 1004 = some B4)
    (hl5 : 260 ≤ B5.length) (hl6 : 260 ≤ B6.length) (hl7 : 260 ≤ B7.length) (hl8 : 260 ≤ B8.length)
    (hl4 : 260 ≤ B4.length) (hQ : mm qb = some QB) (hQl : qo + 8 ≤ QB.length) (hS : mm sb = some SB)
    (hSl : so + 4 ≤ SB.length)
    (hrN : BnRep NB VN) (hrD : BnRep DB VD) (hD1 : 1 ≤ VD) (hk1 : 1 ≤ k) (hk : k < 1984)
    (hfitB : VD * 2 ^ k < bnB ^ 63)
    (hdn : nb ≠ 1005 ∧ nb ≠ 1006 ∧ nb ≠ 1007 ∧ nb ≠ 1008 ∧ nb ≠ 1004)
    (hdd : dbk ≠ 1005 ∧ dbk ≠ 1006 ∧ dbk ≠ 1007 ∧ dbk ≠ 1008 ∧ dbk ≠ 1004)
    (hdq : qb ≠ 1005 ∧ qb ≠ 1006 ∧ qb ≠ 1007 ∧ qb ≠ 1008 ∧ qb ≠ 1004)
    (hds : sb ≠ 1005 ∧ sb ≠ 1006 ∧ sb ≠ 1007 ∧ sb ≠ 1008 ∧ sb ≠ 1004) (hqs : qb ≠ sb) :
    ∃ K s', (∀ j, K ≤ j → execStmt Gen.prog j
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr nb 0, .ptr dbk 0, .int ⟨32, true⟩ (4294967296 - k), .ptr qb qo, .ptr sb so], mm, false⟩
      Gen.tobj_cr_quot.body = .ok (.ret (some (.int ⟨32, true⟩ 1)), s')) ∧
      s'.mem qb = some (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64))) ∧
      s'.mem sb = some (splice SB so (encodeLE 4 (if VN % (VD * 2 ^ k) = 0 then 0 else 1))) ∧
      (∀ x, x ≠ qb → x ≠ sb → x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → s'.mem x = mm x) := by
  obtain ⟨sc1, hc1, ⟨b51, hb51, hr51⟩, hf1⟩ := tobj_bn_copy_rep mm 1005 nb B5 NB VN (Ne.symm hdn.1) h5 hNB hl5 hrN
  obtain ⟨K1, hK1⟩ := exs_fuel hc1
  simp only [params_tobj_bn_copy] at hK1
  have hDB1 : sc1.mem dbk = some DB := by rw [hf1 _ hdd.1, hDB]
  have h61 : sc1.mem 1006 = some B6 := by rw [hf1 _ (by decide), h6]
  obtain ⟨sc2, hc2, ⟨b62, hb62, hr62⟩, hf2⟩ := tobj_bn_copy_rep sc1.mem 1006 dbk B6 DB VD (Ne.symm hdd.2.1) h61 hDB1 hl6 hrD
  obtain ⟨K2, hK2⟩ := exs_fuel hc2
  simp only [params_tobj_bn_copy] at hK2
  have hk32 : k < 2147483648 := by omega
  obtain ⟨sc3, hc3, ⟨b63, hb63, -, hr63⟩, hf3⟩ := tobj_bn_shl_rep sc2.mem 1006 b62 VD k hb62 hr62 hk hfitB
  obtain ⟨K3, hK3⟩ := exs_fuel hc3
  simp only [params_tobj_bn_shl] at hK3
  have hb53 : sc3.mem 1005 = some b51 := by rw [hf3 _ (by decide), hf2 _ (by decide), hb51]
  have h73 : sc3.mem 1007 = some B7 := by rw [hf3 _ (by decide), hf2 _ (by decide), hf1 _ (by decide), h7]
  have h83 : sc3.mem 1008 = some B8 := by rw [hf3 _ (by decide), hf2 _ (by decide), hf1 _ (by decide), h8]
  have h43 : sc3.mem 1004 = some B4 := by rw [hf3 _ (by decide), hf2 _ (by decide), hf1 _ (by decide), h4]
  obtain ⟨sc4, o4, hc4, ho4, ⟨bq, hbq, hrq⟩, ⟨br, hbr, hrr⟩, hf4⟩ := tobj_bn_divmod_rep sc3.mem 1007 1008 1005 1006
    B7 B8 b51 b63 B4 VN (VD * 2 ^ k) (by decide) h73 h83 hb53 hb63 h43 hl7 hl8 hl4 hr51 hr63
    (le_trans hD1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))) hfitB
  obtain ⟨K4, hK4⟩ := exs_fuel hc4
  simp only [params_tobj_bn_divmod] at hK4
  -- the frame down to sc4
  have fr4 : ∀ x, x ≠ 1005 → x ≠ 1006 → x ≠ 1007 → x ≠ 1008 → x ≠ 1004 → sc4.mem x = mm x := by
    intro x a5 a6 a7 a8 a4; rw [hf4 _ a7 a8 a4, hf3 _ a6, hf2 _ a6, hf1 _ a5]
  have hQ4 : sc4.mem qb = some QB := by rw [fr4 _ hdq.1 hdq.2.1 hdq.2.2.1 hdq.2.2.2.1 hdq.2.2.2.2, hQ]
  have hS4 : sc4.mem sb = some SB := by rw [fr4 _ hds.1 hds.2.1 hds.2.2.1 hds.2.2.2.1 hds.2.2.2.2, hS]
  -- low64 of the quotient (expression call, read-only)
  obtain ⟨K5, s5, hK5⟩ := tobj_bn_low64_run sc4.mem 1007 bq _ true hbq hrq
  have hq64 : store sc4.mem (.int ⟨64, false⟩) (.ptr qb qo) (.int ⟨64, false⟩ ((VN / (VD * 2 ^ k)) % 2 ^ 64)) =
      .ok (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64)))) :=
    store_int_cell _ qb _ _ ⟨64, false⟩ QB hQ4 (by simp [IntTy.bytes]; omega)
  -- is_zero of the remainder, on the memory after the q store
  have hbr5 : (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64)))) 1008 = some br := by
    rw [Mem.upd_ne _ _ (Ne.symm hdq.2.2.2.1), hbr]
  obtain ⟨nz, d0, hnz, hd0, hnz31, hd032, hiz⟩ := bn_isZero_rep br _ hrr
  have hz := tobj_bn_is_zero_refines _ 1008 nz d0 br true hbr5 (by obtain ⟨h, _⟩ := hrr; exact h) (by omega) hnz31
    hd032 hnz hd0
  obtain ⟨K6, hK6⟩ := exs_fuel hz
  simp only [params_tobj_bn_is_zero] at hK6
  have hS5 : (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64)))) sb = some SB := by
    rw [Mem.upd_ne _ _ (Ne.symm hqs), hS4]
  have hst : store (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64)))) (.int ⟨32, true⟩)
      (.ptr sb so) (.int ⟨32, true⟩ (if VN % (VD * 2 ^ k) = 0 then 0 else 1)) =
      .ok ((sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64)))).upd sb
        (splice SB so (encodeLE 4 (if VN % (VD * 2 ^ k) = 0 then 0 else 1)))) :=
    store_int_cell _ sb _ _ ⟨32, true⟩ SB hS5 (by simp [IntTy.bytes]; omega)
  rw [hiz] at hK6
  refine ⟨K1 + K2 + K3 + K4 + K5 + K6 + 60,
    ⟨(frameLocals [0, 1, 2, 3, 4] [.ptr nb 0, .ptr dbk 0, .int ⟨32, true⟩ (4294967296 - k), .ptr qb qo, .ptr sb so]).upd 9
      (.int ⟨32, true⟩ 1),
     (sc4.mem.upd qb (splice QB qo (encodeLE 8 ((VN / (VD * 2 ^ k)) % 2 ^ 64)))).upd sb
        (splice SB so (encodeLE 4 (if VN % (VD * 2 ^ k) = 0 then 0 else 1))), false⟩,
    fun j hj => ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + K1 + K2 + K3 + K4 + K5 + K6 + 60 := ⟨j - (K1 + K2 + K3 + K4 + K5 + K6 + 60), by omega⟩
    have e64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [e64] at hq64 hst hK6 ⊢
    rcases ho4 with rfl | rfl
    all_goals
      mc_simp [Gen.tobj_cr_quot, hK1, hK2, binInt_ge0_neg k hk1 hk, evalUn_neg_neg k hk1 hk, hK3, hK4, hK5, hq64]
      rw [hK6 _ (by omega)]
      by_cases h0 : VN % (VD * 2 ^ k) = 0 <;> simp [h0, boolVal, truthy, Res.bind] <;> simp [h0] at hst <;>
        simp [hst, Res.bind]
  · show ((sc4.mem.upd qb _).upd sb _) qb = _
    rw [Mem.upd_ne _ _ hqs, Mem.upd_same]
  · show ((sc4.mem.upd qb _).upd sb _) sb = _
    rw [Mem.upd_same]
  · intro x hxq hxs a5 a6 a7 a8 a4
    show ((sc4.mem.upd qb _).upd sb _) x = _
    rw [Mem.upd_ne _ _ hxs, Mem.upd_ne _ _ hxq, fr4 x a5 a6 a7 a8 a4]

end Obj.Core
