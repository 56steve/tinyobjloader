import Obj.Core.CrParseRun
import Obj.Core.Lex
/-!
# M2b: MiniC refinement of `tobj_parse_real_bits` (the scanner) against `crParse`
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs Obj.C.F64

/-! ## Byte reads and the digit test -/

theorem cast_i32_u8 (x : Nat) (hx : x < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ x) = .ok (.int ⟨32, true⟩ x) := by
  simp [evalCast, IntTy.modulus]; omega

/-- `(int)b[q]` for the cursor in local `v`. -/
theorem byte_eval (s : State) (bb q : Nat) (B : Block) (v : Nat) (l0 : s.locals 0 = some (.ptr bb 0))
    (lv : s.locals v = some (.int ⟨64, false⟩ q)) (hm : s.mem bb = some B) (hq : q < B.length) :
    EvE Gen.prog s (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var v) 1)))
      (.int ⟨32, true⟩ (bAt B q)) := by
  have hidx : EvE Gen.prog s (.index (.var 0) (.var v) 1) (.ptr bb q) :=
    EvE.index (EvE.var l0) (EvE.var lv) (by
      simp only [show (⟨64, false⟩ : IntTy).signed = false from rfl, if_false, Bool.false_eq_true]
      rw [ptrAddN_ptr s.mem bb 0 (q * 1) B hm (by omega)]; simp)
  exact EvE.cast (EvE.load hidx (load_u8 s.mem bb q B hm hq)) (cast_i32_u8 _ (bAt_lt B q))

theorem i32_ge_nat (x k : Nat) (hx : x < 2147483648) (hk : k < 2147483648) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ x) (.int ⟨32, true⟩ k) = .ok (boolVal (decide (k ≤ x))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ x from by omega, show ¬ 2147483648 ≤ k from by omega]

theorem i32_le_nat (x k : Nat) (hx : x < 2147483648) (hk : k < 2147483648) :
    evalBin .le (some ⟨32, true⟩) (.int ⟨32, true⟩ x) (.int ⟨32, true⟩ k) = .ok (boolVal (decide (x ≤ k))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ x from by omega, show ¬ 2147483648 ≤ k from by omega]

theorem i32_eq_nat (x k : Nat) (hx : x < 2147483648) (hk : k < 2147483648) :
    evalBin .eq (some ⟨32, true⟩) (.int ⟨32, true⟩ x) (.int ⟨32, true⟩ k) = .ok (boolVal (decide (x = k))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ x from by omega, show ¬ 2147483648 ≤ k from by omega]

theorem u64_lt_val' (a b : Nat) :
    evalBin .lt (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) = .ok (boolVal (decide (a < b))) :=
  u64_lt_val a b

theorem isDig_iff (c : UInt8) : isDig c = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp [isDig]

/-- `q < end && b[q] >= 48 && b[q] <= 57` is `q < end ∧ isDig b[q]`. -/
theorem digit_cond (s : State) (bb q endp : Nat) (B : Block) (v : Nat) (l0 : s.locals 0 = some (.ptr bb 0))
    (lv : s.locals v = some (.int ⟨64, false⟩ q)) (l2 : s.locals 2 = some (.int ⟨64, false⟩ endp))
    (hm : s.mem bb = some B) (he : endp ≤ B.length) :
    EvE Gen.prog s (.land (.land (.bin .lt (some ⟨64, false⟩) (.var v) (.var 2))
        (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var v) 1)))
          (.const (.int ⟨32, true⟩ 48))))
        (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var v) 1)))
          (.const (.int ⟨32, true⟩ 57))))
      (boolVal (decide (q < endp ∧ isDig (B.getD q 0) = true))) := by
  have hlt := EvE.bin (p := Gen.prog) (EvE.var lv) (EvE.var l2) (u64_lt_val q endp)
  by_cases hq : q < endp
  · have hb := byte_eval s bb q B v l0 lv hm (by omega)
    have hx := bAt_lt B q
    have hge := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ 48)) (i32_ge_nat _ 48 (by omega) (by omega))
    have hle := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ 57)) (i32_le_nat _ 57 (by omega) (by omega))
    have hd : isDig (B.getD q 0) = true ↔ 48 ≤ bAt B q ∧ bAt B q ≤ 57 := by rw [isDig_iff]; rfl
    by_cases h48 : 48 ≤ bAt B q
    · have hin := EvE.land_true (p := Gen.prog) hlt (by rw [decide_eq_true hq]; exact truthy_boolVal true) hge
        (by rw [decide_eq_true h48]; exact truthy_boolVal true)
      by_cases h57 : bAt B q ≤ 57
      · have := EvE.land_true (p := Gen.prog) hin (truthy_boolVal true) hle
          (by rw [decide_eq_true h57]; exact truthy_boolVal true)
        rwa [show decide (q < endp ∧ isDig (B.getD q 0) = true) = true from decide_eq_true ⟨hq, hd.2 ⟨h48, h57⟩⟩]
      · have := EvE.land_true (p := Gen.prog) hin (truthy_boolVal true) hle
          (by rw [decide_eq_false h57]; exact truthy_boolVal false)
        rwa [show decide (q < endp ∧ isDig (B.getD q 0) = true) = false from by
          simp only [decide_eq_false_iff_not, not_and]; intro _ h; exact h57 (hd.1 h).2]
    · have hin := EvE.land_true (p := Gen.prog) hlt (by rw [decide_eq_true hq]; exact truthy_boolVal true) hge
        (by rw [decide_eq_false h48]; exact truthy_boolVal false)
      have := EvE.land_false (b := (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var v) 1))) (.const (.int ⟨32, true⟩ 57)))) hin (truthy_boolVal false)
      rwa [show decide (q < endp ∧ isDig (B.getD q 0) = true) = false from by
        simp only [decide_eq_false_iff_not, not_and]; intro _ h; exact h48 (hd.1 h).1]
  · have hin := EvE.land_false (b := (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var v) 1))) (.const (.int ⟨32, true⟩ 48)))) hlt
      (by rw [decide_eq_false hq]; exact truthy_boolVal false)
    have := EvE.land_false (b := (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var v) 1))) (.const (.int ⟨32, true⟩ 57)))) hin (truthy_boolVal false)
    rwa [show decide (q < endp ∧ isDig (B.getD q 0) = true) = false from by simp [hq]]

/-! ## The digit loops -/

def dgC : Expr := (.land (.land (.bin .lt (some ⟨64, false⟩) (.var 7) (.var 2)) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 48)))) (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 57))))
def dgSet9 : Stmt := (.set 9 (.bin .add (some ⟨32, true⟩) (.var 9) (.const (.int ⟨32, true⟩ 1))))
def dgCall : Stmt := (.call (some 8) 171 [(.const (.ptr 1106 0)), (.var 8), (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 48))))])
def dgIte : Stmt := (.ite (.bin .lt (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))) .skip)
def dgSet7 : Stmt := (.set 7 (.bin .add (some ⟨64, false⟩) (.var 7) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
def dgSet10 : Stmt := (.set 10 (.bin .sub (some ⟨64, true⟩) (.var 10) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))))

theorem loop0_ast : Gen.tobj_parse_real_bits_loop0 =
    .loop (.ite dgC (.seq dgSet9 (.seq dgCall (.seq dgIte dgSet7))) .brk) .skip := rfl
theorem loop1_ast : Gen.tobj_parse_real_bits_loop1 =
    .loop (.ite dgC (.seq dgSet9 (.seq dgCall (.seq dgIte (.seq dgSet10 dgSet7)))) .brk) .skip := rfl

theorem digStep_some (a a' : CrAcc) (d : Nat) (frac : Bool) (h : digStep a d frac = some a') (hnd : a.nd ≤ 200) :
    a'.nmant = a.nmant + 1 ∧ a'.e10 = (if frac then a.e10 - 1 else a.e10) ∧ a'.nd ≤ a.nd + 1 ∧ a'.nd ≤ 200 := by
  unfold digStep at h; dsimp only at h
  split at h
  · split at h
    · cases h
    · rename_i h200; cases h; exact ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩
  · cases h; exact ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega⟩

theorem i32_sub_nat (a c : Nat) (ha : a < 2147483648) (hc : c ≤ a) :
    evalBin .sub (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ c) = .ok (.int ⟨32, true⟩ (a - c)) := by
  have h := binInt_sub_i32r (a : Int) (c : Int) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show ((a : Int) - (c : Int)) = ((a - c : Nat) : Int) by omega, i32r_nat, i32r_nat, i32r_nat] at h
  rw [evalBin_i32]; exact h

theorem cast_u32_i32 (n : Nat) (h : n < 2147483648) :
    evalCast ⟨32, false⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, show ¬ 2147483648 ≤ n from by omega]; omega

theorem i32r_neg1 : i32r (-1) = 4294967295 := by decide

/-- One digit of a digit loop: `nmant++; nd = tobj_cr_digit(&M, nd, b[q] - 48); if (nd < 0) return -1;` -/
theorem dg_core (s : State) (bb q : Nat) (B blk : Block) (M nd nm : Nat) (e : Int) (frac : Bool)
    (hro : s.ro = false) (l0 : s.locals 0 = some (.ptr bb 0)) (l7 : s.locals 7 = some (.int ⟨64, false⟩ q))
    (l8 : s.locals 8 = some (.int ⟨32, true⟩ nd)) (l9 : s.locals 9 = some (.int ⟨32, true⟩ nm))
    (hB : s.mem bb = some B) (hq : q < B.length) (hdig : isDig (B.getD q 0) = true)
    (hM : s.mem 1106 = some blk) (hrep : BnRep blk M) (hnd : nd ≤ 200) (hMlt : M < 10 ^ nd)
    (hnm : nm + 1 < 2147483648) (hbb : bb ≠ 1106) :
    ∃ s1 s2, ExS Gen.prog s dgSet9 .normal s1 ∧ ExS Gen.prog s1 dgCall .normal s2 ∧ s2.ro = false ∧
      s2.mem bb = some B ∧ (∀ i, i ≠ 8 → i ≠ 9 → s2.locals i = s.locals i) ∧
      s2.locals 9 = some (.int ⟨32, true⟩ (nm + 1)) ∧ (∀ x, x ≠ 1106 → s2.mem x = s.mem x) ∧
      match digStep ⟨M, nd, nm, e⟩ ((B.getD q 0).toNat - 48) frac with
      | none => ExS Gen.prog s2 dgIte (.ret (some (.int ⟨32, true⟩ 4294967295))) s2
      | some a' => ExS Gen.prog s2 dgIte .normal s2 ∧ s2.locals 8 = some (.int ⟨32, true⟩ a'.nd) ∧
          ∃ blk', s2.mem 1106 = some blk' ∧ BnRep blk' a'.M := by
  have hx : 48 ≤ bAt B q ∧ bAt B q ≤ 57 := (isDig_iff _).1 hdig
  let s1 : State := { s with locals := s.locals.upd 9 (.int ⟨32, true⟩ (nm + 1)) }
  have hset : ExS Gen.prog s dgSet9 .normal s1 := by
    unfold dgSet9; exact ExS.set (EvE.bin (EvE.var l9) (EvE.const _) (i32_inc_val nm (by omega)))
  have l0' : s1.locals 0 = some (.ptr bb 0) := by simpa [s1, Locals.upd] using l0
  have l7' : s1.locals 7 = some (.int ⟨64, false⟩ q) := by simpa [s1, Locals.upd] using l7
  have l8' : s1.locals 8 = some (.int ⟨32, true⟩ nd) := by simpa [s1, Locals.upd] using l8
  have hbyte := byte_eval s1 bb q B 7 l0' l7' hB hq
  have hsub := EvE.bin (p := Gen.prog) hbyte (EvE.const (.int ⟨32, true⟩ 48)) (i32_sub_nat _ 48 (by omega) hx.1)
  have hcast := EvE.cast hsub (cast_u32_i32 _ (by omega))
  obtain ⟨sd, res, hrun, hfr, hmatch⟩ := tobj_cr_digit_run s1.mem 1106 blk M nd (bAt B q - 48) nm e frac hM hrep hnd
    (by omega) hMlt
  have hcall : ExS Gen.prog s1 dgCall .normal
      { s1 with mem := sd.mem, locals := s1.locals.upd 8 (.int ⟨32, true⟩ res) } := by
    unfold dgCall
    exact ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l8') (EvArgs.cons hcast EvArgs.nil)))
      prog_cr_digit rfl (by have e : s1.ro = false := hro; rw [e]; exact hrun)
  let s2 : State := { s1 with mem := sd.mem, locals := s1.locals.upd 8 (.int ⟨32, true⟩ res) }
  have l82 : s2.locals 8 = some (.int ⟨32, true⟩ res) := by simp [s2, Locals.upd]
  refine ⟨s1, s2, hset, hcall, hro, by rw [show s2.mem bb = sd.mem bb from rfl, hfr bb hbb]; exact hB, ?_,
    by simp [s2, s1, Locals.upd], fun x hx => hfr x hx, ?_⟩
  · intro i h8 h9; simp [s2, s1, Locals.upd, h8, h9]
  · show match digStep ⟨M, nd, nm, e⟩ (bAt B q - 48) frac with
      | none => _ | some a' => _
    cases hds : digStep ⟨M, nd, nm, e⟩ (bAt B q - 48) frac with
    | none =>
      rw [hds] at hmatch
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l82) (EvE.const (.int ⟨32, true⟩ 0)) (by
        rw [hmatch, ← i32r_neg1, show (0 : Nat) = i32r 0 from rfl]
        exact i32r_lt_val (-1) 0 (by omega) (by omega) (by omega) (by omega))
      unfold dgIte
      exact ExS.ite (bc := true) hlt (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true)
        (ExS.ret (EvE.un (EvE.const _) i32_neg1_val))
    | some a' =>
      rw [hds] at hmatch
      obtain ⟨hres, blk', hb', hr'⟩ := hmatch
      obtain ⟨-, -, hnd1, hnd2⟩ := digStep_some _ _ _ _ hds hnd
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l82) (EvE.const (.int ⟨32, true⟩ 0)) (by
        rw [hres, ← i32r_nat a'.nd, show (0 : Nat) = i32r 0 from rfl]
        exact i32r_lt_val _ 0 (by omega) (by simp at hnd2 ⊢; omega) (by omega) (by omega))
      refine ⟨?_, by rw [hres] at l82; exact l82, blk', hb', hr'⟩
      unfold dgIte
      exact ExS.ite (bc := false) hlt (by rw [decide_eq_false (by omega)]; exact truthy_boolVal false) ExS.skip

theorem i64r_toInt (a : Int) (h1 : -9223372036854775808 ≤ a) (h2 : a < 9223372036854775808) :
    IntTy.toInt ⟨64, true⟩ (i64r a) = a := by
  unfold i64r IntTy.toInt IntTy.modulus
  by_cases h : 0 ≤ a
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

theorem wrap_i64r (a : Int) (h1 : -9223372036854775808 ≤ a) (h2 : a < 9223372036854775808) :
    IntTy.wrap ⟨64, true⟩ a = i64r a := by
  unfold IntTy.wrap i64r IntTy.modulus
  by_cases h : 0 ≤ a
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

theorem i64_sub1_val (e : Int) (h1 : -9223372036854775807 ≤ e) (h2 : e < 9223372036854775808) :
    evalBin .sub (some ⟨64, true⟩) (.int ⟨64, true⟩ (i64r e)) (.int ⟨64, true⟩ 1) = .ok (.int ⟨64, true⟩ (i64r (e - 1))) := by
  simp only [evalBin, isPtr, evalBinInt, binInt, intOf, if_true, bind, Res.bind_ok, ite_true, Bool.and_self,
    Bool.false_eq_true, if_false]
  have e64 : (⟨64, true⟩ : IntTy).signed = true := rfl
  simp only [e64, ite_true, i64r_toInt e (by omega) h2]
  rw [show IntTy.toInt ⟨64, true⟩ 1 = 1 from by simp [IntTy.toInt]]
  unfold arith
  simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal, wrap_i64r (e - 1) (by omega) (by omega)]
  omega

theorem cast_i64_one : evalCast ⟨64, true⟩ (.int ⟨32, true⟩ 1) = .ok (.int ⟨64, true⟩ 1) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]

theorem cast_u64_one : evalCast ⟨64, false⟩ (.int ⟨32, true⟩ 1) = .ok (.int ⟨64, false⟩ 1) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]

theorem u64_inc_val (q : Nat) (h : q + 1 < 18446744073709551616) :
    evalBin .add (some ⟨64, false⟩) (.int ⟨64, false⟩ q) (.int ⟨64, false⟩ 1) = .ok (.int ⟨64, false⟩ (q + 1)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind]; omega

/-- What a successful `digLoop` does to the counters. -/
theorem digLoop_bounds (b : Block) (endp : Nat) (frac : Bool) :
    ∀ fuel q (a a' : CrAcc) q', digLoop b endp frac fuel q a = some (a', q') → a.nd ≤ 200 →
      q ≤ q' ∧ a'.nmant = a.nmant + (q' - q) ∧ a'.e10 = (if frac then a.e10 - (q' - q : Nat) else a.e10) ∧
      a'.nd ≤ 200 ∧ (q < endp → q' ≤ endp) ∧ (q' = q ∨ q' ≤ endp)
  | 0, q, a, a', q', h, hnd => by
      simp [digLoop] at h; obtain ⟨rfl, rfl⟩ := h; simp; exact ⟨hnd, fun h => by omega⟩
  | fuel + 1, q, a, a', q', h, hnd => by
      unfold digLoop at h
      split at h
      · rename_i hc
        split at h
        · cases h
        · rename_i a1 h1
          obtain ⟨hm1, he1, -, hnd1⟩ := digStep_some _ _ _ _ h1 hnd
          obtain ⟨hq, hm, he, hnd', hle, hor⟩ := digLoop_bounds b endp frac fuel (q + 1) a1 a' q' h hnd1
          refine ⟨by omega, by rw [hm, hm1]; omega, ?_, hnd', fun _ => by omega, Or.inr (by omega)⟩
          rw [he, he1]; cases frac <;> simp <;> omega
      · cases h; simp; exact ⟨hnd, fun h => by omega⟩

def dgStep (frac : Bool) : Stmt := if frac then .seq dgSet10 dgSet7 else dgSet7
def dgLoop (frac : Bool) : Stmt := .loop (.ite dgC (.seq dgSet9 (.seq dgCall (.seq dgIte (dgStep frac)))) .brk) .skip
theorem loop0_eq : Gen.tobj_parse_real_bits_loop0 = dgLoop false := rfl
theorem loop1_eq : Gen.tobj_parse_real_bits_loop1 = dgLoop true := rfl

/-- The state after a digit loop. -/
def DgPost (s s' : State) (bb : Nat) (B : Block) (a' : CrAcc) (q' : Nat) : Prop :=
  s'.ro = false ∧ s'.locals 7 = some (.int ⟨64, false⟩ q') ∧ s'.locals 8 = some (.int ⟨32, true⟩ a'.nd) ∧
  s'.locals 9 = some (.int ⟨32, true⟩ a'.nmant) ∧ s'.locals 10 = some (.int ⟨64, true⟩ (i64r a'.e10)) ∧
  (∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → s'.locals i = s.locals i) ∧ s'.mem bb = some B ∧
  (∃ blk, s'.mem 1106 = some blk ∧ BnRep blk a'.M) ∧ (∀ x, x ≠ 1106 → s'.mem x = s.mem x)

set_option maxHeartbeats 4000000 in
/-- **A digit loop refines `digLoop`.** -/
theorem dg_loop (bb endp : Nat) (B : Block) (frac : Bool) (hbb : bb ≠ 1106) (he : endp ≤ B.length)
    (hend : endp < 2147483647) :
    ∀ n q (s : State) (M nd nm : Nat) (e : Int), n = endp - q → q ≤ endp → s.ro = false →
      s.locals 0 = some (.ptr bb 0) → s.locals 2 = some (.int ⟨64, false⟩ endp) →
      s.locals 7 = some (.int ⟨64, false⟩ q) → s.locals 8 = some (.int ⟨32, true⟩ nd) →
      s.locals 9 = some (.int ⟨32, true⟩ nm) → s.locals 10 = some (.int ⟨64, true⟩ (i64r e)) →
      s.mem bb = some B → (∃ blk, s.mem 1106 = some blk ∧ BnRep blk M) → AccOK ⟨M, nd, nm, e⟩ → nd ≤ 200 →
      nm + (endp - q) < 2147483647 → -2147483647 ≤ e - (endp - q : Nat) → e ≤ 0 →
      match digLoop B endp frac n q ⟨M, nd, nm, e⟩ with
      | none => ∃ s', ExS Gen.prog s (dgLoop frac) (.ret (some (.int ⟨32, true⟩ 4294967295))) s'
      | some (a', q') => ∃ s', ExS Gen.prog s (dgLoop frac) .normal s' ∧ DgPost s s' bb B a' q'
  | 0, q, s, M, nd, nm, e, hn, hq, hro, l0, l2, l7, l8, l9, l10, hB, hM, hacc, hnd, hnm, he1, he2 => by
      have hc := digit_cond s bb q endp B 7 l0 l7 l2 hB he
      simp only [digLoop]
      refine ⟨s, ?_, hro, l7, l8, l9, l10, fun _ _ _ _ _ => rfl, hB, hM, fun _ _ => rfl⟩
      unfold dgLoop
      exact ExS.loop_brk (ExS.ite (bc := false) hc
        (by rw [show decide (q < endp ∧ isDig (B.getD q 0) = true) = false from by simp; omega];
            exact truthy_boolVal false) ExS.brk)
  | n + 1, q, s, M, nd, nm, e, hn, hq, hro, l0, l2, l7, l8, l9, l10, hB, hM, hacc, hnd, hnm, he1, he2 => by
      have hqe : q < endp := by omega
      have hc := digit_cond s bb q endp B 7 l0 l7 l2 hB he
      by_cases hd : isDig (B.getD q 0) = true
      · obtain ⟨blk, hblk, hrep⟩ := hM
        have hMlt : M < 10 ^ nd := by
          rcases hacc with ⟨h0, h1⟩ | ⟨_, _, h3⟩
          · simp only at h0 h1; rw [h0, h1]; simp
          · exact h3
        obtain ⟨s1, s2, hset, hcall, hro2, hB2, hl2, l92, hfr2, hm⟩ := dg_core s bb q B blk M nd nm e frac hro l0 l7 l8
          l9 hB (by omega) hd hblk hrep hnd hMlt (by omega) hbb
        have hct : truthy (boolVal (decide (q < endp ∧ isDig (B.getD q 0) = true))) = .ok true := by
          rw [decide_eq_true ⟨hqe, hd⟩]; exact truthy_boolVal true
        have hunf : digLoop B endp frac (n + 1) q ⟨M, nd, nm, e⟩ =
            match digStep ⟨M, nd, nm, e⟩ ((B.getD q 0).toNat - 48) frac with
            | none => none
            | some a' => digLoop B endp frac n (q + 1) a' := by
          rw [digLoop, if_pos (And.intro hqe hd)]
          cases digStep ⟨M, nd, nm, e⟩ ((B.getD q 0).toNat - 48) frac <;> rfl
        rw [hunf]
        cases hds : digStep ⟨M, nd, nm, e⟩ ((B.getD q 0).toNat - 48) frac with
        | none =>
          rw [hds] at hm
          refine ⟨s2, ?_⟩
          unfold dgLoop
          exact ExS.loop_ret (ExS.ite (bc := true) hc hct (ExS.seq hset (ExS.seq hcall (ExS.seq_ret hm))))
        | some a' =>
          rw [hds] at hm
          dsimp only
          obtain ⟨hite, l82, blk', hb', hr'⟩ := hm
          obtain ⟨M', nd', nm', e'⟩ := a'
          obtain ⟨hnm', he', hnd1, hnd2⟩ := digStep_some _ _ _ _ hds hnd
          simp only at hnm' he' hnd1 hnd2 l82 hr'
          have hacc' := digStep_ok _ _ _ frac (by have := hd; rw [isDig_iff] at this; omega) hacc hds
          have l72 : s2.locals 7 = some (.int ⟨64, false⟩ q) := by rw [hl2 7 (by decide) (by decide)]; exact l7
          have l102 : s2.locals 10 = some (.int ⟨64, true⟩ (i64r e)) := by rw [hl2 10 (by decide) (by decide)]; exact l10
          -- the step: (e10 = e10 - 1;) q = q + 1
          obtain ⟨s3, hstep, hro3, l73, l103, hl3, hm3⟩ : ∃ s3, ExS Gen.prog s2 (dgStep frac) .normal s3 ∧
              s3.ro = false ∧ s3.locals 7 = some (.int ⟨64, false⟩ (q + 1)) ∧
              s3.locals 10 = some (.int ⟨64, true⟩ (i64r e')) ∧
              (∀ i, i ≠ 7 → i ≠ 10 → s3.locals i = s2.locals i) ∧ s3.mem = s2.mem := by
            have hs7 : ∀ (t : State), t.locals 7 = some (.int ⟨64, false⟩ q) →
                ExS Gen.prog t dgSet7 .normal { t with locals := t.locals.upd 7 (.int ⟨64, false⟩ (q + 1)) } := by
              intro t lt
              unfold dgSet7
              exact ExS.set (EvE.bin (EvE.var lt) (EvE.cast (EvE.const _) cast_u64_one) (u64_inc_val q (by omega)))
            cases frac
            · simp only [ite_false, Bool.false_eq_true] at he'
              refine ⟨_, hs7 s2 l72, hro2, by simp [Locals.upd], ?_, ?_, rfl⟩
              · rw [he']; simpa [Locals.upd] using l102
              · intro i h7 _; simp [Locals.upd, h7]
            · simp only [ite_true] at he'
              let t : State := { s2 with locals := s2.locals.upd 10 (.int ⟨64, true⟩ (i64r (e - 1))) }
              have h10 : ExS Gen.prog s2 dgSet10 .normal t := by
                unfold dgSet10
                exact ExS.set (EvE.bin (EvE.var l102) (EvE.cast (EvE.const _) cast_i64_one)
                  (i64_sub1_val e (by omega) (by omega)))
              refine ⟨_, ExS.seq h10 (hs7 t (by simpa [t, Locals.upd] using l72)), hro2, by simp [Locals.upd], ?_, ?_, rfl⟩
              · rw [he']; simp [t, Locals.upd]
              · intro i h7 h10; simp [t, Locals.upd, h7, h10]
          have l83 : s3.locals 8 = some (.int ⟨32, true⟩ nd') := by rw [hl3 8 (by decide) (by decide)]; exact l82
          have l93 : s3.locals 9 = some (.int ⟨32, true⟩ nm') := by
            rw [hl3 9 (by decide) (by decide), hnm']; exact l92
          have hih := dg_loop bb endp B frac hbb he hend n (q + 1) s3 M' nd' nm' e' (by omega) (by omega) hro3
            (by rw [hl3 0 (by decide) (by decide), hl2 0 (by decide) (by decide)]; exact l0)
            (by rw [hl3 2 (by decide) (by decide), hl2 2 (by decide) (by decide)]; exact l2) l73 l83 l93 l103
            (by rw [hm3]; exact hB2) ⟨blk', by rw [hm3]; exact hb', hr'⟩ hacc' hnd2 (by omega)
            (by cases frac <;> simp at he' <;> omega) (by cases frac <;> simp at he' <;> omega)
          revert hih
          cases hdl : digLoop B endp frac n (q + 1) ⟨M', nd', nm', e'⟩ with
          | none =>
            intro ⟨s', hl⟩
            refine ⟨s', ?_⟩
            unfold dgLoop
            exact ExS.loop_next (ExS.ite (bc := true) hc hct (ExS.seq hset (ExS.seq hcall (ExS.seq hite hstep))))
              (Or.inl rfl) ExS.skip (by unfold dgLoop at hl; exact hl)
          | some r =>
            obtain ⟨a'', q''⟩ := r
            intro ⟨s', hl, hro', l7', l8', l9', l10', hl', hB', hM', hfr'⟩
            refine ⟨s', ?_, hro', l7', l8', l9', l10', ?_, hB', hM', ?_⟩
            · unfold dgLoop
              exact ExS.loop_next (ExS.ite (bc := true) hc hct (ExS.seq hset (ExS.seq hcall (ExS.seq hite hstep))))
                (Or.inl rfl) ExS.skip (by unfold dgLoop at hl; exact hl)
            · intro i h7 h8 h9 h10
              rw [hl' i h7 h8 h9 h10, hl3 i h7 h10, hl2 i h8 h9]
            · intro x hx; rw [hfr' x hx, hm3, hfr2 x hx]
      · have hunf : digLoop B endp frac (n + 1) q ⟨M, nd, nm, e⟩ = some (⟨M, nd, nm, e⟩, q) := by
          rw [digLoop, if_neg (by rintro ⟨_, h⟩; exact hd h)]
        rw [hunf]
        refine ⟨s, ?_, hro, l7, l8, l9, l10, fun _ _ _ _ _ => rfl, hB, hM, fun _ _ => rfl⟩
        unfold dgLoop
        exact ExS.loop_brk (ExS.ite (bc := false) hc
          (by rw [show decide (q < endp ∧ isDig (B.getD q 0) = true) = false from
                decide_eq_false (fun ⟨_, h⟩ => hd h)];
              exact truthy_boolVal false) ExS.brk)

/-! ## The main body -/

def pr0 : Stmt := (.set 7 (.var 1))
def pr1 : Stmt := (.set 8 (.const (.int ⟨32, true⟩ 0)))
def pr2 : Stmt := (.set 9 (.const (.int ⟨32, true⟩ 0)))
def pr3 : Stmt := (.set 10 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
def pr4 : Stmt := (.set 11 (.cond (.var 3) (.const (.int ⟨64, false⟩ 9223372036854775808)) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 0)))))
def pr5 : Stmt := (.call none 60 [(.const (.ptr 1106 0))])
def pr6 : Stmt := Gen.tobj_parse_real_bits_loop0
def pr7 : Stmt := (.ite (.land (.bin .lt (some ⟨64, false⟩) (.var 7) (.var 2)) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 46)))) (.seq (.set 7 (.bin .add (some ⟨64, false⟩) (.var 7) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))) Gen.tobj_parse_real_bits_loop1) .skip)
def pr8 : Stmt := (.ite (.bin .eq (some ⟨32, true⟩) (.var 9) (.const (.int ⟨32, true⟩ 0))) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
def pr9 : Stmt := (.ite (.land (.bin .lt (some ⟨64, false⟩) (.var 7) (.var 2)) (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 101))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 69))))) (.seq (.set 13 (.bin .add (some ⟨64, false⟩) (.var 7) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))) (.seq (.set 14 (.const (.int ⟨32, true⟩ 0))) (.seq (.set 15 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.ite (.land (.bin .lt (some ⟨64, false⟩) (.var 13) (.var 2)) (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 43))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 45))))) (.seq (.set 14 (.cond (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 45))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (.set 13 (.bin .add (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .skip) (.ite (.land (.land (.bin .lt (some ⟨64, false⟩) (.var 13) (.var 2)) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 48)))) (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 57)))) (.seq Gen.tobj_parse_real_bits_loop2 (.seq (.ite (.bin .gt (some ⟨64, true⟩) (.var 15) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 100000)))) (.set 15 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 100000)))) .skip) (.seq (.set 10 (.cond (.var 14) (.bin .sub (some ⟨64, true⟩) (.var 10) (.var 15)) (.bin .add (some ⟨64, true⟩) (.var 10) (.var 15)))) (.set 7 (.var 13))))) .skip))))) .skip)
def pr10 : Stmt := (.store (.int ⟨64, false⟩) (.var 4) (.var 7))
def pr11 : Stmt := (.ite (.bin .eq (some ⟨32, true⟩) (.var 8) (.const (.int ⟨32, true⟩ 0))) (.seq (.store (.int ⟨64, false⟩) (.var 5) (.var 11)) (.ret (some (.const (.int ⟨32, true⟩ 1))))) .skip)
def pr12 : Stmt := (.ite (.bin .ge (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩) (.bin .add (some ⟨64, true⟩) (.var 10) (.cast ⟨64, true⟩ (.var 8))) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 309)))) (.seq (.store (.int ⟨64, false⟩) (.var 5) (.bin .bor (some ⟨64, false⟩) (.var 11) (.const (.int ⟨64, false⟩ 9218868437227405312)))) (.ret (some (.const (.int ⟨32, true⟩ 1))))) .skip)
def pr13 : Stmt := (.ite (.bin .le (some ⟨64, true⟩) (.bin .add (some ⟨64, true⟩) (.var 10) (.cast ⟨64, true⟩ (.var 8))) (.cast ⟨64, true⟩ (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 324))))) (.seq (.store (.int ⟨64, false⟩) (.var 5) (.var 11)) (.ret (some (.const (.int ⟨32, true⟩ 1))))) .skip)
def pr14 : Stmt := (.call (some 12) 173 [(.const (.ptr 1106 0)), (.var 10)])
def pr15 : Stmt := (.ite (.bin .eq (some ⟨64, false⟩) (.var 12) (.const (.int ⟨64, false⟩ 18446744073709551615))) (.ret (some (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))) .skip)
def pr16 : Stmt := (.store (.int ⟨64, false⟩) (.var 5) (.bin .bor (some ⟨64, false⟩) (.var 11) (.var 12)))
def pr17 : Stmt := (.ret (some (.const (.int ⟨32, true⟩ 1))))

theorem pr_body : Gen.tobj_parse_real_bits.body = (.seq pr0 (.seq pr1 (.seq pr2 (.seq pr3 (.seq pr4 (.seq pr5 (.seq pr6 (.seq pr7 (.seq pr8 (.seq pr9 (.seq pr10 (.seq pr11 (.seq pr12 (.seq pr13 (.seq pr14 (.seq pr15 (.seq pr16 pr17))))))))))))))))) := rfl

def exC : Expr := (.land (.bin .lt (some ⟨64, false⟩) (.var 7) (.var 2)) (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 101))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 69)))))
def exS0 : Stmt := (.set 13 (.bin .add (some ⟨64, false⟩) (.var 7) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
def exS1 : Stmt := (.set 14 (.const (.int ⟨32, true⟩ 0)))
def exS2 : Stmt := (.set 15 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
def exS3 : Stmt := (.ite (.land (.bin .lt (some ⟨64, false⟩) (.var 13) (.var 2)) (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 43))) (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 45))))) (.seq (.set 14 (.cond (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 45))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (.set 13 (.bin .add (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))) .skip)
def exDC : Expr := (.land (.land (.bin .lt (some ⟨64, false⟩) (.var 13) (.var 2)) (.bin .ge (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 48)))) (.bin .le (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 57))))
def exT0 : Stmt := (.ite (.bin .gt (some ⟨64, true⟩) (.var 15) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 100000)))) (.set 15 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 100000)))) .skip)
def exT1 : Stmt := (.set 10 (.cond (.var 14) (.bin .sub (some ⟨64, true⟩) (.var 10) (.var 15)) (.bin .add (some ⟨64, true⟩) (.var 10) (.var 15))))
def exT2 : Stmt := (.set 7 (.var 13))

theorem pr9_ast : pr9 = .ite exC (.seq exS0 (.seq exS1 (.seq exS2 (.seq exS3 (.ite exDC (.seq Gen.tobj_parse_real_bits_loop2 (.seq exT0 (.seq exT1 exT2))) .skip))))) .skip := rfl
def exLB0 : Stmt := (.ite (.bin .lt (some ⟨64, true⟩) (.var 15) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 100000)))) (.set 15 (.bin .add (some ⟨64, true⟩) (.bin .mul (some ⟨64, true⟩) (.var 15) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 10)))) (.cast ⟨64, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 48)))))) .skip)
def exLB1 : Stmt := (.set 13 (.bin .add (some ⟨64, false⟩) (.var 13) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
theorem loop2_ast : Gen.tobj_parse_real_bits_loop2 = .loop (.ite exDC (.seq exLB0 exLB1) .brk) .skip := rfl

/-! ## The exponent -/

theorem i64_lt_nat (a k : Nat) (ha : a < 9223372036854775808) (hk : k < 9223372036854775808) :
    evalBin .lt (some ⟨64, true⟩) (.int ⟨64, true⟩ a) (.int ⟨64, true⟩ k) = .ok (boolVal (decide (a < k))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 9223372036854775808 ≤ a from by omega, show ¬ 9223372036854775808 ≤ k from by omega]

theorem i64_gt_nat (a k : Nat) (ha : a < 9223372036854775808) (hk : k < 9223372036854775808) :
    evalBin .gt (some ⟨64, true⟩) (.int ⟨64, true⟩ a) (.int ⟨64, true⟩ k) = .ok (boolVal (decide (a > k))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 9223372036854775808 ≤ a from by omega, show ¬ 9223372036854775808 ≤ k from by omega]

theorem i64_mul_nat (a c : Nat) (h : a * c < 9223372036854775808) (ha : a < 9223372036854775808)
    (hc : c < 9223372036854775808) :
    evalBin .mul (some ⟨64, true⟩) (.int ⟨64, true⟩ a) (.int ⟨64, true⟩ c) = .ok (.int ⟨64, true⟩ (a * c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind,
    show ¬ 9223372036854775808 ≤ a from by omega, show ¬ 9223372036854775808 ≤ c from by omega]
  rw [show (a : Int) * c = ((a * c : Nat) : Int) by push_cast; ring]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2; omega

theorem i64_add_nat (a c : Nat) (h : a + c < 9223372036854775808) :
    evalBin .add (some ⟨64, true⟩) (.int ⟨64, true⟩ a) (.int ⟨64, true⟩ c) = .ok (.int ⟨64, true⟩ (a + c)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind,
    show ¬ 9223372036854775808 ≤ a from by omega, show ¬ 9223372036854775808 ≤ c from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2; omega

theorem cast_i64_i32_nat (n : Nat) (h : n < 2147483648) :
    evalCast ⟨64, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨64, true⟩ n) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, show ¬ 2147483648 ≤ n from by omega]; omega

theorem expDigits_lt (b : Block) (endp : Nat) :
    ∀ fuel r ev, ev < 1000000 → (expDigits b endp fuel r ev).1 < 1000000
  | 0, r, ev, h => by simpa [expDigits] using h
  | fuel + 1, r, ev, h => by
      unfold expDigits
      split
      · rename_i hc
        apply expDigits_lt
        have : (b.getD r 0).toNat ≤ 57 := ((isDig_iff _).1 hc.2).2
        split <;> omega
      · simpa using h

set_option maxHeartbeats 4000000 in
/-- **The exponent digit loop refines `expDigits`.** -/
theorem ex_loop (bb endp : Nat) (B : Block) (he : endp ≤ B.length) (hend : endp < 2147483647) :
    ∀ n r (s : State) (ev : Nat), n = endp - r → r ≤ endp → s.locals 0 = some (.ptr bb 0) →
      s.locals 2 = some (.int ⟨64, false⟩ endp) → s.locals 13 = some (.int ⟨64, false⟩ r) →
      s.locals 15 = some (.int ⟨64, true⟩ ev) → s.mem bb = some B → ev < 1000000 →
      ∃ s', ExS Gen.prog s Gen.tobj_parse_real_bits_loop2 .normal s' ∧
        s'.locals 13 = some (.int ⟨64, false⟩ (expDigits B endp n r ev).2) ∧
        s'.locals 15 = some (.int ⟨64, true⟩ (expDigits B endp n r ev).1) ∧
        (∀ i, i ≠ 13 → i ≠ 15 → s'.locals i = s.locals i) ∧ s'.mem = s.mem ∧ s'.ro = s.ro
  | 0, r, s, ev, hn, hr, l0, l2, l13, l15, hB, hev => by
      have hc := digit_cond s bb r endp B 13 l0 l13 l2 hB he
      refine ⟨s, ?_, by simpa [expDigits] using l13, by simpa [expDigits] using l15, fun _ _ _ => rfl, rfl, rfl⟩
      rw [loop2_ast]
      exact ExS.loop_brk (ExS.ite (bc := false) hc
        (by rw [show decide (r < endp ∧ isDig (B.getD r 0) = true) = false from by simp; omega];
            exact truthy_boolVal false) ExS.brk)
  | n + 1, r, s, ev, hn, hr, l0, l2, l13, l15, hB, hev => by
      have hre : r < endp := by omega
      have hc := digit_cond s bb r endp B 13 l0 l13 l2 hB he
      by_cases hd : isDig (B.getD r 0) = true
      · have hx : 48 ≤ bAt B r ∧ bAt B r ≤ 57 := (isDig_iff _).1 hd
        let ev' := if ev < 100000 then ev * 10 + (bAt B r - 48) else ev
        have hev' : ev' < 1000000 := by simp only [ev']; split <;> omega
        have hlt := EvE.bin (p := Gen.prog) (EvE.var l15) (EvE.cast (EvE.const _) (cast_i64_i32_nat 100000 (by norm_num)))
          (i64_lt_nat ev 100000 (by omega) (by norm_num))
        obtain ⟨s1, hb0, l151, hl1, hm1, hro1⟩ : ∃ s1, ExS Gen.prog s exLB0 .normal s1 ∧
            s1.locals 15 = some (.int ⟨64, true⟩ ev') ∧ (∀ i, i ≠ 15 → s1.locals i = s.locals i) ∧
            s1.mem = s.mem ∧ s1.ro = s.ro := by
          unfold exLB0
          by_cases h1 : ev < 100000
          · have hbyte := byte_eval s bb r B 13 l0 l13 hB (by omega)
            have hsub := EvE.bin (p := Gen.prog) hbyte (EvE.const (.int ⟨32, true⟩ 48)) (i32_sub_nat _ 48 (by omega) hx.1)
            have hcd := EvE.cast hsub (cast_i64_i32_nat _ (by omega))
            have hmul := EvE.bin (p := Gen.prog) (EvE.var l15) (EvE.cast (EvE.const _) (cast_i64_i32_nat 10 (by norm_num)))
              (i64_mul_nat ev 10 (by omega) (by omega) (by norm_num))
            have hadd := EvE.bin (p := Gen.prog) hmul hcd (i64_add_nat _ _ (by omega))
            refine ⟨_, ExS.ite (bc := true) hlt (by rw [decide_eq_true h1]; exact truthy_boolVal true) (ExS.set hadd),
              by simp [Locals.upd, ev', h1], fun i hi => by simp [Locals.upd, hi], rfl, rfl⟩
          · refine ⟨s, ExS.ite (bc := false) hlt (by rw [decide_eq_false h1]; exact truthy_boolVal false) ExS.skip,
              by simp [ev', h1]; exact l15, fun _ _ => rfl, rfl, rfl⟩
        have l131 : s1.locals 13 = some (.int ⟨64, false⟩ r) := by rw [hl1 13 (by decide)]; exact l13
        let s2 : State := { s1 with locals := s1.locals.upd 13 (.int ⟨64, false⟩ (r + 1)) }
        have hb1 : ExS Gen.prog s1 exLB1 .normal s2 := by
          unfold exLB1
          exact ExS.set (EvE.bin (EvE.var l131) (EvE.cast (EvE.const _) cast_u64_one) (u64_inc_val r (by omega)))
        obtain ⟨s', hl, l13', l15', hl', hm', hro'⟩ := ex_loop bb endp B he hend n (r + 1) s2 ev' (by omega) (by omega)
          (by simp [s2, Locals.upd]; rw [hl1 0 (by decide)]; exact l0)
          (by simp [s2, Locals.upd]; rw [hl1 2 (by decide)]; exact l2) (by simp [s2, Locals.upd])
          (by simp [s2, Locals.upd]; exact l151) (by simp [s2]; rw [hm1]; exact hB) hev'
        have hunf : expDigits B endp (n + 1) r ev = expDigits B endp n (r + 1) ev' := by
          rw [expDigits, if_pos ⟨hre, hd⟩]; rfl
        rw [hunf]
        refine ⟨s', ?_, l13', l15', ?_, by rw [hm']; exact hm1, by rw [hro']; exact hro1⟩
        · rw [loop2_ast]
          exact ExS.loop_next (ExS.ite (bc := true) hc (by rw [decide_eq_true ⟨hre, hd⟩]; exact truthy_boolVal true)
            (ExS.seq hb0 hb1)) (Or.inl rfl) ExS.skip (by rw [loop2_ast] at hl; exact hl)
        · intro i h13 h15; rw [hl' i h13 h15]; simp [s2, Locals.upd, h13]; exact hl1 i h15
      · have hunf : expDigits B endp (n + 1) r ev = (ev, r) := by
          rw [expDigits, if_neg (by rintro ⟨_, h⟩; exact hd h)]
        rw [hunf]
        refine ⟨s, ?_, l13, l15, fun _ _ _ => rfl, rfl, rfl⟩
        rw [loop2_ast]
        exact ExS.loop_brk (ExS.ite (bc := false) hc
          (by rw [show decide (r < endp ∧ isDig (B.getD r 0) = true) = false from
                decide_eq_false (fun ⟨_, h⟩ => hd h)]; exact truthy_boolVal false) ExS.brk)

/-- `q < end && (b[q] == k1 || b[q] == k2)`. -/
theorem byte2_cond (s : State) (bb q endp : Nat) (B : Block) (v k1 k2 : Nat) (hk1 : k1 < 256) (hk2 : k2 < 256)
    (l0 : s.locals 0 = some (.ptr bb 0)) (lv : s.locals v = some (.int ⟨64, false⟩ q))
    (l2 : s.locals 2 = some (.int ⟨64, false⟩ endp)) (hm : s.mem bb = some B) (he : endp ≤ B.length) :
    EvE Gen.prog s (.land (.bin .lt (some ⟨64, false⟩) (.var v) (.var 2))
        (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var v) 1)))
          (.const (.int ⟨32, true⟩ k1)))
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var v) 1)))
          (.const (.int ⟨32, true⟩ k2)))))
      (boolVal (decide (q < endp ∧ (bAt B q = k1 ∨ bAt B q = k2)))) := by
  have hlt := EvE.bin (p := Gen.prog) (EvE.var lv) (EvE.var l2) (u64_lt_val q endp)
  by_cases hq : q < endp
  · have hb := byte_eval s bb q B v l0 lv hm (by omega)
    have hx := bAt_lt B q
    have h1 := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ k1)) (i32_eq_nat _ k1 (by omega) (by omega))
    have h2 := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ k2)) (i32_eq_nat _ k2 (by omega) (by omega))
    by_cases e1 : bAt B q = k1
    · have hor := EvE.lor_true (b := (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var v) 1))) (.const (.int ⟨32, true⟩ k2)))) h1 (by rw [decide_eq_true e1]; exact truthy_boolVal true)
      have := EvE.land_true (p := Gen.prog) hlt (by rw [decide_eq_true hq]; exact truthy_boolVal true) hor (truthy_boolVal true)
      rwa [decide_eq_true (show q < endp ∧ (bAt B q = k1 ∨ bAt B q = k2) from ⟨hq, Or.inl e1⟩)]
    · have hor := EvE.lor_false (p := Gen.prog) h1 (by rw [decide_eq_false e1]; exact truthy_boolVal false) h2
        (truthy_boolVal _)
      have := EvE.land_true (p := Gen.prog) hlt (by rw [decide_eq_true hq]; exact truthy_boolVal true) hor
        (truthy_boolVal _)
      by_cases e2 : bAt B q = k2
      · rw [decide_eq_true e2] at this
        rwa [decide_eq_true (show q < endp ∧ (bAt B q = k1 ∨ bAt B q = k2) from ⟨hq, Or.inr e2⟩)]
      · rw [decide_eq_false e2] at this
        rwa [decide_eq_false (show ¬ (q < endp ∧ (bAt B q = k1 ∨ bAt B q = k2)) by omega)]
  · have := EvE.land_false (b := (.lor (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.var 0) (.var v) 1))) (.const (.int ⟨32, true⟩ k1)))
        (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var v) 1)))
          (.const (.int ⟨32, true⟩ k2))))) hlt (by rw [decide_eq_false hq]; exact truthy_boolVal false)
    rwa [decide_eq_false (show ¬ (q < endp ∧ (bAt B q = k1 ∨ bAt B q = k2)) by omega)]

theorem i64r_addsub (e : Int) (ev : Nat) (h1 : -4000000000 ≤ e) (h2 : e ≤ 4000000000) (hev : ev ≤ 100000) :
    evalBin .sub (some ⟨64, true⟩) (.int ⟨64, true⟩ (i64r e)) (.int ⟨64, true⟩ ev) = .ok (.int ⟨64, true⟩ (i64r (e - ev))) ∧
    evalBin .add (some ⟨64, true⟩) (.int ⟨64, true⟩ (i64r e)) (.int ⟨64, true⟩ ev) = .ok (.int ⟨64, true⟩ (i64r (e + ev))) := by
  have hev' : IntTy.toInt ⟨64, true⟩ ev = ev := by
    simp [IntTy.toInt, IntTy.modulus, show ¬ 9223372036854775808 ≤ ev from by omega]
  have e64 : (⟨64, true⟩ : IntTy).signed = true := rfl
  constructor
  all_goals
    simp only [evalBin, isPtr, evalBinInt, binInt, intOf, if_true, bind, Res.bind_ok, Bool.and_self,
      Bool.false_eq_true, if_false]
    simp only [e64, ite_true, i64r_toInt e (by omega) (by omega), hev']
    unfold arith
    simp only [e64, ite_true, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  · rw [wrap_i64r _ (by omega) (by omega)]; simp; omega
  · rw [wrap_i64r _ (by omega) (by omega)]; simp; omega

theorem truthy_i32_01 (b : Bool) : truthy (.int ⟨32, true⟩ (if b then 1 else 0)) = .ok b := by
  cases b <;> rfl

theorem truthy_i32_P (P : Prop) [Decidable P] : truthy (.int ⟨32, true⟩ (if P then 1 else 0)) = .ok (decide P) := by
  by_cases h : P <;> simp [h, truthy]

set_option maxHeartbeats 8000000 in
/-- **The exponent part refines `expPart`.** -/
theorem ex_part (s : State) (bb endp q : Nat) (B : Block) (e10 : Int) (he : endp ≤ B.length)
    (hend : endp < 2147483647) (hq : q ≤ endp) (l0 : s.locals 0 = some (.ptr bb 0))
    (l2 : s.locals 2 = some (.int ⟨64, false⟩ endp)) (l7 : s.locals 7 = some (.int ⟨64, false⟩ q))
    (l10 : s.locals 10 = some (.int ⟨64, true⟩ (i64r e10))) (hB : s.mem bb = some B)
    (he1 : -3000000000 ≤ e10) (he2 : e10 ≤ 3000000000) :
    ∃ s', ExS Gen.prog s pr9 .normal s' ∧ s'.locals 7 = some (.int ⟨64, false⟩ (expPart B endp q).2) ∧
      s'.locals 10 = some (.int ⟨64, true⟩ (i64r (e10 + (expPart B endp q).1))) ∧
      (∀ i, i ≠ 7 → i ≠ 10 → i ≠ 13 → i ≠ 14 → i ≠ 15 → s'.locals i = s.locals i) ∧ s'.mem = s.mem ∧
      s'.ro = s.ro ∧ (expPart B endp q).2 ≤ endp ∧ -100000 ≤ (expPart B endp q).1 ∧ (expPart B endp q).1 ≤ 100000 := by
  have hC := byte2_cond s bb q endp B 7 101 69 (by norm_num) (by norm_num) l0 l7 l2 hB he
  by_cases hE : q < endp ∧ (bAt B q = 101 ∨ bAt B q = 69)
  · have hE' : q < endp ∧ ((B.getD q 0).toNat = 101 ∨ (B.getD q 0).toNat = 69) := hE
    -- r = q + 1, eneg = 0, ev = 0
    let L1 := ((s.locals.upd 13 (.int ⟨64, false⟩ (q + 1))).upd 14 (.int ⟨32, true⟩ 0)).upd 15 (.int ⟨64, true⟩ 0)
    let s1 : State := { s with locals := L1 }
    have hS0 : ExS Gen.prog s exS0 .normal { s with locals := s.locals.upd 13 (.int ⟨64, false⟩ (q + 1)) } := by
      unfold exS0
      exact ExS.set (EvE.bin (EvE.var l7) (EvE.cast (EvE.const _) cast_u64_one) (u64_inc_val q (by omega)))
    have hS1 : ExS Gen.prog { s with locals := s.locals.upd 13 (.int ⟨64, false⟩ (q + 1)) } exS1 .normal
        { s with locals := (s.locals.upd 13 (.int ⟨64, false⟩ (q + 1))).upd 14 (.int ⟨32, true⟩ 0) } := by
      unfold exS1; exact ExS.set (EvE.const _)
    have hS2 : ExS Gen.prog { s with locals := (s.locals.upd 13 (.int ⟨64, false⟩ (q + 1))).upd 14 (.int ⟨32, true⟩ 0) }
        exS2 .normal s1 := by
      unfold exS2; exact ExS.set (EvE.cast (EvE.const _) cast_i64_zero)
    have g : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 15 → s1.locals i = s.locals i := by
      intro i a b c; simp [s1, L1, Locals.upd, a, b, c]
    have l01 : s1.locals 0 = some (.ptr bb 0) := by rw [g 0 (by decide) (by decide) (by decide)]; exact l0
    have l21 : s1.locals 2 = some (.int ⟨64, false⟩ endp) := by rw [g 2 (by decide) (by decide) (by decide)]; exact l2
    have l131 : s1.locals 13 = some (.int ⟨64, false⟩ (q + 1)) := by simp [s1, L1, Locals.upd]
    have hSg := byte2_cond s1 bb (q + 1) endp B 13 43 45 (by norm_num) (by norm_num) l01 l131 l21 hB he
    -- the optional sign
    obtain ⟨s4, hS3, l134, l144, hl4, hm4, hro4⟩ : ∃ s4, ExS Gen.prog s1 exS3 .normal s4 ∧
        s4.locals 13 = some (.int ⟨64, false⟩ (if q + 1 < endp ∧ (bAt B (q + 1) = 43 ∨ bAt B (q + 1) = 45)
          then q + 2 else q + 1)) ∧
        s4.locals 14 = some (.int ⟨32, true⟩ (if (q + 1 < endp ∧ (bAt B (q + 1) = 43 ∨ bAt B (q + 1) = 45)) ∧
          bAt B (q + 1) = 45 then 1 else 0)) ∧
        (∀ i, i ≠ 13 → i ≠ 14 → s4.locals i = s1.locals i) ∧ s4.mem = s1.mem ∧ s4.ro = s1.ro := by
      unfold exS3
      by_cases hsg : q + 1 < endp ∧ (bAt B (q + 1) = 43 ∨ bAt B (q + 1) = 45)
      · have hb := byte_eval s1 bb (q + 1) B 13 l01 l131 hB (by omega)
        have h45 := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ 45))
          (i32_eq_nat _ 45 (by have := bAt_lt B (q + 1); omega) (by norm_num))
        have hcond : EvE Gen.prog s1 (.cond (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.var 0) (.var 13) 1))) (.const (.int ⟨32, true⟩ 45))) (.const (.int ⟨32, true⟩ 1))
            (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, true⟩ (if bAt B (q + 1) = 45 then 1 else 0)) := by
          refine EvE.cond h45 (truthy_boolVal _) ?_
          by_cases h : bAt B (q + 1) = 45 <;> simp [h] <;> exact EvE.const _
        let t : State := { s1 with locals := s1.locals.upd 14 (.int ⟨32, true⟩ (if bAt B (q + 1) = 45 then 1 else 0)) }
        have l13t : t.locals 13 = some (.int ⟨64, false⟩ (q + 1)) := by simpa [t, Locals.upd] using l131
        refine ⟨_, ExS.ite (bc := true) hSg (by rw [decide_eq_true hsg]; exact truthy_boolVal true)
          (ExS.seq (ExS.set hcond) (ExS.set (EvE.bin (EvE.var l13t) (EvE.cast (EvE.const _) cast_u64_one)
            (u64_inc_val (q + 1) (by omega))))), by simp [Locals.upd, hsg], ?_, ?_, rfl, rfl⟩
        · simp [t, Locals.upd, hsg]
        · intro i a b; simp [t, Locals.upd, a, b]
      · refine ⟨s1, ExS.ite (bc := false) hSg (by rw [decide_eq_false hsg]; exact truthy_boolVal false) ExS.skip,
          by simp [hsg]; exact l131, by simp [hsg, s1, L1, Locals.upd], fun _ _ _ => rfl, rfl, rfl⟩
    set sgn := q + 1 < endp ∧ (bAt B (q + 1) = 43 ∨ bAt B (q + 1) = 45) with hsgn
    set r := if sgn then q + 2 else q + 1 with hr
    set eneg := sgn ∧ bAt B (q + 1) = 45 with heneg
    have hr1 : r ≤ endp + 1 := by simp only [hr]; split <;> omega
    have l04 : s4.locals 0 = some (.ptr bb 0) := by rw [hl4 0 (by decide) (by decide)]; exact l01
    have l24 : s4.locals 2 = some (.int ⟨64, false⟩ endp) := by rw [hl4 2 (by decide) (by decide)]; exact l21
    have hB4 : s4.mem bb = some B := by rw [hm4]; exact hB
    have hD := digit_cond s4 bb r endp B 13 l04 l134 l24 hB4 he
    -- the model, up to the digits
    have hmodel : expPart B endp q = if r < endp ∧ isDig (B.getD r 0) = true then
        (if eneg then -((min (expDigits B endp (endp - r) r 0).1 100000 : Nat) : Int)
          else ((min (expDigits B endp (endp - r) r 0).1 100000 : Nat) : Int), (expDigits B endp (endp - r) r 0).2)
        else (0, q) := by
      simp only [expPart, if_pos hE']
      simp only [hr, hsgn, heneg, bAt]
      try (split <;> simp)
    by_cases hdg : r < endp ∧ isDig (B.getD r 0) = true
    · rw [if_pos hdg] at hmodel
      rw [hmodel]
      obtain ⟨s5, hL, l135, l155, hl5, hm5, hro5⟩ := ex_loop bb endp B he hend (endp - r) r s4 0 rfl (by omega) l04 l24
        l134 (by rw [hl4 15 (by decide) (by decide)]; simp [s1, L1, Locals.upd]) hB4 (by norm_num)
      set ev := (expDigits B endp (endp - r) r 0).1 with hev
      set r' := (expDigits B endp (endp - r) r 0).2 with hr'
      have hevlt : ev < 1000000 := expDigits_lt B endp _ r 0 (by norm_num)
      have hr'le : r' ≤ endp := by
        have : ∀ fuel r ev, r ≤ endp → (expDigits B endp fuel r ev).2 ≤ endp := by
          intro fuel; induction fuel with
          | zero => intro r ev h; simpa [expDigits] using h
          | succ k ih =>
            intro r ev h
            unfold expDigits
            split
            · rename_i hc; exact ih _ _ (by omega)
            · simpa using h
        exact this _ _ _ (by omega)
      -- cap
      have hgt := EvE.bin (p := Gen.prog) (EvE.var l155) (EvE.cast (EvE.const _) (cast_i64_i32_nat 100000 (by norm_num)))
        (i64_gt_nat ev 100000 (by omega) (by norm_num))
      obtain ⟨s6, hT0, l156, hl6⟩ : ∃ s6, ExS Gen.prog s5 exT0 .normal s6 ∧
          s6.locals 15 = some (.int ⟨64, true⟩ (min ev 100000)) ∧ (∀ i, i ≠ 15 → s6.locals i = s5.locals i) ∧
          s6.mem = s5.mem ∧ s6.ro = s5.ro := by
        unfold exT0
        by_cases hc : ev > 100000
        · refine ⟨_, ExS.ite (bc := true) hgt (by rw [decide_eq_true hc]; exact truthy_boolVal true)
            (ExS.set (EvE.cast (EvE.const _) (cast_i64_i32_nat 100000 (by norm_num)))), ?_, ?_, rfl, rfl⟩
          · simp [Locals.upd]; omega
          · intro i hi; simp [Locals.upd, hi]
        · refine ⟨s5, ExS.ite (bc := false) hgt (by rw [decide_eq_false hc]; exact truthy_boolVal false) ExS.skip,
            by rw [min_eq_left (by omega)]; exact l155, fun _ _ => rfl, rfl, rfl⟩
      obtain ⟨hl6, hm6, hro6⟩ := hl6
      have l146 : s6.locals 14 = some (.int ⟨32, true⟩ (if eneg then 1 else 0)) := by
        rw [hl6 14 (by decide), hl5 14 (by decide) (by decide)]; exact l144
      have l106 : s6.locals 10 = some (.int ⟨64, true⟩ (i64r e10)) := by
        rw [hl6 10 (by decide), hl5 10 (by decide) (by decide), hl4 10 (by decide) (by decide),
          g 10 (by decide) (by decide) (by decide)]; exact l10
      obtain ⟨hsub, hadd⟩ := i64r_addsub e10 (min ev 100000) (by omega) (by omega) (by omega)
      have hcnd : EvE Gen.prog s6 (.cond (.var 14) (.bin .sub (some ⟨64, true⟩) (.var 10) (.var 15))
          (.bin .add (some ⟨64, true⟩) (.var 10) (.var 15)))
          (.int ⟨64, true⟩ (i64r (e10 + (if eneg then -((min ev 100000 : Nat) : Int) else ((min ev 100000 : Nat) : Int))))) := by
        refine EvE.cond (EvE.var l146) (truthy_i32_P eneg) ?_
        by_cases hn : eneg
        · simp only [decide_eq_true hn, if_true, hn]
          rw [show e10 + -((min ev 100000 : Nat) : Int) = e10 - ((min ev 100000 : Nat) : Int) by ring]
          exact EvE.bin (EvE.var l106) (EvE.var l156) hsub
        · simp only [decide_eq_false hn, hn]
          exact EvE.bin (EvE.var l106) (EvE.var l156) hadd
      let v10 : Val := .int ⟨64, true⟩ (i64r (e10 + (if eneg then -((min ev 100000 : Nat) : Int) else ((min ev 100000 : Nat) : Int))))
      let s7 : State := { s6 with locals := s6.locals.upd 10 v10 }
      have l137 : s7.locals 13 = some (.int ⟨64, false⟩ r') := by
        simp [s7, Locals.upd]; rw [hl6 13 (by decide)]; exact l135
      refine ⟨{ s7 with locals := s7.locals.upd 7 (.int ⟨64, false⟩ r') }, ?_, by simp [Locals.upd], ?_, ?_, ?_, ?_,
        hr'le, ?_, ?_⟩
      · rw [pr9_ast]
        have hT1 : ExS Gen.prog s6 exT1 .normal s7 := by unfold exT1; exact ExS.set hcnd
        have hT2 : ExS Gen.prog s7 exT2 .normal { s7 with locals := s7.locals.upd 7 (.int ⟨64, false⟩ r') } := by
          unfold exT2; exact ExS.set (EvE.var l137)
        exact ExS.ite (bc := true) hC (by rw [decide_eq_true hE]; exact truthy_boolVal true)
          (ExS.seq hS0 (ExS.seq hS1 (ExS.seq hS2 (ExS.seq hS3 (ExS.ite (bc := true) hD
            (by rw [decide_eq_true hdg]; exact truthy_boolVal true) (ExS.seq hL (ExS.seq hT0 (ExS.seq hT1 hT2))))))))
      · simp [s7, v10, Locals.upd]
      · intro i a b c d f
        simp [s7, Locals.upd, a, b]
        rw [hl6 i f, hl5 i c f, hl4 i c d, g i c d f]
      · show s6.mem = s.mem; rw [hm6, hm5, hm4]
      · show s6.ro = s.ro; rw [hro6, hro5, hro4]
      · split <;> omega
      · split <;> omega
    · rw [if_neg hdg] at hmodel
      rw [hmodel]
      refine ⟨s4, ?_, ?_, ?_, ?_, by rw [hm4], by rw [hro4], hq, by norm_num, by norm_num⟩
      · rw [pr9_ast]
        exact ExS.ite (bc := true) hC (by rw [decide_eq_true hE]; exact truthy_boolVal true)
          (ExS.seq hS0 (ExS.seq hS1 (ExS.seq hS2 (ExS.seq hS3 (ExS.ite (bc := false) hD
            (by rw [decide_eq_false hdg]; exact truthy_boolVal false) ExS.skip)))))
      · rw [hl4 7 (by decide) (by decide), g 7 (by decide) (by decide) (by decide)]; exact l7
      · rw [hl4 10 (by decide) (by decide), g 10 (by decide) (by decide) (by decide)]; simpa using l10
      · intro i a b c d f; rw [hl4 i c d, g i c d f]
  · have hmodel : expPart B endp q = (0, q) := by
      simp only [expPart]; rw [if_neg (by exact hE)]
    rw [hmodel]
    refine ⟨s, ?_, l7, by simpa using l10, fun _ _ _ _ _ _ => rfl, rfl, rfl, hq, by norm_num, by norm_num⟩
    rw [pr9_ast]
    exact ExS.ite (bc := false) hC (by rw [decide_eq_false hE]; exact truthy_boolVal false) ExS.skip

/-! ## The tail: stores, filters, conversion -/

/-- The static blocks `tobj_cr_convert` (and `tobj_cr_quot`) use. -/
def PrStatic (m : Mem) : Prop :=
  (∃ b, m 1102 = some b ∧ 260 ≤ b.length) ∧ (∃ b, m 1103 = some b ∧ 8 ≤ b.length) ∧
  (∃ b, m 1104 = some b ∧ 4 ≤ b.length) ∧ (∃ b, m 1004 = some b ∧ 260 ≤ b.length) ∧
  (∃ b, m 1005 = some b ∧ 260 ≤ b.length) ∧ (∃ b, m 1006 = some b ∧ 260 ≤ b.length) ∧
  (∃ b, m 1007 = some b ∧ 260 ≤ b.length) ∧ (∃ b, m 1008 = some b ∧ 260 ≤ b.length)

/-- `x` is none of the static blocks of the parser. -/
def PrFresh (x : Nat) : Prop :=
  x ≠ 1106 ∧ x ≠ 1102 ∧ x ≠ 1103 ∧ x ≠ 1104 ∧ x ≠ 1004 ∧ x ≠ 1005 ∧ x ≠ 1006 ∧ x ≠ 1007 ∧ x ≠ 1008

theorem evalBin_i64 (op : BinOp) (a b : Nat) :
    evalBin op (some ⟨64, true⟩) (.int ⟨64, true⟩ a) (.int ⟨64, true⟩ b) =
      binInt op ⟨64, true⟩ (.int ⟨64, true⟩ a) (.int ⟨64, true⟩ b) := by
  unfold evalBin evalBinInt; simp [isPtr]

theorem i64r_cmp (a b : Int) (ha1 : -9223372036854775808 ≤ a) (ha2 : a < 9223372036854775808)
    (hb1 : -9223372036854775808 ≤ b) (hb2 : b < 9223372036854775808) :
    evalBin .ge (some ⟨64, true⟩) (.int ⟨64, true⟩ (i64r a)) (.int ⟨64, true⟩ (i64r b)) = .ok (boolVal (decide (a ≥ b))) ∧
    evalBin .le (some ⟨64, true⟩) (.int ⟨64, true⟩ (i64r a)) (.int ⟨64, true⟩ (i64r b)) = .ok (boolVal (decide (a ≤ b))) := by
  have e : (⟨64, true⟩ : IntTy).signed = true := rfl
  constructor
  all_goals
    rw [evalBin_i64]
    simp only [binInt, intOf, if_true, bind, Res.bind_ok, ite_true]
    simp only [e, ite_true, i64r_toInt a ha1 ha2, i64r_toInt b hb1 hb2]
    rfl

theorem i64r_nat (n : Nat) : i64r n = n := by simp [i64r]

theorem cast_i64_i32r (a : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) :
    evalCast ⟨64, true⟩ (.int ⟨32, true⟩ (i32r a)) = .ok (.int ⟨64, true⟩ (i64r a)) := by
  simp only [evalCast, if_true]
  rw [i32r_toInt a h1 h2, wrap_i64r a (by omega) (by omega)]

theorem neg324_val : evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ 324) = .ok (.int ⟨32, true⟩ (i32r (-324))) := by
  simp [evalUn, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.inRange, IntTy.minVal,
    IntTy.maxVal, Res.bind, i32r]

theorem u64_bor_val (a b : Nat) :
    evalBin .bor (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) = .ok (.int ⟨64, false⟩ (a ||| b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

theorem u64_eq_val (a b : Nat) :
    evalBin .eq (some ⟨64, false⟩) (.int ⟨64, false⟩ a) (.int ⟨64, false⟩ b) = .ok (boolVal (decide (a = b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

theorem sign_or (neg : Bool) (x : Nat) (hx : x < 2 ^ 63) :
    (if neg then 9223372036854775808 else 0) ||| x = (if neg then p2 63 else 0) + x := by
  cases neg
  · simp
  · simp only [ite_true, p2]
    have := Nat.shiftLeft_add_eq_or_of_lt hx 1
    rw [Nat.one_shiftLeft] at this
    rw [show (9223372036854775808 : Nat) = 2 ^ 63 by norm_num, ← this]

theorem crBits_false_le (m : Nat) (s : Int) : crBits false m s ≤ 2047 * 2 ^ 52 := by
  unfold crBits; simp

/-- The bits the parser stores for a scanned significand `a` (exponent `e`). -/
def tailBits (neg : Bool) (a : CrAcc) (e : Int) : Nat :=
  let sgn := if neg then p2 63 else 0
  if a.nd = 0 then sgn
  else if 309 ≤ e + a.nd - 1 then sgn + 2047 * p2 52
  else if e + a.nd ≤ -324 then sgn
  else
    let N := decN a.M e
    let D := decD e
    let s := crSel N D
    crBits neg (crRound (crA N s / crB D s) (decide (crA N s % crB D s ≠ 0))) s

theorem crBits_split (neg : Bool) (m : Nat) (s : Int) :
    crBits neg m s = (if neg then p2 63 else 0) + crBits false m s := by
  unfold crBits; simp

theorem sign_val (neg : Bool) : (if neg then 9223372036854775808 else 0 : Nat) = (if neg then p2 63 else 0) := by
  cases neg <;> simp [p2]

set_option maxHeartbeats 8000000 in
/-- **The tail of `tobj_parse_real_bits`** (`*pend = q;` … `return 1;`) stores `tailBits`. -/
theorem pr_tail (s : State) (pb po xb xo : Nat) (PB XB MB : Block) (neg : Bool) (a : CrAcc) (q3 : Nat) (e : Int)
    (hro : s.ro = false) (l4 : s.locals 4 = some (.ptr pb po)) (l5 : s.locals 5 = some (.ptr xb xo))
    (l7 : s.locals 7 = some (.int ⟨64, false⟩ q3)) (l8 : s.locals 8 = some (.int ⟨32, true⟩ a.nd))
    (l10 : s.locals 10 = some (.int ⟨64, true⟩ (i64r e)))
    (l11 : s.locals 11 = some (.int ⟨64, false⟩ (if neg then 9223372036854775808 else 0)))
    (hPB : s.mem pb = some PB) (hPl : po + 8 ≤ PB.length) (hXB : s.mem xb = some XB) (hXl : xo + 8 ≤ XB.length)
    (hpx : pb ≠ xb) (fp : PrFresh pb) (fx : PrFresh xb) (hM : s.mem 1106 = some MB) (hrM : BnRep MB a.M)
    (hst : PrStatic s.mem) (hacc : AccOK a) (hnd : a.nd ≤ 200) (hq3 : q3 < 2147483648)
    (he1 : -3000000000 ≤ e) (he2 : e ≤ 3000000000) :
    ∃ s', ExS Gen.prog s (.seq pr10 (.seq pr11 (.seq pr12 (.seq pr13 (.seq pr14 (.seq pr15 (.seq pr16 pr17)))))))
        (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      (∃ X, s'.mem pb = some X ∧ Cell X po 8 q3) ∧ (∃ Y, s'.mem xb = some Y ∧ Cell Y xo 8 (tailBits neg a e)) ∧
      (∀ x, x ≠ pb → x ≠ xb → PrFresh x → s'.mem x = s.mem x) := by
  obtain ⟨fp1, fp2, fp3, fp4, fp5, fp6, fp7, fp8, fp9⟩ := fp
  obtain ⟨fx1, fx2, fx3, fx4, fx5, fx6, fx7, fx8, fx9⟩ := fx
  -- pr10: *pend = q
  have hs10 := store_int_cell s.mem pb po q3 ⟨64, false⟩ PB hPB (by simp [IntTy.bytes]; omega)
  set m10 := s.mem.upd pb (splice PB po (encodeLE (IntTy.bytes ⟨64, false⟩) q3)) with hm10
  have hP10 : ExS Gen.prog s pr10 .normal { s with mem := m10 } := by
    unfold pr10; exact ExS.store (EvE.var l4) (EvE.var l7) hro hs10
  let s10 : State := { s with mem := m10 }
  have hcellP : Cell (splice PB po (encodeLE (IntTy.bytes ⟨64, false⟩) q3)) po 8 q3 := by
    simpa [IntTy.bytes] using cell_splice_same PB po 8 q3 hPl (by norm_num; omega)
  have hX10 : m10 xb = some XB := by rw [hm10, Mem.upd_ne _ _ (Ne.symm hpx)]; exact hXB
  have fr10 : ∀ x, x ≠ pb → m10 x = s.mem x := fun x hx => by rw [hm10, Mem.upd_ne _ _ hx]
  -- storing the bits
  have hstore : ∀ (t : State) (v : Nat), t.ro = false → t.locals 5 = some (.ptr xb xo) → t.mem = m10 →
      v < 2 ^ 64 → ∀ (ex : Expr), EvE Gen.prog t ex (.int ⟨64, false⟩ v) →
      ExS Gen.prog t (.store (.int ⟨64, false⟩) (.var 5) ex) .normal
        { t with mem := m10.upd xb (splice XB xo (encodeLE (IntTy.bytes ⟨64, false⟩) v)) } := by
    intro t v hro' l5' hm' hv ex hex
    have := store_int_cell m10 xb xo v ⟨64, false⟩ XB hX10 (by simp [IntTy.bytes]; omega)
    exact ExS.store (EvE.var l5') hex hro' (by rw [hm']; exact this)
  have hfin : ∀ v, v < 2 ^ 64 → (∃ X, (m10.upd xb (splice XB xo (encodeLE (IntTy.bytes ⟨64, false⟩) v))) pb = some X ∧
      Cell X po 8 q3) ∧ (∃ Y, (m10.upd xb (splice XB xo (encodeLE (IntTy.bytes ⟨64, false⟩) v))) xb = some Y ∧
      Cell Y xo 8 v) := by
    intro v hv
    refine ⟨⟨_, by rw [Mem.upd_ne _ _ hpx, hm10]; exact Mem.upd_same _ _ _, hcellP⟩,
      ⟨_, Mem.upd_same _ _ _, by simpa [IntTy.bytes] using cell_splice_same XB xo 8 v hXl (by norm_num; omega)⟩⟩
  have frfin : ∀ v x, x ≠ pb → x ≠ xb →
      (m10.upd xb (splice XB xo (encodeLE (IntTy.bytes ⟨64, false⟩) v))) x = s.mem x := by
    intro v x a b; rw [Mem.upd_ne _ _ b, fr10 x a]
  have l5' : s10.locals 5 = some (.ptr xb xo) := l5
  have l8' : s10.locals 8 = some (.int ⟨32, true⟩ a.nd) := l8
  have l10' : s10.locals 10 = some (.int ⟨64, true⟩ (i64r e)) := l10
  have l11' : s10.locals 11 = some (.int ⟨64, false⟩ (if neg then 9223372036854775808 else 0)) := l11
  have hsgn : (if neg then 9223372036854775808 else 0 : Nat) < 2 ^ 64 := by split <;> norm_num
  have hc11 := EvE.bin (p := Gen.prog) (EvE.var l8') (EvE.const (.int ⟨32, true⟩ 0)) (i32_eq_nat a.nd 0 (by omega) (by norm_num))
  unfold tailBits
  by_cases h0 : a.nd = 0
  · simp only [if_pos h0]
    refine ⟨_, ExS.seq hP10 (ExS.seq_ret (by
      unfold pr11
      exact ExS.ite (bc := true) hc11 (by rw [decide_eq_true h0]; exact truthy_boolVal true)
        (ExS.seq (hstore s10 _ hro l5' rfl hsgn _ (EvE.var l11')) (ExS.ret (EvE.const _))))), ?_⟩
    obtain ⟨hA, hB'⟩ := hfin _ hsgn
    refine ⟨hA, by rw [← sign_val]; exact hB', fun x a b _ => frfin _ x a b⟩
  · simp only [if_neg h0]
    have hP11 : ExS Gen.prog s10 pr11 .normal s10 := by
      unfold pr11
      exact ExS.ite (bc := false) hc11 (by rw [decide_eq_false h0]; exact truthy_boolVal false) ExS.skip
    obtain ⟨hsub0, hadd0⟩ := i64r_addsub e a.nd (by omega) (by omega) (by omega)
    have hsum := EvE.bin (p := Gen.prog) (EvE.var l10') (EvE.cast (EvE.var l8') (cast_i64_i32_nat a.nd (by omega))) hadd0
    have hm1 := EvE.bin (p := Gen.prog) hsum (EvE.cast (EvE.const _) cast_i64_one) (i64_sub1_val _ (by omega) (by omega))
    have hc12 := EvE.bin (p := Gen.prog) hm1 (EvE.cast (EvE.const _) (cast_i64_i32_nat 309 (by norm_num)))
      (by rw [show (309 : Nat) = i64r 309 from rfl]; exact (i64r_cmp _ 309 (by omega) (by omega) (by omega) (by omega)).1)
    by_cases hinf : 309 ≤ e + a.nd - 1
    · simp only [if_pos hinf]
      have hv : (if neg then 9223372036854775808 else 0) ||| 9218868437227405312 < 2 ^ 64 := by
        rw [sign_or neg _ (by norm_num)]; split <;> simp [p2]
      refine ⟨_, ExS.seq hP10 (ExS.seq hP11 (ExS.seq_ret (by
        unfold pr12
        exact ExS.ite (bc := true) hc12 (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true)
          (ExS.seq (hstore s10 _ hro l5' rfl hv _ (EvE.bin (EvE.var l11') (EvE.const _) (u64_bor_val _ _)))
            (ExS.ret (EvE.const _)))))), ?_⟩
      obtain ⟨hA, Y, hY, hc⟩ := hfin _ hv
      refine ⟨hA, ⟨Y, hY, ?_⟩, fun x a b _ => frfin _ x a b⟩
      have hval : (if neg then 9223372036854775808 else 0) ||| 9218868437227405312 =
          (if neg then p2 63 else 0) + 2047 * p2 52 := by rw [sign_or neg _ (by norm_num)]; simp [p2]
      rw [← hval]; exact hc
    · simp only [if_neg hinf]
      have hP12 : ExS Gen.prog s10 pr12 .normal s10 := by
        unfold pr12
        exact ExS.ite (bc := false) hc12 (by rw [decide_eq_false (by omega)]; exact truthy_boolVal false) ExS.skip
      have hc13 := EvE.bin (p := Gen.prog) hsum (EvE.cast (EvE.un (EvE.const _) neg324_val) (cast_i64_i32r (-324)
        (by norm_num) (by norm_num))) (i64r_cmp _ (-324) (by omega) (by omega) (by norm_num) (by norm_num)).2
      by_cases hzero : e + a.nd ≤ -324
      · simp only [if_pos hzero]
        refine ⟨_, ExS.seq hP10 (ExS.seq hP11 (ExS.seq hP12 (ExS.seq_ret (by
          unfold pr13
          exact ExS.ite (bc := true) hc13 (by rw [decide_eq_true (by omega)]; exact truthy_boolVal true)
            (ExS.seq (hstore s10 _ hro l5' rfl hsgn _ (EvE.var l11')) (ExS.ret (EvE.const _))))))), ?_⟩
        obtain ⟨hA, hB'⟩ := hfin _ hsgn
        refine ⟨hA, by rw [← sign_val]; exact hB', fun x a b _ => frfin _ x a b⟩
      · simp only [if_neg hzero]
        have hP13 : ExS Gen.prog s10 pr13 .normal s10 := by
          unfold pr13
          exact ExS.ite (bc := false) hc13 (by rw [decide_eq_false (by omega)]; exact truthy_boolVal false) ExS.skip
        -- the conversion
        rcases hacc with ⟨h00, -⟩ | ⟨hnd1, hV1, hV2⟩
        · exact absurd h00 h0
        obtain ⟨⟨DB, hD, hDl⟩, ⟨QB, hQ, hQl⟩, ⟨SB, hS, hSl⟩, ⟨B4, h4, hl4⟩, ⟨B5, h5, hl5⟩, ⟨B6, h6, hl6⟩, ⟨B7, h7, hl7⟩,
          ⟨B8, h8, hl8⟩⟩ := hst
        have g : ∀ x, x ≠ pb → m10 x = s.mem x := fr10
        obtain ⟨sc, hrun, hfrc⟩ := tobj_cr_convert_run m10 1106 MB DB QB SB B4 B5 B6 B7 B8 a.M a.nd e
          (by rw [g _ (Ne.symm fp1)]; exact hM) hrM hnd1 hnd hV1 hV2 (by omega) (by omega)
          (by rw [g _ (Ne.symm fp2)]; exact hD) hDl (by rw [g _ (Ne.symm fp3)]; exact hQ) hQl
          (by rw [g _ (Ne.symm fp4)]; exact hS) hSl (by rw [g _ (Ne.symm fp5)]; exact h4)
          (by rw [g _ (Ne.symm fp6)]; exact h5) (by rw [g _ (Ne.symm fp7)]; exact h6)
          (by rw [g _ (Ne.symm fp8)]; exact h7) (by rw [g _ (Ne.symm fp9)]; exact h8) hl4 hl5 hl6 hl7 hl8
          (by unfold CvtFresh; decide)
        set mag := crBits false (crRound (crA (decN a.M e) (crSel (decN a.M e) (decD e)) /
          crB (decD e) (crSel (decN a.M e) (decD e))) (decide (crA (decN a.M e) (crSel (decN a.M e) (decD e)) %
          crB (decD e) (crSel (decN a.M e) (decD e)) ≠ 0))) (crSel (decN a.M e) (decD e)) with hmag
        have hmagle := crBits_false_le (crRound (crA (decN a.M e) (crSel (decN a.M e) (decD e)) /
          crB (decD e) (crSel (decN a.M e) (decD e))) (decide (crA (decN a.M e) (crSel (decN a.M e) (decD e)) %
          crB (decD e) (crSel (decN a.M e) (decD e)) ≠ 0))) (crSel (decN a.M e) (decD e))
        rw [← hmag] at hmagle
        let s14 : State := { s10 with mem := sc.mem, locals := s10.locals.upd 12 (.int ⟨64, false⟩ mag) }
        have hP14 : ExS Gen.prog s10 pr14 .normal s14 := by
          unfold pr14
          exact ExS.call_dst (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.var l10') EvArgs.nil)) prog_cr_convert rfl
            (by have e' : s10.ro = false := hro; rw [e']; exact hrun)
        have l12 : s14.locals 12 = some (.int ⟨64, false⟩ mag) := by simp [s14, Locals.upd]
        have hP15 : ExS Gen.prog s14 pr15 .normal s14 := by
          unfold pr15
          exact ExS.ite (bc := false) (EvE.bin (EvE.var l12) (EvE.const _) (u64_eq_val _ _))
            (by rw [decide_eq_false (by omega)]; exact truthy_boolVal false) ExS.skip
        have hv : (if neg then 9223372036854775808 else 0) ||| mag < 2 ^ 64 := by
          rw [sign_or neg _ (by omega)]; split <;> simp [p2] <;> omega
        -- the store into `bits`, from the post-conversion memory
        have hXc : sc.mem xb = some XB := by
          rw [hfrc xb fx1 fx2 fx3 fx4 fx5 fx6 fx7 fx8 fx9]; exact hX10
        have hst16 := store_int_cell sc.mem xb xo ((if neg then 9223372036854775808 else 0) ||| mag) ⟨64, false⟩ XB hXc
          (by simp [IntTy.bytes]; omega)
        have l5c : s14.locals 5 = some (.ptr xb xo) := by simpa [s14, Locals.upd] using l5'
        have l11c : s14.locals 11 = some (.int ⟨64, false⟩ (if neg then 9223372036854775808 else 0)) := by
          simpa [s14, Locals.upd] using l11'
        have hP16 : ExS Gen.prog s14 pr16 .normal { s14 with mem := sc.mem.upd xb (splice XB xo
            (encodeLE (IntTy.bytes ⟨64, false⟩) ((if neg then 9223372036854775808 else 0) ||| mag))) } := by
          unfold pr16
          exact ExS.store (EvE.var l5c) (EvE.bin (EvE.var l11c) (EvE.var l12) (u64_bor_val _ _)) hro hst16
        refine ⟨_, ExS.seq hP10 (ExS.seq hP11 (ExS.seq hP12 (ExS.seq hP13 (ExS.seq hP14 (ExS.seq hP15
          (ExS.seq hP16 (by unfold pr17; exact ExS.ret (EvE.const _)))))))), ?_, ?_, ?_⟩
        · refine ⟨_, ?_, hcellP⟩
          show (sc.mem.upd xb _) pb = _
          rw [Mem.upd_ne _ _ hpx, hfrc pb fp1 fp2 fp3 fp4 fp5 fp6 fp7 fp8 fp9, hm10]
          exact Mem.upd_same _ _ _
        · refine ⟨_, Mem.upd_same _ _ _, ?_⟩
          have hval : (if neg then 9223372036854775808 else 0) ||| mag =
              crBits neg (crRound (crA (decN a.M e) (crSel (decN a.M e) (decD e)) /
                crB (decD e) (crSel (decN a.M e) (decD e))) (decide (crA (decN a.M e) (crSel (decN a.M e) (decD e)) %
                crB (decD e) (crSel (decN a.M e) (decD e)) ≠ 0))) (crSel (decN a.M e) (decD e)) := by
            rw [sign_or neg _ (by omega), crBits_split]
          rw [← hval]
          simpa [IntTy.bytes] using cell_splice_same XB xo 8 _ hXl (show (if neg then 9223372036854775808 else 0) ||| mag
            < 256 ^ 8 by simpa using hv)
        · intro x a b hf
          obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hf
          show (sc.mem.upd xb _) x = _
          rw [Mem.upd_ne _ _ b, hfrc x f1 f2 f3 f4 f5 f6 f7 f8 f9, fr10 x a]

/-! ## The prefix -/

theorem cast_u64_u32_zero : evalCast ⟨64, false⟩ (.int ⟨32, false⟩ 0) = .ok (.int ⟨64, false⟩ 0) := by
  simp [evalCast, IntTy.modulus]

/-- `q = p; nd = 0; nmant = 0; e10 = 0; sign = …; tobj_bn_zero(&M);` -/
theorem pr_prefix (s : State) (p : Nat) (neg : Bool) (MB : Block) (hro : s.ro = false)
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ p)) (l3 : s.locals 3 = some (.int ⟨32, true⟩ (if neg then 1 else 0)))
    (hM : s.mem 1106 = some MB) (hMl : 260 ≤ MB.length) :
    ∃ s', (∀ (R : Stmt) (o : Outcome) (s2 : State), ExS Gen.prog s' R o s2 →
        ExS Gen.prog s (.seq pr0 (.seq pr1 (.seq pr2 (.seq pr3 (.seq pr4 (.seq pr5 R)))))) o s2) ∧ s'.ro = false ∧
      s'.locals 7 = some (.int ⟨64, false⟩ p) ∧ s'.locals 8 = some (.int ⟨32, true⟩ 0) ∧
      s'.locals 9 = some (.int ⟨32, true⟩ 0) ∧ s'.locals 10 = some (.int ⟨64, true⟩ (i64r 0)) ∧
      s'.locals 11 = some (.int ⟨64, false⟩ (if neg then 9223372036854775808 else 0)) ∧
      (∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → s'.locals i = s.locals i) ∧
      (∃ b, s'.mem 1106 = some b ∧ BnRep b 0) ∧ (∀ x, x ≠ 1106 → s'.mem x = s.mem x) := by
  let L7 := s.locals.upd 7 (.int ⟨64, false⟩ p)
  let L8 := L7.upd 8 (.int ⟨32, true⟩ 0)
  let L9 := L8.upd 9 (.int ⟨32, true⟩ 0)
  let L10 := L9.upd 10 (.int ⟨64, true⟩ 0)
  let L := L10.upd 11 (.int ⟨64, false⟩ (if neg then 9223372036854775808 else 0))
  have h0 : ExS Gen.prog s pr0 .normal { s with locals := L7 } := by
    unfold pr0; exact ExS.set (EvE.var l1)
  have h1 : ExS Gen.prog { s with locals := L7 } pr1 .normal { s with locals := L8 } := by
    unfold pr1; exact ExS.set (EvE.const _)
  have h2 : ExS Gen.prog { s with locals := L8 } pr2 .normal { s with locals := L9 } := by
    unfold pr2; exact ExS.set (EvE.const _)
  have h3 : ExS Gen.prog { s with locals := L9 } pr3 .normal { s with locals := L10 } := by
    unfold pr3; exact ExS.set (EvE.cast (EvE.const _) cast_i64_zero)
  have l3' : ({ s with locals := L10 } : State).locals 3 = some (.int ⟨32, true⟩ (if neg then 1 else 0)) := by
    simpa [L10, L9, L8, L7, Locals.upd] using l3
  have h4 : ExS Gen.prog { s with locals := L10 } pr4 .normal { s with locals := L } := by
    unfold pr4
    refine ExS.set (EvE.cond (EvE.var l3') (truthy_i32_01 neg) ?_)
    cases neg
    · exact EvE.cast (EvE.const _) cast_u64_u32_zero
    · exact EvE.const _
  obtain ⟨sz, hz, ⟨bz, hbz, hrz⟩, hfz⟩ := tobj_bn_zero_rep s.mem 1106 MB hM hMl
  have h5 : ExS Gen.prog { s with locals := L } pr5 .normal { s with locals := L, mem := sz.mem } := by
    unfold pr5
    exact ExS.call (EvArgs.cons (EvE.const _) EvArgs.nil) prog_tobj_bn_zero rfl (by rw [hro]; exact hz) (Or.inl rfl)
  refine ⟨_, fun R o s2 hR => ExS.seq h0 (ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5 hR))))), hro,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨bz, hbz, hrz⟩, hfz⟩
  all_goals simp [L, L10, L9, L8, L7, Locals.upd, i64r]
  intro i a b c d f; simp [a, b, c, d, f]

/-! ## The fraction -/

set_option maxHeartbeats 4000000 in
theorem pr_frac (s : State) (bb endp : Nat) (B : Block) (M nd nm : Nat) (q1 : Nat) (hbb : bb ≠ 1106)
    (he : endp ≤ B.length) (hend : endp < 2147483647) (hro : s.ro = false) (l0 : s.locals 0 = some (.ptr bb 0))
    (l2 : s.locals 2 = some (.int ⟨64, false⟩ endp)) (l7 : s.locals 7 = some (.int ⟨64, false⟩ q1))
    (l8 : s.locals 8 = some (.int ⟨32, true⟩ nd)) (l9 : s.locals 9 = some (.int ⟨32, true⟩ nm))
    (l10 : s.locals 10 = some (.int ⟨64, true⟩ (i64r 0))) (hB : s.mem bb = some B)
    (hM : ∃ blk, s.mem 1106 = some blk ∧ BnRep blk M) (hacc : AccOK ⟨M, nd, nm, 0⟩) (hnd : nd ≤ 200)
    (hnm : nm + (endp - q1) < 2147483647) (hq1 : q1 ≤ endp) :
    match (if q1 < endp ∧ (B.getD q1 0).toNat = 46 then digLoop B endp true (endp - (q1 + 1)) (q1 + 1) ⟨M, nd, nm, 0⟩
      else some (⟨M, nd, nm, 0⟩, q1)) with
    | none => ∃ s', ExS Gen.prog s pr7 (.ret (some (.int ⟨32, true⟩ 4294967295))) s'
    | some (a2, q2) => ∃ s', ExS Gen.prog s pr7 .normal s' ∧ DgPost s s' bb B a2 q2 := by
  have hlt := EvE.bin (p := Gen.prog) (EvE.var l7) (EvE.var l2) (u64_lt_val q1 endp)
  by_cases hd : q1 < endp ∧ (B.getD q1 0).toNat = 46
  · rw [if_pos hd]
    have hb := byte_eval s bb q1 B 7 l0 l7 hB (by omega)
    have heq := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ 46))
      (i32_eq_nat _ 46 (by have := bAt_lt B q1; omega) (by norm_num))
    have hc := EvE.land_true (p := Gen.prog) hlt (by rw [decide_eq_true hd.1]; exact truthy_boolVal true) heq
      (by rw [decide_eq_true (show bAt B q1 = 46 from hd.2)]; exact truthy_boolVal true)
    let t : State := { s with locals := s.locals.upd 7 (.int ⟨64, false⟩ (q1 + 1)) }
    have hset : ExS Gen.prog s (.set 7 (.bin .add (some ⟨64, false⟩) (.var 7) (.cast ⟨64, false⟩
        (.const (.int ⟨32, true⟩ 1))))) .normal t :=
      ExS.set (EvE.bin (EvE.var l7) (EvE.cast (EvE.const _) cast_u64_one) (u64_inc_val q1 (by omega)))
    have gt : ∀ i, i ≠ 7 → t.locals i = s.locals i := fun i hi => by simp [t, Locals.upd, hi]
    have hl := dg_loop bb endp B true hbb he hend (endp - (q1 + 1)) (q1 + 1) t M nd nm 0 rfl (by omega) hro
      (by rw [gt 0 (by decide)]; exact l0) (by rw [gt 2 (by decide)]; exact l2) (by simp [t, Locals.upd])
      (by rw [gt 8 (by decide)]; exact l8) (by rw [gt 9 (by decide)]; exact l9) (by rw [gt 10 (by decide)]; exact l10)
      hB hM hacc hnd (by omega) (by omega) (le_refl _)
    revert hl
    cases digLoop B endp true (endp - (q1 + 1)) (q1 + 1) ⟨M, nd, nm, 0⟩ with
    | none =>
      intro ⟨s', h⟩
      exact ⟨s', by unfold pr7; exact ExS.ite (bc := true) hc (truthy_boolVal true) (ExS.seq hset (by rw [loop1_eq]; exact h))⟩
    | some r =>
      obtain ⟨a2, q2⟩ := r
      intro ⟨s', h, hro', l7', l8', l9', l10', hl', hB', hM', hfr'⟩
      refine ⟨s', by unfold pr7; exact ExS.ite (bc := true) hc (truthy_boolVal true) (ExS.seq hset (by rw [loop1_eq]; exact h)),
        hro', l7', l8', l9', l10', fun i a b c d => by rw [hl' i a b c d, gt i a], hB', hM', hfr'⟩
  · rw [if_neg hd]
    have hc : EvE Gen.prog s (.land (.bin .lt (some ⟨64, false⟩) (.var 7) (.var 2)) (.bin .eq (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 7) 1))) (.const (.int ⟨32, true⟩ 46))))
        (boolVal false) := by
      by_cases h1 : q1 < endp
      · have hb := byte_eval s bb q1 B 7 l0 l7 hB (by omega)
        have heq := EvE.bin (p := Gen.prog) hb (EvE.const (.int ⟨32, true⟩ 46))
          (i32_eq_nat _ 46 (by have := bAt_lt B q1; omega) (by norm_num))
        exact EvE.land_true hlt (by rw [decide_eq_true h1]; exact truthy_boolVal true) heq
          (by rw [decide_eq_false (show ¬ bAt B q1 = 46 from fun h => hd ⟨h1, h⟩)]; exact truthy_boolVal false)
      · exact EvE.land_false hlt (by rw [decide_eq_false h1]; exact truthy_boolVal false)
    exact ⟨s, by unfold pr7; exact ExS.ite (bc := false) hc (truthy_boolVal false) ExS.skip,
      hro, l7, l8, l9, l10, fun _ _ _ _ _ => rfl, hB, hM, fun _ _ => rfl⟩

theorem prStatic_keep {m m' : Mem} (h : PrStatic m) (hf : ∀ x, x ≠ 1106 → m' x = m x) : PrStatic m' := by
  obtain ⟨⟨b1, h1, l1⟩, ⟨b2, h2, l2⟩, ⟨b3, h3, l3⟩, ⟨b4, h4, l4⟩, ⟨b5, h5, l5⟩, ⟨b6, h6, l6⟩, ⟨b7, h7, l7⟩,
    ⟨b8, h8, l8⟩⟩ := h
  exact ⟨⟨b1, by rw [hf _ (by decide)]; exact h1, l1⟩, ⟨b2, by rw [hf _ (by decide)]; exact h2, l2⟩,
    ⟨b3, by rw [hf _ (by decide)]; exact h3, l3⟩, ⟨b4, by rw [hf _ (by decide)]; exact h4, l4⟩,
    ⟨b5, by rw [hf _ (by decide)]; exact h5, l5⟩, ⟨b6, by rw [hf _ (by decide)]; exact h6, l6⟩,
    ⟨b7, by rw [hf _ (by decide)]; exact h7, l7⟩, ⟨b8, by rw [hf _ (by decide)]; exact h8, l8⟩⟩

/-! ## `tobj_parse_real_bits` refines `crParse` -/

set_option maxHeartbeats 16000000 in
/-- **`tobj_parse_real_bits` refines the model `crParse`**: it returns −1 / 0 exactly when the
model rejects (too many digits / syntax), and otherwise returns 1 with `*pend` and `*bits` the
model's cursor and bits (which `crParse_correct` shows are `F64.ofRat` of the decimal). -/
theorem tobj_parse_real_bits_refines (mm : Mem) (bb p endp pb po xb xo : Nat) (B PB XB MB : Block) (neg : Bool)
    (hB : mm bb = some B) (hp : p ≤ endp) (he : endp ≤ B.length) (hend : endp < 2147483647)
    (hPB : mm pb = some PB) (hPl : po + 8 ≤ PB.length) (hXB : mm xb = some XB) (hXl : xo + 8 ≤ XB.length)
    (hpx : pb ≠ xb) (fp : PrFresh pb) (fx : PrFresh xb) (hbb : bb ≠ 1106)
    (hM : mm 1106 = some MB) (hMl : 260 ≤ MB.length) (hst : PrStatic mm) :
    ∃ s' r, ExS Gen.prog ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr bb 0, .int ⟨64, false⟩ p, .int ⟨64, false⟩ endp,
        .int ⟨32, true⟩ (if neg then 1 else 0), .ptr pb po, .ptr xb xo], mm, false⟩
        Gen.tobj_parse_real_bits.body (.ret (some (.int ⟨32, true⟩ r))) s' ∧
      match crParse B p endp neg with
      | none => r = 4294967295
      | some none => r = 0
      | some (some (pend, bits)) => r = 1 ∧ (∃ X, s'.mem pb = some X ∧ Cell X po 8 pend) ∧
          (∃ Y, s'.mem xb = some Y ∧ Cell Y xo 8 bits) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr bb 0, .int ⟨64, false⟩ p, .int ⟨64, false⟩ endp,
    .int ⟨32, true⟩ (if neg then 1 else 0), .ptr pb po, .ptr xb xo], mm, false⟩
  have lk : ∀ i v, i < 6 → [Val.ptr bb 0, .int ⟨64, false⟩ p, .int ⟨64, false⟩ endp,
      .int ⟨32, true⟩ (if neg then 1 else 0), .ptr pb po, .ptr xb xo][i]? = some v → s0.locals i = some v := by
    intro i v hi hv
    interval_cases i <;> simp [s0, frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go] at hv ⊢ <;> exact hv
  have l0 : s0.locals 0 = some (.ptr bb 0) := lk 0 _ (by decide) rfl
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ p) := lk 1 _ (by decide) rfl
  have l2 : s0.locals 2 = some (.int ⟨64, false⟩ endp) := lk 2 _ (by decide) rfl
  have l3 : s0.locals 3 = some (.int ⟨32, true⟩ (if neg then 1 else 0)) := lk 3 _ (by decide) rfl
  have l4 : s0.locals 4 = some (.ptr pb po) := lk 4 _ (by decide) rfl
  have l5 : s0.locals 5 = some (.ptr xb xo) := lk 5 _ (by decide) rfl
  obtain ⟨sP, hpre, hroP, lP7, lP8, lP9, lP10, lP11, hlP, hMP, hfP⟩ := pr_prefix s0 p neg MB rfl l1 l3 hM hMl
  have lPk : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → sP.locals i = s0.locals i := hlP
  have hBP : sP.mem bb = some B := by rw [hfP bb hbb]; exact hB
  have hl1 := dg_loop bb endp B false hbb he hend (endp - p) p sP 0 0 0 0 rfl hp hroP
    (by rw [lPk 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l0)
    (by rw [lPk 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l2) lP7 lP8 lP9 lP10 hBP hMP
    (Or.inl ⟨rfl, rfl⟩) (by norm_num) (by omega) (by omega) (le_refl _)
  revert hl1
  cases h1 : digLoop B endp false (endp - p) p ⟨0, 0, 0, 0⟩ with
  | none =>
    intro ⟨s', h⟩
    have hcp : crParse B p endp neg = none := by unfold crParse; rw [h1]
    rw [hcp]
    exact ⟨s', 4294967295, by
      rw [pr_body]; exact hpre _ _ _ (ExS.seq_ret (by unfold pr6; rw [loop0_eq]; exact h)), rfl⟩
  | some r1 =>
    obtain ⟨a1, q1⟩ := r1
    intro ⟨s1, hL0, hro1, l71, l81, l91, l101, hl1', hB1, hM1, hf1⟩
    obtain ⟨hq1a, hnm1, he1, hnd1, -, hq1b⟩ := digLoop_bounds B endp false _ p ⟨0, 0, 0, 0⟩ a1 q1 h1 (by norm_num)
    have hacc1 := digLoop_ok B endp false _ p _ a1 q1 (Or.inl ⟨rfl, rfl⟩) h1
    have hq1 : q1 ≤ endp := by rcases hq1b with h | h <;> omega
    obtain ⟨M1, nd1, nm1, e1⟩ := a1
    simp only [ite_false, Bool.false_eq_true] at he1 hnm1 hnd1
    subst he1
    simp only at hnm1 hnd1 l81 l91 l101 hM1
    have hfr := pr_frac s1 bb endp B M1 nd1 nm1 q1 hbb he hend hro1
      (by rw [hl1' 0 (by decide) (by decide) (by decide) (by decide), lPk 0 (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact l0)
      (by rw [hl1' 2 (by decide) (by decide) (by decide) (by decide), lPk 2 (by decide) (by decide) (by decide)
        (by decide) (by decide)]; exact l2) l71 l81 l91 l101 hB1 hM1 hacc1 hnd1 (by omega) hq1
    revert hfr
    cases h2 : (if q1 < endp ∧ (B.getD q1 0).toNat = 46 then
        digLoop B endp true (endp - (q1 + 1)) (q1 + 1) ⟨M1, nd1, nm1, 0⟩ else some (⟨M1, nd1, nm1, 0⟩, q1)) with
    | none =>
      intro ⟨s', h⟩
      have hcp : crParse B p endp neg = none := by unfold crParse; rw [h1]; dsimp only; rw [h2]
      rw [hcp]
      exact ⟨s', 4294967295, by
        rw [pr_body]; exact hpre _ _ _ (ExS.seq (by unfold pr6; rw [loop0_eq]; exact hL0) (ExS.seq_ret h)), rfl⟩
    | some r2 =>
      obtain ⟨a2, q2⟩ := r2
      intro ⟨s2, h7, hro2, l72, l82, l92, l102, hl2', hB2, ⟨MB2, hMB2, hrM2⟩, hf2⟩
      -- bounds on a2
      have hb2 : AccOK a2 ∧ a2.nd ≤ 200 ∧ q2 ≤ endp ∧ -(endp : Int) ≤ a2.e10 ∧ a2.e10 ≤ 0 := by
        split at h2
        · rename_i hd
          obtain ⟨hqa, -, hea, hnda, hle, hor⟩ := digLoop_bounds B endp true _ (q1 + 1) _ a2 q2 h2 hnd1
          have hq2' : q2 ≤ endp := by rcases hor with h | h <;> omega
          refine ⟨digLoop_ok B endp true _ _ _ a2 q2 hacc1 h2, hnda, hq2', ?_, ?_⟩
          · rw [hea]; simp; omega
          · rw [hea]; simp
        · cases h2; exact ⟨hacc1, hnd1, hq1, by simp, by simp⟩
      obtain ⟨hacc2, hnd2, hq2, he2a, he2b⟩ := hb2
      have hcp0 : crParse B p endp neg = if a2.nmant = 0 then some none else
          some (some ((expPart B endp q2).2, tailBits neg a2 (a2.e10 + (expPart B endp q2).1))) := by
        unfold crParse; rw [h1]; dsimp only; rw [h2]; dsimp only
        split
        · rfl
        · cases hEP : expPart B endp q2 with
          | mk ex q3 => simp only [tailBits]; split_ifs <;> rfl
      rw [hcp0]
      -- the locals that survive to the tail
      have g2 : ∀ i, i ≠ 7 → i ≠ 8 → i ≠ 9 → i ≠ 10 → i ≠ 11 → s2.locals i = s0.locals i := by
        intro i a b c d f; rw [hl2' i a b c d, hl1' i a b c d, lPk i a b c d f]
      have hc8 := EvE.bin (p := Gen.prog) (EvE.var l92) (EvE.const (.int ⟨32, true⟩ 0))
        (i32_eq_nat a2.nmant 0 (by
          have := (digLoop_bounds B endp false _ p ⟨0, 0, 0, 0⟩ _ q1 h1 (by norm_num)).2.1
          split at h2
          · have := (digLoop_bounds B endp true _ (q1 + 1) _ a2 q2 h2 hnd1).2.1; simp at this; omega
          · cases h2; simp; omega) (by norm_num))
      by_cases hnm : a2.nmant = 0
      · rw [if_pos hnm]
        refine ⟨s2, 0, ?_, rfl⟩
        rw [pr_body]
        exact hpre _ _ _ (ExS.seq (by unfold pr6; rw [loop0_eq]; exact hL0) (ExS.seq h7 (ExS.seq_ret (by
          unfold pr8
          exact ExS.ite (bc := true) hc8 (by rw [decide_eq_true hnm]; exact truthy_boolVal true)
            (ExS.ret (EvE.const _))))))
      · rw [if_neg hnm]
        have hP8 : ExS Gen.prog s2 pr8 .normal s2 := by
          unfold pr8
          exact ExS.ite (bc := false) hc8 (by rw [decide_eq_false hnm]; exact truthy_boolVal false) ExS.skip
        have hfm : ∀ x, x ≠ 1106 → s2.mem x = mm x := fun x hx => by rw [hf2 x hx, hf1 x hx, hfP x hx]
        obtain ⟨s9, h9, l79, l109, hl9, hm9, hro9, hq3, hex1, hex2⟩ := ex_part s2 bb endp q2 B a2.e10 he hend hq2
          (by rw [g2 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l0)
          (by rw [g2 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l2) l72 l102 hB2
          (by omega) (by omega)
        have g9 : ∀ i, i ≠ 7 → i ≠ 10 → i ≠ 13 → i ≠ 14 → i ≠ 15 → s9.locals i = s2.locals i := hl9
        have l119 : s9.locals 11 = some (.int ⟨64, false⟩ (if neg then 9223372036854775808 else 0)) := by
          rw [g9 11 (by decide) (by decide) (by decide) (by decide) (by decide), hl2' 11 (by decide) (by decide)
            (by decide) (by decide), hl1' 11 (by decide) (by decide) (by decide) (by decide)]; exact lP11
        obtain ⟨s', ht, hP, hX, -⟩ := pr_tail s9 pb po xb xo PB XB MB2 neg a2 (expPart B endp q2).2
          (a2.e10 + (expPart B endp q2).1) (by rw [hro9]; exact hro2)
          (by rw [g9 4 (by decide) (by decide) (by decide) (by decide) (by decide),
            g2 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l4)
          (by rw [g9 5 (by decide) (by decide) (by decide) (by decide) (by decide),
            g2 5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l5)
          l79 (by rw [g9 8 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l82) l109 l119
          (by rw [hm9, hfm pb fp.1]; exact hPB) hPl (by rw [hm9, hfm xb fx.1]; exact hXB) hXl hpx fp fx
          (by rw [hm9]; exact hMB2) hrM2 (by rw [hm9]; exact prStatic_keep hst hfm) hacc2 hnd2 (by omega)
          (by omega) (by omega)
        refine ⟨s', 1, ?_, rfl, hP, hX⟩
        rw [pr_body]
        exact hpre _ _ _ (ExS.seq (by unfold pr6; rw [loop0_eq]; exact hL0) (ExS.seq h7 (ExS.seq hP8 (ExS.seq h9 ht))))

set_option maxHeartbeats 4000000 in
/-- **End to end: the C parser is correctly rounded.**  For an in-range decimal with at least one
significant digit, `tobj_parse_real_bits` returns 1 and stores `F64.ofRat (±M·10^e)` — the binary64
value nearest to the exact decimal, ties to even — where `M`, `e` are the scanned significand and
exponent. -/
theorem tobj_parse_real_bits_correct (mm : Mem) (bb p endp pb po xb xo : Nat) (B PB XB MB : Block) (neg : Bool)
    (hB : mm bb = some B) (hp : p ≤ endp) (he : endp ≤ B.length) (hend : endp < 2147483647)
    (hPB : mm pb = some PB) (hPl : po + 8 ≤ PB.length) (hXB : mm xb = some XB) (hXl : xo + 8 ≤ XB.length)
    (hpx : pb ≠ xb) (fp : PrFresh pb) (fx : PrFresh xb) (hbb : bb ≠ 1106)
    (hM : mm 1106 = some MB) (hMl : 260 ≤ MB.length) (hst : PrStatic mm)
    (a1 : CrAcc) (q1 : Nat) (h1 : digLoop B endp false (endp - p) p ⟨0, 0, 0, 0⟩ = some (a1, q1))
    (a2 : CrAcc) (q2 : Nat)
    (h2 : (if q1 < endp ∧ (B.getD q1 0).toNat = 46 then digLoop B endp true (endp - (q1 + 1)) (q1 + 1) a1
      else some (a1, q1)) = some (a2, q2))
    (hnd : 1 ≤ a2.nd) (hr1 : -324 < a2.e10 + (expPart B endp q2).1 + a2.nd)
    (hr2 : a2.e10 + (expPart B endp q2).1 + a2.nd - 1 < 309) :
    ∃ s', ExS Gen.prog ⟨frameLocals [0, 1, 2, 3, 4, 5] [.ptr bb 0, .int ⟨64, false⟩ p, .int ⟨64, false⟩ endp,
        .int ⟨32, true⟩ (if neg then 1 else 0), .ptr pb po, .ptr xb xo], mm, false⟩
        Gen.tobj_parse_real_bits.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      (∃ X, s'.mem pb = some X ∧ Cell X po 8 (expPart B endp q2).2) ∧
      ∃ Y, s'.mem xb = some Y ∧ Cell Y xo 8 (ofRat (if neg then
        -((a2.M : Rat) * (10:Rat) ^ (a2.e10 + (expPart B endp q2).1))
        else (a2.M : Rat) * (10:Rat) ^ (a2.e10 + (expPart B endp q2).1))) := by
  obtain ⟨s', r, hrun, hm⟩ := tobj_parse_real_bits_refines mm bb p endp pb po xb xo B PB XB MB neg hB hp he hend hPB hPl
    hXB hXl hpx fp fx hbb hM hMl hst
  have hok2 : AccOK a2 := by
    have hok1 := digLoop_ok B endp false _ _ _ _ _ (Or.inl ⟨rfl, rfl⟩) h1
    split at h2
    · exact digLoop_ok B endp true _ _ _ _ _ hok1 h2
    · cases h2; exact hok1
  have hnm : a2.nmant ≠ 0 := by
    rcases hok2 with ⟨h0, -⟩ | -
    · omega
    · have hb1 := digLoop_bounds B endp false _ p ⟨0, 0, 0, 0⟩ a1 q1 h1 (by norm_num)
      -- every significant digit was counted as a mantissa digit
      have key : ∀ (b : Block) (endp : Nat) (frac : Bool) fuel q (a a' : CrAcc) q',
          digLoop b endp frac fuel q a = some (a', q') → a'.nd ≤ a.nd + a'.nmant - a.nmant ∧ a.nmant ≤ a'.nmant := by
        intro b endp frac fuel
        induction fuel with
        | zero => intro q a a' q' h; simp [digLoop] at h; obtain ⟨rfl, rfl⟩ := h; omega
        | succ k ih =>
          intro q a a' q' h
          unfold digLoop at h
          split at h
          · split at h
            · cases h
            · rename_i a1 h1'
              have hs : a1.nd ≤ a.nd + 1 ∧ a1.nmant = a.nmant + 1 := by
                unfold digStep at h1'; dsimp only at h1'
                split at h1'
                · split at h1'
                  · cases h1'
                  · cases h1'; exact ⟨le_refl _, rfl⟩
                · cases h1'; exact ⟨Nat.le_succ _, rfl⟩
              have := ih _ _ _ _ h; omega
          · cases h; omega
      have k1 := key B endp false _ p _ a1 q1 h1
      have k2 : a2.nd ≤ a1.nd + a2.nmant - a1.nmant ∧ a1.nmant ≤ a2.nmant := by
        split at h2
        · exact key B endp true _ _ _ _ _ h2
        · cases h2; omega
      simp at k1; omega
  have hcp : crParse B p endp neg = some (some ((expPart B endp q2).2,
      tailBits neg a2 (a2.e10 + (expPart B endp q2).1))) := by
    unfold crParse; rw [h1]; dsimp only; rw [h2]; dsimp only
    rw [if_neg hnm]
    cases hEP : expPart B endp q2 with
    | mk ex q3 => simp only [tailBits]; split_ifs <;> rfl
  rw [hcp] at hm
  obtain ⟨rfl, hP, Y, hY, hc⟩ := hm
  refine ⟨s', hrun, hP, Y, hY, ?_⟩
  have htb : tailBits neg a2 (a2.e10 + (expPart B endp q2).1) =
      ofRat (if neg then -((a2.M : Rat) * (10:Rat) ^ (a2.e10 + (expPart B endp q2).1))
        else (a2.M : Rat) * (10:Rat) ^ (a2.e10 + (expPart B endp q2).1)) := by
    unfold tailBits
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact crParse_correct B p endp neg a1 q1 h1 a2 q2 h2 hnd hr1 hr2
  rw [htb] at hc; exact hc

end Obj.Core
