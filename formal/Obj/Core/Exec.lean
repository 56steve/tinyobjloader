import Obj.C.Gen
import Obj.C.Hoare
import Obj.C.Lemmas
import Obj.Core.Attr
/-!
# Symbolic execution of MiniC by rewriting

Per-constructor equations for `evalExpr` / `evalArgs` / `execStmt` at fuel
`f + 1`.  Unlike the full equation lemmas these only fire on a concrete
constructor, so `simp [mc]` never unfolds the body of an unknown callee:
calls are discharged by callee summaries (`∀ n, K ≤ n → execStmt … = …`).
-/
namespace Obj.Core
open Obj.C

variable {p : Prog} {f : Nat} {s : State}

@[mc] theorem ev_const (v : Val) : evalExpr p (f + 1) s (.const v) = .ok v := rfl
@[mc] theorem ev_var (i : Nat) : evalExpr p (f + 1) s (.var i) =
    (match s.locals i with | some v => .ok v | none => .ub) := rfl
@[mc] theorem ev_load (ty : Ty) (a : Expr) : evalExpr p (f + 1) s (.load ty a) =
    Res.bind (evalExpr p f s a) (fun pa => load s.mem ty pa) := rfl
@[mc] theorem ev_index (b i : Expr) (elem : Nat) : evalExpr p (f + 1) s (.index b i elem) =
    Res.bind (evalExpr p f s b) (fun pb => Res.bind (evalExpr p f s i) (fun vi =>
      match vi with
      | .int t n => if t.signed then ptrAdd s.mem pb (t.toInt n * elem) else ptrAddN s.mem pb (n * elem)
      | _ => .ub)) := rfl
@[mc] theorem ev_field (b : Expr) (off : Nat) : evalExpr p (f + 1) s (.field b off) =
    Res.bind (evalExpr p f s b) (fun pb => ptrAddN s.mem pb off) := rfl
@[mc] theorem ev_bin (op : BinOp) (t : Option IntTy) (a b : Expr) : evalExpr p (f + 1) s (.bin op t a b) =
    Res.bind (evalExpr p f s a) (fun va => Res.bind (evalExpr p f s b) (fun vb => evalBin op t va vb)) := rfl
@[mc] theorem ev_un (op : UnOp) (t : IntTy) (a : Expr) : evalExpr p (f + 1) s (.un op t a) =
    Res.bind (evalExpr p f s a) (fun va => evalUn op t va) := rfl
@[mc] theorem ev_cast (t : IntTy) (a : Expr) : evalExpr p (f + 1) s (.cast t a) =
    Res.bind (evalExpr p f s a) (fun va => evalCast t va) := rfl
@[mc] theorem ev_land (a b : Expr) : evalExpr p (f + 1) s (.land a b) =
    Res.bind (evalExpr p f s a) (fun va => Res.bind (truthy va) (fun ba =>
      if ba then Res.bind (evalExpr p f s b) (fun vb => Res.bind (truthy vb) (fun bb => .ok (boolVal bb)))
      else .ok (boolVal false))) := rfl
@[mc] theorem ev_lor (a b : Expr) : evalExpr p (f + 1) s (.lor a b) =
    Res.bind (evalExpr p f s a) (fun va => Res.bind (truthy va) (fun ba =>
      if ba then .ok (boolVal true)
      else Res.bind (evalExpr p f s b) (fun vb => Res.bind (truthy vb) (fun bb => .ok (boolVal bb))))) := rfl
@[mc] theorem ev_cond (c a b : Expr) : evalExpr p (f + 1) s (.cond c a b) =
    Res.bind (evalExpr p f s c) (fun vc => Res.bind (truthy vc) (fun bc =>
      if bc then evalExpr p f s a else evalExpr p f s b)) := rfl
@[mc] theorem ev_call (g : Nat) (args : List Expr) : evalExpr p (f + 1) s (.call g args) =
    Res.bind (evalArgs p f s args) (fun vs =>
      match p g with
      | none => .ub
      | some fn =>
        if fn.params.length = vs.length then
          Res.bind (execStmt p f ⟨frameLocals fn.params vs, s.mem, true⟩ fn.body) (fun r =>
            match r.1 with
            | .ret (some v) => .ok v
            | _ => .ub)
        else .ub) := rfl

@[mc] theorem ea_nil : evalArgs p (f + 1) s [] = .ok [] := rfl
@[mc] theorem ea_cons (e : Expr) (es : List Expr) : evalArgs p (f + 1) s (e :: es) =
    Res.bind (evalExpr p f s e) (fun v => Res.bind (evalArgs p f s es) (fun vs => .ok (v :: vs))) := rfl

@[mc] theorem ex_skip : execStmt p (f + 1) s .skip = .ok (.normal, s) := rfl
@[mc] theorem ex_set (i : Nat) (e : Expr) : execStmt p (f + 1) s (.set i e) =
    Res.bind (evalExpr p f s e) (fun v => .ok (.normal, { s with locals := s.locals.upd i v })) := rfl
@[mc] theorem ex_store (ty : Ty) (a e : Expr) : execStmt p (f + 1) s (.store ty a e) =
    Res.bind (evalExpr p f s a) (fun pa => Res.bind (evalExpr p f s e) (fun v =>
      Res.bind (guard (!s.ro)) (fun _ => Res.bind (store s.mem ty pa v) (fun m =>
        .ok (.normal, { s with mem := m }))))) := rfl
@[mc] theorem ex_eval (e : Expr) : execStmt p (f + 1) s (.eval e) =
    Res.bind (evalExpr p f s e) (fun _ => .ok (.normal, s)) := rfl
@[mc] theorem ex_call (dst : Option Nat) (g : Nat) (args : List Expr) :
    execStmt p (f + 1) s (.call dst g args) =
    Res.bind (evalArgs p f s args) (fun vs =>
      match p g with
      | none => .ub
      | some fn =>
        if fn.params.length = vs.length then
          Res.bind (execStmt p f ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body) (fun r =>
            match r.1, dst with
            | .ret (some v), some d =>
                .ok (.normal, { s with mem := r.2.mem, locals := s.locals.upd d v })
            | .ret _, none => .ok (.normal, { s with mem := r.2.mem })
            | .normal, none => .ok (.normal, { s with mem := r.2.mem })
            | _, _ => .ub)
        else .ub) := by
  simp only [execStmt]
  cases evalArgs p f s args <;> try rfl
@[mc] theorem ex_seq (a b : Stmt) : execStmt p (f + 1) s (.seq a b) =
    Res.bind (execStmt p f s a) (fun r =>
      match r.1 with
      | .normal => execStmt p f r.2 b
      | o => .ok (o, r.2)) := by
  simp only [execStmt]
  cases execStmt p f s a <;> try rfl
@[mc] theorem ex_ite (c : Expr) (a b : Stmt) : execStmt p (f + 1) s (.ite c a b) =
    Res.bind (evalExpr p f s c) (fun vc => Res.bind (truthy vc) (fun bc =>
      if bc then execStmt p f s a else execStmt p f s b)) := rfl
@[mc] theorem ex_brk : execStmt p (f + 1) s .brk = .ok (.brk, s) := rfl
@[mc] theorem ex_cont : execStmt p (f + 1) s .cont = .ok (.cont, s) := rfl
@[mc] theorem ex_ret_none : execStmt p (f + 1) s (.ret none) = .ok (.ret none, s) := rfl
@[mc] theorem ex_ret (e : Expr) : execStmt p (f + 1) s (.ret (some e)) =
    Res.bind (evalExpr p f s e) (fun v => .ok (.ret (some v), s)) := rfl

/-! Monad plumbing. -/
@[mc] theorem bind_ok' {α β} (a : α) (g : α → Res β) : Res.bind (.ok a) g = g a := rfl
@[mc] theorem bind_ub' {α β} (g : α → Res β) : Res.bind (.ub) g = .ub := rfl
@[mc] theorem bind_ite' {α β} (c : Prop) [Decidable c] (a b : Res α) (g : α → Res β) :
    Res.bind (if c then a else b) g = if c then Res.bind a g else Res.bind b g := by
  split <;> rfl
@[mc] theorem ite_ite_same {α} (A B : Prop) [Decidable A] [Decidable B] (x y : α) :
    (if A then x else if B then x else y) = if A ∨ B then x else y := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
@[mc] theorem ite_ok_pair {α β} (c : Prop) [Decidable c] (a b : α) (s : β) :
    (if c then (Res.ok (a, s) : Res (α × β)) else Res.ok (b, s)) = Res.ok (if c then a else b, s) := by
  split <;> rfl
theorem ite_ok_val {α} (c : Prop) [Decidable c] (a b : α) :
    (if c then (Res.ok a : Res α) else Res.ok b) = Res.ok (if c then a else b) := by
  split <;> rfl
theorem ite_val_int (c : Prop) [Decidable c] (t : IntTy) (a b : Nat) :
    (if c then Val.int t a else Val.int t b) = Val.int t (if c then a else b) := by
  split <;> rfl
theorem ite_val_f64 (c : Prop) [Decidable c] (a b : Nat) :
    (if c then Val.f64 a else Val.f64 b) = Val.f64 (if c then a else b) := by
  split <;> rfl
@[mc] theorem guard_false : guard (!false) = .ok () := rfl
@[mc] theorem guard_true : guard true = .ok () := rfl

/-! Loops (never unfolded by `mc`; use these with an induction). -/
theorem exec_loop_next {body step : Stmt} {s1 s2 : State} {o : Outcome} {r : Res (Outcome × State)}
    (hb : execStmt p f s body = .ok (o, s1)) (ho : o = .normal ∨ o = .cont)
    (hs : execStmt p f s1 step = .ok (.normal, s2))
    (hr : execStmt p f s2 (.loop body step) = r) :
    execStmt p (f + 1) s (.loop body step) = r := by
  rcases ho with rfl | rfl <;> simp [execStmt, hb, hs, hr]

theorem exec_loop_brk {body step : Stmt} {s1 : State}
    (hb : execStmt p f s body = .ok (.brk, s1)) :
    execStmt p (f + 1) s (.loop body step) = .ok (.normal, s1) := by
  simp [execStmt, hb]

theorem exec_loop_ret {body step : Stmt} {s1 : State} {v : Option Val}
    (hb : execStmt p f s body = .ok (.ret v, s1)) :
    execStmt p (f + 1) s (.loop body step) = .ok (.ret v, s1) := by
  simp [execStmt, hb]

def loopBody : Stmt → Stmt
  | .loop b _ => b
  | _ => .skip
def loopStep : Stmt → Stmt
  | .loop _ st => st
  | _ => .skip

/-! Summaries ⇒ `ExS`. -/
theorem ExS.of_run {st : Stmt} {o : Outcome} {s' : State} (K : Nat)
    (h : ∀ n, K ≤ n → execStmt p n s st = .ok (o, s')) : ExS p s st o s' := ⟨K, h⟩

/-! Locals. -/
@[mc] theorem upd_same (l : Locals) (i : Nat) (v : Val) : l.upd i v i = some v := by
  simp [Locals.upd]
@[mc] theorem upd_other (l : Locals) (i j : Nat) (v : Val) (h : j ≠ i := by decide) :
    l.upd i v j = l j := by simp [Locals.upd, h]

@[mc high] theorem frameLocals_nil (vs : List Val) (i : Nat) : frameLocals [] vs i = none := by
  simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]

@[mc high] theorem frameLocals_cons (q : Nat) (ps : List Nat) (v : Val) (vs : List Val) (i : Nat) :
    frameLocals (q :: ps) (v :: vs) i = if i = q then some v else frameLocals ps vs i := by
  unfold frameLocals
  by_cases h : i = q
  · subst h; simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
  · simp only [h, ite_false]
    have : (q :: ps).idxOf? i = (ps.idxOf? i).map (· + 1) := by
      simp [List.idxOf?, List.findIdx?_cons, beq_iff_eq, Ne.symm h]
    rw [this]
    cases ps.idxOf? i <;> simp

theorem upd_self (l : Locals) (i : Nat) (v : Val) (h : l i = some v) : l.upd i v = l := by
  funext j; simp [Locals.upd]; intro hj; subst hj; exact h.symm

/-! Int casts of naturals against literals (comparison results). -/
@[mc] theorem cast_le_lit (c k : Nat) : ((c : Int) ≤ (OfNat.ofNat k : Int)) ↔ c ≤ OfNat.ofNat k :=
  Int.ofNat_le
@[mc] theorem lit_le_cast (c k : Nat) : ((OfNat.ofNat k : Int) ≤ (c : Int)) ↔ OfNat.ofNat k ≤ c :=
  Int.ofNat_le
@[mc] theorem cast_lt_lit (c k : Nat) : ((c : Int) < (OfNat.ofNat k : Int)) ↔ c < OfNat.ofNat k :=
  Int.ofNat_lt
@[mc] theorem lit_lt_cast (c k : Nat) : ((OfNat.ofNat k : Int) < (c : Int)) ↔ OfNat.ofNat k < c :=
  Int.ofNat_lt
@[mc] theorem cast_eq_lit (c k : Nat) : ((c : Int) = (OfNat.ofNat k : Int)) ↔ c = OfNat.ofNat k :=
  Int.ofNat_inj

/-! ## Value-level evaluation (small operands) -/

abbrev i32 : IntTy := ⟨32, true⟩
abbrev u8t : IntTy := ⟨8, false⟩
abbrev i8t : IntTy := ⟨8, true⟩
abbrev i64 : IntTy := ⟨64, true⟩
abbrev u32 : IntTy := ⟨32, false⟩

@[mc] theorem un_lnot (t : IntTy) (v : Val) :
    evalUn .lnot t v = Res.bind (truthy v) (fun b => .ok (boolVal (!b))) := rfl
@[mc] theorem un_neg_f64 (t : IntTy) (x : Nat) : evalUn .neg t (.f64 x) = .ok (.f64 (F64.negBits x)) := rfl

@[mc] theorem truthy_bool (b : Bool) : truthy (boolVal b) = .ok b := by cases b <;> rfl
@[mc] theorem truthy_int (t : IntTy) (n : Nat) : truthy (.int t n) = .ok (n != 0) := rfl
@[mc] theorem truthy_ptr (b o : Nat) : truthy (.ptr b o) = .ok true := rfl
@[mc] theorem truthy_null : truthy .null = .ok false := rfl

/-- Signed representation of a small non-negative value is itself. -/
theorem toInt_small (t : IntTy) (a : Nat) (h : a < 2 ^ (t.width - 1)) : t.toInt a = a := by
  unfold IntTy.toInt; split
  · rename_i hh; exfalso; have := hh.2; omega
  · rfl

/-- Unsigned -> unsigned conversion of an in-range value. -/
@[mc] theorem cast_u_to_u (w w' a : Nat) (h : a < 2 ^ w') :
    evalCast ⟨w', false⟩ (.int ⟨w, false⟩ a) = .ok (.int ⟨w', false⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

/-- Unsigned -> signed conversion: plain `% 2^w'` (no range condition). -/
@[mc] theorem cast_u_to_s_mod (w w' a : Nat) :
    evalCast ⟨w', true⟩ (.int ⟨w, false⟩ a) = .ok (.int ⟨w', true⟩ (a % 2 ^ w')) := by
  simp [evalCast, IntTy.modulus]

/-- `-k` for a small `i32` constant `k > 0`. -/
@[mc] theorem un_neg_i32_small (k : Nat) (h0 : 0 < k) (hk : k < 2147483648) :
    evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ k) = .ok (.int ⟨32, true⟩ (4294967296 - k)) := by
  unfold evalUn
  simp only [intOf, ite_true, Res.bind_eq, Res.bind_ok]
  rw [toInt_small ⟨32, true⟩ k (by simp; omega)]
  unfold arith
  have hr : IntTy.inRange ⟨32, true⟩ (-(k : Int)) = true := by
    simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega
  simp only [ite_true, hr]
  congr 2
  simp only [IntTy.wrap, IntTy.modulus]
  have : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
  rw [this]; omega

/-- Unsigned -> signed conversion of an in-range value (unsigned source: plain `% 2^w'`). -/
@[mc] theorem cast_u_to_s (w w' a : Nat) (h : a < 2 ^ w') :
    evalCast ⟨w', true⟩ (.int ⟨w, false⟩ a) = .ok (.int ⟨w', true⟩ a) := by
  simp [evalCast, IntTy.modulus, Nat.mod_eq_of_lt h]

theorem wrap_nat (t : IntTy) (a : Nat) (h : a < 2 ^ t.width) : t.wrap (a : Int) = a := by
  unfold IntTy.wrap IntTy.modulus
  have h' : (a : Int) < ((2 ^ t.width : Nat) : Int) := by exact_mod_cast h
  rw [Int.emod_eq_of_lt (by omega) h']
  rfl

/-- Signed -> any conversion of a small non-negative value. -/
@[mc] theorem cast_s_to_any (w w' : Nat) (sg : Bool) (a : Nat) (h : a < 2 ^ (w - 1)) (hlt : a < 2 ^ w') :
    evalCast ⟨w', sg⟩ (.int ⟨w, true⟩ a) = .ok (.int ⟨w', sg⟩ a) := by
  simp only [evalCast, ite_true]
  rw [toInt_small ⟨w, true⟩ a h, wrap_nat ⟨w', sg⟩ a hlt]

@[mc] theorem bin_int (op : BinOp) (t ta tb : IntTy) (a b : Nat) :
    evalBin op (some t) (.int ta a) (.int tb b) = binInt op t (.int ta a) (.int tb b) := rfl
theorem bin_s (op : BinOp) (w a b : Nat) :
    evalBin op (some ⟨w, true⟩) (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) =
      binInt op ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) := rfl
theorem bin_u (op : BinOp) (w a b : Nat) :
    evalBin op (some ⟨w, false⟩) (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) =
      binInt op ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) := rfl

section
variable (w a b : Nat)
@[mc] theorem bu_lt : binInt .lt ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (boolVal (decide (a < b))) := by simp [binInt, intOf]
@[mc] theorem bu_le : binInt .le ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (boolVal (decide (a ≤ b))) := by simp [binInt, intOf]
@[mc] theorem bu_gt : binInt .gt ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (boolVal (decide (a > b))) := by simp [binInt, intOf]
@[mc] theorem bu_ge : binInt .ge ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (boolVal (decide (a ≥ b))) := by simp [binInt, intOf]
@[mc] theorem bu_eq : binInt .eq ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (boolVal (decide (a = b))) := by simp [binInt, intOf]
@[mc] theorem bu_ne : binInt .ne ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (boolVal (decide (a ≠ b))) := by simp [binInt, intOf]
@[mc] theorem bu_add : binInt .add ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (.int ⟨w, false⟩ ((a + b) % 2 ^ w)) := by simp [binInt, intOf, IntTy.modulus]
@[mc] theorem bu_sub : binInt .sub ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (.int ⟨w, false⟩ (if b ≤ a then a - b else a + 2 ^ w - b)) := by simp [binInt, intOf, IntTy.modulus]
@[mc] theorem bu_mul : binInt .mul ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (.int ⟨w, false⟩ ((a * b) % 2 ^ w)) := by simp [binInt, intOf, IntTy.modulus]
@[mc] theorem bu_band : binInt .band ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (.int ⟨w, false⟩ (a &&& b)) := by simp [binInt, intOf]
@[mc] theorem bu_bor : binInt .bor ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨w, false⟩ b) = .ok (.int ⟨w, false⟩ (a ||| b)) := by simp [binInt, intOf]

variable (ha : a < 2 ^ (w - 1)) (hb : b < 2 ^ (w - 1))
include ha hb
@[mc] theorem bs_lt : binInt .lt ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (boolVal (decide (a < b))) := by
  simp [binInt, intOf, toInt_small ⟨w, true⟩ a ha, toInt_small ⟨w, true⟩ b hb]
@[mc] theorem bs_le : binInt .le ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (boolVal (decide (a ≤ b))) := by
  simp [binInt, intOf, toInt_small ⟨w, true⟩ a ha, toInt_small ⟨w, true⟩ b hb]
@[mc] theorem bs_gt : binInt .gt ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (boolVal (decide (a > b))) := by
  simp [binInt, intOf, toInt_small ⟨w, true⟩ a ha, toInt_small ⟨w, true⟩ b hb]
@[mc] theorem bs_ge : binInt .ge ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (boolVal (decide (a ≥ b))) := by
  simp [binInt, intOf, toInt_small ⟨w, true⟩ a ha, toInt_small ⟨w, true⟩ b hb]
@[mc] theorem bs_eq : binInt .eq ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (boolVal (decide (a = b))) := by
  simp [binInt, intOf, toInt_small ⟨w, true⟩ a ha, toInt_small ⟨w, true⟩ b hb, Int.ofNat_inj]
@[mc] theorem bs_ne : binInt .ne ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (boolVal (decide (a ≠ b))) := by
  simp [binInt, intOf, toInt_small ⟨w, true⟩ a ha, toInt_small ⟨w, true⟩ b hb, Int.ofNat_inj]
end

/-- In-range check + wrap of a small non-negative result. -/
theorem arith_small (t : IntTy) (hs : t.signed = true) (z : Nat) (hz : z < 2 ^ (t.width - 1))
    (hw : 1 ≤ t.width) : arith t (z : Int) = .ok (.int t z) := by
  have hpow : 2 ^ t.width = 2 * 2 ^ (t.width - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt : z < 2 ^ t.width := by omega
  have hz' : ((z : Int)) < ((2 ^ (t.width - 1) : Nat) : Int) := by exact_mod_cast hz
  have hp1 : ((2 ^ (t.width - 1) : Nat) : Int) = (2 : Int) ^ (t.width - 1) := by
    simp [Int.natCast_pow]
  simp only [arith, hs, ite_true, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  rw [← hp1, wrap_nat t z hlt]
  have h1 : -((2 ^ (t.width - 1) : Nat) : Int) ≤ (z : Int) := by omega
  have h2 : (z : Int) ≤ ((2 ^ (t.width - 1) : Nat) : Int) - 1 := by omega
  rw [hp1] at h1 h2
  simp [h1, h2]

@[mc] theorem bs_add (w a b : Nat) (hw : 1 ≤ w) (hab : a + b < 2 ^ (w - 1)) :
    binInt .add ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (.int ⟨w, true⟩ (a + b)) := by
  have ha : a < 2 ^ (w - 1) := by omega
  have hb : b < 2 ^ (w - 1) := by omega
  simp only [binInt, intOf, ite_true, Res.bind_eq, Res.bind_ok, toInt_small ⟨w, true⟩ a ha,
    toInt_small ⟨w, true⟩ b hb]
  exact_mod_cast arith_small ⟨w, true⟩ rfl (a + b) hab hw
@[mc] theorem bs_sub (w a b : Nat) (hw : 1 ≤ w) (ha : a < 2 ^ (w - 1)) (hb : b ≤ a) :
    binInt .sub ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (.int ⟨w, true⟩ (a - b)) := by
  have hb' : b < 2 ^ (w - 1) := by omega
  simp only [binInt, intOf, ite_true, Res.bind_eq, Res.bind_ok, toInt_small ⟨w, true⟩ a ha,
    toInt_small ⟨w, true⟩ b hb']
  have := arith_small ⟨w, true⟩ rfl (a - b) (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha) hw
  rw [show ((a : Int) - (b : Int)) = ((a - b : Nat) : Int) by omega]
  exact this
@[mc] theorem bs_mul (w a b : Nat) (hw : 1 ≤ w) (ha : a < 2 ^ (w - 1)) (hb : b < 2 ^ (w - 1))
    (hab : a * b < 2 ^ (w - 1)) :
    binInt .mul ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (.int ⟨w, true⟩ (a * b)) := by
  simp only [binInt, intOf, ite_true, Res.bind_eq, Res.bind_ok, toInt_small ⟨w, true⟩ a ha,
    toInt_small ⟨w, true⟩ b hb]
  exact_mod_cast arith_small ⟨w, true⟩ rfl (a * b) hab hw

/-! Doubles. -/
@[mc] theorem bin_f64 (op : BinOp) (t : Option IntTy) (a b : Nat) :
    evalBin op t (.f64 a) (.f64 b) = binF64 op a b := rfl
@[mc] theorem f64_mul (a b : Nat) : binF64 .mul a b = .ok (.f64 (F64.mulBits a b)) := rfl
@[mc] theorem f64_div (a b : Nat) : binF64 .div a b = .ok (.f64 (F64.divBits a b)) := rfl
@[mc] theorem f64_add (a b : Nat) : binF64 .add a b = .ok (.f64 (F64.addBits a b)) := rfl
@[mc] theorem f64_sub (a b : Nat) : binF64 .sub a b = .ok (.f64 (F64.subBits a b)) := rfl
/-- IEEE comparisons, kept symbolic (`f64Key`, `f64IsNaN`). -/
@[mc] theorem f64_eq (a b : Nat) :
    binF64 .eq a b = .ok (boolVal (!(f64IsNaN a || f64IsNaN b) && decide (f64Key a = f64Key b))) := rfl
@[mc] theorem f64_gt (a b : Nat) :
    binF64 .gt a b = .ok (boolVal (!(f64IsNaN a || f64IsNaN b) && decide (f64Key a > f64Key b))) := rfl
@[mc] theorem f64_ge (a b : Nat) :
    binF64 .ge a b = .ok (boolVal (!(f64IsNaN a || f64IsNaN b) && decide (f64Key a ≥ f64Key b))) := rfl
@[mc] theorem f64_lt (a b : Nat) :
    binF64 .lt a b = .ok (boolVal (!(f64IsNaN a || f64IsNaN b) && decide (f64Key a < f64Key b))) := rfl
@[mc] theorem f64_le (a b : Nat) :
    binF64 .le a b = .ok (boolVal (!(f64IsNaN a || f64IsNaN b) && decide (f64Key a ≤ f64Key b))) := rfl
@[mc] theorem cast_f64_id (x : Nat) : evalCast ⟨64, false⟩ (.f64 x) = .ok (.f64 x) := rfl

/-! Shifts and bit operations on representations. -/
@[mc] theorem bu_shr (w a : Nat) (sg : Bool) (wb k : Nat) (hk : k < w) (hk2 : k < 2 ^ (wb - 1)) :
    binInt .shr ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨wb, sg⟩ k) = .ok (.int ⟨w, false⟩ (a / 2 ^ k)) := by
  have ht : (⟨wb, sg⟩ : IntTy).toInt k = k := by
    unfold IntTy.toInt; split
    · rename_i hh; exfalso; have := hh.2; simp at this; omega
    · rfl
  simp [binInt, intOf, ht, Obj.C.guard, hk]
@[mc] theorem bu_shl (w a : Nat) (sg : Bool) (wb k : Nat) (hk : k < w) (hk2 : k < 2 ^ (wb - 1)) :
    binInt .shl ⟨w, false⟩ (.int ⟨w, false⟩ a) (.int ⟨wb, sg⟩ k) =
      .ok (.int ⟨w, false⟩ ((a * 2 ^ k) % 2 ^ w)) := by
  have ht : (⟨wb, sg⟩ : IntTy).toInt k = k := by
    unfold IntTy.toInt; split
    · rename_i hh; exfalso; have := hh.2; simp at this; omega
    · rfl
  simp [binInt, intOf, ht, Obj.C.guard, hk, IntTy.modulus]
@[mc] theorem bs_band (w a b : Nat) :
    binInt .band ⟨w, true⟩ (.int ⟨w, true⟩ a) (.int ⟨w, true⟩ b) = .ok (.int ⟨w, true⟩ (a &&& b)) := by
  simp [binInt, intOf]
@[mc] theorem ptrAddN_ptr (m : Mem) (b o k : Nat) (blk : Block) (hm : m b = some blk)
    (h : o + k ≤ blk.length) : ptrAddN m (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, h]

@[mc] theorem mod64_small (a : Nat) (h : a < 18446744073709551616) : a % 18446744073709551616 = a :=
  Nat.mod_eq_of_lt h
@[mc] theorem mod32_small (a : Nat) (h : a < 4294967296) : a % 4294967296 = a := Nat.mod_eq_of_lt h
@[mc] theorem mod8_small (a : Nat) (h : a < 256) : a % 256 = a := Nat.mod_eq_of_lt h

@[mc] theorem upd_upd (l : Locals) (i : Nat) (a b : Val) : (l.upd i a).upd i b = l.upd i b := by
  funext j; simp [Locals.upd]; split <;> simp_all

/-! ## Generic counting loops

`upTo c x e` / `downTo c x lo`: first position (moving up / down) where the
continue-condition fails.  These model C loops of the shape
`while (x < e && c(x)) x = x + 1;` and `while (x > lo && c(x-1)) x = x - 1;`. -/

def upTo (c : Nat → Bool) (x e : Nat) : Nat :=
  if x < e ∧ c x = true then upTo c (x + 1) e else x
termination_by e - x

def downTo (c : Nat → Bool) (x lo : Nat) : Nat :=
  if lo < x ∧ c (x - 1) = true then downTo c (x - 1) lo else x
termination_by x - lo

theorem upTo_step (c : Nat → Bool) (x e : Nat) (h : x < e ∧ c x = true) :
    upTo c x e = upTo c (x + 1) e := by rw [upTo]; simp [h]
theorem upTo_stop (c : Nat → Bool) (x e : Nat) (h : ¬ (x < e ∧ c x = true)) :
    upTo c x e = x := by rw [upTo]; simp only [h, if_false]
theorem downTo_step (c : Nat → Bool) (x lo : Nat) (h : lo < x ∧ c (x - 1) = true) :
    downTo c x lo = downTo c (x - 1) lo := by rw [downTo]; simp [h]
theorem downTo_stop (c : Nat → Bool) (x lo : Nat) (h : ¬ (lo < x ∧ c (x - 1) = true)) :
    downTo c x lo = x := by rw [downTo]; simp only [h, if_false]

theorem upTo_ge (c : Nat → Bool) (x e : Nat) : x ≤ upTo c x e := by
  induction h : e - x generalizing x with
  | zero => rw [upTo]; split <;> omega
  | succ d ih =>
    rw [upTo]; split
    · have := ih (x + 1) (by omega); omega
    · omega
theorem upTo_le (c : Nat → Bool) (x e : Nat) (hx : x ≤ e) : upTo c x e ≤ e := by
  induction h : e - x generalizing x with
  | zero => rw [upTo]; split <;> omega
  | succ d ih =>
    rw [upTo]; split
    · exact ih (x + 1) (by omega) (by omega)
    · omega
theorem downTo_le (c : Nat → Bool) (x lo : Nat) : downTo c x lo ≤ x := by
  induction h : x - lo generalizing x with
  | zero => rw [downTo]; split <;> omega
  | succ d ih =>
    rw [downTo]; split
    · have := ih (x - 1) (by omega); omega
    · omega
theorem downTo_ge (c : Nat → Bool) (x lo : Nat) (hx : lo ≤ x) : lo ≤ downTo c x lo := by
  induction h : x - lo generalizing x with
  | zero => rw [downTo]; split <;> omega
  | succ d ih =>
    rw [downTo]; split
    · exact ih (x - 1) (by omega) (by omega)
    · omega

theorem upTo_all (c : Nat → Bool) (x e : Nat) : ∀ y, x ≤ y → y < upTo c x e → c y = true := by
  induction h : e - x generalizing x with
  | zero => intro y h1 h2; rw [upTo_stop c x e (by omega)] at h2; omega
  | succ d ih =>
    intro y h1 h2
    by_cases hc : x < e ∧ c x = true
    · rw [upTo_step c x e hc] at h2
      by_cases hy : y = x
      · subst hy; exact hc.2
      · exact ih (x + 1) (by omega) y (by omega) h2
    · rw [upTo_stop c x e hc] at h2; omega

theorem downTo_all (c : Nat → Bool) (x lo : Nat) : ∀ y, downTo c x lo ≤ y → y < x → c y = true := by
  induction h : x - lo generalizing x with
  | zero => intro y h1 h2; rw [downTo_stop c x lo (by omega)] at h1; omega
  | succ d ih =>
    intro y h1 h2
    by_cases hc : lo < x ∧ c (x - 1) = true
    · rw [downTo_step c x lo hc] at h1
      by_cases hy : y = x - 1
      · subst hy; exact hc.2
      · exact ih (x - 1) (by omega) y h1 (by omega)
    · rw [downTo_stop c x lo hc] at h1; omega

abbrev u64 : IntTy := ⟨64, false⟩

/-- A `while (x < e && c(x)) x++` loop over local `i`. -/
theorem loop_up {body : Stmt} {i : Nat} (c : Nat → Bool) (e K : Nat) (P : State → Prop)
    (hbody : ∀ x s f, x ≤ e → P s → s.locals i = some (.int u64 x) → K ≤ f →
      execStmt p f s body =
        if x < e ∧ c x = true then .ok (.normal, { s with locals := s.locals.upd i (.int u64 (x + 1)) })
        else .ok (.brk, s))
    (hP : ∀ x s, P s → P { s with locals := s.locals.upd i (.int u64 x) }) :
    ∀ x s, x ≤ e → P s → s.locals i = some (.int u64 x) → ∀ n, (e - x) + K + 2 ≤ n →
      execStmt p n s (.loop body .skip) =
        .ok (.normal, { s with locals := s.locals.upd i (.int u64 (upTo c x e)) }) := by
  intro x
  induction h : e - x generalizing x with
  | zero =>
    intro s hx hs hi n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := hbody x s n hx hs hi (by omega)
    rw [if_neg (by omega)] at hb
    rw [upTo_stop c x e (by omega), upd_self _ _ _ hi]
    exact exec_loop_brk hb
  | succ d ih =>
    intro s hx hs hi n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := hbody x s n hx hs hi (by omega)
    by_cases hc : x < e ∧ c x = true
    · rw [if_pos hc] at hb
      rw [upTo_step c x e hc]
      have hr := ih (x + 1) (by omega) { s with locals := s.locals.upd i (.int u64 (x + 1)) }
        (by omega) (hP _ _ hs) (by simp [Locals.upd]) n (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      refine exec_loop_next hb (Or.inl rfl) ex_skip ?_
      exact hr.trans (by simp [upd_upd])
    · rw [if_neg hc] at hb
      rw [upTo_stop c x e hc, upd_self _ _ _ hi]
      exact exec_loop_brk hb

/-- A `while (x > lo && c(x-1)) x--` loop over local `i` (starting at most `hi`). -/
theorem loop_down {body : Stmt} {i : Nat} (c : Nat → Bool) (lo hi K : Nat) (P : State → Prop)
    (hbody : ∀ x s f, lo ≤ x → x ≤ hi → P s → s.locals i = some (.int u64 x) → K ≤ f →
      execStmt p f s body =
        if lo < x ∧ c (x - 1) = true then
          .ok (.normal, { s with locals := s.locals.upd i (.int u64 (x - 1)) })
        else .ok (.brk, s))
    (hP : ∀ x s, P s → P { s with locals := s.locals.upd i (.int u64 x) }) :
    ∀ x s, lo ≤ x → x ≤ hi → P s → s.locals i = some (.int u64 x) → ∀ n, (x - lo) + K + 2 ≤ n →
      execStmt p n s (.loop body .skip) =
        .ok (.normal, { s with locals := s.locals.upd i (.int u64 (downTo c x lo)) }) := by
  intro x
  induction h : x - lo generalizing x with
  | zero =>
    intro s hx hxh hs hi n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := hbody x s n hx hxh hs hi (by omega)
    rw [if_neg (by omega)] at hb
    rw [downTo_stop c x lo (by omega), upd_self _ _ _ hi]
    exact exec_loop_brk hb
  | succ d ih =>
    intro s hx hxh hs hi n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := hbody x s n hx hxh hs hi (by omega)
    by_cases hc : lo < x ∧ c (x - 1) = true
    · rw [if_pos hc] at hb
      rw [downTo_step c x lo hc]
      have hr := ih (x - 1) (by omega) { s with locals := s.locals.upd i (.int u64 (x - 1)) }
        (by omega) (by omega) (hP _ _ hs) (by simp [Locals.upd]) n (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      refine exec_loop_next hb (Or.inl rfl) ex_skip ?_
      exact hr.trans (by simp [upd_upd])
    · rw [if_neg hc] at hb
      rw [downTo_stop c x lo hc, upd_self _ _ _ hi]
      exact exec_loop_brk hb

/-- Accumulator of a counting loop: `a` updated by `g a x` at each step. -/
def foldUp (c : Nat → Bool) (g : Nat → Nat → Nat) (x e a : Nat) : Nat :=
  if x < e ∧ c x = true then foldUp c g (x + 1) e (g a x) else a
termination_by e - x

theorem foldUp_step (c : Nat → Bool) (g : Nat → Nat → Nat) (x e a : Nat) (h : x < e ∧ c x = true) :
    foldUp c g x e a = foldUp c g (x + 1) e (g a x) := by rw [foldUp]; simp [h]
theorem foldUp_stop (c : Nat → Bool) (g : Nat → Nat → Nat) (x e a : Nat) (h : ¬ (x < e ∧ c x = true)) :
    foldUp c g x e a = a := by rw [foldUp]; simp only [h, if_false]

theorem upd_comm (l : Locals) (i j : Nat) (a b : Val) (h : i ≠ j) :
    (l.upd i a).upd j b = (l.upd j b).upd i a := by
  funext k; simp only [Locals.upd]; split <;> split <;> simp_all

/-- `while (x < e && c(x)) { acc = g(acc, x); x++; }` over locals `i` (x) and `j` (acc). -/
theorem loop_up_acc {body : Stmt} {i j : Nat} (hij : i ≠ j) (c : Nat → Bool) (g : Nat → Nat → Nat)
    (enc : Nat → Val) (lo e K : Nat) (P : State → Prop) (Q : Nat → Prop)
    (hQ : ∀ a x, Q a → lo ≤ x → x < e → c x = true → Q (g a x))
    (hbody : ∀ x a s f, lo ≤ x → x ≤ e → P s → Q a → s.locals i = some (.int u64 x) → s.locals j = some (enc a) →
      K ≤ f → execStmt p f s body =
        if x < e ∧ c x = true then
          .ok (.normal, { s with locals := (s.locals.upd j (enc (g a x))).upd i (.int u64 (x + 1)) })
        else .ok (.brk, s))
    (hP : ∀ x a s, P s → P { s with locals := (s.locals.upd j (enc a)).upd i (.int u64 x) }) :
    ∀ x a s, lo ≤ x → x ≤ e → P s → Q a → s.locals i = some (.int u64 x) → s.locals j = some (enc a) →
      ∀ n, (e - x) + K + 2 ≤ n →
      execStmt p n s (.loop body .skip) =
        .ok (.normal, { s with locals :=
          (s.locals.upd j (enc (foldUp c g x e a))).upd i (.int u64 (upTo c x e)) }) := by
  intro x
  induction h : e - x generalizing x with
  | zero =>
    intro a s hlo hx hs hq hi hj n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := hbody x a s n hlo hx hs hq hi hj (by omega)
    rw [if_neg (by omega)] at hb
    rw [upTo_stop c x e (by omega), foldUp_stop c g x e a (by omega), upd_self _ _ _ hj,
      upd_self _ _ _ hi]
    exact exec_loop_brk hb
  | succ d ih =>
    intro a s hlo hx hs hq hi hj n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hb := hbody x a s n hlo hx hs hq hi hj (by omega)
    by_cases hc : x < e ∧ c x = true
    · rw [if_pos hc] at hb
      rw [upTo_step c x e hc, foldUp_step c g x e a hc]
      have hr := ih (x + 1) (by omega) (g a x)
        { s with locals := (s.locals.upd j (enc (g a x))).upd i (.int u64 (x + 1)) }
        (by omega) (by omega) (hP _ _ _ hs) (hQ a x hq hlo hc.1 hc.2) (by simp [Locals.upd])
        (by simp [Locals.upd, Ne.symm hij]) n (by omega)
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine exec_loop_next hb (Or.inl rfl) ex_skip ?_
      refine hr.trans ?_
      congr 3
      funext k; simp only [Locals.upd]
      by_cases h1 : k = j <;> by_cases h2 : k = i <;> simp_all
    · rw [if_neg hc] at hb
      rw [upTo_stop c x e hc, foldUp_stop c g x e a hc, upd_self _ _ _ hj, upd_self _ _ _ hi]
      exact exec_loop_brk hb

end Obj.Core

/- Evaluation helpers are opaque to unification from here on: `simp [mc]`
   must use the value lemmas above, never evaluate by defeq (which can try to
   reduce `2^64`-sized arithmetic and hang). -/
set_option allowUnsafeReducibility true in
attribute [irreducible] Obj.C.evalCast Obj.C.evalBin Obj.C.evalBinInt Obj.C.binInt Obj.C.evalUn
  Obj.C.load Obj.C.store Obj.C.readBytes Obj.C.writeBytes Obj.C.ptrAdd Obj.C.ptrAddN
  Obj.C.IntTy.wrap Obj.C.IntTy.toInt Obj.C.arith

/-- Symbolic execution + value evaluation, side conditions by `omega`. -/
syntax "mc_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| mc_simp [$ts,*]) => `(tactic| simp (config := {implicitDefEqProofs := false})
      (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply, $ts,*])
  | `(tactic| mc_simp) => `(tactic| simp (config := {implicitDefEqProofs := false})
      (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply])

theorem Obj.Core.fuel60 {P : Nat → Prop} (h : ∀ j, P (j + 60)) : ∀ n, 60 ≤ n → P n := by
  intro n hn; obtain ⟨j, rfl⟩ : ∃ j, n = j + 60 := ⟨n - 60, by omega⟩; exact h j

/-- Close a `∃ l, ∀ n, 60 ≤ n → execStmt … = .ok (…, ⟨l, …⟩)` goal by
    symbolic execution (case splits must already be done). -/
syntax "mc_fin" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| mc_fin [$ts,*]) => `(tactic| (apply Exists.intro; apply Obj.Core.fuel60; intro j; mc_simp [$ts,*]; try rfl))
