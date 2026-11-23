import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Loop
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Writer state and the exponent printer of `tobj_w2_emit` -/

/-- The emitter's writer state: `w` in local 0, and `out` emitted so far. -/
def WS (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (s : State) (out : List Nat) : Prop :=
  s.locals 0 = some (.ptr wb 0) ∧ s.ro = false ∧ W2 s.mem wb bufv cap blk0 out ∧ out.length < 2 ^ 40

theorem emit1 (s : State) (ce : Expr) (c : Nat) (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block)
    (out : List Nat) (hce : EvE Gen.prog s ce (.int ⟨8, true⟩ c)) (hW : WS wb bufv cap blk0 s out)
    (hlen : out.length + 1 < 2 ^ 40) :
    ∃ m', ExS Gen.prog s (.call none 77 [.var 0, ce]) .normal { s with mem := m' } ∧
      WS wb bufv cap blk0 { s with mem := m' } (out ++ [c]) ∧ W2Fr wb bufv s.mem m' := by
  obtain ⟨l0, hro, hw, _⟩ := hW
  obtain ⟨m', hc, hw', hfr⟩ := w2_byte_call s (.var 0) ce wb bufv cap blk0 out c (EvE.var l0) hce hro hw
    (by omega)
  exact ⟨m', hc, ⟨l0, hro, hw', by simp; omega⟩, hfr⟩

/-- Blocks the emitter uses besides the writer are disjoint from it. -/
def BlkOK (wb : Nat) (bufv : Val) (b : Nat) : Prop := wb ≠ b ∧ ∀ bb, bufv = .ptr bb 0 → bb ≠ b

theorem w2_congr (m m' : Mem) (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (out : List Nat)
    (h : W2 m wb bufv cap blk0 out) (hw : m' wb = m wb) (hb : ∀ bb, bufv = .ptr bb 0 → m' bb = m bb) :
    W2 m' wb bufv cap blk0 out := by
  obtain ⟨⟨wblk, hmw, r⟩, hcap, hbuf⟩ := h
  refine ⟨⟨wblk, by rw [hw]; exact hmw, r⟩, hcap, ?_⟩
  rcases hbuf with h0 | ⟨bb, rfl, a, b, c, d⟩
  · exact Or.inl h0
  · exact Or.inr ⟨bb, rfl, a, b, c, by rw [hb bb rfl]; exact d⟩

theorem w2fr_keep (wb : Nat) (bufv : Val) (m m' : Mem) (b : Nat) (h : BlkOK wb bufv b)
    (hfr : W2Fr wb bufv m m') : m' b = m b :=
  hfr b (Ne.symm h.1) (fun bb hb => Ne.symm (h.2 bb hb))

/-! #### Pure model of the exponent digits -/

/-- Characters `tmp[0..n)` after the pop loop (least significant first). -/
def expL (x : Nat) : List Nat :=
  if x = 0 then [48] else (List.range (nDig x)).map (fun i => 48 + x / 10 ^ i % 10)

/-- After padding to two digits. -/
def expP (x : Nat) : List Nat := expL x ++ List.replicate (2 - (expL x).length) 48

/-- Bytes printed for the exponent magnitude. -/
def expOut (x : Nat) : List Nat := (expP x).reverse

theorem i32_mod10_val (a : Nat) (ha : a < 2147483648) :
    evalBin .mod (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 10) =
      .ok (.int ⟨32, true⟩ (a % 10)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind, show ¬ 2147483648 ≤ a from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  have h : (a : Int).tmod 10 = ((a % 10 : Nat) : Int) := rfl
  rw [h]
  congr 2; omega

theorem i32_div10_val (a : Nat) (ha : a < 2147483648) :
    evalBin .div (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 10) =
      .ok (.int ⟨32, true⟩ (a / 10)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind, show ¬ 2147483648 ≤ a from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2; omega

theorem load_tmp (m : Mem) (tb : Block) (f : Nat → Nat) (n i : Nat) (hm : m 10020 = some tb)
    (hds : DsF tb f n) (hi : i < n) (hf : f i < 256) (hl : n ≤ tb.length) :
    load m (.int ⟨8, true⟩) (.ptr 10020 i) = .ok (.int ⟨8, true⟩ (f i)) := by
  have hil : i < tb.length := by omega
  rw [load_i8_at m 10020 i tb hm hil]
  have h := hds i hi
  rw [List.getElem?_eq_getElem hil] at h
  have h' : tb[i] = (f i).toUInt8 := Option.some.inj h
  rw [h']
  simp [Nat.toUInt8, Nat.mod_eq_of_lt hf]

/-- Writing byte `v` at position `n` extends a `DsF` prefix. -/
theorem dsF_push (tb : Block) (f : Nat → Nat) (n v : Nat) (hds : DsF tb f n) (hn : n < tb.length)
    (hv : v < 256) :
    DsF (splice tb n (encodeLE 1 v)) (fun i => if i = n then v else f i) (n + 1) := by
  intro i hi
  rw [splice_getElem? _ _ _ (by rw [encodeLE_length]; omega)]
  simp only [encodeLE_length]
  by_cases h : i < n
  · rw [if_pos h, hds i h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
    have : i = n := by omega
    subst this
    simp [encodeLE, Nat.mod_eq_of_lt hv]

theorem inc1_eval (s : State) (c i : Nat) (hi : i + 1 < 2147483648)
    (h : s.locals c = some (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var c))
      (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))) (.int ⟨32, true⟩ (i + 1)) :=
  EvE.cast (EvE.bin (EvE.cast (EvE.var h) (bnCast_i32_i32 i (by omega)))
    (EvE.cast (EvE.const _) (bnCast_i32_i32 1 (by norm_num))) (i32_add1_val i (by omega)))
    (bnCast_i32_i32 (i + 1) (by omega))

theorem dsF_congr (tb : Block) (f g : Nat → Nat) (n : Nat) (h : DsF tb f n) (he : ∀ i, i < n → f i = g i) :
    DsF tb g n := fun i hi => by rw [h i hi, he i hi]

theorem dsF_mono (tb : Block) (f : Nat → Nat) (n n' : Nat) (h : DsF tb f n) (hn : n' ≤ n) : DsF tb f n' :=
  fun i hi => h i (by omega)

theorem div_pow_succ'' (d j : Nat) : d / 10 ^ j / 10 = d / 10 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

def l9Body : Stmt :=
  .ite (.land (.bin .gt (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
      (.bin .lt (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 8))))
    (.seq (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1)
        (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 48))
          (.bin .mod (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 10))))))
      (.seq (.set 21 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
          (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))))
        (.set 19 (.bin .div (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 10))))))
    .brk

theorem w2_loop9_ast : Gen.tobj_w2_emit_loop9 = .loop l9Body .skip := rfl

/-- Post-state facts shared by the `tmp` loops. -/
def TmpPost (s sf : State) (tb : Block) (f : Nat → Nat) (n : Nat) (v1 v2 : Nat) : Prop :=
  sf.locals 21 = some (.int ⟨32, true⟩ n) ∧ sf.ro = s.ro ∧
  (∃ tb', sf.mem 10020 = some tb' ∧ tb'.length = tb.length ∧ DsF tb' f n) ∧
  (∀ y, y ≠ 10020 → sf.mem y = s.mem y) ∧ (∀ i, i ≠ v1 → i ≠ v2 → sf.locals i = s.locals i)

theorem loop9_run (x : Nat) (hx3 : x < 1000) (tb : Block) (htl : 8 ≤ tb.length) :
    ∀ k s j, j + k = nDig x → s.locals 19 = some (.int ⟨32, true⟩ (x / 10 ^ j)) →
      s.locals 21 = some (.int ⟨32, true⟩ j) → s.ro = false →
      (∃ tb0, s.mem 10020 = some tb0 ∧ tb0.length = tb.length ∧ DsF tb0 (fun i => 48 + x / 10 ^ i % 10) j) →
      ∃ sf, ExS Gen.prog s (.loop l9Body .skip) .normal sf ∧
        TmpPost s sf tb (fun i => 48 + x / 10 ^ i % 10) (nDig x) 19 21 := by
  have hnd : nDig x ≤ 3 := nDig_le 3 x (by norm_num; omega)
  intro k
  induction k with
  | zero =>
    intro s j hj l19 l21 hro ⟨tb0, hm0, hl0, hd0⟩
    have hz : x / 10 ^ j = 0 := by rw [show j = nDig x from by omega]; exact nDig_div x
    rw [hz] at l19
    have hgt := EvE.bin (p := Gen.prog) (EvE.var l19) (EvE.const (.int ⟨32, true⟩ 0)) (i32_gt_val 0 0 (by norm_num) (by norm_num))
    rw [show decide (0 > 0) = false from by decide] at hgt
    have hb : ExS Gen.prog s l9Body .brk s := by
      unfold l9Body; exact ExS.ite (EvE.land_false hgt (truthy_boolVal false)) (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, ExS.loop_brk hb, by rw [show nDig x = j from by omega]; exact l21, rfl,
      ⟨tb0, hm0, hl0, by rw [show nDig x = j from by omega]; exact hd0⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro s j hj l19 l21 hro ⟨tb0, hm0, hl0, hd0⟩
    have hjn : j < nDig x := by omega
    have hnz : x / 10 ^ j ≠ 0 := nDig_ne x j hjn
    have hxl : x / 10 ^ j < 1000 := lt_of_le_of_lt (Nat.div_le_self _ _) hx3
    have hgt := EvE.bin (p := Gen.prog) (EvE.var l19) (EvE.const (.int ⟨32, true⟩ 0))
      (i32_gt_val (x / 10 ^ j) 0 (by omega) (by norm_num))
    rw [show decide (x / 10 ^ j > 0) = true from by simpa using Nat.pos_of_ne_zero hnz] at hgt
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l21) (EvE.const (.int ⟨32, true⟩ 8)) (i32_lt_val j 8 (by omega) (by norm_num))
    rw [show decide (j < 8) = true from by simp; omega] at hlt
    have hland := EvE.land_true hgt (truthy_boolVal true) hlt (truthy_boolVal true)
    set d := x / 10 ^ j % 10 with hd
    have hd10 : d < 10 := Nat.mod_lt _ (by norm_num)
    have hcE : EvE Gen.prog s (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 48))
        (.bin .mod (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 10))))) (.int ⟨8, true⟩ (48 + d)) :=
      EvE.cast (EvE.bin (EvE.const _) (EvE.bin (EvE.var l19) (EvE.const _) (i32_mod10_val _ (by omega)))
        (i32_add_small 48 d (by omega))) (cast_i8_i32 _ (by omega))
    have hidx := idx_byte_i32 s 10020 tb0 j _ hm0 (by omega) (by omega) (EvE.var l21)
    have hst := store_int s.mem 10020 j tb0 hm0 ⟨8, true⟩ (48 + d) (by simp [IntTy.bytes]; omega)
    let tb1 := splice tb0 j (encodeLE 1 (48 + d))
    let s1 : State := { s with mem := s.mem.upd 10020 tb1 }
    have hS1 : ExS Gen.prog s (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1)
        (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 48))
          (.bin .mod (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 10)))))) .normal s1 :=
      ExS.store hidx hcE hro (by simpa [IntTy.bytes] using hst)
    let s2 : State := { s1 with locals := s1.locals.upd 21 (.int ⟨32, true⟩ (j + 1)) }
    have hS2 := ExS.set (p := Gen.prog) (i := 21) (inc1_eval s1 21 j (by omega) l21)
    have l19_2 : s2.locals 19 = some (.int ⟨32, true⟩ (x / 10 ^ j)) := by simpa [s2, s1, Locals.upd] using l19
    have hdiv := EvE.bin (p := Gen.prog) (EvE.var l19_2) (EvE.const (.int ⟨32, true⟩ 10)) (i32_div10_val _ (by omega))
    rw [div_pow_succ''] at hdiv
    let s3 : State := { s2 with locals := s2.locals.upd 19 (.int ⟨32, true⟩ (x / 10 ^ (j + 1))) }
    have hb : ExS Gen.prog s l9Body .normal s3 := by
      unfold l9Body
      exact ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.seq hS1 (ExS.seq hS2 (ExS.set hdiv)))
    have htb1 : tb1.length = tb.length := by
      show (splice tb0 j (encodeLE 1 (48 + d))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl0
    obtain ⟨sf, hl, l21f, hrof, ⟨tbf, hmf, hlf, hdf⟩, hfrf, hlof⟩ :=
      ih s3 (j + 1) (by omega) (by simp [s3, Locals.upd]) (by simp [s3, s2, Locals.upd]) hro
        ⟨tb1, (Mem.upd_same _ _ _ : (s.mem.upd 10020 tb1) 10020 = some tb1), htb1,
          dsF_congr _ _ _ _ (dsF_push tb0 _ j (48 + d) hd0 (by omega) (by omega)) (by
            intro i hi; by_cases h : i = j
            · subst h; simp [hd]
            · simp [h])⟩
    refine ⟨sf, ExS.loop_next hb (Or.inl rfl) ExS.skip hl, l21f, hrof, ⟨tbf, hmf, hlf, hdf⟩, ?_, ?_⟩
    · intro y hy; rw [hfrf y hy]; show (s.mem.upd 10020 tb1) y = _; exact Mem.upd_ne _ _ hy
    · intro i h1 h2; rw [hlof i h1 h2]; simp [s3, s2, s1, Locals.upd, h1, h2]

def l10Body : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 2)))
    (.seq (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48))))
      (.set 21 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
        (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))))))
    .brk

theorem w2_loop10_ast : Gen.tobj_w2_emit_loop10 = .loop l10Body .skip := rfl

def padF (f : Nat → Nat) (n : Nat) (i : Nat) : Nat := if i < n then f i else 48

theorem loop10_run (tb : Block) (htl : 8 ≤ tb.length) (f : Nat → Nat) (n0 : Nat) (hn0 : n0 ≤ 3) :
    ∀ k s n, n + k = max n0 2 → n0 ≤ n → s.locals 21 = some (.int ⟨32, true⟩ n) → s.ro = false →
      (∃ tb0, s.mem 10020 = some tb0 ∧ tb0.length = tb.length ∧ DsF tb0 (padF f n0) n) →
      ∃ sf, ExS Gen.prog s (.loop l10Body .skip) .normal sf ∧ TmpPost s sf tb (padF f n0) (max n0 2) 21 21 := by
  intro k
  induction k with
  | zero =>
    intro s n hk hn l21 hro ⟨tb0, hm0, hl0, hd0⟩
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l21) (EvE.const (.int ⟨32, true⟩ 2)) (i32_lt_val n 2 (by omega) (by norm_num))
    rw [show decide (n < 2) = false from by simp; omega] at hlt
    have hb : ExS Gen.prog s l10Body .brk s := by
      unfold l10Body; exact ExS.ite hlt (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, ExS.loop_brk hb, by rw [show max n0 2 = n from by omega]; exact l21, rfl,
      ⟨tb0, hm0, hl0, by rw [show max n0 2 = n from by omega]; exact hd0⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro s n hk hn l21 hro ⟨tb0, hm0, hl0, hd0⟩
    have hlt := EvE.bin (p := Gen.prog) (EvE.var l21) (EvE.const (.int ⟨32, true⟩ 2)) (i32_lt_val n 2 (by omega) (by norm_num))
    rw [show decide (n < 2) = true from by simp; omega] at hlt
    have hidx := idx_byte_i32 s 10020 tb0 n _ hm0 (by omega) (by omega) (EvE.var l21)
    have hst := store_int s.mem 10020 n tb0 hm0 ⟨8, true⟩ 48 (by simp [IntTy.bytes]; omega)
    let tb1 := splice tb0 n (encodeLE 1 48)
    let s1 : State := { s with mem := s.mem.upd 10020 tb1 }
    have hS1 : ExS Gen.prog s (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1)
        (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))) .normal s1 :=
      ExS.store hidx (chr_const_eval s 48 (by norm_num)) hro (by simpa [IntTy.bytes] using hst)
    have hS2 := ExS.set (p := Gen.prog) (i := 21) (inc1_eval s1 21 n (by omega) l21)
    have hb : ExS Gen.prog s l10Body .normal { s1 with locals := s1.locals.upd 21 (.int ⟨32, true⟩ (n + 1)) } := by
      unfold l10Body; exact ExS.ite hlt (bc := true) (truthy_boolVal true) (ExS.seq hS1 hS2)
    have htb1 : tb1.length = tb.length := by
      show (splice tb0 n (encodeLE 1 48)).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hl0
    obtain ⟨sf, hl, l21f, hrof, ⟨tbf, hmf, hlf, hdf⟩, hfrf, hlof⟩ :=
      ih { s1 with locals := s1.locals.upd 21 (.int ⟨32, true⟩ (n + 1)) } (n + 1) (by omega) (by omega)
        (by simp [Locals.upd]) hro
        ⟨tb1, (Mem.upd_same _ _ _ : (s.mem.upd 10020 tb1) 10020 = some tb1), htb1,
          dsF_congr _ _ _ _ (dsF_push tb0 _ n 48 hd0 (by omega) (by norm_num)) (by
            intro i hi; by_cases h : i = n
            · subst h; simp [padF]; omega
            · simp [h])⟩
    refine ⟨sf, ExS.loop_next hb (Or.inl rfl) ExS.skip hl, l21f, hrof, ⟨tbf, hmf, hlf, hdf⟩, ?_, ?_⟩
    · intro y hy; rw [hfrf y hy]; show (s.mem.upd 10020 tb1) y = _; exact Mem.upd_ne _ _ hy
    · intro i h1 _; rw [hlof i h1 h1]; simp [Locals.upd, h1]; rfl

def l11Body : Stmt :=
  .ite (.bin .gt (some ⟨32, true⟩) (.var 21) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 21 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
        (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))))
      (.call none 77 [(.var 0), (.load (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1))]))
    .brk

theorem w2_loop11_ast : Gen.tobj_w2_emit_loop11 = .loop l11Body .skip := rfl

theorem w2fr_trans {wb : Nat} {bufv : Val} {a b c : Mem} (h1 : W2Fr wb bufv a b) (h2 : W2Fr wb bufv b c) :
    W2Fr wb bufv a c := fun x hx hb => (h2 x hx hb).trans (h1 x hx hb)

theorem w2fr_refl (wb : Nat) (bufv : Val) (m : Mem) : W2Fr wb bufv m m := fun _ _ _ => rfl

theorem loop11_run (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (hbk : BlkOK wb bufv 10020)
    (tb : Block) (f : Nat → Nat) (L : Nat) (hL : L ≤ 8) (htl : L ≤ tb.length) (hf : ∀ i, f i < 128) :
    ∀ k s out, k ≤ L → s.locals 21 = some (.int ⟨32, true⟩ k) → s.mem 10020 = some tb → DsF tb f L →
      WS wb bufv cap blk0 s out → out.length + k < 2 ^ 40 →
      ∃ sf, ExS Gen.prog s (.loop l11Body .skip) .normal sf ∧
        WS wb bufv cap blk0 sf (out ++ (List.range k).reverse.map f) ∧ sf.mem 10020 = some tb ∧
        W2Fr wb bufv s.mem sf.mem ∧ (∀ i, i ≠ 21 → sf.locals i = s.locals i) := by
  intro k
  induction k with
  | zero =>
    intro s out _ l21 hm hd hW _
    have hgt := EvE.bin (p := Gen.prog) (EvE.var l21) (EvE.const (.int ⟨32, true⟩ 0)) (i32_gt_val 0 0 (by norm_num) (by norm_num))
    rw [show decide (0 > 0) = false from by decide] at hgt
    have hb : ExS Gen.prog s l11Body .brk s := by
      unfold l11Body; exact ExS.ite hgt (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, ExS.loop_brk hb, by simpa using hW, hm, w2fr_refl _ _ _, fun _ _ => rfl⟩
  | succ k ih =>
    intro s out hk l21 hm hd hW hlen
    have hgt := EvE.bin (p := Gen.prog) (EvE.var l21) (EvE.const (.int ⟨32, true⟩ 0))
      (i32_gt_val (k + 1) 0 (by omega) (by norm_num))
    rw [show decide (k + 1 > 0) = true from by simp] at hgt
    have hdec : EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
        (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))) (.int ⟨32, true⟩ k) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var l21) (bnCast_i32_i32 _ (by omega)))
        (EvE.cast (EvE.const _) (bnCast_i32_i32 1 (by norm_num)))
        (i32_sub_val (k + 1) 1 (by omega) (by omega) (by omega))) (bnCast_i32_i32 _ (by omega))
    let s1 : State := { s with locals := s.locals.upd 21 (.int ⟨32, true⟩ k) }
    have l21_1 : s1.locals 21 = some (.int ⟨32, true⟩ k) := by simp [s1, Locals.upd]
    have hld := EvE.load (idx_byte_i32 s1 10020 tb k _ hm (by omega) (by omega) (EvE.var l21_1))
      (load_tmp s1.mem tb f L k hm hd (by omega) (by have := hf k; omega) htl)
    have hW1 : WS wb bufv cap blk0 s1 out := by
      obtain ⟨l0, hro, hw, hl⟩ := hW
      exact ⟨by simpa [s1, Locals.upd] using l0, hro, hw, hl⟩
    obtain ⟨m', hc, hW2, hfr⟩ := emit1 s1 _ (f k) wb bufv cap blk0 out hld hW1 (by omega)
    have hb : ExS Gen.prog s l11Body .normal { s1 with mem := m' } := by
      unfold l11Body; exact ExS.ite hgt (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hdec) hc)
    have hm2 : m' 10020 = some tb := by rw [w2fr_keep wb bufv s1.mem m' 10020 hbk hfr]; exact hm
    obtain ⟨sf, hl, hWf, hmf, hfrf, hlof⟩ :=
      ih { s1 with mem := m' } (out ++ [f k]) (by omega) l21_1 hm2 hd hW2 (by simp; omega)
    refine ⟨sf, ExS.loop_next hb (Or.inl rfl) ExS.skip hl, ?_, hmf, w2fr_trans hfr hfrf, ?_⟩
    · have : out ++ [f k] ++ List.map f (List.range k).reverse = out ++ List.map f (List.range (k + 1)).reverse := by
        simp [List.range_succ]
      rw [← this]; exact hWf
    · intro i hi; rw [hlof i hi]; simp [s1, Locals.upd, hi]

/-! #### The whole exponent tail -/

theorem range_rev_getD (l : List Nat) :
    (List.range l.length).reverse.map (fun i => l.getD i 0) = l.reverse := by
  rw [List.map_reverse]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2]; rfl

theorem expL_length (x : Nat) : (expL x).length = if x = 0 then 1 else nDig x := by
  unfold expL; split <;> simp

theorem expL_getD (x i : Nat) (hx : x ≠ 0) (hi : i < nDig x) : (expL x).getD i 0 = 48 + x / 10 ^ i % 10 := by
  unfold expL; simp [hx, hi]

theorem expP_length (x : Nat) : (expP x).length = max (expL x).length 2 := by
  unfold expP; simp; omega

theorem expP_getD (x i : Nat) (hi : i < (expP x).length) :
    (expP x).getD i 0 = padF (fun j => (expL x).getD j 0) (expL x).length i := by
  unfold expP padF
  by_cases h : i < (expL x).length
  · rw [if_pos h]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [if_neg h]
    rw [expP_length] at hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (expL x).length ≤ i)]
    rw [List.getElem?_replicate, if_pos (by omega)]
    rfl

theorem expP_mem (x c : Nat) (h : c ∈ expP x) : c < 128 := by
  unfold expP at h
  rcases List.mem_append.mp h with h1 | h1
  · unfold expL at h1
    split at h1
    · simp at h1; omega
    · simp at h1
      obtain ⟨a, _, ha⟩ := h1
      omega
  · have := List.eq_of_mem_replicate h1; omega

theorem expP_char (x i : Nat) : (expP x).getD i 0 < 128 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (expP x)[i]? with
  | none => simp
  | some c => simpa using expP_mem x c (List.mem_of_getElem? h)

def expTail : Stmt :=
  .seq (.set 21 (.const (.int ⟨32, true⟩ 0)))
    (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48))))
          (.set 21 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
            (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))))))
        .skip)
      (.seq (.loop l9Body .skip) (.seq (.loop l10Body .skip) (.loop l11Body .skip))))

theorem exp_tail (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (hbk : BlkOK wb bufv 10020)
    (x : Nat) (hx : x < 1000) (s : State) (out : List Nat) (tb : Block)
    (l19 : s.locals 19 = some (.int ⟨32, true⟩ x)) (hm : s.mem 10020 = some tb) (htl : 8 ≤ tb.length)
    (hW : WS wb bufv cap blk0 s out) (hlen : out.length + 8 < 2 ^ 40) :
    ∃ sf, ExS Gen.prog s expTail .normal sf ∧ WS wb bufv cap blk0 sf (out ++ expOut x) ∧
      (∀ y, y ≠ wb → (∀ bb, bufv = .ptr bb 0 → y ≠ bb) → y ≠ 10020 → sf.mem y = s.mem y) ∧
      (∀ i, i ≠ 19 → i ≠ 21 → sf.locals i = s.locals i) := by
  have hro := hW.2.1
  have hnd3 : nDig x ≤ 3 := nDig_le 3 x (by norm_num; omega)
  let s1 : State := { s with locals := s.locals.upd 21 (.int ⟨32, true⟩ 0) }
  have l21_1 : s1.locals 21 = some (.int ⟨32, true⟩ 0) := by simp [s1, Locals.upd]
  have l19_1 : s1.locals 19 = some (.int ⟨32, true⟩ x) := by simpa [s1, Locals.upd] using l19
  have heq := EvE.bin (p := Gen.prog) (EvE.var l19_1) (EvE.const (.int ⟨32, true⟩ 0)) (evalBin_eq_i32 x 0 (by omega) (by norm_num))
  set n0 := (expL x).length with hn0
  set f := fun j => (expL x).getD j 0 with hf
  -- after the zero special case and the pop loop
  have hpop : ∃ t, ExS Gen.prog s1 (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1) (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48))))
          (.set 21 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 21))
            (.cast ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))))))
        .skip) (.loop l9Body .skip)) .normal t ∧ TmpPost s1 t tb f n0 19 21 := by
    by_cases hx0 : x = 0
    · subst hx0
      rw [show decide (0 = 0) = true from rfl] at heq
      have hidx := idx_byte_i32 s1 10020 tb 0 _ hm (by omega) (by omega) (EvE.var l21_1)
      have hst := store_int s1.mem 10020 0 tb hm ⟨8, true⟩ 48 (by simp [IntTy.bytes]; omega)
      let tb1 := splice tb 0 (encodeLE 1 48)
      let s2 : State := { s1 with mem := s1.mem.upd 10020 tb1 }
      have hS2 : ExS Gen.prog s1 (.store (.int ⟨8, true⟩) (.index (.const (.ptr 10020 0)) (.var 21) 1)
          (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))) .normal s2 :=
        ExS.store hidx (chr_const_eval s1 48 (by norm_num)) hro (by simpa [IntTy.bytes] using hst)
      let s3 : State := { s2 with locals := s2.locals.upd 21 (.int ⟨32, true⟩ 1) }
      have hS3 : ExS Gen.prog s2 _ .normal s3 := ExS.set (inc1_eval s2 21 0 (by norm_num) l21_1)
      have l19_3 : s3.locals 19 = some (.int ⟨32, true⟩ 0) := by simpa [s3, s2, Locals.upd] using l19_1
      have hgt := EvE.bin (p := Gen.prog) (EvE.var l19_3) (EvE.const (.int ⟨32, true⟩ 0)) (i32_gt_val 0 0 (by norm_num) (by norm_num))
      rw [show decide (0 > 0) = false from by decide] at hgt
      have hb : ExS Gen.prog s3 l9Body .brk s3 := by
        unfold l9Body; exact ExS.ite (EvE.land_false hgt (truthy_boolVal false)) (bc := false) (truthy_boolVal false) ExS.brk
      refine ⟨s3, ExS.seq (ExS.ite heq (bc := true) (truthy_boolVal true) (ExS.seq hS2 hS3)) (ExS.loop_brk hb),
        ?_, rfl, ⟨tb1, (Mem.upd_same _ _ _ : (s1.mem.upd 10020 tb1) 10020 = some tb1), ?_, ?_⟩, ?_, ?_⟩
      · simp [s3, Locals.upd, hn0, expL]
      · show (splice tb 0 (encodeLE 1 48)).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
      · intro i hi
        simp [hn0, expL] at hi
        subst hi
        show (splice tb 0 (encodeLE 1 48))[0]? = _
        rw [splice_getElem? _ _ _ (by rw [encodeLE_length]; omega)]
        simp [encodeLE, hf, expL]
      · intro y hy; show (s1.mem.upd 10020 tb1) y = _; exact Mem.upd_ne _ _ hy
      · intro i h1 h2; simp [s3, s2, Locals.upd, h2]
    · rw [show decide (x = 0) = false from by simpa using hx0] at heq
      obtain ⟨t, hl, l21t, hrot, ⟨tb', hmt, hlt, hdt⟩, hfrt, hlot⟩ :=
        loop9_run x hx tb htl (nDig x) s1 0 (by omega) (by simpa using l19_1) l21_1 hro
          ⟨tb, hm, rfl, fun i hi => by omega⟩
      refine ⟨t, ExS.seq (ExS.ite heq (bc := false) (truthy_boolVal false) ExS.skip) hl, ?_, hrot,
        ⟨tb', hmt, hlt, ?_⟩, hfrt, hlot⟩
      · rw [hn0, expL_length, if_neg hx0]; exact l21t
      · rw [hn0, expL_length, if_neg hx0]
        exact dsF_congr _ _ _ _ hdt (fun i hi => by rw [hf]; simp only; rw [expL_getD x i hx0 hi])
  obtain ⟨t9, h9, l21_9, hro9, ⟨tb9, hm9, hl9, hd9⟩, hfr9, hlo9⟩ := hpop
  have hn03 : n0 ≤ 3 := by rw [hn0, expL_length]; split <;> omega
  obtain ⟨t10, h10, l21_10, hro10, ⟨tb10, hm10, hl10, hd10⟩, hfr10, hlo10⟩ :=
    loop10_run tb htl f n0 hn03 (max n0 2 - n0) t9 n0 (by omega) le_rfl l21_9 (by rw [hro9]; exact hro)
      ⟨tb9, hm9, hl9, dsF_congr _ _ _ _ hd9 (fun i hi => by simp [padF, hi])⟩
  have hPl : (expP x).length = max n0 2 := by rw [expP_length]
  have hd10' : DsF tb10 (fun i => (expP x).getD i 0) (expP x).length := by
    rw [hPl]; exact dsF_congr _ _ _ _ hd10 (fun i hi => by rw [expP_getD x i (by omega)])
  have hfrT : ∀ y, y ≠ 10020 → t10.mem y = s.mem y := by
    intro y hy; rw [hfr10 y hy, hfr9 y hy]
  have hW10 : WS wb bufv cap blk0 t10 out := by
    obtain ⟨l0, _, hw, hl⟩ := hW
    refine ⟨?_, by rw [hro10, hro9]; exact hro, ?_, hl⟩
    · rw [hlo10 0 (by decide) (by decide), hlo9 0 (by decide) (by decide)]; simpa [s1, Locals.upd] using l0
    · exact w2_congr _ _ wb bufv cap blk0 out hw (hfrT wb hbk.1) (fun bb hb => hfrT bb (hbk.2 bb hb))
  have hL8 : (expP x).length ≤ 8 := by rw [hPl]; omega
  obtain ⟨sf, h11, hWf, hmf, hfrf, hlof⟩ :=
    loop11_run wb bufv cap blk0 hbk tb10 (fun i => (expP x).getD i 0) (expP x).length hL8
      (by rw [hl10]; omega) (expP_char x) (expP x).length t10 out le_rfl (by rw [hPl]; exact l21_10)
      hm10 hd10' hW10 (by omega)
  rw [range_rev_getD] at hWf
  obtain ⟨ta, hA, hB⟩ := dm_seq_inv h9
  refine ⟨sf, ?_, hWf, ?_, ?_⟩
  · unfold expTail
    exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq hA (ExS.seq hB (ExS.seq h10 h11)))
  · intro y h1 h2 h3
    rw [hfrf y h1 h2, hfrT y h3]
  · intro i h1 h2
    rw [hlof i h2, hlo10 i h2 h2, hlo9 i h1 h2]; simp [s1, Locals.upd, h2]

end Obj.C.Proofs
