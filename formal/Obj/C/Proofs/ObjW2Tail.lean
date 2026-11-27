import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Emit
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### The notation-dependent tail of `tobj_w2_emit` and its pure model -/

def gD (g : Nat → Nat) (i : Nat) : List Nat := [48 + g i]
def g6 (g : Nat → Nat) (ndig e : Nat) (i : Nat) : List Nat :=
  (48 + g i) :: (if i = e ∧ i ≠ ndig - 1 then [46] else [])
def zG (_ : Nat) : List Nat := [48]

def plainNeg (g : Nat → Nat) (ndig e : Nat) : List Nat :=
  [48, 46] ++ runOut zG 0 (e - 1) ++ runOut (gD g) 0 ndig
def plainPos (g : Nat → Nat) (ndig e : Nat) : List Nat :=
  runOut (g6 g ndig e) 0 ndig ++ runOut zG ndig (max ndig (e + 1))
def sciT (g : Nat → Nat) (ndig : Nat) (e10 : Int) : List Nat :=
  [48 + g 0] ++ (if 1 < ndig then 46 :: runOut (gD g) 1 ndig else []) ++ [101] ++
    (if e10 < 0 then [45] else [43]) ++ expOut e10.natAbs

/-- Bytes after the sign, given the digits `g`, their trimmed count and the exponent. -/
def tailM (g : Nat → Nat) (ndig : Nat) (e10 : Int) : List Nat :=
  if -4 ≤ e10 ∧ e10 < 17 then
    (if e10 < 0 then plainNeg g ndig (-e10).toNat else plainPos g ndig e10.toNat)
  else sciT g ndig e10

theorem i32_cmp_w (a b : Int) (ha : -2147483648 ≤ a ∧ a ≤ 2147483647) (hb : -2147483648 ≤ b ∧ b ≤ 2147483647) :
    evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ (w32 a)) (.int ⟨32, true⟩ (w32 b)) =
      .ok (boolVal (decide (a < b))) ∧
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ (w32 a)) (.int ⟨32, true⟩ (w32 b)) =
      .ok (boolVal (decide (a ≥ b))) := by
  have hta : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ a) = a := toInt_i32_wrap a ha
  have htb : IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ b) = b := toInt_i32_wrap b hb
  constructor <;>
  · unfold evalBin
    rw [if_neg (by simp [isPtr])]
    unfold evalBinInt
    simp only [binInt, intOf, Res.bind_eq, Res.bind_ok, ite_true,
      show (⟨32, true⟩ : IntTy).signed = true from rfl, w32, hta, htb]
    rfl

theorem w32_nat_eq (n : Nat) (h : n < 2147483648) : w32 (n : Int) = n := by
  simp [w32, IntTy.wrap, IntTy.modulus]; omega

/-- Facts about the state when the notation branch starts. -/
structure TailCtx (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (g : Nat → Nat) (nd ndig : Nat)
    (e10 : Int) (db tb : Block) (s : State) : Prop where
  l6 : s.locals 6 = some (.int ⟨32, true⟩ ndig)
  l7 : s.locals 7 = some (.int ⟨32, true⟩ (w32 e10))
  hdb : s.mem 10004 = some db
  hds : DsF db g nd
  hg : ∀ i, g i < 10
  hnd : 1 ≤ ndig ∧ ndig ≤ nd ∧ nd ≤ 17
  hdl : 19 ≤ db.length
  htb : s.mem 10020 = some tb
  htl : 8 ≤ tb.length
  hk4 : BlkOK wb bufv 10004
  hk20 : BlkOK wb bufv 10020
  he : -1000 < e10 ∧ e10 < 1000

theorem runOut_nil (G : Nat → List Nat) (lo : Nat) : runOut G lo lo = [] := by simp [runOut]

theorem g6_len (g : Nat → Nat) (ndig e i : Nat) : (g6 g ndig e i).length ≤ 2 := by
  unfold g6; split <;> simp

def body6 : Stmt :=
  .seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 48))
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) (.var 16) 1)))))])
    (.ite (.land (.bin .eq (some ⟨32, true⟩) (.var 16) (.var 7))
        (.bin .ne (some ⟨32, true⟩) (.var 16) (.bin .sub (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))))
      (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))]) .skip)

theorem w2_loop6_ast : Gen.tobj_w2_emit_loop6 =
    .loop (.ite (.bin .lt (some ⟨32, true⟩) (.var 16) (.var 6)) body6 .brk) (incStep 16) := rfl

theorem w2_loop7_ast : Gen.tobj_w2_emit_loop7 =
    .loop (.ite (.bin .le (some ⟨32, true⟩) (.var 17) (.var 7))
      (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))]) .brk) (incStep 17) := rfl

theorem tail_pos (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (g : Nat → Nat) (nd ndig : Nat)
    (e10 : Int) (db tb : Block) (s : State) (out : List Nat)
    (C : TailCtx wb bufv cap blk0 g nd ndig e10 db tb s) (h0 : 0 ≤ e10) (h17 : e10 < 17)
    (hW : WS wb bufv cap blk0 s out) (hlen : out.length + 100 < 2 ^ 40) :
    ∃ sf, ExS Gen.prog s (.seq (.seq (.set 16 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop6)
        (.seq (.set 17 (.var 6)) Gen.tobj_w2_emit_loop7)) .normal sf ∧
      WS wb bufv cap blk0 sf (out ++ plainPos g ndig e10.toNat) ∧ W2Fr wb bufv s.mem sf.mem := by
  obtain ⟨l6, l7, hdb, hds, hg, ⟨hn1, hn2, hn3⟩, hdl, _, _, hk4, _, _⟩ := C
  set e := e10.toNat with he
  have hw7 : w32 e10 = e := by rw [he, ← w32_nat_eq e10.toNat (by omega)]; congr 1; omega
  rw [hw7] at l7
  -- loop 6
  let t0 : State := { s with locals := s.locals.upd 16 (.int ⟨32, true⟩ 0) }
  have hmd : ∀ t : State, W2Fr wb bufv t0.mem t.mem → t.mem 10004 = some db := by
    intro t h; rw [w2fr_keep wb bufv t0.mem t.mem 10004 hk4 h]; exact hdb
  have hW0 : WS wb bufv cap blk0 t0 out := by
    obtain ⟨l0, hro, hw, hl⟩ := hW; exact ⟨by simpa [t0, Locals.upd] using l0, hro, hw, hl⟩
  have hL6 : t0.locals 6 = some (.int ⟨32, true⟩ ndig) := by simpa [t0, Locals.upd] using l6
  have hL7 : t0.locals 7 = some (.int ⟨32, true⟩ e) := by simpa [t0, Locals.upd] using l7
  obtain ⟨t6, h6, hI6⟩ := emit_loop wb bufv cap blk0 16 t0.locals t0.mem out (g6 g ndig e) (g6_len g ndig e)
    0 ndig (by decide) (by omega) (by omega) (by omega) _ body6
    (by
      intro i t o _ hi hWt l16 hfix hfr hol
      have t6' : t.locals 6 = some (.int ⟨32, true⟩ ndig) := by rw [hfix 6 (by decide)]; exact hL6
      have t7' : t.locals 7 = some (.int ⟨32, true⟩ e) := by rw [hfix 7 (by decide)]; exact hL7
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l16) (EvE.var t6') (i32_lt_val i ndig (by omega) (by omega))
      rw [show decide (i < ndig) = true from by simpa using hi] at hlt
      have hch := chr_digit_eval t db g nd i (.var 16) (hmd t hfr) hds (by omega) (hg i) (by omega) (by omega)
        (EvE.var l16)
      obtain ⟨m1, hc1, hW1, hfr1⟩ := emit1 t _ _ wb bufv cap blk0 o hch hWt (by omega)
      let t1 : State := { t with mem := m1 }
      have heq := EvE.bin (p := Gen.prog) (EvE.var (s := t1) l16) (EvE.var t7') (evalBin_eq_i32 i e (by omega) (by omega))
      by_cases hie : i = e ∧ i ≠ ndig - 1
      · rw [show decide (i = e) = true from by simpa using hie.1] at heq
        have hsub := EvE.bin (p := Gen.prog) (EvE.var (s := t1) t6') (EvE.const (.int ⟨32, true⟩ 1))
          (i32_sub_val ndig 1 (by omega) (by omega) (by omega))
        have hne := EvE.bin (p := Gen.prog) (EvE.var (s := t1) l16) hsub (i32_ne_val i (ndig - 1) (by omega) (by omega))
        rw [show decide (i ≠ ndig - 1) = true from by simpa using hie.2] at hne
        have hland := EvE.land_true heq (truthy_boolVal true) hne (truthy_boolVal true)
        obtain ⟨m2, hc2, hW2, hfr2⟩ := emit1 t1 _ 46 wb bufv cap blk0 _ (chr_const_eval t1 46 (by norm_num)) hW1
          (by simp; omega)
        refine ⟨m2, hlt, ?_, ?_, w2fr_trans hfr1 hfr2⟩
        · unfold body6
          exact ExS.seq hc1 (ExS.ite hland (bc := true) (truthy_boolVal true) hc2)
        · have : o ++ g6 g ndig e i = o ++ [48 + g i] ++ [46] := by unfold g6; rw [if_pos hie]; simp
          rw [this]; exact hW2
      · have hland : EvE Gen.prog t1 (.land (.bin .eq (some ⟨32, true⟩) (.var 16) (.var 7))
            (.bin .ne (some ⟨32, true⟩) (.var 16) (.bin .sub (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))))
            (boolVal false) := by
          by_cases hie1 : i = e
          · rw [show decide (i = e) = true from by simpa using hie1] at heq
            have hsub := EvE.bin (p := Gen.prog) (EvE.var (s := t1) t6') (EvE.const (.int ⟨32, true⟩ 1))
              (i32_sub_val ndig 1 (by omega) (by omega) (by omega))
            have hne := EvE.bin (p := Gen.prog) (EvE.var (s := t1) l16) hsub (i32_ne_val i (ndig - 1) (by omega) (by omega))
            rw [show decide (i ≠ ndig - 1) = false from by simp; omega] at hne
            exact EvE.land_true heq (truthy_boolVal true) hne (truthy_boolVal false)
          · rw [show decide (i = e) = false from by simpa using hie1] at heq
            exact EvE.land_false heq (truthy_boolVal false)
        refine ⟨m1, hlt, ?_, ?_, hfr1⟩
        · unfold body6
          exact ExS.seq hc1 (ExS.ite hland (bc := false) (truthy_boolVal false) ExS.skip)
        · have : o ++ g6 g ndig e i = o ++ [48 + g i] := by unfold g6; rw [if_neg hie]
          rw [this]; exact hW1)
    (by
      intro t l16 hfix _
      have t6' : t.locals 6 = some (.int ⟨32, true⟩ ndig) := by rw [hfix 6 (by decide)]; exact hL6
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l16) (EvE.var t6') (i32_lt_val ndig ndig (by omega) (by omega))
      simpa using hlt)
    t0 ⟨by rw [runOut_nil, List.append_nil]; exact hW0, by simp [t0, Locals.upd], fun _ _ => rfl,
      w2fr_refl _ _ _⟩
  obtain ⟨hW6, l16_6, hfix6, hfr6⟩ := hI6
  -- loop 7
  have l6_6 : t6.locals 6 = some (.int ⟨32, true⟩ ndig) := by rw [hfix6 6 (by decide)]; exact hL6
  let t7 : State := { t6 with locals := t6.locals.upd 17 (.int ⟨32, true⟩ ndig) }
  have hW7 : WS wb bufv cap blk0 t7 (out ++ runOut (g6 g ndig e) 0 ndig) := by
    obtain ⟨l0, hro, hw, hl⟩ := hW6; exact ⟨by simpa [t7, Locals.upd] using l0, hro, hw, hl⟩
  have hL7' : t7.locals 7 = some (.int ⟨32, true⟩ e) := by
    simp only [t7, Locals.upd]; simp; rw [hfix6 7 (by decide)]; exact hL7
  have hl6len := runOut_len (g6 g ndig e) (g6_len g ndig e) 0 ndig (by omega)
  obtain ⟨t8, h8, hI8⟩ := emit_loop wb bufv cap blk0 17 t7.locals t7.mem (out ++ runOut (g6 g ndig e) 0 ndig)
    zG (fun _ => by simp [zG]) ndig (max ndig (e + 1)) (by decide) (by omega) (by omega) (by simp; omega) _ _
    (by
      intro i t o hi1 hi2 hWt l17 hfix _ hol
      have t7' : t.locals 7 = some (.int ⟨32, true⟩ e) := by rw [hfix 7 (by decide)]; exact hL7'
      have hle := EvE.bin (p := Gen.prog) (EvE.var l17) (EvE.var t7') (i32_le_val i e (by omega) (by omega))
      rw [show decide (i ≤ e) = true from by simp; omega] at hle
      obtain ⟨m1, hc1, hW1, hfr1⟩ := emit1 t _ 48 wb bufv cap blk0 o (chr_const_eval t 48 (by norm_num)) hWt (by omega)
      exact ⟨m1, hle, hc1, hW1, hfr1⟩)
    (by
      intro t l17 hfix _
      have t7' : t.locals 7 = some (.int ⟨32, true⟩ e) := by rw [hfix 7 (by decide)]; exact hL7'
      have hle := EvE.bin (p := Gen.prog) (EvE.var l17) (EvE.var t7') (i32_le_val (max ndig (e + 1)) e (by omega) (by omega))
      rw [show decide (max ndig (e + 1) ≤ e) = false from by simpa using (show ¬ max ndig (e + 1) ≤ e by omega)] at hle
      exact hle)
    t7 ⟨by rw [runOut_nil, List.append_nil]; exact hW7, by simp [t7, Locals.upd], fun _ _ => rfl, w2fr_refl _ _ _⟩
  obtain ⟨hW8, _, _, hfr8⟩ := hI8
  refine ⟨t8, ExS.seq (ExS.seq (ExS.set (EvE.const _)) (by rw [w2_loop6_ast]; exact h6))
    (ExS.seq (ExS.set (EvE.var l6_6)) (by rw [w2_loop7_ast]; exact h8)), ?_, w2fr_trans hfr6 hfr8⟩
  rw [List.append_assoc] at hW8
  exact hW8

def digBody (c : Nat) : Stmt :=
  .call none 77 [(.var 0), (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 48))
    (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) (.var c) 1)))))]

theorem w2_loop5_ast : Gen.tobj_w2_emit_loop5 =
    .loop (.ite (.bin .lt (some ⟨32, true⟩) (.var 15) (.var 6)) (digBody 15) .brk) (incStep 15) := rfl
theorem w2_loop8_ast : Gen.tobj_w2_emit_loop8 =
    .loop (.ite (.bin .lt (some ⟨32, true⟩) (.var 18) (.var 6)) (digBody 18) .brk) (incStep 18) := rfl
theorem w2_loop4_ast : Gen.tobj_w2_emit_loop4 =
    .loop (.ite (.bin .lt (some ⟨32, true⟩) (.var 14) (.bin .sub (some ⟨32, true⟩) (.un .neg ⟨32, true⟩ (.var 7))
      (.const (.int ⟨32, true⟩ 1)))) (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))]) .brk)
      (incStep 14) := rfl

/-- `for (c = lo; c < ndig; c++) putc('0' + ds[c])`. -/
theorem dig_loop (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (g : Nat → Nat) (nd ndig : Nat)
    (db : Block) (c lo : Nat) (hc0 : c ≠ 0) (hc6 : c ≠ 6) (hlo : lo ≤ ndig) (hn : ndig ≤ nd) (hnd : nd ≤ 17)
    (hds : DsF db g nd) (hg : ∀ i, g i < 10) (hdl : 19 ≤ db.length) (hk4 : BlkOK wb bufv 10004)
    (t0 : State) (out : List Nat) (hm : t0.mem 10004 = some db)
    (l6 : t0.locals 6 = some (.int ⟨32, true⟩ ndig)) (lc : t0.locals c = some (.int ⟨32, true⟩ lo))
    (hW : WS wb bufv cap blk0 t0 out) (hlen : out.length + 40 < 2 ^ 40) :
    ∃ sf, ExS Gen.prog t0 (.loop (.ite (.bin .lt (some ⟨32, true⟩) (.var c) (.var 6)) (digBody c) .brk) (incStep c))
      .normal sf ∧ WS wb bufv cap blk0 sf (out ++ runOut (gD g) lo ndig) ∧ W2Fr wb bufv t0.mem sf.mem ∧
      ∀ j, j ≠ c → sf.locals j = t0.locals j := by
  obtain ⟨sf, h, hW', _, hfix, hfr⟩ := emit_loop wb bufv cap blk0 c t0.locals t0.mem out (gD g)
    (fun _ => by simp [gD]) lo ndig hc0 (by omega) hlo (by omega) _ (digBody c)
    (by
      intro i t o _ hi hWt lct hfix hfr hol
      have t6' : t.locals 6 = some (.int ⟨32, true⟩ ndig) := by rw [hfix 6 (Ne.symm hc6)]; exact l6
      have hlt := EvE.bin (p := Gen.prog) (EvE.var lct) (EvE.var t6') (i32_lt_val i ndig (by omega) (by omega))
      rw [show decide (i < ndig) = true from by simpa using hi] at hlt
      have hmd : t.mem 10004 = some db := by rw [w2fr_keep wb bufv t0.mem t.mem 10004 hk4 hfr]; exact hm
      have hch := chr_digit_eval t db g nd i (.var c) hmd hds (by omega) (hg i) (by omega) (by omega) (EvE.var lct)
      obtain ⟨m1, hc1, hW1, hfr1⟩ := emit1 t _ _ wb bufv cap blk0 o hch hWt (by omega)
      exact ⟨m1, hlt, hc1, hW1, hfr1⟩)
    (by
      intro t lct hfix _
      have t6' : t.locals 6 = some (.int ⟨32, true⟩ ndig) := by rw [hfix 6 (Ne.symm hc6)]; exact l6
      have hlt := EvE.bin (p := Gen.prog) (EvE.var lct) (EvE.var t6') (i32_lt_val ndig ndig (by omega) (by omega))
      simpa using hlt)
    t0 ⟨by rw [runOut_nil, List.append_nil]; exact hW, lc, fun _ _ => rfl, w2fr_refl _ _ _⟩
  exact ⟨sf, h, hW', hfr, hfix⟩

theorem tail_neg (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (g : Nat → Nat) (nd ndig : Nat)
    (e10 : Int) (db tb : Block) (s : State) (out : List Nat)
    (C : TailCtx wb bufv cap blk0 g nd ndig e10 db tb s) (h0 : e10 < 0) (h4 : -4 ≤ e10)
    (hW : WS wb bufv cap blk0 s out) (hlen : out.length + 100 < 2 ^ 40) :
    ∃ sf, ExS Gen.prog s (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))])
        (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
          (.seq (.seq (.set 14 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop4)
            (.seq (.set 15 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop5)))) .normal sf ∧
      WS wb bufv cap blk0 sf (out ++ plainNeg g ndig (-e10).toNat) ∧ W2Fr wb bufv s.mem sf.mem := by
  obtain ⟨l6, l7, hdb, hds, hg, ⟨hn1, hn2, hn3⟩, hdl, _, _, hk4, _, _⟩ := C
  set e := (-e10).toNat with he
  obtain ⟨m1, hc1, hW1, hfr1⟩ := emit1 s _ 48 wb bufv cap blk0 out (chr_const_eval s 48 (by norm_num)) hW (by omega)
  let s1 : State := { s with mem := m1 }
  obtain ⟨m2, hc2, hW2, hfr2⟩ := emit1 s1 _ 46 wb bufv cap blk0 _ (chr_const_eval s1 46 (by norm_num)) hW1
    (by simp; omega)
  let s2 : State := { s1 with mem := m2 }
  -- zeros
  let t0 : State := { s2 with locals := s2.locals.upd 14 (.int ⟨32, true⟩ 0) }
  have hL7 : t0.locals 7 = some (.int ⟨32, true⟩ (w32 e10)) := by simpa [t0, s2, s1, Locals.upd] using l7
  have hW0 : WS wb bufv cap blk0 t0 (out ++ [48] ++ [46]) := by
    obtain ⟨l0, hro, hw, hl⟩ := hW2; exact ⟨by simpa [t0, Locals.upd] using l0, hro, hw, hl⟩
  obtain ⟨t4, h4', hI4⟩ := emit_loop wb bufv cap blk0 14 t0.locals t0.mem (out ++ [48] ++ [46]) zG
    (fun _ => by simp [zG]) 0 (e - 1) (by decide) (by omega) (by omega) (by simp; omega) _ _
    (by
      intro i t o _ hi hWt l14 hfix _ hol
      have t7' : t.locals 7 = some (.int ⟨32, true⟩ (w32 e10)) := by rw [hfix 7 (by decide)]; exact hL7
      have hneg := EvE.un (p := Gen.prog) (EvE.var t7') (i32_neg_wrap e10 h0 (by omega))
      have hsub := EvE.bin (p := Gen.prog) hneg (EvE.const (.int ⟨32, true⟩ 1)) (i32_sub_val e 1 (by omega) (by omega) (by omega))
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l14) hsub (i32_lt_val i (e - 1) (by omega) (by omega))
      rw [show decide (i < e - 1) = true from by simpa using hi] at hlt
      obtain ⟨m', hc, hW', hfr'⟩ := emit1 t _ 48 wb bufv cap blk0 o (chr_const_eval t 48 (by norm_num)) hWt (by omega)
      exact ⟨m', hlt, hc, hW', hfr'⟩)
    (by
      intro t l14 hfix _
      have t7' : t.locals 7 = some (.int ⟨32, true⟩ (w32 e10)) := by rw [hfix 7 (by decide)]; exact hL7
      have hneg := EvE.un (p := Gen.prog) (EvE.var t7') (i32_neg_wrap e10 h0 (by omega))
      have hsub := EvE.bin (p := Gen.prog) hneg (EvE.const (.int ⟨32, true⟩ 1)) (i32_sub_val e 1 (by omega) (by omega) (by omega))
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l14) hsub (i32_lt_val (e - 1) (e - 1) (by omega) (by omega))
      simpa using hlt)
    t0 ⟨by rw [runOut_nil, List.append_nil]; exact hW0, by simp [t0, Locals.upd], fun _ _ => rfl, w2fr_refl _ _ _⟩
  obtain ⟨hW4, _, hfix4, hfr4⟩ := hI4
  -- digits
  let t5 : State := { t4 with locals := t4.locals.upd 15 (.int ⟨32, true⟩ 0) }
  have hm5 : t5.mem 10004 = some db := by
    show t4.mem 10004 = _
    rw [w2fr_keep wb bufv t0.mem t4.mem 10004 hk4 hfr4, show t0.mem = m2 from rfl,
      w2fr_keep wb bufv s1.mem m2 10004 hk4 hfr2, show s1.mem = m1 from rfl,
      w2fr_keep wb bufv s.mem m1 10004 hk4 hfr1]; exact hdb
  have hl6 : t5.locals 6 = some (.int ⟨32, true⟩ ndig) := by
    simp only [t5, Locals.upd]; simp; rw [hfix4 6 (by decide)]; simpa [t0, s2, s1, Locals.upd] using l6
  have hW5 : WS wb bufv cap blk0 t5 (out ++ [48] ++ [46] ++ runOut zG 0 (e - 1)) := by
    obtain ⟨l0, hro, hw, hl⟩ := hW4; exact ⟨by simpa [t5, Locals.upd] using l0, hro, hw, hl⟩
  have hzl := runOut_len zG (fun _ => by simp [zG]) 0 (e - 1) (by omega)
  obtain ⟨t6, h6, hW6, hfr6, _⟩ := dig_loop wb bufv cap blk0 g nd ndig db 15 0 (by decide) (by decide) (by omega) hn2 hn3
    hds hg hdl hk4 t5 _ hm5 hl6 (by simp [t5, Locals.upd]) hW5 (by simp; omega)
  refine ⟨t6, ExS.seq hc1 (ExS.seq hc2 (ExS.seq (ExS.seq (ExS.set (EvE.const _)) (by rw [w2_loop4_ast]; exact h4'))
    (ExS.seq (ExS.set (EvE.const _)) (by rw [w2_loop5_ast]; exact h6)))), ?_, ?_⟩
  · have : out ++ plainNeg g ndig e = out ++ [48] ++ [46] ++ runOut zG 0 (e - 1) ++ runOut (gD g) 0 ndig := by
      simp [plainNeg]
    rw [this]; exact hW6
  · exact w2fr_trans hfr1 (w2fr_trans hfr2 (w2fr_trans hfr4 hfr6))

theorem tail_sci (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (g : Nat → Nat) (nd ndig : Nat)
    (e10 : Int) (db tb : Block) (s : State) (out : List Nat)
    (C : TailCtx wb bufv cap blk0 g nd ndig e10 db tb s)
    (hW : WS wb bufv cap blk0 s out) (hlen : out.length + 100 < 2 ^ 40) :
    ∃ sf, ExS Gen.prog s (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 48)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.const (.ptr 10004 0)) (.const (.int ⟨32, true⟩ 0)) 1)))))])
        (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
            (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
              (.seq (.set 18 (.const (.int ⟨32, true⟩ 1))) Gen.tobj_w2_emit_loop8)) .skip)
          (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 101)))])
            (.seq (.set 19 (.var 7))
              (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
                  (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))])
                    (.set 19 (.un .neg ⟨32, true⟩ (.var 19))))
                  (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 43)))]))
                expTail))))) .normal sf ∧
      WS wb bufv cap blk0 sf (out ++ sciT g ndig e10) ∧
      (∀ y, y ≠ wb → (∀ bb, bufv = .ptr bb 0 → y ≠ bb) → y ≠ 10020 → sf.mem y = s.mem y) := by
  obtain ⟨l6, l7, hdb, hds, hg, ⟨hn1, hn2, hn3⟩, hdl, htb, htl, hk4, hk20, hel, heu⟩ := C
  -- leading digit
  have hch := chr_digit_eval s db g nd 0 _ hdb hds (by omega) (hg 0) (by omega) (by omega) (EvE.const (.int ⟨32, true⟩ 0))
  obtain ⟨m1, hc1, hW1, hfr1⟩ := emit1 s _ _ wb bufv cap blk0 out hch hW (by omega)
  let s1 : State := { s with mem := m1 }
  have hm1 : s1.mem 10004 = some db := by show m1 10004 = _; rw [w2fr_keep wb bufv s.mem m1 10004 hk4 hfr1]; exact hdb
  have hgt := EvE.bin (p := Gen.prog) (EvE.var (s := s1) l6) (EvE.const (.int ⟨32, true⟩ 1)) (i32_gt_val ndig 1 (by omega) (by norm_num))
  -- fraction digits
  have hfrac : ∃ s2, ExS Gen.prog s1 (.ite (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
        (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
          (.seq (.set 18 (.const (.int ⟨32, true⟩ 1))) Gen.tobj_w2_emit_loop8)) .skip) .normal s2 ∧
      WS wb bufv cap blk0 s2 (out ++ [48 + g 0] ++ (if 1 < ndig then 46 :: runOut (gD g) 1 ndig else [])) ∧
      W2Fr wb bufv s1.mem s2.mem ∧ (∀ j, j ≠ 18 → s2.locals j = s1.locals j) := by
    by_cases h1 : 1 < ndig
    · rw [show decide (ndig > 1) = true from by simpa using h1] at hgt
      obtain ⟨m2, hc2, hW2, hfr2⟩ := emit1 s1 _ 46 wb bufv cap blk0 _ (chr_const_eval s1 46 (by norm_num)) hW1
        (by simp; omega)
      let t0 : State := { s1 with mem := m2, locals := s1.locals.upd 18 (.int ⟨32, true⟩ 1) }
      have hW0 : WS wb bufv cap blk0 t0 (out ++ [48 + g 0] ++ [46]) := by
        obtain ⟨l0, hro, hw, hl⟩ := hW2; exact ⟨by simpa [t0, Locals.upd] using l0, hro, hw, hl⟩
      have hm0 : t0.mem 10004 = some db := by
        show m2 10004 = _; rw [w2fr_keep wb bufv s1.mem m2 10004 hk4 hfr2]; exact hm1
      obtain ⟨t8, h8, hW8, hfr8, hfix8⟩ := dig_loop wb bufv cap blk0 g nd ndig db 18 1 (by decide) (by decide)
        (by omega) hn2 hn3 hds hg hdl hk4 t0 _ hm0 (by simpa [t0, Locals.upd] using l6) (by simp [t0, Locals.upd])
        hW0 (by simp; omega)
      refine ⟨t8, ExS.ite hgt (bc := true) (truthy_boolVal true)
        (ExS.seq hc2 (ExS.seq (ExS.set (EvE.const _)) (by rw [w2_loop8_ast]; exact h8))), ?_,
        w2fr_trans hfr2 hfr8, ?_⟩
      · rw [if_pos h1]; simpa using hW8
      · intro j hj; rw [hfix8 j hj]; simp [t0, Locals.upd, hj]
    · rw [show decide (ndig > 1) = false from by simpa using h1] at hgt
      exact ⟨s1, ExS.ite hgt (bc := false) (truthy_boolVal false) ExS.skip, by rw [if_neg h1]; simpa using hW1,
        w2fr_refl _ _ _, fun _ _ => rfl⟩
  obtain ⟨s2, h2, hW2, hfr2, hfix2⟩ := hfrac
  set pre := out ++ [48 + g 0] ++ (if 1 < ndig then 46 :: runOut (gD g) 1 ndig else []) with hpre
  have hprel : pre.length ≤ out.length + 40 := by
    rw [hpre]; split
    · have := runOut_len (gD g) (fun _ => by simp [gD]) 1 ndig (by omega); simp; omega
    · simp
  -- 'e'
  obtain ⟨m3, hc3, hW3, hfr3⟩ := emit1 s2 _ 101 wb bufv cap blk0 pre (chr_const_eval s2 101 (by norm_num)) hW2 (by omega)
  let s3 : State := { s2 with mem := m3 }
  have l7_3 : s3.locals 7 = some (.int ⟨32, true⟩ (w32 e10)) := by
    show s2.locals 7 = _; rw [hfix2 7 (by decide)]; exact l7
  let s4 : State := { s3 with locals := s3.locals.upd 19 (.int ⟨32, true⟩ (w32 e10)) }
  have l19 : s4.locals 19 = some (.int ⟨32, true⟩ (w32 e10)) := by simp [s4, Locals.upd]
  have hW4 : WS wb bufv cap blk0 s4 (pre ++ [101]) := by
    obtain ⟨l0, hro, hw, hl⟩ := hW3; exact ⟨by simpa [s4, Locals.upd] using l0, hro, hw, hl⟩
  have hlt := EvE.bin (p := Gen.prog) (EvE.var l19) (EvE.const (.int ⟨32, true⟩ 0))
    (show evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ (w32 e10)) (.int ⟨32, true⟩ 0) = _ from
      (by simpa [w32_nat_eq 0 (by norm_num)] using
        (i32_cmp_w e10 0 ⟨by omega, by omega⟩ ⟨by norm_num, by norm_num⟩).1))
  -- sign of the exponent
  have hsgn : ∃ s5, ExS Gen.prog s4 (.ite (.bin .lt (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))])
          (.set 19 (.un .neg ⟨32, true⟩ (.var 19))))
        (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 43)))])) .normal s5 ∧
      WS wb bufv cap blk0 s5 (pre ++ [101] ++ (if e10 < 0 then [45] else [43])) ∧
      s5.locals 19 = some (.int ⟨32, true⟩ e10.natAbs) ∧ W2Fr wb bufv s4.mem s5.mem ∧
      (∀ j, j ≠ 19 → s5.locals j = s4.locals j) := by
    by_cases hn : e10 < 0
    · rw [show decide (e10 < 0) = true from by simpa using hn] at hlt
      obtain ⟨m5, hc5, hW5, hfr5⟩ := emit1 s4 _ 45 wb bufv cap blk0 _ (chr_const_eval s4 45 (by norm_num)) hW4
        (by simp; omega)
      have l19' : ({ s4 with mem := m5 } : State).locals 19 = some (.int ⟨32, true⟩ (w32 e10)) := l19
      have hneg := EvE.un (p := Gen.prog) (EvE.var l19') (i32_neg_wrap e10 hn (by omega))
      refine ⟨_, ExS.ite hlt (bc := true) (truthy_boolVal true) (ExS.seq hc5 (ExS.set hneg)), ?_, ?_, hfr5, ?_⟩
      · rw [if_pos hn]; obtain ⟨l0, hro, hw, hl⟩ := hW5
        exact ⟨by simpa [Locals.upd] using l0, hro, hw, hl⟩
      · simp [Locals.upd]; omega
      · intro j hj; simp [Locals.upd, hj]
    · rw [show decide (e10 < 0) = false from by simpa using hn] at hlt
      obtain ⟨m5, hc5, hW5, hfr5⟩ := emit1 s4 _ 43 wb bufv cap blk0 _ (chr_const_eval s4 43 (by norm_num)) hW4
        (by simp; omega)
      refine ⟨_, ExS.ite hlt (bc := false) (truthy_boolVal false) hc5, by rw [if_neg hn]; exact hW5, ?_, hfr5,
        fun _ _ => rfl⟩
      show s4.locals 19 = _
      rw [l19]; congr 2
      rw [show w32 e10 = e10.toNat from wrap_nonneg e10 (by omega) (by omega)]; omega
  obtain ⟨s5, h5, hW5, l19_5, hfr5, hfix5⟩ := hsgn
  have hm5 : s5.mem 10020 = some tb := by
    rw [w2fr_keep wb bufv s4.mem s5.mem 10020 hk20 hfr5]
    show m3 10020 = _; rw [w2fr_keep wb bufv s2.mem m3 10020 hk20 hfr3,
      w2fr_keep wb bufv s1.mem s2.mem 10020 hk20 hfr2]
    show m1 10020 = _; rw [w2fr_keep wb bufv s.mem m1 10020 hk20 hfr1]; exact htb
  obtain ⟨sf, hf, hWf, hfrf, _⟩ := exp_tail wb bufv cap blk0 hk20 e10.natAbs (by omega) s5 _ tb l19_5 hm5 htl hW5
    (by split <;> simp <;> omega)
  refine ⟨sf, ExS.seq hc1 (ExS.seq h2 (ExS.seq hc3 (ExS.seq (ExS.set (EvE.var l7_3)) (ExS.seq h5 hf)))), ?_, ?_⟩
  · have : out ++ sciT g ndig e10 = pre ++ [101] ++ (if e10 < 0 then [45] else [43]) ++ expOut e10.natAbs := by
      simp [sciT, hpre]
    rw [this]; exact hWf
  · intro y h1 h2' h3
    rw [hfrf y h1 h2' h3, hfr5 y h1 h2']
    show m3 y = _; rw [hfr3 y h1 h2', hfr2 y h1 h2']; show m1 y = _; exact hfr1 y h1 h2'

theorem neg4_eval : evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ 4) = .ok (.int ⟨32, true⟩ (w32 (-4))) := by
  simp [evalUn, intOf, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.inRange,
    IntTy.minVal, IntTy.maxVal, w32, arith]

theorem const_w32 (s : State) (n : Nat) (h : n < 2147483648) :
    EvE Gen.prog s (.const (.int ⟨32, true⟩ n)) (.int ⟨32, true⟩ (w32 (n : Int))) := by
  rw [w32_nat_eq n h]; exact EvE.const _

theorem tail_all (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (g : Nat → Nat) (nd ndig : Nat)
    (e10 : Int) (db tb : Block) (s : State) (out : List Nat)
    (C : TailCtx wb bufv cap blk0 g nd ndig e10 db tb s)
    (hW : WS wb bufv cap blk0 s out) (hlen : out.length + 100 < 2 ^ 40) (T : Stmt)
    (hT : T = .ite (.land (.bin .ge (some ⟨32, true⟩) (.var 7) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 4))))
        (.bin .lt (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 17))))
      (.ite (.bin .lt (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 0)))
        (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 48)))])
          (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
            (.seq (.seq (.set 14 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop4)
              (.seq (.set 15 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop5))))
        (.seq (.seq (.set 16 (.const (.int ⟨32, true⟩ 0))) Gen.tobj_w2_emit_loop6)
          (.seq (.set 17 (.var 6)) Gen.tobj_w2_emit_loop7)))
      (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩)
          (.const (.int ⟨32, true⟩ 48)) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
            (.index (.const (.ptr 10004 0)) (.const (.int ⟨32, true⟩ 0)) 1)))))])
        (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
            (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 46)))])
              (.seq (.set 18 (.const (.int ⟨32, true⟩ 1))) Gen.tobj_w2_emit_loop8)) .skip)
          (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 101)))])
            (.seq (.set 19 (.var 7))
              (.seq (.ite (.bin .lt (some ⟨32, true⟩) (.var 19) (.const (.int ⟨32, true⟩ 0)))
                  (.seq (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 45)))])
                    (.set 19 (.un .neg ⟨32, true⟩ (.var 19))))
                  (.call none 77 [(.var 0), (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ 43)))]))
                expTail)))))) :
    ∃ sf, ExS Gen.prog s T .normal sf ∧ WS wb bufv cap blk0 sf (out ++ tailM g ndig e10) ∧
      (∀ y, y ≠ wb → (∀ bb, bufv = .ptr bb 0 → y ≠ bb) → y ≠ 10020 → sf.mem y = s.mem y) := by
  subst hT
  have C' := C
  obtain ⟨_, l7, _, _, _, _, _, _, _, _, _, hel, heu⟩ := C'
  have hn4 := EvE.un (p := Gen.prog) (EvE.const (s := s) (.int ⟨32, true⟩ 4)) neg4_eval
  have hge := EvE.bin (p := Gen.prog) (EvE.var l7) hn4 (i32_cmp_w e10 (-4) ⟨by omega, by omega⟩ ⟨by norm_num, by norm_num⟩).2
  have hlt17 := EvE.bin (p := Gen.prog) (EvE.var l7) (const_w32 s 17 (by norm_num))
    (i32_cmp_w e10 ((17 : Nat) : Int) ⟨by omega, by omega⟩ ⟨by norm_num, by norm_num⟩).1
  have hlt0 := EvE.bin (p := Gen.prog) (EvE.var l7) (const_w32 s 0 (by norm_num))
    (i32_cmp_w e10 ((0 : Nat) : Int) ⟨by omega, by omega⟩ ⟨by norm_num, by norm_num⟩).1
  push_cast at hlt17 hlt0
  by_cases hp : -4 ≤ e10 ∧ e10 < 17
  · rw [show decide (e10 ≥ -4) = true from by simpa using hp.1] at hge
    rw [show decide (e10 < 17) = true from by simpa using hp.2] at hlt17
    have hland := EvE.land_true hge (truthy_boolVal true) hlt17 (truthy_boolVal true)
    by_cases hn : e10 < 0
    · rw [show decide (e10 < 0) = true from by simpa using hn] at hlt0
      obtain ⟨sf, h, hW', hfr⟩ := tail_neg wb bufv cap blk0 g nd ndig e10 db tb s out C hn hp.1 hW hlen
      refine ⟨sf, ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.ite hlt0 (bc := true) (truthy_boolVal true) h),
        by unfold tailM; rw [if_pos hp, if_pos hn]; exact hW', fun y a b _ => hfr y a b⟩
    · rw [show decide (e10 < 0) = false from by simpa using hn] at hlt0
      obtain ⟨sf, h, hW', hfr⟩ := tail_pos wb bufv cap blk0 g nd ndig e10 db tb s out C (by omega) hp.2 hW hlen
      refine ⟨sf, ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.ite hlt0 (bc := false) (truthy_boolVal false) h),
        by unfold tailM; rw [if_pos hp, if_neg hn]; exact hW', fun y a b _ => hfr y a b⟩
  · have hland : EvE Gen.prog s (.land (.bin .ge (some ⟨32, true⟩) (.var 7) (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 4))))
        (.bin .lt (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 17)))) (boolVal false) := by
      by_cases h4 : -4 ≤ e10
      · rw [show decide (e10 ≥ -4) = true from by simpa using h4] at hge
        rw [show decide (e10 < 17) = false from by simp; omega] at hlt17
        exact EvE.land_true hge (truthy_boolVal true) hlt17 (truthy_boolVal false)
      · rw [show decide (e10 ≥ -4) = false from by simp; omega] at hge
        exact EvE.land_false hge (truthy_boolVal false)
    obtain ⟨sf, h, hW', hfr⟩ := tail_sci wb bufv cap blk0 g nd ndig e10 db tb s out C hW hlen
    exact ⟨sf, ExS.ite hland (bc := false) (truthy_boolVal false) h, by unfold tailM; rw [if_neg hp]; exact hW', hfr⟩

end Obj.C.Proofs
