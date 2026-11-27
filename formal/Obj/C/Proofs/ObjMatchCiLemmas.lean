import Obj.C.Proofs.ObjSliceEq
import Obj.C.Proofs.ObjSkipBom
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_match_ci` — pure model and comparison primitives

`matchCiFrom` is the case-insensitive prefix match of a NUL-terminated word
against bytes `[po, eo)`; it returns the number of consumed bytes on success.
The lowercasing test is the signed `char` range test `65..90`, so it is stated
through the signed value `svi`. -/

def svi (c : Nat) : Int := if c < 128 then (c : Int) else (c : Int) - 256

theorem toInt_sv (c : Nat) (hc : c < 256) : IntTy.toInt ⟨32, true⟩ (sv c) = svi c := by
  unfold svi
  by_cases h : c < 128
  · rw [sv_eq c h, i32_toInt_small c (by omega), if_pos h]
  · rw [sv_hi c h]
    unfold IntTy.toInt
    rw [show (⟨32, true⟩ : IntTy).signed = true from rfl,
      show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      show 2 ^ ((⟨32, true⟩ : IntTy).width - 1) = 2147483648 from by decide]
    have hge : 2147483648 ≤ c + 4294967040 := by omega
    rw [if_pos (show (⟨32, true⟩ : IntTy).signed = true ∧ c + 4294967040 ≥ 2147483648
      from ⟨rfl, hge⟩), if_neg h]
    push_cast
    omega

theorem binInt_ge_i32_svi (c lit : Nat) (hc : c < 256) (hl : lit < 2147483648) :
    binInt .ge ⟨32, true⟩ (.int ⟨32, true⟩ (sv c)) (.int ⟨32, true⟩ lit)
      = .ok (boolVal (decide (svi c ≥ (lit : Int)))) := by
  have h1 := toInt_sv c hc
  have h2 := i32_toInt_small lit hl
  simp only [binInt, intOf, h1, h2, Res.bind_eq, Res.bind_ok, ite_true, pure]

theorem binInt_le_i32_svi (c lit : Nat) (hc : c < 256) (hl : lit < 2147483648) :
    binInt .le ⟨32, true⟩ (.int ⟨32, true⟩ (sv c)) (.int ⟨32, true⟩ lit)
      = .ok (boolVal (decide (svi c ≤ (lit : Int)))) := by
  have h1 := toInt_sv c hc
  have h2 := i32_toInt_small lit hl
  simp only [binInt, intOf, h1, h2, Res.bind_eq, Res.bind_ok, ite_true, pure]

theorem evalBin_ge_i32_svi (c lit : Nat) (hc : c < 256) (hl : lit < 2147483648) :
    evalBin .ge (some ⟨32, true⟩) (.int ⟨32, true⟩ (sv c)) (.int ⟨32, true⟩ lit)
      = .ok (boolVal (decide (svi c ≥ (lit : Int)))) := by
  simp only [evalBin]; rw [if_neg (by simp [isPtr])]; simpa [Obj.C.evalBinInt] using binInt_ge_i32_svi c lit hc hl

theorem evalBin_le_i32_svi (c lit : Nat) (hc : c < 256) (hl : lit < 2147483648) :
    evalBin .le (some ⟨32, true⟩) (.int ⟨32, true⟩ (sv c)) (.int ⟨32, true⟩ lit)
      = .ok (boolVal (decide (svi c ≤ (lit : Int)))) := by
  simp only [evalBin]; rw [if_neg (by simp [isPtr])]; simpa [Obj.C.evalBinInt] using binInt_le_i32_svi c lit hc hl

theorem cast_i32_i8_narrow (r : Nat) (hr : r < 128) :
    evalCast ⟨8, true⟩ (.int ⟨32, true⟩ r) = .ok (.int ⟨8, true⟩ r) := by
  simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus]
  omega

def lowerB (c : Nat) : Bool := decide (65 ≤ svi c ∧ svi c ≤ 90)

def lowerN (c : Nat) : Nat := if lowerB c then c - 65 + 97 else c

theorem lowerB_true {c : Nat} (h1 : 65 ≤ svi c) (h2 : svi c ≤ 90) : lowerB c = true := by
  simp [lowerB, h1, h2]

theorem lowerB_false {c : Nat} (h : ¬ (65 ≤ svi c ∧ svi c ≤ 90)) : lowerB c = false := by
  simp [lowerB, h]

theorem lowerN_eq {c : Nat} (h : lowerB c = true) : lowerN c = c - 65 + 97 := by
  simp [lowerN, h]

theorem lowerN_ne {c : Nat} (h : lowerB c = false) : lowerN c = c := by
  simp [lowerN, h]

theorem lowerB_byte_high {c : Nat} (hc : 128 ≤ c) (h256 : c < 256) : lowerB c = false := by
  have hs : svi c = (c : Int) - 256 := by unfold svi; rw [if_neg (by omega)]
  unfold lowerB
  rw [hs]
  simp
  omega

theorem lowerB_byte_low {c : Nat} (hc : c < 128) : svi c = (c : Int) := by
  unfold svi; rw [if_pos hc]

/-- Pure case-insensitive prefix match; `some i` on success (consumed bytes). -/
def matchCiFrom (blk word : Block) (po eo i : Nat) : Option Nat :=
  if (word.getD i 0).toNat = 0 then some i
  else if eo ≤ po + i then none
  else if lowerN (blk.getD (po + i) 0).toNat = (word.getD i 0).toNat then
    matchCiFrom blk word po eo (i + 1)
  else none
termination_by word.length - i
decreasing_by
  simp only [List.getD_eq_getElem?_getD] at *
  have hi : i < word.length := by
    by_contra hge
    have hnone : word[i]? = none := List.getElem?_eq_none (by omega)
    simp [hnone] at *
  omega

theorem matchCiFrom_nul {blk word : Block} {po eo i : Nat}
    (h : (word.getD i 0).toNat = 0) : matchCiFrom blk word po eo i = some i := by
  have h' : (word[i]?.getD 0).toNat = 0 := by simpa [List.getD_eq_getElem?_getD] using h
  rw [matchCiFrom]; simp [h']

theorem matchCiFrom_end {blk word : Block} {po eo i : Nat}
    (h1 : (word.getD i 0).toNat ≠ 0) (h2 : eo ≤ po + i) :
    matchCiFrom blk word po eo i = none := by
  have h1' : (word[i]?.getD 0).toNat ≠ 0 := by simpa [List.getD_eq_getElem?_getD] using h1
  rw [matchCiFrom]; simp [h1', h2]

theorem matchCiFrom_miss {blk word : Block} {po eo i : Nat}
    (h1 : (word.getD i 0).toNat ≠ 0) (h2 : ¬ eo ≤ po + i)
    (h3 : lowerN (blk.getD (po + i) 0).toNat ≠ (word.getD i 0).toNat) :
    matchCiFrom blk word po eo i = none := by
  have h1' : (word[i]?.getD 0).toNat ≠ 0 := by simpa [List.getD_eq_getElem?_getD] using h1
  have h3' : lowerN (blk[po + i]?.getD 0).toNat ≠ (word[i]?.getD 0).toNat := by
    simpa [List.getD_eq_getElem?_getD] using h3
  rw [matchCiFrom]; simp [h1', h2, h3']

theorem matchCiFrom_cont {blk word : Block} {po eo i : Nat}
    (h1 : (word.getD i 0).toNat ≠ 0) (h2 : ¬ eo ≤ po + i)
    (h3 : lowerN (blk.getD (po + i) 0).toNat = (word.getD i 0).toNat) :
    matchCiFrom blk word po eo i = matchCiFrom blk word po eo (i + 1) := by
  have h1' : (word[i]?.getD 0).toNat ≠ 0 := by simpa [List.getD_eq_getElem?_getD] using h1
  have h3' : lowerN (blk[po + i]?.getD 0).toNat = (word[i]?.getD 0).toNat := by
    simpa [List.getD_eq_getElem?_getD] using h3
  rw [matchCiFrom]; simp [h1', h2, h3']

theorem binInt_sub_i32_small (a b : Nat) (hb : b ≤ a) (ha : a < 2147483648) (hb2 : b < 2147483648) :
    binInt .sub ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (.int ⟨32, true⟩ (a - b)) := by
  have h1 := i32_toInt_small a ha
  have h2 := i32_toInt_small b hb2
  simp only [binInt, intOf, h1, h2, Res.bind_eq, Res.bind_ok, ite_true, pure]
  have hd : ((a : Int) - b) = ((a - b : Nat) : Int) := by omega
  have hrange : (⟨32, true⟩ : IntTy).inRange ((a : Int) - b) = true := by
    rw [hd]; simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega
  unfold arith
  rw [if_pos rfl, if_pos hrange]
  congr 1
  unfold IntTy.wrap
  rw [hd]
  have hm : (⟨32, true⟩ : IntTy).modulus = 4294967296 := rfl
  rw [hm]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

theorem evalBin_sub_i32_small (a b : Nat) (hb : b ≤ a) (ha : a < 2147483648) (hb2 : b < 2147483648) :
    evalBin .sub (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (.int ⟨32, true⟩ (a - b)) := by
  simp only [evalBin]
  rw [if_neg (by simp [isPtr])]
  show evalBinInt .sub (some ⟨32, true⟩) _ _ = _
  simpa [Obj.C.evalBinInt] using binInt_sub_i32_small a b hb ha hb2

theorem binInt_add_i32_small (a b : Nat) (hab : a + b < 2147483648) (ha : a < 2147483648) (hb2 : b < 2147483648) :
    binInt .add ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (.int ⟨32, true⟩ (a + b)) := by
  have h1 := i32_toInt_small a ha
  have h2 := i32_toInt_small b hb2
  simp only [binInt, intOf, h1, h2, Res.bind_eq, Res.bind_ok, ite_true, pure]
  have hd : ((a : Int) + b) = ((a + b : Nat) : Int) := by omega
  have hrange : (⟨32, true⟩ : IntTy).inRange ((a : Int) + b) = true := by
    rw [hd]; simp [IntTy.inRange, IntTy.minVal, IntTy.maxVal]; omega
  unfold arith
  rw [if_pos rfl, if_pos hrange]
  congr 1
  unfold IntTy.wrap
  rw [hd]
  have hm : (⟨32, true⟩ : IntTy).modulus = 4294967296 := rfl
  rw [hm]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  congr 1

theorem evalBin_add_i32_small (a b : Nat) (hab : a + b < 2147483648) (ha : a < 2147483648) (hb2 : b < 2147483648) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (.int ⟨32, true⟩ (a + b)) := by
  simp only [evalBin]
  rw [if_neg (by simp [isPtr])]
  show evalBinInt .add (some ⟨32, true⟩) _ _ = _
  simpa [Obj.C.evalBinInt] using binInt_add_i32_small a b hab ha hb2

theorem evalBin_ge_ptr (b po eo : Nat) :
    evalBin .ge (some u64) (.ptr b po) (.ptr b eo) = .ok (boolVal (decide (po ≥ eo))) := by
  simp [evalBin, isPtr, boolVal]

theorem lowerB_true_range {c : Nat} (h256 : c < 256) (h : lowerB c = true) :
    65 ≤ c ∧ c ≤ 90 := by
  unfold lowerB at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩
  by_cases hc : c < 128
  · rw [lowerB_byte_low hc] at h1 h2; omega
  · have hs : svi c = (c : Int) - 256 := by unfold svi; rw [if_neg hc]
    rw [hs] at h1; omega

theorem lowerB_false_range {c : Nat} (h256 : c < 256) (h : lowerB c = false) :
    c < 65 ∨ 90 < c := by
  unfold lowerB at h
  simp only [decide_eq_false_iff_not, not_and, not_le] at h
  by_cases hc : c < 128
  · rw [lowerB_byte_low hc] at h; omega
  · omega

theorem lowerB_bool_eq (c : Nat) :
    (decide (svi c ≥ (65 : Int)) && decide (svi c ≤ (90 : Int))) = lowerB c := by
  unfold lowerB
  by_cases h1 : 65 ≤ svi c <;> by_cases h2 : svi c ≤ 90 <;> simp [h1, h2]

def mcC : Expr := .cast ⟨32, true⟩ (.var 5)

def mcLowerCond : Expr :=
  .land (.bin .ge (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 65)))
    (.bin .le (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 90)))

def mcLowerSet : Stmt :=
  .set 5 (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩)
    (.bin .sub (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 65)))
    (.const (.int ⟨32, true⟩ 97))))

theorem mcC_ev (s : State) (c : Nat) (h5 : s.locals 5 = some (.int ⟨8, true⟩ c)) (hc : c < 256) :
    EvE Gen.prog s mcC (.int ⟨32, true⟩ (sv c)) :=
  EvE.cast (EvE.var h5) (cast_i8_i32_full c hc)

theorem mcLowerCond_ev (s : State) (c : Nat) (h5 : s.locals 5 = some (.int ⟨8, true⟩ c))
    (hc : c < 256) : EvE Gen.prog s mcLowerCond (boolVal (lowerB c)) := by
  have hcC := mcC_ev s c h5 hc
  have h1 : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 65)))
      (boolVal (decide (svi c ≥ (65 : Int)))) :=
    EvE.bin hcC (EvE.const _) (evalBin_ge_i32_svi c 65 hc (by omega))
  have h2 : EvE Gen.prog s (.bin .le (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 90)))
      (boolVal (decide (svi c ≤ (90 : Int)))) :=
    EvE.bin hcC (EvE.const _) (evalBin_le_i32_svi c 90 hc (by omega))
  have hl := land_boolA h1 h2
  rw [show (decide (svi c ≥ (65 : Int)) && decide (svi c ≤ (90 : Int))) = lowerB c
    from lowerB_bool_eq c] at hl
  exact hl

theorem mcLowerSet_exs (s : State) (c : Nat) (h5 : s.locals 5 = some (.int ⟨8, true⟩ c))
    (hc : c < 256) (hlow : lowerB c = true) :
    ExS Gen.prog s mcLowerSet .normal
      { s with locals := s.locals.upd 5 (.int ⟨8, true⟩ (lowerN c)) } := by
  obtain ⟨h65, h90⟩ := lowerB_true_range hc hlow
  have hc128 : c < 128 := by omega
  have hsv : sv c = c := sv_eq c hc128
  have hcast5 : EvE Gen.prog s mcC (.int ⟨32, true⟩ c) := by
    simpa [mcC, hsv] using mcC_ev s c h5 hc
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 65)))
      (.int ⟨32, true⟩ (c - 65)) :=
    EvE.bin hcast5 (EvE.const _) (evalBin_sub_i32_small c 65 (by omega) (by omega) (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨32, true⟩)
        (.bin .sub (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 65)))
        (.const (.int ⟨32, true⟩ 97)))
      (.int ⟨32, true⟩ (c - 65 + 97)) :=
    EvE.bin hsub (EvE.const _)
      (evalBin_add_i32_small (c - 65) 97 (by omega) (by omega) (by omega))
  have hcast8 : EvE Gen.prog s
      (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩)
        (.bin .sub (some ⟨32, true⟩) mcC (.const (.int ⟨32, true⟩ 65)))
        (.const (.int ⟨32, true⟩ 97))))
      (.int ⟨8, true⟩ (c - 65 + 97)) :=
    EvE.cast hadd (cast_i32_i8_narrow (c - 65 + 97) (by omega))
  have hN : c - 65 + 97 = lowerN c := (lowerN_eq hlow).symm
  rw [mcLowerSet]
  exact ExS.set (by simpa [hN] using hcast8)

def mcPIdx : Expr := .index (.var 3) (.var 4) 1
def mcWIdx : Expr := .index (.var 2) (.var 4) 1
def mcWord : Expr := .load (.int ⟨8, true⟩) mcWIdx
def mcPByte : Expr := .load (.int ⟨8, true⟩) mcPIdx
def mcEnd : Expr := .bin .ge (some u64) mcPIdx (.var 1)
def mcCmp : Expr := .bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5)) (.cast ⟨32, true⟩ mcWord)

theorem mcSpringIdx (s : State) (b : Nat) (blk : Block) (po i : Nat)
    (h3 : s.locals 3 = some (.ptr b po)) (h4 : s.locals 4 = some (.int u64 i))
    (hm : s.mem b = some blk) (hi : po + i ≤ blk.length) :
    EvE Gen.prog s mcPIdx (.ptr b (po + i)) := by
  simpa [mcPIdx] using idx_byte_u64 s b po blk i (.var 3) (.var 4)
    (EvE.var h3) hm hi (EvE.var h4)

theorem mcWord_ev (s : State) (wb : Nat) (wblk : Block) (i : Nat)
    (h2 : s.locals 2 = some (.ptr wb 0)) (h4 : s.locals 4 = some (.int u64 i))
    (hmw : s.mem wb = some wblk) (hi : i < wblk.length) :
    EvE Gen.prog s mcWord (.int ⟨8, true⟩ (wblk[i]'hi).toNat) := by
  have hidx : EvE Gen.prog s mcWIdx (.ptr wb i) := by
    simpa [mcWIdx, Nat.zero_add] using idx_byte_u64 s wb 0 wblk i (.var 2) (.var 4)
      (EvE.var h2) hmw (by omega) (EvE.var h4)
  simpa [mcWord, Nat.zero_add] using
    (EvE.load hidx (load_i8_at s.mem wb i wblk hmw hi))

theorem mcPByte_ev (s : State) (b : Nat) (blk : Block) (po i : Nat)
    (h3 : s.locals 3 = some (.ptr b po)) (h4 : s.locals 4 = some (.int u64 i))
    (hmb : s.mem b = some blk) (hi : po + i < blk.length) :
    EvE Gen.prog s mcPByte (.int ⟨8, true⟩ (blk[po + i]'hi).toNat) := by
  have hidx := mcSpringIdx s b blk po i h3 h4 hmb (by omega)
  exact EvE.load hidx (load_i8_at s.mem b (po + i) blk hmb hi)

theorem mcEnd_ev (s : State) (b : Nat) (blk : Block) (po eo i : Nat)
    (h3 : s.locals 3 = some (.ptr b po)) (h4 : s.locals 4 = some (.int u64 i))
    (h1 : s.locals 1 = some (.ptr b eo)) (hm : s.mem b = some blk)
    (hi : po + i ≤ blk.length) :
    EvE Gen.prog s mcEnd (boolVal (decide (eo ≤ po + i))) := by
  have hidx := mcSpringIdx s b blk po i h3 h4 hm hi
  have := EvE.bin (p := Gen.prog) hidx (EvE.var h1) (evalBin_ge_ptr b (po + i) eo)
  simpa [mcEnd] using this

theorem mcCmp_ev (s : State) (c w : Nat)
    (h5 : s.locals 5 = some (.int ⟨8, true⟩ c)) (hc : c < 256)
    (hw : EvE Gen.prog s mcWord (.int ⟨8, true⟩ w)) (hwlt : w < 256) :
    EvE Gen.prog s mcCmp (boolVal (decide (c ≠ w))) := by
  have hcw : EvE Gen.prog s (.cast ⟨32, true⟩ mcWord) (.int ⟨32, true⟩ (sv w)) :=
    EvE.cast hw (cast_i8_i32_full w hwlt)
  have hbin := EvE.bin (p := Gen.prog) (mcC_ev s c h5 hc) hcw
    (evalBin_ne_i32_wide (sv c) (sv w) (sv_lt c hc) (sv_lt w hwlt))
  rw [show decide (sv c ≠ sv w) = decide (c ≠ w) from decide_sv_ne hc hwlt] at hbin
  simpa [mcCmp, mcC] using hbin

def mcRetFalse : Stmt :=
  .ret (some (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))

def mcInc : Stmt :=
  .set 4 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 4)) (.const (.int ⟨64, false⟩ 1))))

def mcInner : Stmt :=
  .seq (.ite mcEnd mcRetFalse .skip)
    (.seq (.set 5 mcPByte)
      (.seq (.ite mcLowerCond mcLowerSet .skip)
        (.seq (.ite mcCmp mcRetFalse .skip) mcInc)))

def mciBody : Stmt := .ite mcWord mcInner .brk

theorem mci_loop_ast : Gen.tobj_match_ci_loop0 = .loop mciBody .skip := rfl

def mcRetTrue : Expr :=
  .cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))

theorem mc_body_eq : Gen.tobj_match_ci.body =
    .seq (.set 3 (.load .ptr (.var 0)))
      (.seq (.set 4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.seq Gen.tobj_match_ci_loop0
          (.seq (.store .ptr (.var 0) (.index (.var 3) (.var 4) 1))
            (.ret (some mcRetTrue))))) := rfl

theorem mcLower_ite_exs (t : State) (c : Nat)
    (h5 : t.locals 5 = some (.int ⟨8, true⟩ c)) (hc : c < 256) :
    ∃ s', ExS Gen.prog t (.ite mcLowerCond mcLowerSet .skip) .normal s' ∧
      s'.locals 5 = some (.int ⟨8, true⟩ (lowerN c)) ∧
      s'.mem = t.mem ∧ s'.ro = t.ro ∧
      (∀ v, v ≠ 5 → s'.locals v = t.locals v) := by
  have hcond := mcLowerCond_ev t c h5 hc
  by_cases hlow : lowerB c = true
  · have ht : truthy (boolVal (lowerB c)) = .ok true := by simp [truthy, boolVal, hlow]
    have hset := mcLowerSet_exs t c h5 hc hlow
    refine ⟨{ t with locals := t.locals.upd 5 (.int ⟨8, true⟩ (lowerN c)) }, ?_, ?_, rfl, rfl, ?_⟩
    · exact ExS.ite (p := Gen.prog) (s := t) hcond (bc := true) ht hset
    · simp [Locals.upd]
    · intro v hv; simp [Locals.upd, hv]
  · have hfalse : lowerB c = false := by
      cases h : lowerB c <;> simp_all
    have ht : truthy (boolVal (lowerB c)) = .ok false := by simp [truthy, boolVal, hfalse]
    have h5' : t.locals 5 = some (.int ⟨8, true⟩ (lowerN c)) := by
      rw [← lowerN_ne hfalse] at h5; exact h5
    refine ⟨t, ?_, h5', rfl, rfl, fun _ _ => rfl⟩
    exact ExS.ite (p := Gen.prog) (s := t) hcond (bc := false) ht
      (ExS.skip (p := Gen.prog) (s := t))

theorem lowerN_lt_256 {c : Nat} (hc : c < 256) : lowerN c < 256 := by
  by_cases h : lowerB c = true
  · rw [lowerN_eq h]
    have := lowerB_true_range hc h; omega
  · have hf : lowerB c = false := by cases h' : lowerB c <;> simp_all
    rw [lowerN_ne hf]; exact hc

end Obj.C.Proofs
