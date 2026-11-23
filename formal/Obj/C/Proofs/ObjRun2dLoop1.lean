import Obj.C.Proofs.ObjRun2dBits
import Obj.C.Proofs.ObjRun2dReflex
namespace Obj.C.Proofs
open Obj.C Obj

/-- The reflex test of one vertex: `o = wind*orient2d(a,b,c)` tested against `-eps`. -/
def reflexFlag (wd ed a0 a1 b0 b1 c0 c1 : Nat) : Bool :=
  !(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1)) || f64IsNaN (F64.negBits ed))
    && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1)) < f64Key (F64.negBits ed))

/-- Count of set flags among `0 … j-1`. -/
def cntN (F : Nat → Bool) (j : Nat) : Nat :=
  (List.range j).foldl (fun a k => a + (if F k then 1 else 0)) 0

theorem cntN_succ (F : Nat → Bool) (j : Nat) :
    cntN F (j+1) = cntN F j + (if F j then 1 else 0) := by
  unfold cntN
  rw [List.range_succ, List.foldl_append]
  simp

theorem cntN_le (F : Nat → Bool) (j : Nat) : cntN F j ≤ j := by
  induction j with
  | zero => simp [cntN]
  | succ k ih => rw [cntN_succ]; split <;> omega

theorem enc_bt (R : Block) (q : Nat) (h : q < R.length) :
    (R.drop q).take 1 = encodeLE 1 (bt R q) := by
  unfold bt
  have hl : ((R.drop q).take 1).length = 1 := by simp; omega
  exact (enc1_dec1 _ hl).symm

theorem bt_lt (R : Block) (q : Nat) (h : q < R.length) : bt R q < 256 := by
  unfold bt
  have hl : ((R.drop q).take 1).length = 1 := by simp; omega
  generalize (R.drop q).take 1 = l at hl ⊢
  match l, hl with
  | [b], _ => simp [decodeLE]; exact b.toNat_lt

theorem bt_upd_len (R : Block) (o v : Nat) (ho : o < R.length) :
    (R.take o ++ encodeLE 1 v ++ R.drop (o + 1)).length = R.length := by
  simp; omega

theorem mod8_eq (x : Nat) : x &&& 7 = x % 8 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 3
  simpa using this


/-- The bit `kk` of byte `ro + kk/8` after `set_reflex`'s byte update for bit `j`.  Bit `j` becomes
    `b`; every other bit is unchanged. -/
theorem bit_after_set (R : Block) (ro j kk : Nat) (b : Bool) (hlen : ro + j / 8 < R.length) :
    (bt (R.take (ro + j / 8) ++ encodeLE 1 (if b then bt R (ro + j / 8) ||| 2 ^ (j &&& 7)
        else bt R (ro + j / 8) &&& (255 - 2 ^ (j &&& 7))) ++ R.drop (ro + j / 8 + 1))
        (ro + kk / 8)).testBit (kk &&& 7)
      = (if kk = j then b else (bt R (ro + kk / 8)).testBit (kk &&& 7)) := by
  have hx := bt_lt R (ro + j / 8) hlen
  have ht : j &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  by_cases hsame : ro + kk / 8 = ro + j / 8
  · rw [hsame]
    have hy : (if b then bt R (ro + j / 8) ||| 2 ^ (j &&& 7)
        else bt R (ro + j / 8) &&& (255 - 2 ^ (j &&& 7))) < 256 := by
      cases b
      · simp only [Bool.false_eq_true, if_false]
        exact Nat.lt_of_le_of_lt Nat.and_le_left hx
      · simp only [if_true]
        have h1 : 2 ^ (j &&& 7) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
        exact Nat.or_lt_two_pow (show bt R (ro + j / 8) < 2 ^ 8 by omega) h1
    rw [bt_upd_same _ _ _ hlen hy]
    by_cases hkj : kk = j
    · subst hkj
      cases b
      · simp only [Bool.false_eq_true, if_false, Nat.testBit_and, mask_testBit (kk &&& 7) ht _ ht]
        simp
      · simp only [if_true, Nat.testBit_or, Nat.testBit_two_pow]
        simp
    · have hmod : kk &&& 7 ≠ j &&& 7 := by
        rw [mod8_eq, mod8_eq]
        omega
      have hi : kk &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      rw [if_neg hkj]
      cases b
      · simp only [Bool.false_eq_true, if_false, Nat.testBit_and, mask_testBit (j &&& 7) ht _ hi]
        simp [hmod]
      · simp only [if_true, Nat.testBit_or, Nat.testBit_two_pow]
        simp [Ne.symm hmod]
  · rw [bt_upd_other _ _ _ _ hlen hsame]
    have hkj : kk ≠ j := by
      intro h; apply hsame; rw [h]
    rw [if_neg hkj]

/-- **`tobj_tess_run2d_loop1`** (reflex init + count).  For `j < n` the iteration sets bit `j` of
    the reflex bitmap to `F j` (the reflex test of vertex `j`) and adds `F j` to the count.  The
    loop leaves the count `cntN F n` and the bits `bit kk = F kk` for `kk < n`. -/
theorem run2d_reflex_loop (m : Mem) (wb pb po nb no vb vo rb ro_ n wd ed : Nat)
    (wblk pblk nblk vblk rblk : Block) (PV QV CX CY : Nat → Nat) (F : Nat → Bool)
    (s : State)
    (hn2 : n < 2147483648) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hwr : wb ≠ rb) (hpr : pb ≠ rb) (hnr : nb ≠ rb) (hvr : vb ≠ rb)
    (hF : ∀ j < n, F j = reflexFlag wd ed (CX (PV j)) (CY (PV j)) (CX j) (CY j)
      (CX (QV j)) (CY (QV j)))
    (hsm : s.mem = m) (hsro : s.ro = false)
    (l0 : s.locals 0 = some (.ptr wb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l6 : s.locals 6 = some (.f64 ed)) (l8 : s.locals 8 = some (.f64 wd))
    (l9 : s.locals 9 = some (.int ⟨32, false⟩ 0)) (l11 : s.locals 11 = some (.int ⟨32, false⟩ 0))
    (hw : m wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr vb vo)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro_)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hvb : vb < 4294967295) (hvo : vo < 4294967296)
    (hrb : rb < 4294967295) (hro : ro_ < 4294967296)
    (hpblk : m pb = some pblk) (hnblk : m nb = some nblk)
    (hvblk : m vb = some vblk) (hrblk : m rb = some rblk)
    (hPV : ∀ j < n, PV j < n) (hQV : ∀ j < n, QV j < n)
    (hvarr : ∀ j < n, (vblk.drop (vo + j * 4)).take 4 = encodeLE 4 (PV j))
    (hvl : vo + 4 * n ≤ vblk.length)
    (hnarr : ∀ j < n, (nblk.drop (no + j * 4)).take 4 = encodeLE 4 (QV j))
    (hnl : no + 4 * n ≤ nblk.length)
    (hpts : ∀ k < n, (pblk.drop (po + 2 * k * 8)).take 16 = encodeLE 8 (CX k) ++ encodeLE 8 (CY k)
      ∧ po + 2 * k * 8 + 16 ≤ pblk.length ∧ CX k < 2 ^ 64 ∧ CY k < 2 ^ 64)
    (hrl : ro_ + n / 2 ^ 3 + 1 ≤ rblk.length) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_run2d_loop1 .normal sf ∧
      sf.locals 9 = some (.int ⟨32, false⟩ (cntN F n)) ∧
      (∃ R, sf.mem rb = some R ∧ R.length = rblk.length ∧
        ∀ kk < n, (bt R (ro_ + kk / 2 ^ 3)).testBit (kk &&& 7) = F kk) ∧
      (∀ b, b ≠ rb → sf.mem b = m b) := by
  rw [loop1_eq]
  subst hsm
  let P : Nat → State → Prop := fun k st => k ≤ n ∧ st.locals 0 = some (.ptr wb 0) ∧
    st.locals 1 = some (.int ⟨32, false⟩ n) ∧ st.locals 6 = some (.f64 ed) ∧
    st.locals 8 = some (.f64 wd) ∧ st.locals 11 = some (.int ⟨32, false⟩ (n - k)) ∧
    st.locals 9 = some (.int ⟨32, false⟩ (cntN F (n - k))) ∧ st.ro = false ∧
    (∃ R, st.mem rb = some R ∧ R.length = rblk.length ∧
      ∀ kk < n, (bt R (ro_ + kk / 2 ^ 3)).testBit (kk &&& 7) =
        (if kk < n - k then F kk else (bt rblk (ro_ + kk / 2 ^ 3)).testBit (kk &&& 7))) ∧
    (∀ b, b ≠ rb → st.mem b = s.mem b)
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl n, l0, l1, l6, l8, ?_, ?_, hsro, ⟨rblk, ?_, rfl, ?_⟩, ?_⟩
    · rw [show n - n = 0 from by omega]; exact l11
    · rw [show n - n = 0 from by omega]
      simp [cntN, l9]
    · rw [hrblk]
    · intro kk hkk
      simp
    · intro b _
      rfl
  have hstep' : ∀ k st, P (k+1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) reflexIterBody .brk)
        .normal sA ∧
      ExS Gen.prog sA (.set 11 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 11)) (.const (.int ⟨32, false⟩ 1))))) .normal sB ∧ P k sB := by
    intro k st hs
    obtain ⟨hk, l0s, l1s, l6s, l8s, l11s, l9s, hros, ⟨R, hRmem, hRlen, hRbits⟩, hother⟩ := hs
    obtain ⟨j, hj⟩ : ∃ j, j = n - (k+1) := ⟨_, rfl⟩
    rw [← hj] at l11s l9s hRbits
    have hjn : j < n := by omega
    have hdivj : j / 2 ^ 3 ≤ n / 2 ^ 3 := Nat.div_le_div_right (show j ≤ n by omega)
    have hRj : ro_ + j / 2 ^ 3 < R.length := by rw [hRlen]; omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) (boolVal true) :=
      EvE.bin (EvE.var l11s) (EvE.var l1s) (by rw [lt_u32]; simp [hjn])
    have hwst : st.mem wb = some wblk := (hother wb hwr).trans hw
    have hpst : st.mem pb = some pblk := (hother pb hpr).trans hpblk
    have hnst : st.mem nb = some nblk := (hother nb hnr).trans hnblk
    have hvst : st.mem vb = some vblk := (hother vb hvr).trans hvblk
    obtain ⟨s', hbody, hmemS, hloc9, hother', hro'⟩ := reflex_iter_refines st.mem wb pb po nb no vb vo rb
      ro_ j (PV j) (QV j) (bt R (ro_ + j / 2 ^ 3)) wd ed (cntN F j) (CX (PV j)) (CY (PV j))
      (CX j) (CY j) (CX (QV j)) (CY (QV j)) wblk pblk nblk vblk R st rfl hros l0s l9s l11s l6s l8s
      hwst hwl hc0 hc8 hc16 hc24 hpb hpo hnb hno hvb hvo hrb hro hpst hnst hvst hRmem
      (by omega) (by have := hPV j hjn; omega) (by have := hQV j hjn; omega)
      (hvarr j hjn) (by omega) (hnarr j hjn) (by omega)
      (hpts (PV j) (hPV j hjn)).2.1 (hpts j hjn).2.1 (hpts (QV j) (hQV j hjn)).2.1
      (hpts (PV j) (hPV j hjn)).1 (hpts j hjn).1 (hpts (QV j) (hQV j hjn)).1
      ⟨(hpts (PV j) (hPV j hjn)).2.2.1, (hpts (PV j) (hPV j hjn)).2.2.2, (hpts j hjn).2.2.1,
        (hpts j hjn).2.2.2, (hpts (QV j) (hQV j hjn)).2.2.1, (hpts (QV j) (hQV j hjn)).2.2.2⟩
      hwd hed (by have := cntN_le F j; omega) (by rw [hRlen]; omega)
      (enc_bt R (ro_ + j / 2 ^ 3) hRj) (bt_lt R (ro_ + j / 2 ^ 3) hRj)
    -- the reflex flag of vertex j, as the Bool `F j`
    generalize hcm : (!(f64IsNaN (F64.mulBits wd (orient2dGen (CX (PV j)) (CY (PV j)) (CX j) (CY j)
        (CX (QV j)) (CY (QV j)))) || f64IsNaN (F64.negBits ed))
        && decide (f64Key (F64.mulBits wd (orient2dGen (CX (PV j)) (CY (PV j)) (CX j) (CY j)
          (CX (QV j)) (CY (QV j)))) < f64Key (F64.negBits ed))) = CMPb at hmemS hloc9
    have hCF : CMPb = F j := by rw [← hcm]; exact (hF j hjn).symm
    rw [hCF] at hmemS hloc9
    have hl11' : s'.locals 11 = some (.int ⟨32, false⟩ j) := by
      rw [hother' 11 (by decide) (by decide) (by decide)]; exact l11s
    have hcnt : EvE Gen.prog s' (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 11)) (.const (.int ⟨32, false⟩ 1)))) (.int ⟨32, false⟩ (j + 1)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var hl11') (cast_u32 j (by omega))) (EvE.const _)
        (add_u32 j 1 (by omega))) (cast_u32 (j + 1) (by omega))
    have hs11 : ExS Gen.prog s' (.set 11 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 11)) (.const (.int ⟨32, false⟩ 1))))) .normal
        { s' with locals := s'.locals.upd 11 (.int ⟨32, false⟩ (j + 1)) } :=
      ExS.set (p := Gen.prog) (i := 11) hcnt
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) reflexIterBody .brk)
        .normal s' :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    refine ⟨s', { s' with locals := s'.locals.upd 11 (.int ⟨32, false⟩ (j + 1)) }, hif, hs11, ?_⟩
    have h0' : s'.locals 0 = some (.ptr wb 0) := by rw [hother' 0 (by decide) (by decide) (by decide)]; exact l0s
    have h1' : s'.locals 1 = some (.int ⟨32, false⟩ n) := by rw [hother' 1 (by decide) (by decide) (by decide)]; exact l1s
    have h6' : s'.locals 6 = some (.f64 ed) := by rw [hother' 6 (by decide) (by decide) (by decide)]; exact l6s
    have h8' : s'.locals 8 = some (.f64 wd) := by rw [hother' 8 (by decide) (by decide) (by decide)]; exact l8s
    have h9' : s'.locals 9 = some (.int ⟨32, false⟩ (cntN F j + (if F j then 1 else 0))) := hloc9
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Locals.upd, h0']
    · simp [Locals.upd, h1']
    · simp [Locals.upd, h6']
    · simp [Locals.upd, h8']
    · simp [Locals.upd, show n - k = j + 1 from by omega]
    · simp [Locals.upd, h9', show n - k = j + 1 from by omega, cntN_succ]
    · exact hro'.trans hros
    · refine ⟨R.take (ro_ + j / 2 ^ 3) ++ encodeLE 1 (if F j then bt R (ro_ + j / 2 ^ 3) ||| 2 ^ (j &&& 7)
          else bt R (ro_ + j / 2 ^ 3) &&& (255 - 2 ^ (j &&& 7))) ++ R.drop (ro_ + j / 2 ^ 3 + 1),
        ?_, ?_, ?_⟩
      · rw [hmemS]; simp [Mem.upd]
      · exact (bt_upd_len R _ _ hRj).trans hRlen
      · intro kk hkk
        rw [bit_after_set R ro_ j kk (F j) hRj]
        by_cases hkj : kk = j
        · rw [if_pos hkj, if_pos (show kk < n - k by omega), hkj]
        · rw [if_neg hkj]
          have IH := hRbits kk hkk
          rw [IH]
          by_cases hlt : kk < j
          · rw [if_pos hlt, if_pos (show kk < n - k by omega)]
          · rw [if_neg hlt, if_neg (show ¬ kk < n - k by omega)]
    · intro b hb
      show s'.mem b = _
      rw [hmemS]
      simp [Mem.upd, hb]
      exact hother b hb
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 11)
      (.var 1)) reflexIterBody .brk) .brk s1 ∧
      (s1.locals 9 = some (.int ⟨32, false⟩ (cntN F n)) ∧
       (∃ R, s1.mem rb = some R ∧ R.length = rblk.length ∧
         ∀ kk < n, (bt R (ro_ + kk / 2 ^ 3)).testBit (kk &&& 7) = F kk) ∧
       (∀ b, b ≠ rb → s1.mem b = s.mem b)) := by
    intro st hs
    obtain ⟨hk, l0s, l1s, l6s, l8s, l11s, l9s, hros, ⟨R, hRm, hRl, hRb⟩, hother⟩ := hs
    rw [show n - 0 = n from by omega] at l11s l9s hRb
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) (boolVal false) :=
      EvE.bin (EvE.var l11s) (EvE.var l1s) (by rw [lt_u32]; simp)
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), l9s, ⟨R, hRm, hRl, ?_⟩, hother⟩
    intro kk hkk
    rw [hRb kk hkk, if_pos hkk]
  exact ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun st => st.locals 9 = some (.int ⟨32, false⟩ (cntN F n)) ∧
      (∃ R, st.mem rb = some R ∧ R.length = rblk.length ∧
        ∀ kk < n, (bt R (ro_ + kk / 2 ^ 3)).testBit (kk &&& 7) = F kk) ∧
      (∀ b, b ≠ rb → st.mem b = s.mem b))
    (n := n) (s := s) hinv0 hstep' hexit


end Obj.C.Proofs
