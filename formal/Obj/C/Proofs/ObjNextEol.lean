import Obj.C.Proofs.ObjMaterialNull
import Obj.C.Proofs.ObjSmallHelpers
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_next_eol`

Scalar scan for the next `'\n'` or `'\r'` (the SIMD branches are compiled out
of the translated unit).  Pure model: `nextEolFrom`, the first index at or
after the start whose byte is 10 or 13, or `len`. -/

theorem binInt_ne_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    binInt .ne ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a ≠ b))) := by
  have h1 := i32_toInt_small a ha
  have h2 := i32_toInt_small b hb
  simp only [binInt, intOf, h1, h2, Res.bind_eq, Res.bind_ok, ite_true, pure]
  congr 2
  by_cases hab : a = b
  · simp [hab]
  · have hib : ((a : Int) = ↑b) = False := by simp [Int.ofNat_inj, hab]
    simp [hab, hib]

theorem ne_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .ne (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp only [evalBin]
  rw [if_neg (by simp [isPtr])]
  simpa [Obj.C.evalBinInt] using binInt_ne_i32 a b ha hb

def nEolByte : Expr :=
  .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1))

def nEol10 : Expr := .bin .ne (some ⟨32, true⟩) nEolByte (.const (.int ⟨32, true⟩ 10))
def nEol13 : Expr := .bin .ne (some ⟨32, true⟩) nEolByte (.const (.int ⟨32, true⟩ 13))

def nEolGuard : Expr :=
  .land (.land (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2)) nEol10) nEol13

def nEolBody : Stmt :=
  .ite nEolGuard
    (.set 1 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 1)) (.const (.int ⟨64, false⟩ 1))))) .brk

theorem nEol_loop_ast : Gen.tobj_next_eol_loop0 = .loop nEolBody .skip := rfl

def isEolByte (c : UInt8) : Bool := c.toNat == 10 || c.toNat == 13

def nextEolFrom (b : Block) (i len : Nat) : Nat :=
  if i < len ∧ !isEolByte (b.getD i 0) then nextEolFrom b (i + 1) len else i
termination_by len - i
decreasing_by omega

theorem nextEolFrom_stop {b : Block} {i len : Nat}
    (h : ¬ (i < len ∧ isEolByte (b.getD i 0) = false)) : nextEolFrom b i len = i := by
  rw [nextEolFrom]
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  simp [h]

theorem nextEolFrom_step {b : Block} {i len : Nat}
    (h : i < len ∧ isEolByte (b.getD i 0) = false) :
    nextEolFrom b i len = nextEolFrom b (i + 1) len := by
  rw [nextEolFrom]
  simp only [List.getD_eq_getElem?_getD] at h ⊢
  simp [h]

theorem isEolByte_iff (c : UInt8) : isEolByte c = true ↔ c.toNat = 10 ∨ c.toNat = 13 := by
  simp [isEolByte, Bool.or_eq_true]

theorem isEolByte_eq_false (c : UInt8) (h : c.toNat ≠ 10) (h2 : c.toNat ≠ 13) :
    isEolByte c = false := by
  rw [Bool.eq_false_iff]
  intro ht
  exact (isEolByte_iff c).mp ht |>.elim h h2

/-- **`tobj_next_eol` returns `nextEolFrom`.** -/
theorem tobj_next_eol_refines (m : Mem) (vb : Nat) (blk : Block) (start len : Nat) (ro : Bool)
    (hm : m vb = some blk) (hstart : start ≤ len) (hlen : len ≤ blk.length)
    (hblk64 : blk.length < 18446744073709551616) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_next_eol.params [.ptr vb 0, .int u64 start, .int u64 len], m, ro⟩
      Gen.tobj_next_eol.body (.ret (some (.int u64 (nextEolFrom blk start len)))) s' ∧
      s'.mem = m := by
  let s0 : State := ⟨frameLocals Gen.tobj_next_eol.params [.ptr vb 0, .int u64 start, .int u64 len], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.tobj_next_eol, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u64 start) := by
    simp [s0, frameLocals, Gen.tobj_next_eol, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int u64 len) := by
    simp [s0, frameLocals, Gen.tobj_next_eol, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have ht (b : Bool) : truthy (boolVal b) = .ok b := by cases b <;> rfl
  have hloop : ∀ k i (t : State), t.mem = m →
      t.locals 0 = some (.ptr vb 0) → t.locals 1 = some (.int u64 i) →
      t.locals 2 = some (.int u64 len) → i ≤ len → len - i = k →
      nextEolFrom blk start len = nextEolFrom blk i len →
      ∃ t', ExS Gen.prog t (.loop nEolBody .skip) .normal t' ∧
        t'.locals 1 = some (.int u64 (nextEolFrom blk start len)) ∧ t'.mem = m := by
    intro k
    induction k with
    | zero =>
      intro i t htm t0 t1 t2 hile hk heq
      have hieq : i = len := by omega
      subst hieq
      have hltF : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2))
          (boolVal false) := by
        have := EvE.bin (p := Gen.prog) (EvE.var t1) (EvE.var t2) (u64_lt_val i i)
        simpa using this
      have hL : EvE Gen.prog t
          (.land (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2)) nEol10) (boolVal false) :=
        EvE.land_false (p := Gen.prog) hltF (by rfl)
      have hg : EvE Gen.prog t nEolGuard (boolVal false) :=
        EvE.land_false (p := Gen.prog) hL (by rfl)
      have hstop : nextEolFrom blk i i = i :=
        nextEolFrom_stop (by simp)
      have hbrk : ExS Gen.prog t (.loop nEolBody .skip) .normal t :=
        ExS.loop_brk (by rw [nEolBody]; exact ExS.ite hg (bc := false) (by rfl) ExS.brk)
      exact ⟨t, hbrk, by rw [heq, hstop]; exact t1, htm⟩
    | succ k ih =>
      intro i t htm t0 t1 t2 hile hk heq
      have hilen : i < len := by omega
      have hidx : EvE Gen.prog t (.index (.var 0) (.var 1) 1) (.ptr vb i) := by
        simpa using idx_byte_u64 t vb 0 blk i (.var 0) (.var 1) (EvE.var t0)
          (by rw [htm]; exact hm) (by omega) (EvE.var t1)
      have hgetD : blk.getD i 0 = blk[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hld : EvE Gen.prog t (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1))
          (.int ⟨8, false⟩ (blk.getD i 0).toNat) := by
        have h := load_u8_at t.mem vb i blk (by rw [htm]; exact hm) (by omega)
        rw [hgetD]
        simpa using EvE.load hidx h
      have hcast : EvE Gen.prog t nEolByte (.int ⟨32, true⟩ (blk.getD i 0).toNat) :=
        EvE.cast hld (cast_i8_u32 _ (by have h := UInt8.toNat_lt (blk.getD i 0); omega))
      have hltT : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2))
          (boolVal true) := by
        have := EvE.bin (p := Gen.prog) (EvE.var t1) (EvE.var t2) (u64_lt_val i len)
        simpa [hilen] using this
      by_cases h10 : (blk.getD i 0).toNat = 10
      · have h10' : (blk[i]?.getD 0).toNat = 10 := by
          simpa [List.getD_eq_getElem?_getD] using h10
        have heol : isEolByte (blk.getD i 0) = true := (isEolByte_iff _).mpr (Or.inl h10)
        have hne : EvE Gen.prog t nEol10 (boolVal false) := by
          have := EvE.bin (p := Gen.prog) hcast (EvE.const _)
            (ne_i32 _ 10 (by have h := UInt8.toNat_lt (blk.getD i 0); omega) (by omega))
          simpa [h10', nEol10] using this
        have hL : EvE Gen.prog t
            (.land (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2)) nEol10) (boolVal false) :=
          EvE.land_true (p := Gen.prog) hltT (by rfl) hne (by rfl)
        have hg : EvE Gen.prog t nEolGuard (boolVal false) :=
          EvE.land_false (p := Gen.prog) hL (by rfl)
        have hstop : nextEolFrom blk i len = i :=
          nextEolFrom_stop (by rw [heol]; simp)
        have hbrk : ExS Gen.prog t (.loop nEolBody .skip) .normal t :=
          ExS.loop_brk (by rw [nEolBody]; exact ExS.ite hg (bc := false) (by rfl) ExS.brk)
        exact ⟨t, hbrk, by rw [heq, hstop]; exact t1, htm⟩
      · by_cases h13 : (blk.getD i 0).toNat = 13
        · have h10' : (blk[i]?.getD 0).toNat ≠ 10 := by
            simpa [List.getD_eq_getElem?_getD] using h10
          have h13' : (blk[i]?.getD 0).toNat = 13 := by
            simpa [List.getD_eq_getElem?_getD] using h13
          have heol : isEolByte (blk.getD i 0) = true := (isEolByte_iff _).mpr (Or.inr h13)
          have hne10 : EvE Gen.prog t nEol10 (boolVal true) := by
            have := EvE.bin (p := Gen.prog) hcast (EvE.const _)
              (ne_i32 _ 10 (by have h := UInt8.toNat_lt (blk.getD i 0); omega) (by omega))
            simpa [h10', nEol10] using this
          have hne13 : EvE Gen.prog t nEol13 (boolVal false) := by
            have := EvE.bin (p := Gen.prog) hcast (EvE.const _)
              (ne_i32 _ 13 (by have h := UInt8.toNat_lt (blk.getD i 0); omega) (by omega))
            simpa [h13', nEol13] using this
          have hL : EvE Gen.prog t
              (.land (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2)) nEol10) (boolVal true) :=
            EvE.land_true (p := Gen.prog) hltT (by rfl) hne10 (by rfl)
          have hg : EvE Gen.prog t nEolGuard (boolVal false) :=
            EvE.land_true (p := Gen.prog) hL (by rfl) hne13 (by rfl)
          have hstop : nextEolFrom blk i len = i :=
            nextEolFrom_stop (by rw [heol]; simp)
          have hbrk : ExS Gen.prog t (.loop nEolBody .skip) .normal t :=
            ExS.loop_brk (by rw [nEolBody]; exact ExS.ite hg (bc := false) (by rfl) ExS.brk)
          exact ⟨t, hbrk, by rw [heq, hstop]; exact t1, htm⟩
        · have h10' : (blk[i]?.getD 0).toNat ≠ 10 := by
            simpa [List.getD_eq_getElem?_getD] using h10
          have h13' : (blk[i]?.getD 0).toNat ≠ 13 := by
            simpa [List.getD_eq_getElem?_getD] using h13
          have hne10 : EvE Gen.prog t nEol10 (boolVal true) := by
            have := EvE.bin (p := Gen.prog) hcast (EvE.const _)
              (ne_i32 _ 10 (by have h := UInt8.toNat_lt (blk.getD i 0); omega) (by omega))
            simpa [h10', nEol10] using this
          have hne13 : EvE Gen.prog t nEol13 (boolVal true) := by
            have := EvE.bin (p := Gen.prog) hcast (EvE.const _)
              (ne_i32 _ 13 (by have h := UInt8.toNat_lt (blk.getD i 0); omega) (by omega))
            simpa [h13', nEol13] using this
          have hL : EvE Gen.prog t
              (.land (.bin .lt (some ⟨64, false⟩) (.var 1) (.var 2)) nEol10) (boolVal true) :=
            EvE.land_true (p := Gen.prog) hltT (by rfl) hne10 (by rfl)
          have hg : EvE Gen.prog t nEolGuard (boolVal true) :=
            EvE.land_true (p := Gen.prog) hL (by rfl) hne13 (by rfl)
          have hset : EvE Gen.prog t
              (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
                (.cast ⟨64, false⟩ (.var 1)) (.const (.int ⟨64, false⟩ 1))))
              (.int u64 (i + 1)) :=
            u64_inc_eval t 1 i (by omega) t1
          let t1' : State := { t with locals := t.locals.upd 1 (.int u64 (i + 1)) }
          have hb : ExS Gen.prog t nEolBody .normal t1' := by
            rw [nEolBody]
            exact ExS.ite hg (bc := true) (by rfl) (ExS.set hset)
          have hno : isEolByte (blk.getD i 0) = false := isEolByte_eq_false _ h10 h13
          have hstep : nextEolFrom blk i len = nextEolFrom blk (i + 1) len :=
            nextEolFrom_step (by exact ⟨hilen, hno⟩)
          have heq' : nextEolFrom blk start len = nextEolFrom blk (i + 1) len := heq.trans hstep
          obtain ⟨t', hl, hl1, hmem'⟩ := ih (i + 1) t1' (by simp [t1', htm])
            (by simp [t1', Locals.upd, t0]) (by simp [t1', Locals.upd])
            (by simp [t1', Locals.upd]; omega) (by omega) (by omega) heq'
          exact ⟨t', ExS.loop_next hb (Or.inl rfl) ExS.skip hl, hl1, hmem'⟩
  obtain ⟨t', hl, hl1, hmem'⟩ := hloop (len - start) start s0 rfl l0 l1 l2 hstart rfl rfl
  have hbody : Gen.tobj_next_eol.body = .seq (.loop nEolBody .skip) (.ret (some (.var 1))) := rfl
  rw [hbody]
  exact ⟨t', by simpa [s0] using ExS.seq hl (ExS.ret (EvE.var hl1)), by simpa [s0] using hmem'⟩

end Obj.C.Proofs
