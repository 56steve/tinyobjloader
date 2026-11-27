import Obj.C.Proofs.ObjNextEol
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_slice_eq`

`(p,len)` equals the NUL-terminated literal `lit` iff every byte is equal and
non-NUL up to `len` and `lit[len] == 0`.  Bytes are read as signed `char`, so
the model works on the wrapped i32 values; equality/zero of those is equivalent
to equality/zero of the underlying bytes. -/

def sv (v : Nat) : Nat := if v < 128 then v else v + 4294967040

theorem sv_eq_zero (v : Nat) (hv : v < 256) : (sv v = 0) ↔ v = 0 := by
  unfold sv; split <;> omega

theorem sv_inj {v w : Nat} (hv : v < 256) (hw : w < 256) : (sv v = sv w) ↔ v = w := by
  unfold sv; split <;> split <;> omega

theorem sv_lt (v : Nat) (hv : v < 256) : sv v < 4294967296 := by
  unfold sv; split <;> omega

theorem decide_sv_zero (v : Nat) (hv : v < 256) : decide (sv v = 0) = decide (v = 0) := by
  congr 1; exact propext (sv_eq_zero v hv)

theorem decide_sv_ne {v w : Nat} (hv : v < 256) (hw : w < 256) :
    decide (sv v ≠ sv w) = decide (v ≠ w) := by
  congr 1; exact propext (not_congr (sv_inj hv hw))

theorem cast_i8_i32_lo (v : Nat) (h : v < 128) :
    evalCast ⟨32, true⟩ (.int ⟨8, true⟩ v) = .ok (.int ⟨32, true⟩ v) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  omega

theorem cast_i8_i32_hi (v : Nat) (h128 : 128 ≤ v) (hv : v < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, true⟩ v) = .ok (.int ⟨32, true⟩ (v + 4294967040)) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  omega

theorem sv_eq (v : Nat) (h : v < 128) : sv v = v := by unfold sv; simp [h]
theorem sv_hi (v : Nat) (h : ¬ v < 128) : sv v = v + 4294967040 := by unfold sv; simp [h]

theorem cast_i8_i32_full (v : Nat) (hv : v < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, true⟩ v) = .ok (.int ⟨32, true⟩ (sv v)) := by
  by_cases h : v < 128
  · rw [sv_eq v h]; exact cast_i8_i32_lo v h
  · rw [sv_hi v h]; exact cast_i8_i32_hi v (by omega) hv

theorem toInt_i32_inj {a b : Nat} (ha : a < 4294967296) (hb : b < 4294967296)
    (h : IntTy.toInt ⟨32, true⟩ a = IntTy.toInt ⟨32, true⟩ b) : a = b := by
  unfold IntTy.toInt at h
  simp only [IntTy.modulus] at h
  split at h <;> split at h <;> omega

theorem binInt_eq_i32_wide (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    binInt .eq ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a = b))) := by
  simp only [binInt, intOf]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : IntTy.toInt ⟨32, true⟩ a ≠ IntTy.toInt ⟨32, true⟩ b := by
      intro hc; exact hab (toInt_i32_inj ha hb hc)
    simp [hab, hne]

theorem binInt_ne_i32_wide (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    binInt .ne ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp only [binInt, intOf]
  by_cases hab : a = b
  · subst hab; simp
  · have hne : IntTy.toInt ⟨32, true⟩ a ≠ IntTy.toInt ⟨32, true⟩ b := by
      intro hc; exact hab (toInt_i32_inj ha hb hc)
    simp [hab, hne]

theorem evalBin_eq_i32_wide (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .eq (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a = b))) := by
  simp only [evalBin]; rw [if_neg (by simp [isPtr])]; simpa [Obj.C.evalBinInt] using binInt_eq_i32_wide a b ha hb

theorem evalBin_ne_i32_wide (a b : Nat) (ha : a < 4294967296) (hb : b < 4294967296) :
    evalBin .ne (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp only [evalBin]; rw [if_neg (by simp [isPtr])]; simpa [Obj.C.evalBinInt] using binInt_ne_i32_wide a b ha hb

theorem lor_boolA {p : Prog} {s : State} {a b : Expr} {ba bb : Bool}
    (ha : EvE p s a (boolVal ba)) (hb : EvE p s b (boolVal bb)) :
    EvE p s (.lor a b) (boolVal (ba || bb)) := by
  cases ba with
  | true => simpa using EvE.lor_true (p := p) ha (by rfl)
  | false =>
      have hbb : truthy (boolVal bb) = .ok bb := by cases bb <;> rfl
      simpa using EvE.lor_false (p := p) ha (by rfl) hb hbb

theorem cond_u8_bool (s : State) (c : Expr) (b : Bool)
    (hc : EvE Gen.prog s c (boolVal b)) :
    EvE Gen.prog s (.cond c (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0)))
      (.int ⟨8, false⟩ (if b then 1 else 0)) := by
  cases b
  · exact EvE.cond (p := Gen.prog) (s := s) hc (bc := false) (by rfl) (EvE.const _)
  · exact EvE.cond (p := Gen.prog) (s := s) hc (bc := true) (by rfl) (EvE.const _)

def stopAt (p lit : Block) (i : Nat) : Bool :=
  decide ((lit.getD i 0).toNat = 0) || decide ((p.getD i 0).toNat ≠ (lit.getD i 0).toNat)

def sliceEqFrom (p lit : Block) (i len : Nat) : Bool :=
  if i < len then (if stopAt p lit i then false else sliceEqFrom p lit (i + 1) len)
  else decide ((lit.getD i 0).toNat = 0)
termination_by len - i
decreasing_by omega

theorem sliceEqFrom_stop {p lit : Block} {i len : Nat} (h : ¬ i < len) :
    sliceEqFrom p lit i len = decide ((lit.getD i 0).toNat = 0) := by
  rw [sliceEqFrom]; simp [h]

theorem sliceEqFrom_ret {p lit : Block} {i len : Nat} (hi : i < len)
    (hs : stopAt p lit i = true) : sliceEqFrom p lit i len = false := by
  rw [sliceEqFrom]; simp [hi, hs]

theorem sliceEqFrom_cont {p lit : Block} {i len : Nat} (hi : i < len)
    (hs : stopAt p lit i = false) :
    sliceEqFrom p lit i len = sliceEqFrom p lit (i + 1) len := by
  rw [sliceEqFrom]; simp [hi, hs]

def slByteP : Expr := .cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.index (.var 0) (.var 3) 1))
def slByteL : Expr := .cast ⟨32, true⟩ (.load (.int ⟨8, true⟩) (.index (.var 2) (.var 3) 1))

def slEqZero : Expr := .bin .eq (some ⟨32, true⟩) slByteL (.const (.int ⟨32, true⟩ 0))
def slNe : Expr := .bin .ne (some ⟨32, true⟩) slByteP slByteL
def slStop : Expr := .lor slEqZero slNe

def slBody : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1))
    (.ite slStop (.ret (some (.cond (.const (.int ⟨32, true⟩ 0))
      (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))) .skip)
    .brk

def slStep : Stmt :=
  .set 3 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
    (.cast ⟨64, false⟩ (.var 3)) (.const (.int ⟨64, false⟩ 1))))

theorem sl_loop_ast : Gen.tobj_slice_eq_loop0 = .loop slBody slStep := rfl

def slRetExpr : Expr :=
  .cond (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩
      (.load (.int ⟨8, true⟩) (.index (.var 2) (.var 1) 1)))
    (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))

theorem sl_body_eq : Gen.tobj_slice_eq.body = .seq
    (.seq (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_slice_eq_loop0)
    (.ret (some slRetExpr)) := rfl

/-- **`tobj_slice_eq` refines `sliceEqFrom`.** -/
theorem tobj_slice_eq_refines (m : Mem) (pb lb : Nat) (pblk lblk : Block) (len : Nat)
    (hp : m pb = some pblk) (hl : m lb = some lblk)
    (hlenP : len ≤ pblk.length) (hlenL : len < lblk.length)
    (hP64 : pblk.length < 18446744073709551616) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_slice_eq.params [.ptr pb 0, .int u64 len, .ptr lb 0], m, false⟩
      Gen.tobj_slice_eq.body
      (.ret (some (.int ⟨8, false⟩ (if sliceEqFrom pblk lblk 0 len then 1 else 0)))) s' := by
  let s0 : State := ⟨frameLocals Gen.tobj_slice_eq.params [.ptr pb 0, .int u64 len, .ptr lb 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr pb 0) := by
    simp [s0, frameLocals, Gen.tobj_slice_eq, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u64 len) := by
    simp [s0, frameLocals, Gen.tobj_slice_eq, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr lb 0) := by
    simp [s0, frameLocals, Gen.tobj_slice_eq, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hiter : ∀ (t : State) (i : Nat), t.mem = m →
      t.locals 0 = some (.ptr pb 0) → t.locals 2 = some (.ptr lb 0) →
      t.locals 3 = some (.int u64 i) → t.locals 1 = some (.int u64 len) → i < len →
      (ExS Gen.prog t slBody .normal t ∧ stopAt pblk lblk i = false)
      ∨ (∃ t', ExS Gen.prog t slBody (.ret (some (.int ⟨8, false⟩ 0))) t'
        ∧ stopAt pblk lblk i = true) := by
    intro t i htm t0 t2 t3 t1 hilen
    have hidxP : EvE Gen.prog t (.index (.var 0) (.var 3) 1) (.ptr pb i) := by
      simpa using idx_byte_u64 t pb 0 pblk i (.var 0) (.var 3) (EvE.var t0)
        (by rw [htm]; exact hp) (by omega) (EvE.var t3)
    have hidxL : EvE Gen.prog t (.index (.var 2) (.var 3) 1) (.ptr lb i) := by
      simpa using idx_byte_u64 t lb 0 lblk i (.var 2) (.var 3) (EvE.var t2)
        (by rw [htm]; exact hl) (by omega) (EvE.var t3)
    have hpvlt : (pblk[i]'(by omega)).toNat < 256 := UInt8.toNat_lt _
    have hlvlt : (lblk[i]'(by omega)).toNat < 256 := UInt8.toNat_lt _
    have hldP : EvE Gen.prog t (.load (.int ⟨8, true⟩) (.index (.var 0) (.var 3) 1))
        (.int ⟨8, true⟩ (pblk[i]'(by omega)).toNat) :=
      EvE.load hidxP (load_i8_at t.mem pb i pblk (by rw [htm]; exact hp) (by omega))
    have hldL : EvE Gen.prog t (.load (.int ⟨8, true⟩) (.index (.var 2) (.var 3) 1))
        (.int ⟨8, true⟩ (lblk[i]'(by omega)).toNat) :=
      EvE.load hidxL (load_i8_at t.mem lb i lblk (by rw [htm]; exact hl) (by omega))
    have hcP : EvE Gen.prog t slByteP (.int ⟨32, true⟩ (sv (pblk[i]'(by omega)).toNat)) :=
      EvE.cast hldP (cast_i8_i32_full _ hpvlt)
    have hcL : EvE Gen.prog t slByteL (.int ⟨32, true⟩ (sv (lblk[i]'(by omega)).toNat)) :=
      EvE.cast hldL (cast_i8_i32_full _ hlvlt)
    have hltE : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (boolVal true) := by
      have := EvE.bin (p := Gen.prog) (EvE.var t3) (EvE.var t1) (u64_lt_val i len)
      simpa [hilen] using this
    have hEqZero : EvE Gen.prog t slEqZero (boolVal (decide ((lblk.getD i 0).toNat = 0))) := by
      have := EvE.bin (p := Gen.prog) hcL (EvE.const _)
        (evalBin_eq_i32_wide (sv (lblk[i]'(by omega)).toNat) 0 (sv_lt _ hlvlt) (by omega))
      have hget : lblk.getD i 0 = lblk[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hget]
      simpa [slEqZero, decide_sv_zero _ hlvlt] using this
    have hNe : EvE Gen.prog t slNe (boolVal (decide ((pblk.getD i 0).toNat ≠ (lblk.getD i 0).toNat))) := by
      have := EvE.bin (p := Gen.prog) hcP hcL
        (evalBin_ne_i32_wide (sv (pblk[i]'(by omega)).toNat)
          (sv (lblk[i]'(by omega)).toNat) (sv_lt _ hpvlt) (sv_lt _ hlvlt))
      have hgp : pblk.getD i 0 = pblk[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hgl : lblk.getD i 0 = lblk[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hgp, hgl]
      simpa [slNe, decide_sv_ne hpvlt hlvlt] using this
    have hStop : EvE Gen.prog t slStop (boolVal (stopAt pblk lblk i)) := by
      rw [slStop]
      simpa [stopAt] using lor_boolA hEqZero hNe
    by_cases hs : stopAt pblk lblk i = true
    · have hinner : ExS Gen.prog t (.ite slStop
          (.ret (some (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1))
            (.const (.int ⟨8, false⟩ 0))))) .skip) (.ret (some (.int ⟨8, false⟩ 0))) t :=
        ExS.ite (p := Gen.prog) (s := t) hStop (bc := true) (by simp [truthy, boolVal, hs])
          (ExS.ret (EvE.cond (EvE.const _) (bc := false) (by rfl) (EvE.const _)))
      have hbody : ExS Gen.prog t slBody (.ret (some (.int ⟨8, false⟩ 0))) t := by
        rw [slBody]
        exact ExS.ite (p := Gen.prog) (s := t) hltE (bc := true) (by rfl) hinner
      exact Or.inr ⟨t, hbody, hs⟩
    · have hsf : stopAt pblk lblk i = false := by
        cases h : stopAt pblk lblk i <;> simp_all
      have hinner : ExS Gen.prog t (.ite slStop
          (.ret (some (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1))
            (.const (.int ⟨8, false⟩ 0))))) .skip) .normal t :=
        ExS.ite (p := Gen.prog) (s := t) hStop (bc := false) (by simp [truthy, boolVal, hsf])
          (ExS.skip (p := Gen.prog) (s := t))
      have hbody : ExS Gen.prog t slBody .normal t := by
        rw [slBody]
        exact ExS.ite (p := Gen.prog) (s := t) hltE (bc := true) (by rfl) hinner
      exact Or.inl ⟨hbody, hsf⟩
  have hloop : ∀ k i (t : State), t.mem = m →
      t.locals 0 = some (.ptr pb 0) → t.locals 2 = some (.ptr lb 0) →
      t.locals 3 = some (.int u64 i) → t.locals 1 = some (.int u64 len) →
      i ≤ len → len - i = k →
      sliceEqFrom pblk lblk 0 len = sliceEqFrom pblk lblk i len →
      (∃ t', ExS Gen.prog t (.loop slBody slStep) .normal t' ∧
          t'.mem = m ∧ t'.locals 0 = some (.ptr pb 0) ∧
          t'.locals 2 = some (.ptr lb 0) ∧ t'.locals 3 = some (.int u64 len) ∧
          t'.locals 1 = some (.int u64 len) ∧
          sliceEqFrom pblk lblk 0 len = decide ((lblk.getD len 0).toNat = 0))
      ∨ (∃ t', ExS Gen.prog t (.loop slBody slStep) (.ret (some (.int ⟨8, false⟩ 0))) t' ∧
          sliceEqFrom pblk lblk 0 len = false) := by
    intro k
    induction k with
    | zero =>
      intro i t htm t0 t2 t3 t1 hile hk heq
      have hieq : i = len := by omega
      have hltF : EvE Gen.prog t (.bin .lt (some ⟨64, false⟩) (.var 3) (.var 1)) (boolVal false) := by
        have := EvE.bin (p := Gen.prog) (EvE.var t3) (EvE.var t1) (u64_lt_val i len)
        simpa [hieq] using this
      have hb : ExS Gen.prog t slBody .brk t := by
        rw [slBody]
        exact ExS.ite (p := Gen.prog) (s := t) hltF (bc := false) (by rfl) ExS.brk
      have hstop : sliceEqFrom pblk lblk len len = decide ((lblk.getD len 0).toNat = 0) :=
        sliceEqFrom_stop (p := pblk) (lit := lblk) (i := len) (by omega)
      refine Or.inl ⟨t, ExS.loop_brk hb, htm, t0, t2, ?_, t1, ?_⟩
      · rw [hieq] at t3; exact t3
      · rw [heq, hieq]; exact hstop
    | succ k ih =>
      intro i t htm t0 t2 t3 t1 hile hk heq
      have hilen : i < len := by omega
      rcases hiter t i htm t0 t2 t3 t1 hilen with ⟨hbody, hsf⟩ | ⟨t', hbody, hsf⟩
      · let t'' : State := { t with locals := t.locals.upd 3 (.int u64 (i + 1)) }
        have hstep : ExS Gen.prog t slStep .normal t'' :=
          ExS.set (u64_inc_eval t 3 i (by omega) t3)
        have hcont : sliceEqFrom pblk lblk i len = sliceEqFrom pblk lblk (i + 1) len :=
          sliceEqFrom_cont hilen hsf
        have heq' : sliceEqFrom pblk lblk 0 len = sliceEqFrom pblk lblk (i + 1) len :=
          heq.trans hcont
        rcases ih (i + 1) t'' (by simp [t'', htm])
          (by simp [t'', Locals.upd, t0]) (by simp [t'', Locals.upd, t2])
          (by simp [t'', Locals.upd]) (by simp [t'', Locals.upd, t1])
          (by omega) (by omega) heq' with
          ⟨s', hloopN, hmem, h0', h2', h3', h1', hval⟩ | ⟨s', hloopR, hval⟩
        · refine Or.inl ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hloopN,
            hmem, h0', h2', h3', h1', hval⟩
        · exact Or.inr ⟨s', ExS.loop_next hbody (Or.inl rfl) hstep hloopR, hval⟩
      · have hfalse : sliceEqFrom pblk lblk i len = false := sliceEqFrom_ret hilen hsf
        refine Or.inr ⟨t', ExS.loop_ret hbody, ?_⟩
        rw [heq]; exact hfalse
  -- entry: local 3 := 0, then loop, then the final return
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.int u64 0) }
  have hset0 : ExS Gen.prog s0 (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      .normal s1 :=
    ExS.set (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))
  rcases hloop (len - 0) 0 s1 rfl
    (by simp [s1, Locals.upd, l0]) (by simp [s1, Locals.upd, l2])
    (by simp [s1, Locals.upd]) (by simp [s1, Locals.upd, l1]) (by omega) (by omega) rfl with
    ⟨t', hloopN, htm, ht0, ht2, ht3, ht1, hval⟩ | ⟨t', hloopR, hval⟩
  · -- normal: run the final return from t'
    have hidxL : EvE Gen.prog t' (.index (.var 2) (.var 1) 1) (.ptr lb len) := by
      simpa using idx_byte_u64 t' lb 0 lblk len (.var 2) (.var 1) (EvE.var ht2)
        (by rw [htm]; exact hl) (by omega) (EvE.var ht1)
    have hlvlt : (lblk[len]'(by omega)).toNat < 256 := UInt8.toNat_lt _
    have hldL : EvE Gen.prog t' (.load (.int ⟨8, true⟩) (.index (.var 2) (.var 1) 1))
        (.int ⟨8, true⟩ (lblk[len]'(by omega)).toNat) :=
      EvE.load hidxL (load_i8_at t'.mem lb len lblk (by rw [htm]; exact hl) (by omega))
    have hcast : EvE Gen.prog t' (.cast ⟨32, true⟩
        (.load (.int ⟨8, true⟩) (.index (.var 2) (.var 1) 1)))
        (.int ⟨32, true⟩ (sv (lblk[len]'(by omega)).toNat)) :=
      EvE.cast hldL (cast_i8_i32_full _ hlvlt)
    have heqE : EvE Gen.prog t' (.bin .eq (some ⟨32, true⟩) (.cast ⟨32, true⟩
        (.load (.int ⟨8, true⟩) (.index (.var 2) (.var 1) 1)))
        (.const (.int ⟨32, true⟩ 0))) (boolVal (decide ((lblk[len]'(by omega)).toNat = 0))) := by
      have := EvE.bin (p := Gen.prog) hcast (EvE.const _)
        (evalBin_eq_i32_wide (sv (lblk[len]'(by omega)).toNat) 0 (sv_lt _ hlvlt) (by omega))
      simpa [slEqZero, decide_sv_zero _ hlvlt] using this
    have hcond : EvE Gen.prog t' slRetExpr
        (.int ⟨8, false⟩ (if sliceEqFrom pblk lblk 0 len then 1 else 0)) := by
      have hgetL : lblk.getD len 0 = lblk[len]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hd : decide ((lblk.getD len 0).toNat = 0)
          = decide ((lblk[len]'(by omega)).toNat = 0) := by rw [hgetL]
      rw [slRetExpr, hval, hd]
      exact cond_u8_bool t' _ (decide ((lblk[len]'(by omega)).toNat = 0)) heqE
    have hseq1 : ExS Gen.prog s0 (.seq (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
        (.loop slBody slStep)) .normal t' :=
      ExS.seq hset0 (by simpa [sl_loop_ast] using hloopN)
    refine ⟨t', ?_⟩
    rw [sl_body_eq]
    -- output of the final statement at t'
    exact ExS.seq hseq1 (ExS.ret hcond)
  · -- stopped: the loop returns `false`; the final return is skipped
    have hres : (if sliceEqFrom pblk lblk 0 len then (1 : Nat) else 0) = 0 := by
      simp [hval]
    refine ⟨t', ?_⟩
    rw [sl_body_eq]
    have hinner : ExS Gen.prog s0
        (.seq (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_slice_eq_loop0)
        (.ret (some (.int ⟨8, false⟩ 0))) t' :=
      ExS.seq hset0 (by simpa [sl_loop_ast] using hloopR)
    have hseq1 : ExS Gen.prog s0 (.seq (.seq (.set 3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_slice_eq_loop0) (.ret (some slRetExpr))) (.ret (some (.int ⟨8, false⟩ 0))) t' :=
      ExS.seq_ret hinner
    simpa [hres] using hseq1

end Obj.C.Proofs
