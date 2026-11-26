import Obj.Core.Prog
/-!
# Verified core: byte classes and cursor scanners

`tobj_core_sp`, `tobj_core_dg`, `tobj_core_skip`, `tobj_core_tokend`,
`tobj_core_rtrim` refine pure models over the input block.
-/
namespace Obj.Core
open Obj.C

/-- Byte `i` of a block (0 past the end). -/
def bAt (blk : Block) (i : Nat) : Nat := (blk.getD i 0).toNat
theorem bAt_lt (blk : Block) (i : Nat) : bAt blk i < 256 := by
  unfold bAt; exact (blk.getD i 0).toNat_lt

def isSp (c : Nat) : Bool := c == 32 || c == 9
def isDg (c : Nat) : Bool := decide (48 ≤ c) && decide (c ≤ 57)

/-- `tobj_core_skip` model: first non-blank at or after `p` (or `e`). -/
def skipM (blk : Block) (p e : Nat) : Nat := upTo (fun x => isSp (bAt blk x)) p e
/-- `tobj_core_tokend` model: first blank at or after `p` (or `e`). -/
def tokendM (blk : Block) (p e : Nat) : Nat := upTo (fun x => !isSp (bAt blk x)) p e
/-- `tobj_core_rtrim` model: strip trailing blanks of `[p, e)`. -/
def rtrimM (blk : Block) (p e : Nat) : Nat := downTo (fun x => isSp (bAt blk x)) e p

/-- `(uint8_t)` of a signed-char value is the raw byte. -/
theorem i8_to_u8 (c : Nat) (hc : c < 256) :
    (⟨8, false⟩ : IntTy).wrap ((⟨8, true⟩ : IntTy).toInt c) = c := by
  simp only [IntTy.wrap, IntTy.toInt, IntTy.modulus]
  split <;> omega

def lowerB (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c


theorem load_b8 (sg : Bool) (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk) (h : o < blk.length) :
    load m (.int ⟨8, sg⟩) (.ptr b o) = .ok (.int ⟨8, sg⟩ (bAt blk o)) := by
  have hd : blk.drop o = blk[o] :: blk.drop (o + 1) := List.drop_eq_getElem_cons h
  have hrb : readBytes m b o 1 = .ok [blk[o]] := by
    simp only [readBytes, hm]
    rw [if_pos (by omega), hd]
    rfl
  have : Ty.size (.int ⟨8, sg⟩) = 1 := by cases sg <;> rfl
  have hb : bAt blk o = (blk[o]'h).toNat := by
    simp [bAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [load, this, hrb, hb]
  simp [decodeLE]

theorem load_u8 (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk) (h : o < blk.length) :
    load m (.int ⟨8, false⟩) (.ptr b o) = .ok (.int ⟨8, false⟩ (bAt blk o)) :=
  load_b8 false m b o blk hm h
theorem load_i8 (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk) (h : o < blk.length) :
    load m (.int ⟨8, true⟩) (.ptr b o) = .ok (.int ⟨8, true⟩ (bAt blk o)) :=
  load_b8 true m b o blk hm h

theorem sp_run (c : Nat) (hc : c < 256) (m : Mem) (ro : Bool) (n : Nat) (hn : 10 ≤ n) :
    execStmt Gen.prog n ⟨frameLocals [0] [.int ⟨8, false⟩ c], m, ro⟩ Gen.tobj_core_sp.body
      = .ok (.ret (some (.int ⟨8, false⟩ (if isSp c then 1 else 0))),
              ⟨frameLocals [0] [.int ⟨8, false⟩ c], m, ro⟩) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  mc_simp [Gen.tobj_core_sp, Nat.mod_eq_of_lt (show c < 4294967296 by omega),
    show ¬ 2147483648 ≤ c by omega, isSp]
  by_cases h1 : c = 32 <;> by_cases h2 : c = 9 <;> simp_all <;> split <;> simp_all <;> omega

theorem dg_run (c : Nat) (hc : c < 256) (m : Mem) (ro : Bool) (n : Nat) (hn : 10 ≤ n) :
    execStmt Gen.prog n ⟨frameLocals [0] [.int ⟨8, false⟩ c], m, ro⟩ Gen.tobj_core_dg.body
      = .ok (.ret (some (.int ⟨8, false⟩ (if isDg c then 1 else 0))),
              ⟨frameLocals [0] [.int ⟨8, false⟩ c], m, ro⟩) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  mc_simp [Gen.tobj_core_dg, Nat.mod_eq_of_lt (show c < 4294967296 by omega),
    show ¬ 2147483648 ≤ c by omega, isDg]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (simp_all; done) | omega

theorem lower_run (c : Nat) (hc : c < 256) (m : Mem) (ro : Bool) (n : Nat) (hn : 12 ≤ n) :
    execStmt Gen.prog n ⟨frameLocals [0] [.int ⟨8, false⟩ c], m, ro⟩ Gen.tobj_core_lower.body
      = .ok (.ret (some (.int ⟨8, false⟩ (lowerB c))),
              ⟨frameLocals [0] [.int ⟨8, false⟩ c], m, ro⟩) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 12 := ⟨n - 12, by omega⟩
  mc_simp [Gen.tobj_core_lower, lowerB]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (simp_all; done) | omega | (simp_all; omega)

/-- Facts every scanner loop keeps about its frame. -/
def ScanP (vb e : Nat) (m : Mem) (s : State) : Prop :=
  s.locals 0 = some (.ptr vb 0) ∧ s.locals 2 = some (.int u64 e) ∧ s.mem = m

theorem scanP_upd1 (vb e : Nat) (m : Mem) (x : Nat) (s : State) (h : ScanP vb e m s) :
    ScanP vb e m { s with locals := s.locals.upd 1 (.int u64 x) } := by
  obtain ⟨h0, h2, h3⟩ := h; exact ⟨by simp [-Obj.C.frameLocals_apply, mc, h0], by simp [-Obj.C.frameLocals_apply, mc, h2], h3⟩

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk)

include hm in
theorem skip_body (e : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) :
    ∀ x s f, x ≤ e → ScanP vb e m s → s.locals 1 = some (.int u64 x) → 15 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_skip_loop0) =
      if x < e ∧ isSp (bAt blk x) = true then
        .ok (.normal, { s with locals := s.locals.upd 1 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro p s f hpe ⟨h0, h2, hmem⟩ h1 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 15 := ⟨f - 15, by omega⟩
  have hc := bAt_lt blk p
  mc_simp [loopBody, Gen.tobj_core_skip_loop0, h0, h1, h2, hmem, hm, load_u8 m vb _ blk hm, sp_run _ hc]
  by_cases hlt : p < e
  · have hp1 : (p + 1) % 18446744073709551616 = p + 1 := Nat.mod_eq_of_lt (by omega)
    have hpl : p ≤ blk.length := by omega
    by_cases hs : isSp (bAt blk p) <;> mc_simp [hlt, hs, hp1, hpl]
  · simp [hlt]

include hm in
theorem tokend_body (e : Nat) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) :
    ∀ x s f, x ≤ e → ScanP vb e m s → s.locals 1 = some (.int u64 x) → 15 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_tokend_loop0) =
      if x < e ∧ (!isSp (bAt blk x)) = true then
        .ok (.normal, { s with locals := s.locals.upd 1 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro p s f hpe ⟨h0, h2, hmem⟩ h1 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 15 := ⟨f - 15, by omega⟩
  have hc := bAt_lt blk p
  mc_simp [loopBody, Gen.tobj_core_tokend_loop0, h0, h1, h2, hmem, hm, load_u8 m vb _ blk hm,
    sp_run _ hc]
  by_cases hlt : p < e
  · have hp1 : (p + 1) % 18446744073709551616 = p + 1 := Nat.mod_eq_of_lt (by omega)
    have hpl : p ≤ blk.length := by omega
    by_cases hs : isSp (bAt blk p) <;> mc_simp [hlt, hs, hp1, hpl]
  · simp [hlt]

theorem frame3 (vb p e : Nat) (i : Nat) :
    frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e] i =
      if i = 0 then some (.ptr vb 0) else if i = 1 then some (.int u64 p)
      else if i = 2 then some (.int u64 e) else none := by
  simp [-Obj.C.frameLocals_apply, mc]

include hm in
/-- **`tobj_core_skip` refines `skipM`.** -/
theorem skip_run (p e : Nat) (ro : Bool) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) (hpe : p ≤ e) :
    ∀ n, (e - p) + 30 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩
        Gen.tobj_core_skip.body =
      .ok (.ret (some (.int u64 (skipM blk p e))),
        ⟨(frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e]).upd 1
          (.int u64 (skipM blk p e)), m, ro⟩) := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have hl := loop_up (p := Gen.prog) (body := loopBody Gen.tobj_core_skip_loop0) (i := 1)
    (fun x => isSp (bAt blk x)) e 15 (ScanP vb e m) (skip_body blk m vb hm e he he64)
    (fun x s h => scanP_upd1 vb e m x s h) p
    ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩ hpe
    ⟨by simp [-Obj.C.frameLocals_apply, mc], by simp [-Obj.C.frameLocals_apply, mc], rfl⟩ (by simp [-Obj.C.frameLocals_apply, mc]) (n + 1 + 1) (by omega)
  show execStmt Gen.prog (n + 1 + 1 + 1) _ (.seq Gen.tobj_core_skip_loop0 (.ret (some (.var 1)))) = _
  rw [ex_seq]
  erw [hl]
  simp [-Obj.C.frameLocals_apply, mc, skipM]

include hm in
/-- **`tobj_core_tokend` refines `tokendM`.** -/
theorem tokend_run (p e : Nat) (ro : Bool) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) (hpe : p ≤ e) :
    ∀ n, (e - p) + 30 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩
        Gen.tobj_core_tokend.body =
      .ok (.ret (some (.int u64 (tokendM blk p e))),
        ⟨(frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e]).upd 1
          (.int u64 (tokendM blk p e)), m, ro⟩) := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have hl := loop_up (p := Gen.prog) (body := loopBody Gen.tobj_core_tokend_loop0) (i := 1)
    (fun x => !isSp (bAt blk x)) e 15 (ScanP vb e m) (tokend_body blk m vb hm e he he64)
    (fun x s h => scanP_upd1 vb e m x s h) p
    ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩ hpe
    ⟨by simp [-Obj.C.frameLocals_apply, mc], by simp [-Obj.C.frameLocals_apply, mc], rfl⟩ (by simp [-Obj.C.frameLocals_apply, mc]) (n + 1 + 1) (by omega)
  show execStmt Gen.prog (n + 1 + 1 + 1) _ (.seq Gen.tobj_core_tokend_loop0 (.ret (some (.var 1)))) = _
  rw [ex_seq]
  erw [hl]
  simp [-Obj.C.frameLocals_apply, mc, tokendM]


/-- `tobj_core_rtrim` frame: block, lower bound, memory. -/
def RtrimP (vb p : Nat) (m : Mem) (s : State) : Prop :=
  s.locals 0 = some (.ptr vb 0) ∧ s.locals 1 = some (.int u64 p) ∧ s.mem = m

include hm in
theorem rtrim_body (p E : Nat) (hE : E ≤ blk.length) (hE64 : E < 2 ^ 64) :
    ∀ x s f, p ≤ x → x ≤ E → RtrimP vb p m s → s.locals 2 = some (.int u64 x) → 15 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_rtrim_loop0) =
      if p < x ∧ isSp (bAt blk (x - 1)) = true then
        .ok (.normal, { s with locals := s.locals.upd 2 (.int u64 (x - 1)) })
      else .ok (.brk, s) := by
  intro x s f hpx hxE ⟨h0, h1, hmem⟩ h2 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 15 := ⟨f - 15, by omega⟩
  have hc := bAt_lt blk (x - 1)
  by_cases hlt : p < x
  · have h1x : 1 ≤ x := by omega
    have hx1 : x - 1 < blk.length := by omega
    mc_simp [loopBody, Gen.tobj_core_rtrim_loop0, h0, h1, h2, hmem, hm, load_u8 m vb _ blk hm hx1,
      sp_run _ hc, hlt, h1x]
    by_cases hs : isSp (bAt blk (x - 1)) <;> mc_simp [hs]
  · mc_simp [loopBody, Gen.tobj_core_rtrim_loop0, h0, h1, h2, hmem, hm, hlt]

include hm in
/-- **`tobj_core_rtrim` refines `rtrimM`.** -/
theorem rtrim_run (p e : Nat) (ro : Bool) (he : e ≤ blk.length) (he64 : e < 2 ^ 64) (hpe : p ≤ e) :
    ∀ n, (e - p) + 30 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩
        Gen.tobj_core_rtrim.body =
      .ok (.ret (some (.int u64 (rtrimM blk p e))),
        ⟨(frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e]).upd 2
          (.int u64 (rtrimM blk p e)), m, ro⟩) := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have hb := rtrim_body blk m vb hm p e he he64
  have hl := loop_down (p := Gen.prog) (body := loopBody Gen.tobj_core_rtrim_loop0) (i := 2)
    (fun x => isSp (bAt blk x)) p e 15 (RtrimP vb p m) (rtrim_body blk m vb hm p e he he64)
    (fun x s ⟨h0, h1, h3⟩ => ⟨by simp [-Obj.C.frameLocals_apply, mc, h0], by simp [-Obj.C.frameLocals_apply, mc, h1], h3⟩) e
    ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 p, .int u64 e], m, ro⟩ hpe (Nat.le_refl e)
    ⟨by simp [-Obj.C.frameLocals_apply, mc], by simp [-Obj.C.frameLocals_apply, mc], rfl⟩ (by simp [-Obj.C.frameLocals_apply, mc]) (n + 1 + 1) (by omega)
  show execStmt Gen.prog (n + 1 + 1 + 1) _ (.seq Gen.tobj_core_rtrim_loop0 (.ret (some (.var 2)))) = _
  rw [ex_seq]
  erw [hl]
  simp [-Obj.C.frameLocals_apply, mc, rtrimM]
end

/-! ### `tobj_core_kw`, `tobj_core_match_ci` (literal block `L` at `.ptr 4096 o`) -/

/-- Every byte of the literal block is ASCII. -/
def AsciiBlk (L : Block) : Prop := ∀ j, bAt L j < 128

set_option maxRecDepth 100000 in
theorem literals_ascii : AsciiBlk Gen.literals := by
  intro j
  unfold bAt
  by_cases h : j < Gen.literals.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    simp only [Option.getD_some]
    have : ∀ k (hk : k < Gen.literals.length), (Gen.literals[k]'hk).toNat < 128 := by decide
    exact this j h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    decide

/-- `tobj_core_kw` model. -/
def kwM (blk L : Block) (p e o wn : Nat) : Bool :=
  (e - p == wn) && (upTo (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn == wn)

/-- `tobj_core_match_ci` model (`p + wn` on a match, else 0). -/
def matchCiM (blk L : Block) (p e o wn : Nat) : Nat :=
  if upTo (fun i => decide (p + i < e) && (lowerB (bAt blk (p + i)) == bAt L (o + i))) 0 wn = wn
  then p + wn else 0

@[mc] theorem lit_cast_u8 (L : Block) (hA : AsciiBlk L) (j : Nat) :
    evalCast ⟨8, false⟩ (.int ⟨8, true⟩ (bAt L j)) = .ok (.int ⟨8, false⟩ (bAt L j)) :=
  cast_s_to_any 8 8 false _ (by have := hA j; simpa using this) (bAt_lt L j)

def KwP (vb p e o wn : Nat) (m : Mem) (s : State) : Prop :=
  s.locals 0 = some (.ptr vb 0) ∧ s.locals 1 = some (.int u64 p) ∧ s.locals 2 = some (.int u64 e) ∧
  s.locals 3 = some (.ptr 4096 o) ∧ s.locals 4 = some (.int u64 wn) ∧ s.mem = m

theorem kwP_upd5 (vb p e o wn : Nat) (m : Mem) (x : Nat) (s : State) (h : KwP vb p e o wn m s) :
    KwP vb p e o wn m { s with locals := s.locals.upd 5 (.int u64 x) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨by simp [-Obj.C.frameLocals_apply, mc, h0], by simp [-Obj.C.frameLocals_apply, mc, h1], by simp [-Obj.C.frameLocals_apply, mc, h2], by simp [-Obj.C.frameLocals_apply, mc, h3], by simp [-Obj.C.frameLocals_apply, mc, h4], h5⟩

section
variable (blk L : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk) (hL : m 4096 = some L)
  (hA : AsciiBlk L)

include hm hL hA in
theorem kw_body (p e o wn : Nat) (hpe : p + wn = e) (he : e ≤ blk.length) (he64 : e < 2 ^ 64)
    (ho : o + wn ≤ L.length) :
    ∀ x s f, x ≤ wn → KwP vb p e o wn m s → s.locals 5 = some (.int u64 x) → 15 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_kw_loop0) =
      if x < wn ∧ (bAt blk (p + x) == bAt L (o + x)) = true then
        .ok (.normal, { s with locals := s.locals.upd 5 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro x s f hx ⟨h0, h1, h2, h3, h4, hmem⟩ h5 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 15 := ⟨f - 15, by omega⟩
  have hc := bAt_lt blk (p + x)
  have hcl := bAt_lt L (o + x)
  have hca := hA (o + x)
  by_cases hlt : x < wn
  · have hpx : (p + x) % 18446744073709551616 = p + x := Nat.mod_eq_of_lt (by omega)
    mc_simp [loopBody, Gen.tobj_core_kw_loop0, h0, h1, h2, h3, h4, h5, hmem, hm, hL, hlt, hpx,
      load_u8 m vb (p + x) blk hm (by omega), load_i8 m 4096 (o + x) L hL (by omega), lit_cast_u8 L hA]
  · mc_simp [loopBody, Gen.tobj_core_kw_loop0, h0, h1, h2, h3, h4, h5, hmem, hlt]

include hm hL hA in
/-- **`tobj_core_kw` refines `kwM`.** -/
theorem kw_run (p e o wn : Nat) (ro : Bool) (hpe : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 64)
    (ho : o + wn ≤ L.length) (hwn : wn < 2 ^ 32) :
    ∃ l, ∀ n, wn + 40 ≤ n →
      execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 p, .int u64 e, .ptr 4096 o, .int u64 wn], m, ro⟩
        Gen.tobj_core_kw.body =
      .ok (.ret (some (.int ⟨8, false⟩ (if kwM blk L p e o wn then 1 else 0))), ⟨l, m, ro⟩) := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 p, .int u64 e, .ptr 4096 o, .int u64 wn], m, ro⟩
  by_cases hne : e - p = wn
  · let s1 : State := { s0 with locals := s0.locals.upd 5 (.int u64 0) }
    have hl := loop_up (p := Gen.prog) (body := loopBody Gen.tobj_core_kw_loop0) (i := 5)
      (fun i => bAt blk (p + i) == bAt L (o + i)) wn 15 (KwP vb p e o wn m)
      (kw_body blk L m vb hm hL hA p e o wn (by omega) he he64 ho)
      (fun x s h => kwP_upd5 vb p e o wn m x s h) 0 s1 (Nat.zero_le _)
      ⟨by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc],
        by simp [-Obj.C.frameLocals_apply, s1, s0, mc], rfl⟩ (by simp [-Obj.C.frameLocals_apply, s1, mc])
    refine ⟨(s1.locals.upd 5 (.int u64 (upTo (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn))), ?_⟩
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have hl' := hl (n + 7) (by omega)
    rw [show Stmt.loop (loopBody Gen.tobj_core_kw_loop0) Stmt.skip = Gen.tobj_core_kw_loop0 from rfl] at hl'
    have hup := upTo_le (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn (Nat.zero_le _)
    show execStmt Gen.prog (n + 10) s0 (.seq _ (.seq (.set 5 _) (.seq Gen.tobj_core_kw_loop0 _))) = _
    simp only [s1, s0] at hl'
    have hnlt : ¬ e < p := by omega
    mc_simp [s0, s1, hne, hnlt, hpe, hl', kwM]
    split <;> rfl
  · refine ⟨s0.locals, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    mc_simp [Gen.tobj_core_kw, s0, kwM, hne, hpe]

include hm hL hA in
theorem mci_body (p e o wn : Nat) (hp : p ≤ e) (he : e ≤ blk.length) (hew : e + wn < 2 ^ 64)
    (ho : o + wn ≤ L.length) :
    ∀ x s f, x ≤ wn → KwP vb p e o wn m s → s.locals 5 = some (.int u64 x) → 20 ≤ f →
    execStmt Gen.prog f s (loopBody Gen.tobj_core_match_ci_loop0) =
      if x < wn ∧ (decide (p + x < e) && (lowerB (bAt blk (p + x)) == bAt L (o + x))) = true then
        .ok (.normal, { s with locals := s.locals.upd 5 (.int u64 (x + 1)) })
      else .ok (.brk, s) := by
  intro x s f hx ⟨h0, h1, h2, h3, h4, hmem⟩ h5 hf
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 20 := ⟨f - 20, by omega⟩
  have hc := bAt_lt blk (p + x)
  have hcl := bAt_lt L (o + x)
  have hlw : lowerB (bAt blk (p + x)) < 256 := by unfold lowerB; split <;> omega
  by_cases hlt : x < wn
  · by_cases hpe : p + x < e
    · mc_simp [loopBody, Gen.tobj_core_match_ci_loop0, h0, h1, h2, h3, h4, h5, hmem, hm, hL, hlt, hpe,
        load_u8 m vb (p + x) blk hm (by omega), load_i8 m 4096 (o + x) L hL (by omega), lit_cast_u8 L hA,
        lower_run _ hc]
    · mc_simp [loopBody, Gen.tobj_core_match_ci_loop0, h0, h1, h2, h3, h4, h5, hmem, hm, hL, hlt, hpe]
  · mc_simp [loopBody, Gen.tobj_core_match_ci_loop0, h0, h1, h2, h3, h4, h5, hmem, hlt]

include hm hL hA in
/-- **`tobj_core_match_ci` refines `matchCiM`.** -/
theorem match_ci_run (p e o wn : Nat) (ro : Bool) (hpe : p ≤ e) (he : e ≤ blk.length)
    (hew : e + wn < 2 ^ 64) (ho : o + wn ≤ L.length) :
    ∃ l, ∀ n, wn + 40 ≤ n →
      execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 p, .int u64 e, .ptr 4096 o, .int u64 wn], m, ro⟩
        Gen.tobj_core_match_ci.body =
      .ok (.ret (some (.int u64 (matchCiM blk L p e o wn))), ⟨l, m, ro⟩) := by
  let s0 : State :=
    ⟨frameLocals [0, 1, 2, 3, 4] [.ptr vb 0, .int u64 p, .int u64 e, .ptr 4096 o, .int u64 wn], m, ro⟩
  let c := fun i => decide (p + i < e) && (lowerB (bAt blk (p + i)) == bAt L (o + i))
  let s1 : State := { s0 with locals := s0.locals.upd 5 (.int u64 0) }
  have hl := loop_up (p := Gen.prog) (body := loopBody Gen.tobj_core_match_ci_loop0) (i := 5)
    c wn 20 (KwP vb p e o wn m)
    (mci_body blk L m vb hm hL hA p e o wn hpe he hew ho)
    (fun x s h => kwP_upd5 vb p e o wn m x s h) 0 s1 (Nat.zero_le _)
    ⟨by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc], by simp [-Obj.C.frameLocals_apply, s1, s0, mc],
      by simp [-Obj.C.frameLocals_apply, s1, s0, mc], rfl⟩ (by simp [-Obj.C.frameLocals_apply, s1, mc])
  refine ⟨(s1.locals.upd 5 (.int u64 (upTo c 0 wn))), ?_⟩
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
  have hl' := hl (n + 8) (by omega)
  rw [show Stmt.loop (loopBody Gen.tobj_core_match_ci_loop0) Stmt.skip = Gen.tobj_core_match_ci_loop0
    from rfl] at hl'
  simp only [s1, s0] at hl'
  show execStmt Gen.prog (n + 10) s0 (.seq (.set 5 _) (.seq Gen.tobj_core_match_ci_loop0 _)) = _
  mc_simp [s0, s1, hl', matchCiM]
  split <;> rfl
end

end Obj.Core
