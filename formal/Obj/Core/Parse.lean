import Obj.Core.LineBnd
import Obj.Core.Chain
import Obj.C.Proofs.ObjLineIndexCrlf
import Obj.C.Proofs.ObjSkipBom
/-! The main loop `tobj_core_parse`: the record stream of a whole buffer. -/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-- Next line start after a line ending at `e`. -/
def nextStart (blk : Block) (e len : Nat) : Nat := if len ≤ e then len else crlfNext blk e len + 1

theorem nextStart_gt (blk : Block) (i len : Nat) (h : i < len) :
    i < nextStart blk (nextEolFrom blk i len) len ∧ nextStart blk (nextEolFrom blk i len) len ≤ len := by
  have h1 := nextEolFrom_ge (b := blk) (len := len) (Nat.le_of_lt h)
  have h2 := nextEolFrom_le (b := blk) (len := len) (Nat.le_of_lt h)
  unfold nextStart; split
  · omega
  · have := crlfNext_ge blk (nextEolFrom blk i len) len
    have := crlfNext_lt_len blk (e := nextEolFrom blk i len) (len := len) (by omega)
    omega

/-- Model of the line loop: (all lines ok, final state, records). -/
def parseLoop (blk : Block) (len LV LA LL : Nat) (i : Nat) (σ : CSt) : Bool × CSt × List Rec :=
  if h : i < len then
    let r := lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL
    if r.1 then
      let rest := parseLoop blk len LV LA LL (nextStart blk (nextEolFrom blk i len) len) r.2.1
      (rest.1, rest.2.1, r.2.2 ++ rest.2.2)
    else (false, r.2.1, r.2.2)
  else (true, σ, [])
termination_by len - i
decreasing_by have := nextStart_gt blk i len h; omega

/-! Initialising `st`: a chain of disjoint field writes. -/
def spliceW (B : Block) : List (Nat × Nat × Nat) → Block
  | [] => B
  | (o, k, v) :: ws => spliceW (splice B o (encodeLE k v)) ws

/-- Writes sorted by offset, non-overlapping, in bounds. -/
def WOk (n : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (o, k, v) :: ws => o + k ≤ n ∧ v < 256 ^ k ∧ (∀ w ∈ ws, o + k ≤ w.1) ∧ WOk n ws

theorem spliceW_length (B : Block) : ∀ ws, WOk B.length ws → (spliceW B ws).length = B.length
  | [], _ => rfl
  | (o, k, v) :: ws, ⟨h1, _, _, h4⟩ => by
    have hl : (splice B o (encodeLE k v)).length = B.length := splice_length' _ _ _ _ h1
    simp only [spliceW]
    rw [spliceW_length _ ws (by rw [hl]; exact h4), hl]

theorem spliceW_keep (B : Block) (o' k' v' : Nat) (hc : Cell B o' k' v') :
    ∀ ws, WOk B.length ws → (∀ w ∈ ws, o' + k' ≤ w.1) → Cell (spliceW B ws) o' k' v'
  | [], _, _ => hc
  | (o, k, v) :: ws, ⟨h1, h2, h3, h4⟩, hd => by
    have hl : (splice B o (encodeLE k v)).length = B.length := splice_length' _ _ _ _ h1
    simp only [spliceW]
    exact spliceW_keep _ o' k' v' (cell_splice_other B o 0 _ o' k' v' (by simp; omega) hc
      (Or.inl (hd (o, k, v) (by simp)))) ws (by rw [hl]; exact h4) (fun w hw => hd w (by simp [hw]))

theorem spliceW_cell (B : Block) : ∀ ws, WOk B.length ws → ∀ w ∈ ws, Cell (spliceW B ws) w.1 w.2.1 w.2.2
  | [], _, w, hw => by simp at hw
  | (o, k, v) :: ws, ⟨h1, h2, h3, h4⟩, w, hw => by
    have hl : (splice B o (encodeLE k v)).length = B.length := splice_length' _ _ _ _ h1
    simp only [spliceW]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact spliceW_keep _ _ _ _ (cell_splice_same B o k v h1 h2) ws (by rw [hl]; exact h4) h3
    · exact spliceW_cell _ ws (by rw [hl]; exact h4) w hw

theorem stAt_spliceW (B : Block) (σ : CSt) (h96 : 96 ≤ B.length) (hw : WOk B.length σ.fields) :
    StAt (spliceW B σ.fields) 0 σ := by
  refine ⟨by rw [spliceW_length B _ hw]; omega, fun f hf => ?_⟩
  simpa using spliceW_cell B σ.fields hw f hf

/-- Counter bounds along the parse (`i` = current line start, `n` = records so far). -/
def PB (σ : CSt) (i n : Nat) : Prop :=
  σ.nrec = n ∧ n ≤ 6 * i ∧ σ.line ≤ i ∧ σ.nv ≤ σ.line ∧ σ.nvt ≤ σ.line ∧ σ.nvn ≤ σ.line ∧ σ.nev ≤ σ.line ∧
    σ.ev1 ≤ σ.nev ∧ σ.sg < 2 ^ 32 ∧ σ.err < 2 ^ 32 ∧ σ.cap < 2 ^ 57

theorem pb_bnd (σ : CSt) (i n len : Nat) (h : PB σ i n) (hi : i ≤ len) (hl : len < 2 ^ 56) : Bnd σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨by omega, h11, by omega, by omega, by omega, by omega, by omega, by omega, h9, h10⟩

/-- One line keeps the bounds (the line start advances to `i'`). -/
theorem pb_step (σ σ' : CSt) (i e i' n k : Nat) (h : PB σ i n) (hg : Grow { σ with line := σ.line + 1 } σ')
    (hn : σ'.nrec = n + k) (hk : k ≤ 3 * (e - i) + 3) (hii : i < i') (he : e ≤ i') : PB σ' i' (n + k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g9', g10, g11, g12⟩ := hg
  simp only at g1 g2 g3 g4 g5 g6 g7 g8 g9 g9' g10
  refine ⟨hn, by omega, by omega, by omega, by omega, by omega, by omega, ?_, g11, g12, by omega⟩
  rcases g10 with g | g <;> omega

theorem pb_mono (σ : CSt) (i i' n : Nat) (h : PB σ i n) (hi : i ≤ i') : PB σ i' n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, by omega, by omega, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem parseLoop_stop (blk : Block) (len LV LA LL i : Nat) (σ : CSt) (h : len ≤ i) :
    parseLoop blk len LV LA LL i σ = (true, σ, []) := by rw [parseLoop, dif_neg (by omega)]

theorem parseLoop_step (blk : Block) (len LV LA LL i : Nat) (σ : CSt) (h : i < len) :
    parseLoop blk len LV LA LL i σ =
      if (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).1 then
        ((parseLoop blk len LV LA LL (nextStart blk (nextEolFrom blk i len) len)
            (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).2.1).1,
         (parseLoop blk len LV LA LL (nextStart blk (nextEolFrom blk i len) len)
            (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).2.1).2.1,
         (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).2.2 ++
         (parseLoop blk len LV LA LL (nextStart blk (nextEolFrom blk i len) len)
            (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).2.1).2.2)
      else (false, (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).2.1,
        (lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL).2.2) := by
  rw [parseLoop, dif_pos h]

section
variable (blk : Block) (vb lb lo : Nat) (LB : Block) (LV LA LL len : Nat) (σ0 : CSt) (i0 : Nat) (l5 l6 : Option Val)

def pF : Bool × CSt × List Rec := parseLoop blk len LV LA LL i0 σ0

def PInv (s : State) : Prop := ∃ (i : Nat) (σ : CSt) (okb : Bool) (dn rest : List Rec),
  s.locals 0 = some (.ptr vb 0) ∧ s.locals 1 = some (.int u64 len) ∧ s.locals 8 = some (.int u64 i) ∧
  s.locals 9 = some (.int ⟨8, false⟩ (if okb then 1 else 0)) ∧ s.locals 5 = l5 ∧ s.locals 6 = l6 ∧ s.ro = false ∧ i ≤ len ∧
  Env blk vb 1207 0 lb lo LB LV LA LL s.mem σ dn ∧ σ.out = σ0.out ∧ σ.cap = σ0.cap ∧ PB σ i dn.length ∧
  (okb = true → parseLoop blk len LV LA LL i σ = ((pF blk LV LA LL len σ0 i0).1, (pF blk LV LA LL len σ0 i0).2.1, rest) ∧
      dn ++ rest = (pF blk LV LA LL len σ0 i0).2.2) ∧
  (okb = false → pF blk LV LA LL len σ0 i0 = (false, σ, dn))

def PPost (s : State) : Prop :=
  s.locals 9 = some (.int ⟨8, false⟩ (if (pF blk LV LA LL len σ0 i0).1 then 1 else 0)) ∧ s.locals 5 = l5 ∧
  s.locals 6 = l6 ∧ s.ro = false ∧
  Env blk vb 1207 0 lb lo LB LV LA LL s.mem (pF blk LV LA LL len σ0 i0).2.1 (pF blk LV LA LL len σ0 i0).2.2 ∧
  PB (pF blk LV LA LL len σ0 i0).2.1 len (pF blk LV LA LL len σ0 i0).2.2.length ∧
  (pF blk LV LA LL len σ0 i0).2.1.out = σ0.out ∧ (pF blk LV LA LL len σ0 i0).2.1.cap = σ0.cap

def pMeasure (s : State) : Nat :=
  match s.locals 8, s.locals 9 with
  | some (.int _ i), some (.int _ 1) => len + 1 - i
  | _, _ => 0
end

section
variable (blk : Block) (vb lb lo : Nat) (LB : Block) (LV LA LL len : Nat) (σ0 : CSt) (i0 : Nat) (l5 l6 : Option Val)

set_option maxHeartbeats 32000000 in
theorem parse_step (hd0 : EnvDis vb 1207 0 lb lo σ0) (hl : len < 2 ^ 56) (hlb : len ≤ blk.length)
    (hblk : blk.length < 2 ^ 64) (s : State) (hs : PInv blk vb lb lo LB LV LA LL len σ0 i0 l5 l6 s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_parse_loop0) = .ok (.brk, s')) ∧
        PPost blk vb lb lo LB LV LA LL len σ0 i0 l5 l6 s') ∨
      ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_core_parse_loop0) = .ok (.normal, s')) ∧
        PInv blk vb lb lo LB LV LA LL len σ0 i0 l5 l6 s' ∧ pMeasure len s' < pMeasure len s) := by
  obtain ⟨i, σ, okb, dn, rest, h0, h1, h8, h9, h5, h6, hro, hil, hE, hout, hcap, hpb, hT, hF⟩ := hs
  have hd := envDis_congr vb 1207 0 lb lo σ0 σ hd0 hout
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  cases okb with
  | false =>
    have hFv := hF rfl
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
    · obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
      rw [hs0]
      refine (exec_ite_false' (by omega) ?_).trans ?_
      · mc_simp [h8, h1, h9]
      · mc_simp
    · unfold PPost; rw [hFv]; exact ⟨by simpa using h9, h5, h6, hro, hE, pb_mono σ i len _ hpb hil, hout, hcap⟩
  | true =>
    obtain ⟨hpl, hdn⟩ := hT rfl
    by_cases hi : i < len
    · have hm := hE.1
      have he1 := nextEolFrom_ge (b := blk) (i := i) (len := len) hil
      have he2 := nextEolFrom_le (b := blk) (i := i) (len := len) hil
      generalize hEo : nextEolFrom blk i len = e at he1 he2
      obtain ⟨sne, ⟨Kne, hne⟩, _⟩ := tobj_next_eol_refines s.mem vb blk i len true hm hil hlb hblk
      simp only [params_tobj_next_eol, hEo, Obj.C.Proofs.u64] at hne
      obtain ⟨pa, _, _, _, _, _, _, _, _, _, lline, _⟩ := env_loads blk vb 1207 0 lb lo LB LV LA LL _ σ _ hE hd
      simp only [Nat.zero_add] at pa lline
      obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb 1207 0 lb lo LB LV LA LL _ σ _ hE
      have hb := pb_bnd σ i dn.length len hpb hil hl
      have hpb0 := hpb
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hpb
      have hse := store_int_cell s.mem 1207 72 (σ.line + 1) u64 SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
      simp only [IntTy.bytes] at hse
      have hst1 := stAt_line SB 0 σ hst (σ.line + 1) (by omega)
      simp only [Nat.zero_add] at hst1
      have hE1 := env_st blk vb 1207 0 lb lo LB LV LA LL s.mem σ _ dn hE hd _ hst1 rfl rfl rfl rfl rfl
      have hd1 := envDis_congr vb 1207 0 lb lo σ0 { σ with line := σ.line + 1 } hd0 hout
      have hb1 : Bnd { σ with line := σ.line + 1 } := by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
        exact ⟨b1, b2, by simp; omega, b4, b5, b6, b7, b8, b9, b10⟩
      obtain ⟨K1, s1, hex1, hE2⟩ := line_run blk vb 1207 0 lb lo LB LV LA LL _ _ dn hE1 hd1 hb1 i e
        (by simp; omega) he1 (by omega) (by omega)
      have hm1 := hE2.1
      obtain ⟨scr, ⟨Kc, hcr⟩, _⟩ := tobj_crlf_next_refines s1.mem vb blk e len true hm1 hlb hblk
      simp only [params_tobj_crlf_next, Obj.C.Proofs.u64] at hcr
      obtain ⟨hg, hk⟩ := lineM_grow blk i e { σ with line := σ.line + 1 } LV LA LL he1 (by simpa using p9) (by simpa using p10)
      have hgt := nextStart_gt blk i len hi
      rw [hEo] at hgt
      have hei : e ≤ nextStart blk e len := by
        unfold nextStart; split
        · omega
        · have := crlfNext_ge blk e len; omega
      have hc1 := crlfNext_le_succ blk e len
      have hpl' := hpl
      rw [parseLoop_step blk len LV LA LL i σ hi, hEo] at hpl'
      generalize hR : lineM blk i e { σ with line := σ.line + 1 } LV LA LL = R at hex1 hE2 hg hk hpl'
      have hnr : R.2.1.nrec = dn.length + R.2.2.length := by
        have := hE2.2.2.2.2.2.2.2.2.1; simp at this; omega
      have hpbn := pb_step σ R.2.1 i e (nextStart blk e len) dn.length R.2.2.length hpb0 hg hnr hk hgt.1 hei
      have hout' : R.2.1.out = σ0.out := by rw [hg.2.2.1]; exact hout
      have hcap' : R.2.1.cap = σ0.cap := by rw [hg.2.2.2.1]; exact hcap
      refine ⟨Kne + K1 + Kc + e + 200, ⟨((s.locals.upd 10 (.int u64 e)).upd 9
        (.int ⟨8, false⟩ (if R.1 then 1 else 0))).upd 8 (.int u64 (nextStart blk e len)), s1.mem, false⟩,
        Or.inr ⟨fun f hf => ?_, ?_, ?_⟩⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + Kne + K1 + Kc + e + 200 := ⟨f - (Kne + K1 + Kc + e + 200), by omega⟩
        rw [hs0]
        refine (exec_ite_true' (by omega) ?_).trans ?_
        · mc_simp [h8, h1, h9, hi]
        · mc_simp [h0, h1, h8, hne, pa, lline, hse, hex1, hcr, nextStart]
          split <;> rfl
      · cases hr1 : R.1 with
        | true =>
          simp only [hr1, if_true] at hpl'
          simp only [Prod.mk.injEq] at hpl'
          obtain ⟨q1, q2, q3⟩ := hpl'
          refine ⟨nextStart blk e len, R.2.1, true, dn ++ R.2.2,
            (parseLoop blk len LV LA LL (nextStart blk e len) R.2.1).2.2, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hgt.2, hE2, hout', hcap',
            by simpa using hpbn, fun _ => ⟨by rw [← q1, ← q2], by rw [List.append_assoc, q3]; exact hdn⟩,
            fun h => absurd h (by simp)⟩
          · mc_simp [h0]
          · mc_simp [h1]
          · mc_simp
          · mc_simp
          · mc_simp [h5]
          · mc_simp [h6]
        | false =>
          simp only [hr1, Bool.false_eq_true, if_false, Prod.mk.injEq] at hpl'
          obtain ⟨q1, q2, q3⟩ := hpl'
          refine ⟨nextStart blk e len, R.2.1, false, dn ++ R.2.2, [], ?_, ?_, ?_, ?_, ?_, ?_, rfl, hgt.2, hE2, hout', hcap',
            by simpa using hpbn, fun h => absurd h (by simp), fun _ => ?_⟩
          · mc_simp [h0]
          · mc_simp [h1]
          · mc_simp
          · mc_simp
          · mc_simp [h5]
          · mc_simp [h6]
          · show pF blk LV LA LL len σ0 i0 = _
            have : pF blk LV LA LL len σ0 i0 = ((pF blk LV LA LL len σ0 i0).1, (pF blk LV LA LL len σ0 i0).2.1,
              (pF blk LV LA LL len σ0 i0).2.2) := rfl
            rw [this, ← q1, ← q2, ← hdn, ← q3]
      · cases hr1 : R.1 <;> mc_simp [pMeasure, h8, h9, hr1] <;> omega
    · rw [parseLoop_stop blk len LV LA LL i σ (by omega)] at hpl
      simp only [Prod.mk.injEq] at hpl
      obtain ⟨hF1, hF2, hr⟩ := hpl
      subst hr
      refine ⟨20, s, Or.inl ⟨fun f hf => ?_, ?_⟩⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
        rw [hs0]
        refine (exec_ite_false' (by omega) ?_).trans ?_
        · mc_simp [h8, h1, h9, hi]
        · mc_simp
      · rw [List.append_nil] at hdn
        refine ⟨by rw [h9, ← hF1], h5, h6, hro, by rw [← hF2, ← hdn]; exact hE, ?_⟩
        refine ⟨by rw [← hF2, ← hdn]; exact pb_mono σ i len _ hpb hil, by rw [← hF2]; exact hout, by rw [← hF2]; exact hcap⟩
end

theorem store_ptr_upd (m : Mem) (b o : Nat) (pv : Val) (X : Block) (h : o + 8 ≤ X.length) :
    store (m.upd b X) .ptr (.ptr b o) pv = .ok (m.upd b (splice X o (encodeLE 8 (ptrPack pv)))) := by
  rw [store_ptr_cell _ b o pv X (by simp [Mem.upd]) h, mem_upd_upd]

/-- The parser state right after `tobj_core_parse`'s initialisation. -/
def coreInit (vb lb lo : Nat) (outv : Val) (cap : Nat) : CSt :=
  ⟨.ptr vb 0, .ptr lb lo, outv, (if outv = .null then 0 else cap), 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- First line start (UTF-8 BOM skipped). -/
def bomSkip (blk : Block) (len : Nat) : Nat :=
  skipBomVal len (blk.getD 0 0).toNat (blk.getD 1 0).toNat (blk.getD 2 0).toNat

/-- **Model of `tobj_core_parse`**: (result code, records, `*nrec`, `*err_line`). -/
def parseM (blk : Block) (len LV LA LL : Nat) (vb lb lo : Nat) (outv : Val) (cap : Nat) :
    Nat × List Rec × Nat × Nat :=
  let r := parseLoop blk len LV LA LL (bomSkip blk len) (coreInit vb lb lo outv cap)
  (if r.1 then 0 else r.2.1.err, r.2.2, r.2.1.nrec, if r.1 then 0 else r.2.1.line)

theorem wok_fields (σ : CSt) (n : Nat) (hn : 96 ≤ n) (h0 : ptrPack σ.buf < 2 ^ 64) (h1 : ptrPack σ.lim < 2 ^ 64) (h2 : ptrPack σ.out < 2 ^ 64) (h3 : σ.cap < 2 ^ 64) (h4 : σ.nrec < 2 ^ 64) (h5 : σ.nv < 2 ^ 64) (h6 : σ.nvt < 2 ^ 64) (h7 : σ.nvn < 2 ^ 64) (h8 : σ.nev < 2 ^ 64) (h9 : σ.line < 2 ^ 64) (h10 : σ.ev1 < 2 ^ 64) (h11 : σ.sg < 2 ^ 32) (h12 : σ.err < 2 ^ 32) : WOk n σ.fields := by
  simp only [CSt.fields, WOk]
  exact ⟨by omega, by simpa using h0, by simp, by omega, by simpa using h1, by simp, by omega, by simpa using h2, by simp, by omega, by simpa using h3, by simp, by omega, by simpa using h4, by simp, by omega, by simpa using h5, by simp, by omega, by simpa using h6, by simp, by omega, by simpa using h7, by simp, by omega, by simpa using h8, by simp, by omega, by simpa using h9, by simp, by omega, by simpa using h10, by simp, by omega, by simpa using h11, by simp, by omega, by simpa using h12, by simp, trivial⟩

end Obj.Core
