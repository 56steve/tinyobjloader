import Obj.C.Proofs.ObjNextEol
import Obj.C.Splice
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `nextEolFrom` bounds -/

theorem nextEolFrom_ge {b : Block} {i len : Nat} (h : i ≤ len) :
    i ≤ nextEolFrom b i len := by
  by_cases hs : i < len ∧ isEolByte (b.getD i 0) = false
  · rw [nextEolFrom_step hs]
    have := nextEolFrom_ge (b := b) (i := i + 1) (len := len) (by omega)
    omega
  · rw [nextEolFrom_stop hs]
termination_by len - i
decreasing_by omega

theorem nextEolFrom_le {b : Block} {i len : Nat} (h : i ≤ len) :
    nextEolFrom b i len ≤ len := by
  by_cases hs : i < len ∧ isEolByte (b.getD i 0) = false
  · rw [nextEolFrom_step hs]
    exact nextEolFrom_le (b := b) (i := i + 1) (len := len) (by omega)
  · rw [nextEolFrom_stop hs]
    exact h
termination_by len - i
decreasing_by omega

/-! ### Pure line index -/

/-- CRLF coalescing after a terminator at `e` (the `e >= len` case is handled
    by the caller, matching the C core). -/
def crlfNext (b : Block) (e len : Nat) : Nat :=
  if e < len ∧ b.getD e 0 = 13 ∧ e + 1 < len ∧ b.getD (e + 1) 0 = 10 then e + 1 else e

/-- Pure line index: `(pos, len)` pairs, BOM already skipped by the caller. -/
def lineIndexAux (b : Block) (i len : Nat) : List (Nat × Nat) :=
  if h : i < len then
    let e := nextEolFrom b i len
    (i, e - i) :: (if e ≥ len then [] else lineIndexAux b (crlfNext b e len + 1) len)
  else []
termination_by len - i
decreasing_by
  have hle := nextEolFrom_le (b := b) (i := i) (len := len) (by omega)
  have hlt : nextEolFrom b i len < len := by omega
  have hge := nextEolFrom_ge (b := b) (i := i) (len := len) (by omega)
  have hcr : crlfNext b (nextEolFrom b i len) len + 1 ≥ i + 1 := by
    unfold crlfNext
    split <;> omega
  omega

theorem lineIndexAux_nil {b : Block} {i len : Nat} (h : ¬ i < len) :
    lineIndexAux b i len = [] := by
  rw [lineIndexAux]
  simp [h]

theorem lineIndexAux_cons {b : Block} {i len : Nat} (h : i < len) :
    lineIndexAux b i len =
      (i, nextEolFrom b i len - i) ::
        (if nextEolFrom b i len ≥ len then []
         else lineIndexAux b (crlfNext b (nextEolFrom b i len) len + 1) len) := by
  rw [lineIndexAux]
  simp [h]

theorem lineIndexAux_length_le {b : Block} {i len : Nat} (h : i ≤ len) :
    (lineIndexAux b i len).length ≤ len - i := by
  by_cases hlt : i < len
  · rw [lineIndexAux_cons hlt]
    by_cases hge : nextEolFrom b i len ≥ len
    · simp [hge]
      have := nextEolFrom_ge (b := b) (i := i) (len := len) h
      omega
    · simp only [hge, if_false, List.length_cons]
      have hile := nextEolFrom_le (b := b) (i := i) (len := len) h
      have hlt' : nextEolFrom b i len < len := by omega
      have hle' : crlfNext b (nextEolFrom b i len) len + 1 ≤ len := by
        unfold crlfNext
        split <;> omega
      have ih := lineIndexAux_length_le (b := b)
        (i := crlfNext b (nextEolFrom b i len) len + 1) (len := len) hle'
      have hgei := nextEolFrom_ge (b := b) (i := i) (len := len) h
      have hcr : crlfNext b (nextEolFrom b i len) len ≥ nextEolFrom b i len := by
        unfold crlfNext
        split <;> omega
      omega
  · rw [lineIndexAux_nil hlt]
    simp
termination_by len - i
decreasing_by
  have hle := nextEolFrom_le (b := b) (i := i) (len := len) (by omega)
  have hlt : nextEolFrom b i len < len := by omega
  have hge := nextEolFrom_ge (b := b) (i := i) (len := len) (by omega)
  have hcr : crlfNext b (nextEolFrom b i len) len + 1 ≥ i + 1 := by
    unfold crlfNext
    split <;> omega
  omega


theorem lineIndexAux_entries_ge (b : Block) (len i : Nat) :
    ∀ p l, (p, l) ∈ lineIndexAux b i len → i ≤ p := by
  by_cases hlt : i < len
  · intro p l hm
    rw [lineIndexAux_cons hlt] at hm
    by_cases hge : nextEolFrom b i len ≥ len
    · simp only [hge, if_true, List.mem_singleton, Prod.mk.injEq] at hm
      exact le_of_eq hm.1.symm
    · simp only [hge, if_false, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, -⟩ | hmem
      · exact le_rfl
      · have hxle : i ≤ len := by omega
        have hgei := nextEolFrom_ge (b := b) (i := i) (len := len) hxle
        have hcr : crlfNext b (nextEolFrom b i len) len + 1 ≥ i := by
          unfold crlfNext; split <;> omega
        exact le_trans hcr
          (lineIndexAux_entries_ge b len (crlfNext b (nextEolFrom b i len) len + 1) p l hmem)
  · intro p l hm
    rw [lineIndexAux_nil hlt] at hm
    simp at hm
termination_by len - i
decreasing_by
  have hle := nextEolFrom_le (b := b) (i := i) (len := len) (by omega)
  have hlt' : nextEolFrom b i len < len := by omega
  have hge := nextEolFrom_ge (b := b) (i := i) (len := len) (by omega)
  have hcr : crlfNext b (nextEolFrom b i len) len + 1 ≥ i + 1 := by
    unfold crlfNext; split <;> omega
  omega

theorem lineIndexAux_entries_lt (b : Block) (len i : Nat) :
    ∀ p l, (p, l) ∈ lineIndexAux b i len → p < len := by
  by_cases hlt : i < len
  · intro p l hm
    rw [lineIndexAux_cons hlt] at hm
    by_cases hge : nextEolFrom b i len ≥ len
    · simp only [hge, if_true, List.mem_singleton, Prod.mk.injEq] at hm
      rw [hm.1]; exact hlt
    · simp only [hge, if_false, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, -⟩ | hmem
      · exact hlt
      · exact lineIndexAux_entries_lt b len (crlfNext b (nextEolFrom b i len) len + 1) p l hmem
  · intro p l hm
    rw [lineIndexAux_nil hlt] at hm
    simp at hm
termination_by len - i
decreasing_by
  have hle := nextEolFrom_le (b := b) (i := i) (len := len) (by omega)
  have hlt' : nextEolFrom b i len < len := by omega
  have hge := nextEolFrom_ge (b := b) (i := i) (len := len) (by omega)
  have hcr : crlfNext b (nextEolFrom b i len) len + 1 ≥ i + 1 := by
    unfold crlfNext; split <;> omega
  omega

theorem crlfNext_ge (b : Block) (e len : Nat) : e ≤ crlfNext b e len := by
  unfold crlfNext; split <;> omega

theorem lineIndexAux_next_gt (b : Block) {i len : Nat} (hi : i < len)
    (hne : ¬ nextEolFrom b i len ≥ len) :
    i < crlfNext b (nextEolFrom b i len) len + 1 := by
  have hge := nextEolFrom_ge (b := b) (i := i) (len := len) (by omega)
  have hcr := crlfNext_ge b (nextEolFrom b i len) len
  omega

def SortedPos : List (Nat × Nat) → Prop
  | [] => True
  | [_] => True
  | (p, _) :: q :: rest => p < q.1 ∧ SortedPos (q :: rest)

theorem lineIndexAux_sorted (b : Block) (len i : Nat) :
    SortedPos (lineIndexAux b i len) := by
  by_cases hlt : i < len
  · rw [lineIndexAux_cons hlt]
    by_cases hge : nextEolFrom b i len ≥ len
    · simp [hge, SortedPos]
    · simp only [hge, if_false]
      cases hrest : lineIndexAux b (crlfNext b (nextEolFrom b i len) len + 1) len with
      | nil => simp [SortedPos]
      | cons q t =>
        have hne : crlfNext b (nextEolFrom b i len) len + 1 < len := by
          by_contra hc
          push_neg at hc
          rw [lineIndexAux_nil (by omega)] at hrest
          simp at hrest
        rw [lineIndexAux_cons hne] at hrest
        simp only [List.cons.injEq, Prod.mk.injEq, and_assoc] at hrest
        rcases hrest with ⟨hq1, ht⟩
        refine ⟨?_, ?_⟩
        · have hqval : q.1 = crlfNext b (nextEolFrom b i len) len + 1 := by
            have := congrArg Prod.fst hq1
            simpa using this.symm
          rw [hqval]; exact lineIndexAux_next_gt b hlt hge
        · rw [← hq1, ← ht, ← lineIndexAux_cons hne]
          exact lineIndexAux_sorted b len (crlfNext b (nextEolFrom b i len) len + 1)
  · rw [lineIndexAux_nil hlt]
    simp [SortedPos]
termination_by len - i
decreasing_by
  have hle := nextEolFrom_le (b := b) (i := i) (len := len) (by omega)
  have hlt' : nextEolFrom b i len < len := by omega
  have hge := nextEolFrom_ge (b := b) (i := i) (len := len) (by omega)
  have hcr : crlfNext b (nextEolFrom b i len) len + 1 ≥ i + 1 := by
    unfold crlfNext; split <;> omega
  omega


/-- Write one `tobj_line { pos, len }` at slot `k` (stride 16). -/
def writeLineAt (blk : Block) (k p l : Nat) : Block :=
  splice blk (16 * k) (encodeLE 8 p ++ encodeLE 8 l)

theorem writeLineAt_length (blk : Block) (k p l : Nat)
    (h : 16 * k + 16 ≤ blk.length) : (writeLineAt blk k p l).length = blk.length := by
  unfold writeLineAt
  rw [splice_length _ _ _ (by simp [encodeLE_length]; omega)]

/-- Fold the writes for an entry list starting at slot `k`. -/
def writeLinesAt (blk : Block) : Nat → List (Nat × Nat) → Block
  | _, [] => blk
  | k, (p, l) :: t => writeLinesAt (writeLineAt blk k p l) (k + 1) t

theorem writeLinesAt_length (blk : Block) (k : Nat) (entries : List (Nat × Nat))
    (h : 16 * k + 16 * entries.length ≤ blk.length) :
    (writeLinesAt blk k entries).length = blk.length := by
  induction entries generalizing blk k with
  | nil => simp [writeLinesAt]
  | cons e t ih =>
    obtain ⟨p, l⟩ := e
    simp only [writeLinesAt, List.length_cons]
    simp only [List.length_cons] at h
    have hstep : 16 * k + 16 ≤ blk.length := by omega
    rw [ih (writeLineAt blk k p l) (k + 1) (by
      rw [writeLineAt_length blk k p l hstep]
      omega)]
    exact writeLineAt_length blk k p l hstep


theorem writeLinesAt_append (blk : Block) (k : Nat) (a b : List (Nat × Nat)) :
    writeLinesAt blk k (a ++ b) = writeLinesAt (writeLinesAt blk k a) (k + a.length) b := by
  induction a generalizing blk k with
  | nil => simp [writeLinesAt]
  | cons e t ih =>
    obtain ⟨p, l⟩ := e
    simp only [List.cons_append, writeLinesAt, List.length_cons]
    rw [ih]
    congr 1
    omega


theorem lineIndexAux_length_zero (b : Block) (i len : Nat) :
    (lineIndexAux b i len).length = 0 ↔ ¬ i < len := by
  by_cases h : i < len
  · rw [lineIndexAux_cons h]; simp [h]
  · rw [lineIndexAux_nil h]; simp [h]

theorem lineIndexAux_length_pos (b : Block) {i len : Nat} (h : i < len) :
    0 < (lineIndexAux b i len).length := by
  rw [lineIndexAux_cons h]; simp

theorem lineIndexAux_length_eq_zero_iff (b : Block) (i len : Nat) :
    (lineIndexAux b i len).length = 0 ↔ len ≤ i := by
  rw [lineIndexAux_length_zero]; omega


theorem lineIndexAux_length_cons (b : Block) {i len : Nat} (h : i < len) :
    (lineIndexAux b i len).length =
      1 + (if nextEolFrom b i len ≥ len then 0
           else (lineIndexAux b (crlfNext b (nextEolFrom b i len) len + 1) len).length) := by
  rw [lineIndexAux_cons h]
  by_cases hge : nextEolFrom b i len ≥ len
  · simp [hge]
  · simp [hge]; omega

theorem lineIndexAux_step_decomp (b : Block) {i len : Nat} (h : i < len)
    (hge : ¬ nextEolFrom b i len ≥ len) :
    lineIndexAux b i len =
      (i, nextEolFrom b i len - i) ::
        lineIndexAux b (crlfNext b (nextEolFrom b i len) len + 1) len := by
  rw [lineIndexAux_cons h]; simp [hge]

theorem lineIndexAux_break_decomp (b : Block) {i len : Nat} (h : i < len)
    (hge : nextEolFrom b i len ≥ len) :
    lineIndexAux b i len = [(i, nextEolFrom b i len - i)] := by
  rw [lineIndexAux_cons h]; simp [hge]


/-- Invariant of the allocation-free line-index loop (count half).  `ocap` is
    the output block length; stores preserve it. -/
def LIInv (vb ob len start i n ocap : Nat) (buf out0 out : Block)
    (pref : List (Nat × Nat)) (s : State) : Prop :=
  s.mem vb = some buf ∧ s.mem ob = some out ∧ out.length = ocap ∧
  s.ro = false ∧
  s.locals 0 = some (.ptr vb 0) ∧ s.locals 1 = some (.int ⟨64, false⟩ len) ∧
  s.locals 2 = some (.ptr ob 0) ∧ s.locals 3 = some (.int ⟨64, false⟩ n) ∧
  s.locals 4 = some (.int ⟨64, false⟩ i) ∧
  i ≤ len ∧ n ≤ len ∧
  n = pref.length ∧
  lineIndexAux buf start len = pref ++ lineIndexAux buf i len ∧
  out = writeLinesAt out0 0 pref

theorem LIInv.count_at_exit {vb ob len start i n ocap : Nat} {buf out0 out : Block}
    {pref : List (Nat × Nat)} {s : State} (h : LIInv vb ob len start i n ocap buf out0 out pref s)
    (hge : len ≤ i) : n = (lineIndexAux buf start len).length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hn, heq, -⟩ := h
  have hnil : lineIndexAux buf i len = [] := by
    rw [lineIndexAux_nil]; omega
  rw [heq, hnil, List.append_nil, ← hn]


/-- The 16-byte line write is the two 8-byte stores performed by the C core. -/
theorem writeLineAt_splice2 (blk : Block) (k p l : Nat)
    (h : 16 * k + 16 ≤ blk.length) :
    writeLineAt blk k p l =
      splice (splice blk (16 * k) (encodeLE 8 p)) (16 * k + 8) (encodeLE 8 l) := by
  unfold writeLineAt
  rw [← splice_append blk (16 * k) (encodeLE 8 p) (encodeLE 8 l) (by
    simp [encodeLE_length]; omega)]
  simp [encodeLE_length]


theorem crlfNext_le_succ (b : Block) (e len : Nat) : crlfNext b e len ≤ e + 1 := by
  unfold crlfNext; split <;> omega

theorem crlfNext_lt_len (b : Block) {e len : Nat} (h : e < len) :
    crlfNext b e len < len := by
  unfold crlfNext; split <;> omega

theorem crlfNext_le_len (b : Block) {e len : Nat} (h : e < len) :
    crlfNext b e len ≤ len := le_of_lt (crlfNext_lt_len b h)


end Obj.C.Proofs
