import Obj.Core.LineBridge
/-!
# CR-aware line splitting

`splitLinesCR` treats both LF (10) and CR (13) as separators.  A CRLF therefore
contributes an extra empty line between its CR and LF; this is harmless for the
OBJ topology fold because empty lines tokenize to `[]`, which `fbParseTokens`
ignores.  The exact C line-index correspondence is stated after filtering empty
token lists.
-/
namespace Obj
open Obj.C
open Obj.Core

/-- Byte predicate: CR or LF. -/
def isEolCR (c : Nat) : Bool := c == 10 || c == 13

/-- CR/LF splitting, with CR treated as an independent separator. -/
def splitLinesCR (bs : RawBytes) : List RawBytes :=
  (splitBy isEolCR bs).map stripCR

@[simp] theorem splitLinesCR_nil : splitLinesCR [] = [[]] := rfl

example : splitLinesCR [97, 10, 98, 10] = [[97], [98], []] := by decide
example : splitLinesCR [97, 13, 10, 98, 10] = [[97], [], [98], []] := by decide
example : splitLinesCR [97, 13, 98, 10] = [[97], [98], []] := by decide
example : splitLinesCR [97, 13, 13, 10, 98] = [[97], [], [], [98]] := by decide

theorem splitLinesCR_noEOL (l : RawBytes)
    (h : ∀ c ∈ l, c ≠ 10 ∧ c ≠ 13) : splitLinesCR l = [l] := by
  have hmem : ∀ c ∈ l, isEolCR c = false := by
    intro c hc
    have hc' := h c hc
    simp [isEolCR, hc'.1, hc'.2]
  have hlast : l.getLast? ≠ some 13 := by
    intro hlast
    exact (h 13 (List.mem_of_getLast? hlast)).2 rfl
  have hsplit : splitBy isEolCR l = [l] := by
    simpa [splitBy] using splitBy_nosep isEolCR l [] [] hmem
  simpa [splitLinesCR, stripCR, hlast] using congrArg (List.map stripCR) hsplit

theorem splitLinesCR_at_eol (blk : Obj.C.Block) (i e len : Nat)
    (hi : i ≤ e) (he : e < len) (hlen : len ≤ blk.length)
    (heol : bAt blk e = 10 ∨ bAt blk e = 13)
    (hno : ∀ k, i ≤ k → k < e → bAt blk k ≠ 10 ∧ bAt blk k ≠ 13) :
    splitLinesCR (bytesOf blk i len) =
      bytesOf blk i e :: splitLinesCR (bytesOf blk (e + 1) len) := by
  have hmem : ∀ c ∈ bytesOf blk i e, isEolCR c = false := by
    intro c hc
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
    have hklt : k < (bytesOf blk i e).length := by
      by_contra hnot
      have hge : (bytesOf blk i e).length ≤ k := by omega
      have hnone := List.getElem?_eq_none (l := bytesOf blk i e) (i := k) hge
      rw [hnone] at hk
      cases hk
    have hklt' : i + k < e := by
      have hle := bytesOf_length blk i e
      omega
    have hb := bytesOf_get blk i e k hklt'
    have hval : bAt blk (i + k) = c := by simpa using (hk.symm.trans hb).symm
    have hne := hno (i + k) (by omega) hklt'
    simp [isEolCR, ← hval, hne.1, hne.2]
  have hfirst : bytesOf blk i len = bytesOf blk i e ++ bAt blk e :: bytesOf blk (e + 1) len := by
    rw [← bytesOf_split blk i e len hi (by omega)]
    rw [bytesOf_cons blk e len he]
  have hsep : isEolCR (bAt blk e) = true := by
    rcases heol with h | h <;> simp [isEolCR, h]
  have hsp := splitBy_append_sep isEolCR (bytesOf blk i e)
    (bytesOf blk (e + 1) len) (bAt blk e) hmem hsep
  have hlast : (bytesOf blk i e).getLast? ≠ some 13 := by
    intro hlast
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_getLast? hlast)
    have hklt : k < (bytesOf blk i e).length := by
      by_contra hnot
      have hge : (bytesOf blk i e).length ≤ k := by omega
      have hnone := List.getElem?_eq_none (l := bytesOf blk i e) (i := k) hge
      rw [hnone] at hk
      cases hk
    have hklt' : i + k < e := by
      have hle := bytesOf_length blk i e
      omega
    have hb := bytesOf_get blk i e k hklt'
    have h13 : bAt blk (i + k) = 13 := by
      have hval : bAt blk (i + k) = 13 := by
        have := Option.some.inj (by simpa using hk.symm.trans hb)
        simpa using this.symm
      exact hval
    exact (hno (i + k) (by omega) hklt').2 h13
  rw [splitLinesCR, hfirst]
  rw [hsp]
  simp [splitLinesCR, stripCR, hlast]

theorem splitLinesCR_at_crlf (blk : Obj.C.Block) (i e len : Nat)
    (hi : i ≤ e) (he2 : e + 1 < len) (hlen : len ≤ blk.length)
    (hcr : bAt blk e = 13) (hlf : bAt blk (e + 1) = 10)
    (hno : ∀ k, i ≤ k → k < e → bAt blk k ≠ 10 ∧ bAt blk k ≠ 13) :
    splitLinesCR (bytesOf blk i len) =
      bytesOf blk i e :: [] :: splitLinesCR (bytesOf blk (e + 2) len) := by
  have h1 := splitLinesCR_at_eol blk i e len hi (by omega) hlen (Or.inr hcr) hno
  have h2 := splitLinesCR_at_eol blk (e + 1) (e + 1) len (by omega) (by omega) hlen
    (Or.inl (by simpa using hlf))
    (by intro k hk1 hk2; omega)
  rw [h1]
  have hsuf : bytesOf blk (e + 1) len = bytesOf blk (e + 1) (e + 1) ++
      10 :: bytesOf blk (e + 2) len := by
    rw [bytesOf_cons blk (e + 1) len (by omega)]
    rw [hlf]
    simp [bytesOf]
  have h2' : splitLinesCR (bytesOf blk (e + 1) len) =
      [] :: splitLinesCR (bytesOf blk (e + 2) len) := by
    simpa [bytesOf] using h2
  rw [h2']

end Obj

namespace Obj.Core
open Obj.C.Proofs

@[simp] theorem tokens_nil_cr : tokens ([] : RawBytes) = [] := by
  simp [tokens, splitBy]

theorem lineIndex_sub_lt_one {i e len : Nat} (hie : i ≤ e) (helt : e < len) :
    len - (e + 1) < len - i := by omega

theorem lineIndex_sub_lt_two {i e len : Nat} (hie : i ≤ e) (helt : e < len) :
    len - (e + 2) < len - i := by omega

/-- The C line index, consumed as a fold over token lines, agrees with the
    CR/LF splitter.  Empty lines produced between the two bytes of CRLF are
    harmless because `f` ignores the empty token list. -/
theorem lineIndexAux_fold_cr {α : Type} (blk : Obj.C.Block) (i len : Nat)
    (hi : i ≤ len) (he : len ≤ blk.length)
    (f : α → List RawBytes → α) (hf : ∀ a, f a [] = a) (a : α) :
    ((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl f a =
      (((splitLinesCR (bytesOf blk i len)).map tokens).foldl f a) := by
  induction hlen : len - i using Nat.strongRecOn generalizing i a with
  | _ d ih =>
      by_cases hil : i < len
      · let e := nextEolFrom blk i len
        have hie : i ≤ e := nextEolFrom_ge (by omega)
        have hel : e ≤ len := nextEolFrom_le (by omega)
        by_cases hend : e ≥ len
        · have heq : e = len := by omega
          have hsingle : splitLinesCR (bytesOf blk i len) = [bytesOf blk i len] := by
            apply splitLinesCR_noEOL
            intro c hc
            obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
            have hklt : k < (bytesOf blk i len).length := by
              by_contra hnot
              have hge : (bytesOf blk i len).length ≤ k := by omega
              have hnone := List.getElem?_eq_none (l := bytesOf blk i len) (i := k) hge
              rw [hnone] at hk
              cases hk
            have hklt' : i + k < len := by
              have hle := bytesOf_length blk i len
              omega
            have hb := bytesOf_get blk i len k hklt'
            have hval : bAt blk (i + k) = c := by
              simpa using (hk.symm.trans hb).symm
            have hne := nextEolFrom_no_eol_before blk i len (i + k) hi (by omega)
              (by simpa [e, heq] using hklt')
            rw [hval] at hne
            exact hne
          have hline : lineIndexAux blk i len = [(i, len - i)] := by
            rw [lineIndexAux]
            rw [dif_pos hil]
            dsimp only
            rw [if_pos (by omega : nextEolFrom blk i len ≥ len)]
            have hnf : nextEolFrom blk i len = len := by simpa [e] using heq
            simp [hnf]
          rw [hline, hsingle]
          simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          rw [show i + (len - i) = len by omega]
        · have hlt : e < len := by omega
          have heol := nextEolFrom_isEol blk i len hi (by simpa [e] using hlt)
          have hno : ∀ k, i ≤ k → k < e → bAt blk k ≠ 10 ∧ bAt blk k ≠ 13 := by
            intro k hik hke
            exact nextEolFrom_no_eol_before blk i len k hi hik (by simpa [e] using hke)
          have hline' : lineIndexAux blk i len =
              (i, e - i) :: lineIndexAux blk (crlfNext blk e len + 1) len := by
            rw [lineIndexAux]
            rw [dif_pos hil]
            dsimp only
            rw [if_neg (by omega : ¬ nextEolFrom blk i len ≥ len)]
          have hieq : i + (e - i) = e := by omega
          have hdec1 : len - (e + 1) < d := by
            rw [← hlen]; exact lineIndex_sub_lt_one hie hlt
          have hdec2 : len - (e + 2) < d := by
            rw [← hlen]; exact lineIndex_sub_lt_two hie hlt
          by_cases hcrlf : crlfNext blk e len = e + 1
          · have hcond : e < len ∧ blk.getD e 0 = 13 ∧ e + 1 < len ∧ blk.getD (e + 1) 0 = 10 := by
              by_contra hc
              unfold crlfNext at hcrlf
              rw [if_neg hc] at hcrlf
              omega
            have hlt1 : e + 1 < len := hcond.2.2.1
            have hcr : bAt blk e = 13 := by
              have hc := congrArg (fun x : UInt8 => x.toNat) hcond.2.1
              simpa [bAt] using hc
            have hlf : bAt blk (e + 1) = 10 := by
              have hc := congrArg (fun x : UInt8 => x.toNat) hcond.2.2.2
              simpa [bAt] using hc
            have hsplit := splitLinesCR_at_crlf blk i e len hie hlt1 he hcr hlf hno
            have htail := ih (len - (e + 2)) hdec2 (e + 2) (by omega)
              (f a (tokens (bytesOf blk i e))) rfl
            rw [hline']
            simp only [List.map_cons, List.foldl_cons]
            rw [hieq, hsplit]
            simp only [List.map_cons, List.foldl_cons, tokens_nil_cr, hf]
            simpa [hcrlf] using htail
          · have hcf : crlfNext blk e len = e := by
              have hge := crlfNext_ge blk e len
              have hle := crlfNext_le_succ blk e len
              omega
            have hsplit := splitLinesCR_at_eol blk i e len hie hlt he heol hno
            have htail := ih (len - (e + 1)) hdec1 (e + 1) (by omega)
              (f a (tokens (bytesOf blk i e))) rfl
            rw [hline']
            simp only [List.map_cons, List.foldl_cons]
            rw [hieq, hsplit]
            simp only [List.map_cons, List.foldl_cons]
            simpa [hcf] using htail
      · have heq : i = len := by omega
        subst i
        simp [lineIndexAux, splitLinesCR, splitBy, stripCR, isEolCR, tokens, hf, Obj.Core.bytesOf]

end Obj.Core
