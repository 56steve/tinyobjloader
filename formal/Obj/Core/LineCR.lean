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
    (hno : ∀ k, i ≤ k → k ≤ e → bAt blk k ≠ 10 ∧ bAt blk k ≠ 13) :
    splitLinesCR (bytesOf blk i len) =
      bytesOf blk i e :: [] :: splitLinesCR (bytesOf blk (e + 2) len) := by
  have h1 := splitLinesCR_at_eol blk i e len hi (by omega) hlen (Or.inr hcr)
    (fun k hik hke => hno k hik (by omega))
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
