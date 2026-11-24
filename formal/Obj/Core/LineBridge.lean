import Obj.Core.TokenBridge
import Obj.C.Proofs.ObjNextEol
import Obj.C.Proofs.ObjLineIndex

namespace Obj

def splitF (p : Nat → Bool) (c : Nat) (acc : List (List Nat)) : List (List Nat) :=
  if p c = true then [] :: acc
  else match acc with | cur :: a => (c :: cur) :: a | [] => [[c]]

theorem splitF_foldr_nonempty (p : Nat → Bool) (bs : List Nat) :
    0 < (bs.foldr (splitF p) [[]]).length := by
  induction bs with
  | nil => simp [splitF]
  | cons b bs ih =>
      rw [List.foldr_cons]
      by_cases hb : p b = true
      · simp [splitF, hb]
      · cases h : bs.foldr (splitF p) [[]] with
        | nil => simp [h] at ih
        | cons x xs => simp [splitF, hb]

theorem splitLines_nonempty (bs : List Nat) : 0 < (splitLines bs).length := by
  unfold splitLines splitBy
  rw [List.length_map]
  change 0 < (bs.foldr (splitF (fun c => c == 10)) [[]]).length
  exact splitF_foldr_nonempty (fun c => c == 10) bs

end Obj

namespace Obj.Core

open Obj.C
open Obj
open Obj.C.Proofs

theorem nextEolFrom_isEol (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : nextEolFrom blk i len < len) :
    bAt blk (nextEolFrom blk i len) = 10 ∨ bAt blk (nextEolFrom blk i len) = 13 := by
  induction hlen : len - i using Nat.strongRecOn generalizing i with
  | _ d ih =>
      by_cases hip : i < len
      · by_cases heol : isEolByte (blk.getD i 0) = true
        · have hstop := nextEolFrom_stop (b := blk) (i := i) (len := len) (by
            intro hcon
            rw [heol] at hcon
            simp at hcon)
          rw [hstop] at he ⊢
          unfold isEolByte at heol
          simpa [bAt, Bool.or_eq_true, List.getD_eq_getElem?_getD] using heol
        · have hstep := nextEolFrom_step (b := blk) (i := i) (len := len) ⟨hip, Bool.eq_false_iff.mpr heol⟩
          rw [hstep] at he ⊢
          have hm : len - (i + 1) < d := by omega
          have hi1 : i + 1 ≤ len := by omega
          have hmlen : len - (i + 1) = len - (i + 1) := rfl
          exact ih (len - (i + 1)) hm (i + 1) hi1 he hmlen
      · have hstop := nextEolFrom_stop (b := blk) (i := i) (len := len) (by
          intro hcon
          exact hip hcon.1)
        rw [hstop] at he
        omega

theorem splitLines_singleton_noeol (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length)
    (hno : ∀ k, i ≤ k → k < len → bAt blk k ≠ 10 ∧ bAt blk k ≠ 13) :
    splitLines (bytesOf blk i len) = [bytesOf blk i len] := by
  have hmem : ∀ c ∈ bytesOf blk i len, c ≠ 10 := by
    intro c hc
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
    have hklt : k < (bytesOf blk i len).length := by
      by_contra hnot
      have hge : (bytesOf blk i len).length ≤ k := by omega
      have hnone := List.getElem?_eq_none (l := bytesOf blk i len) (i := k) hge
      rw [hnone] at hk
      cases hk
    have hklt' : i + k < len := by
      have hlenbytes := bytesOf_length blk i len
      omega
    have hb := bytesOf_get blk i len k hklt'
    rw [hb] at hk
    have hval := Option.some.inj hk
    intro hc10
    apply (hno (i + k) (by omega) hklt').1
    rw [hval, hc10]
  have hmem13 : ∀ c ∈ bytesOf blk i len, c ≠ 13 := by
    intro c hc
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
    have hklt : k < (bytesOf blk i len).length := by
      by_contra hnot
      have hge : (bytesOf blk i len).length ≤ k := by omega
      have hnone := List.getElem?_eq_none (l := bytesOf blk i len) (i := k) hge
      rw [hnone] at hk
      cases hk
    have hklt' : i + k < len := by
      have hlenbytes := bytesOf_length blk i len
      omega
    have hb := bytesOf_get blk i len k hklt'
    rw [hb] at hk
    have hval := Option.some.inj hk
    intro hc13
    apply (hno (i + k) (by omega) hklt').2
    rw [hval, hc13]
  have hlast : (bytesOf blk i len).getLast? ≠ some 13 := by
    intro h
    have hmemlast := List.mem_of_getLast? h
    exact hmem13 _ hmemlast rfl
  have hsplit := splitBy_nosep (fun c => c == 10) (bytesOf blk i len) [] []
    (by
      intro c hc
      have := hmem c hc
      simp [this])
  rw [splitLines, splitBy]
  rw [hsplit]
  simp [stripCR, hlast]

theorem splitLines_at_lf (blk : Obj.C.Block) (i e len : Nat) (hi : i ≤ e) (he : e < len)
    (hlen : len ≤ blk.length) (hlf : bAt blk e = 10)
    (hno : ∀ k, i ≤ k → k < e → bAt blk k ≠ 10)
    (hnocr : ∀ k, i ≤ k → k < e → bAt blk k ≠ 13) :
    splitLines (bytesOf blk i len) =
      bytesOf blk i e :: splitLines (bytesOf blk (e + 1) len) := by
  have hmem : ∀ c ∈ bytesOf blk i e, c ≠ 10 := by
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
    rw [hb] at hk
    have hval := Option.some.inj hk
    intro hc10
    apply hno (i + k) (by omega) hklt'
    rw [hval, hc10]
  have hfirst : bytesOf blk i len = bytesOf blk i e ++ 10 :: bytesOf blk (e + 1) len := by
    rw [← bytesOf_split blk i e len hi (by omega)]
    rw [bytesOf_cons blk e len he]
    rw [hlf]
  have hmem' : ∀ c ∈ bytesOf blk i e, (c == 10) = false := by
    intro c hc
    have := hmem c hc
    simp [this]
  have hsp := splitBy_append_sep (fun c => c == 10) (bytesOf blk i e) (bytesOf blk (e + 1) len) 10
    hmem' (by decide)
  have hlast : (bytesOf blk i e).getLast? ≠ some 13 := by
    intro h
    have hm := List.mem_of_getLast? h
    -- derive contradiction from hnocr
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hm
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
    rw [hb] at hk
    have hval := Option.some.inj hk
    have h13 : bAt blk (i + k) = 13 := by simpa using hval
    exact hnocr (i + k) (by omega) hklt' h13
  rw [splitLines, hfirst]
  rw [hsp]
  simp [splitLines, stripCR, hlast]

def dropTrailingEmpty : List (List Nat) → List (List Nat)
  | [] => []
  | [l] => if l.isEmpty then [] else [l]
  | l :: ls => l :: dropTrailingEmpty ls

open Obj.C
open Obj
open Obj.C.Proofs


theorem lineIndexAux_bytes_lf (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length)
    (hno : ∀ k, i ≤ k → k < len → bAt blk k ≠ 10 ∧ bAt blk k ≠ 13) :
    (lineIndexAux blk i len).map (fun p => bytesOf blk p.1 (p.1 + p.2)) =
      dropTrailingEmpty (splitLines (bytesOf blk i len)) := by
  induction hlen : len - i using Nat.strongRecOn generalizing i with
  | _ d ih =>
      by_cases hil : i < len
      · let e := nextEolFrom blk i len
        have hie : i ≤ e := nextEolFrom_ge (by omega)
        have hel : e ≤ len := nextEolFrom_le (by omega)
        by_cases hend : e ≥ len
        · have heq : e = len := by omega
          have hspan : bytesOf blk i e = bytesOf blk i len := by rw [heq]
          have hsingle := splitLines_singleton_noeol blk i len hi he (by
            intro k hik hkl
            exact hno k hik hkl)
          rw [← hspan]
          have hnonempty : (bytesOf blk i e).length ≠ 0 := by
            rw [bytesOf_length]
            omega
          have hline : lineIndexAux blk i len = [(i, len - i)] := by
            unfold lineIndexAux
            rw [dif_pos hil]
            dsimp only
            rw [if_pos (by omega : nextEolFrom blk i len ≥ len)]
            have hnf : nextEolFrom blk i len = len := by simpa [e] using heq
            simp [hnf]
          rw [hline]
          rw [hspan]
          simp only [List.map_cons, List.map_nil]
          have heqi : i + (len - i) = len := by omega
          rw [heqi]
          have hnotempty : ¬ (bytesOf blk i len).isEmpty := by
            intro hempty
            apply hnonempty
            have hlen0 : (bytesOf blk i len).length = 0 := (List.isEmpty_iff_length_eq_zero).1 hempty
            rw [hspan]
            exact hlen0
          simp [hsingle, dropTrailingEmpty, hnotempty]
        · have hlt : e < len := by omega
          have heol := nextEolFrom_isEol blk i len hi (by simpa [e] using hlt)
          have hlf : bAt blk e = 10 := by
            cases heol with
            | inl h => exact h
            | inr h => exact False.elim ((hno e hie hlt).2 h)
          have hnoLF : ∀ k, i ≤ k → k < e → bAt blk k ≠ 10 := by
            intro k hik hke h10
            exact (hno k hik (by omega)).1 h10
          have hnocr : ∀ k, i ≤ k → k < e → bAt blk k ≠ 13 := by
            intro k hik hke h13
            exact (hno k hik (by omega)).2 h13
          have hsplit := splitLines_at_lf blk i e len hie hlt he hlf hnoLF hnocr
          have hcrlf : crlfNext blk e len = e := by
            unfold crlfNext
            have hnot13 : (blk.getD e 0) ≠ 13 := by
              intro h13
              have hb13 : bAt blk e = 13 := by
                change (List.getD blk e 0).toNat = 13
                rw [h13]
                decide
              omega
            have hnot13' : (blk[e]?.getD 0) ≠ 13 := by
              simpa [List.getD_eq_getElem?_getD] using hnot13
            simp [hnot13']
          have hrest := ih (len - (e + 1)) (by omega) (e + 1) (by omega)
            (by
              intro k hk1 hk2
              exact hno k (by omega) (by omega)) rfl
          have hline' : lineIndexAux blk i len = (i, e - i) :: lineIndexAux blk (crlfNext blk e len + 1) len := by
            rw [lineIndexAux]
            rw [dif_pos hil]
            dsimp only
            rw [if_neg (by omega : ¬ e ≥ len)]
          rw [hline', hcrlf]
          simp only [List.map_cons]
          rw [hsplit]
          have hie_strict : i < e := by
            by_contra hnot
            have hei : e = i := by omega
            have hnf : nextEolFrom blk i len = i := by simpa [e] using hei
            have hlf_i : bAt blk i = 10 := by simpa [e, hnf] using hlf
            exact (hno i (le_refl _) (by omega)).1 hlf_i
          have hspan_ne : (bytesOf blk i e).length ≠ 0 := by
            rw [bytesOf_length]
            omega
          have hieq : i + (e - i) = e := by omega
          rw [hieq]
          cases hR : splitLines (bytesOf blk (e + 1) len) with
          | nil =>
              rw [hR] at hrest
              rw [hrest]
              simp [dropTrailingEmpty]
              intro hempty
              apply hspan_ne
              rw [hempty]
              simp
          | cons x xs => simp [dropTrailingEmpty, hR, hrest]
      · have heq : i = len := by omega
        subst i
        simp [lineIndexAux, bytesOf, splitLines, splitBy, stripCR, dropTrailingEmpty]

theorem splitLines_at_crlf (blk : Obj.C.Block) (i e len : Nat) (hi : i ≤ e) (he2 : e + 1 < len)
    (hlen : len ≤ blk.length) (hcr : bAt blk e = 13) (hlf : bAt blk (e + 1) = 10)
    (hno : ∀ k, i ≤ k → k ≤ e → bAt blk k ≠ 10) :
    splitLines (bytesOf blk i len) =
      bytesOf blk i e :: splitLines (bytesOf blk (e + 2) len) := by
  have hmem : ∀ c ∈ bytesOf blk i (e + 1), (c == 10) = false := by
    intro c hc
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
    have hklt : k < (bytesOf blk i (e + 1)).length := by
      by_contra hnot
      have hge : (bytesOf blk i (e + 1)).length ≤ k := by omega
      have hnone := List.getElem?_eq_none (l := bytesOf blk i (e + 1)) (i := k) hge
      rw [hnone] at hk
      cases hk
    have hklt' : i + k < e + 1 := by
      have hle := bytesOf_length blk i (e + 1)
      omega
    have hb := bytesOf_get blk i (e + 1) k hklt'
    rw [hb] at hk
    have hval := Option.some.inj hk
    by_cases hke : i + k = e + 1
    · omega
    · have hnot10 := hno (i + k) (by omega) (by omega)
      simp [← hval, hnot10]
  have hfirst : bytesOf blk i len = bytesOf blk i (e + 1) ++ 10 :: bytesOf blk (e + 2) len := by
    rw [← bytesOf_split blk i (e + 1) len (by omega) (by omega)]
    rw [bytesOf_cons blk (e + 1) len (by omega)]
    rw [hlf]
  have hsp := splitBy_append_sep (fun c => c == 10) (bytesOf blk i (e + 1))
    (bytesOf blk (e + 2) len) 10 hmem (by decide)
  have hb : bytesOf blk i (e + 1) = bytesOf blk i e ++ [13] := by
    rw [← bytesOf_split blk i e (e + 1) (by omega) (by omega)]
    rw [bytesOf_cons blk e (e + 1) (by omega)]
    rw [hcr]
    simp [bytesOf]
  have hlast : (bytesOf blk i (e + 1)).getLast? = some 13 := by
    rw [hb]
    simp
  have hdrop : (bytesOf blk i (e + 1)).dropLast = bytesOf blk i e := by
    rw [hb]
    simp
  rw [splitLines, hfirst]
  rw [hsp]
  simp [splitLines, stripCR, hlast, hdrop]

theorem nextEolFrom_no_eol_before (blk : Obj.C.Block) (i len k : Nat) (hi : i ≤ len)
    (hik : i ≤ k) (hk : k < nextEolFrom blk i len) :
    bAt blk k ≠ 10 ∧ bAt blk k ≠ 13 := by
  induction hlen : len - i using Nat.strongRecOn generalizing i k with
  | _ d ih =>
      by_cases hip : i < len
      · by_cases heol : isEolByte (blk.getD i 0) = true
        · have hstop := nextEolFrom_stop (b := blk) (i := i) (len := len) (by
            intro hcon
            rw [heol] at hcon
            simp at hcon)
          rw [hstop] at hk
          omega
        · have hstep := nextEolFrom_step (b := blk) (i := i) (len := len) ⟨hip, Bool.eq_false_iff.mpr heol⟩
          rw [hstep] at hk
          by_cases hki : k = i
          · subst k
            unfold isEolByte at heol
            constructor
            · intro h
              have h' : (blk[i]?.getD 0).toNat = 10 := by simpa [bAt, List.getD_eq_getElem?_getD] using h
              apply heol
              simp [h', Bool.or_eq_true]
            · intro h
              have h' : (blk[i]?.getD 0).toNat = 13 := by simpa [bAt, List.getD_eq_getElem?_getD] using h
              apply heol
              simp [h', Bool.or_eq_true]
          · have hinew : i + 1 ≤ len := by omega
            have hknew : i + 1 ≤ k := by omega
            have hres := ih (len - (i + 1)) (by omega) (i + 1) k hinew hknew hk rfl
            exact hres
      · have hstop := nextEolFrom_stop (b := blk) (i := i) (len := len) (by
          intro hcon
          exact hip hcon.1)
        rw [hstop] at hk
        omega




theorem lineIndexAux_bytes (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length)
    (hnocr : ∀ k, i ≤ k → k < len → bAt blk k = 13 → k + 1 < len ∧ bAt blk (k + 1) = 10)
 :
    (lineIndexAux blk i len).map (fun p => bytesOf blk p.1 (p.1 + p.2)) =
      dropTrailingEmpty (splitLines (bytesOf blk i len)) := by
  induction hlen : len - i using Nat.strongRecOn generalizing i with
  | _ d ih =>
      by_cases hil : i < len
      · let e := nextEolFrom blk i len
        have hie : i ≤ e := nextEolFrom_ge (by omega)
        have hel : e ≤ len := nextEolFrom_le (by omega)
        by_cases hend : e ≥ len
        · have heq : e = len := by omega
          have hspan : bytesOf blk i e = bytesOf blk i len := by rw [heq]
          have hsingle := splitLines_singleton_noeol blk i len hi he (by
            intro k hik hkl
            have := nextEolFrom_no_eol_before blk i len k hi hik (by simpa [e, heq] using hkl)
            exact this)
          have hline : lineIndexAux blk i len = [(i, len - i)] := by
            rw [lineIndexAux]
            rw [dif_pos hil]
            dsimp only
            rw [if_pos (by omega : nextEolFrom blk i len ≥ len)]
            have hnf : nextEolFrom blk i len = len := by simpa [e] using heq
            simp [hnf]
          rw [hline]
          simp only [List.map_cons, List.map_nil]
          have heqi : i + (len - i) = len := by omega
          rw [heqi]
          have hnonempty : (bytesOf blk i len).length ≠ 0 := by
            rw [bytesOf_length]
            omega
          have hnotempty : ¬ (bytesOf blk i len).isEmpty := by
            intro hempty
            apply hnonempty
            exact (List.isEmpty_iff_length_eq_zero).1 hempty
          simp [hsingle, dropTrailingEmpty, hnotempty]
        · have hlt : e < len := by omega
          have heol := nextEolFrom_isEol blk i len hi (by simpa [e] using hlt)
          have hnoLF : ∀ k, i ≤ k → k < e → bAt blk k ≠ 10 := by
            intro k hik hke h10
            exact (nextEolFrom_no_eol_before blk i len k hi hik (by simpa [e] using hke)).1 h10
          have hnoCR : ∀ k, i ≤ k → k < e → bAt blk k ≠ 13 := by
            intro k hik hke h13
            exact (nextEolFrom_no_eol_before blk i len k hi hik (by simpa [e] using hke)).2 h13
          have hline' : lineIndexAux blk i len = (i, e - i) :: lineIndexAux blk (crlfNext blk e len + 1) len := by
            rw [lineIndexAux]
            rw [dif_pos hil]
            dsimp only
            rw [if_neg (by omega : ¬ nextEolFrom blk i len ≥ len)]
          have hsplit : splitLines (bytesOf blk i len) =
              bytesOf blk i e :: splitLines (bytesOf blk (crlfNext blk e len + 1) len) := by
            cases heol with
            | inl hlf =>
                have hcrlf : crlfNext blk e len = e := by
                  unfold crlfNext
                  have hnot13 : (blk.getD e 0) ≠ 13 := by
                    intro h13
                    have hb13 : bAt blk e = 13 := by
                      change (List.getD blk e 0).toNat = 13
                      rw [h13]
                      decide
                    have hlf_e : bAt blk e = 10 := by simpa [e] using hlf
                    omega
                  have hnot13' : (blk[e]?.getD 0) ≠ 13 := by
                    simpa [List.getD_eq_getElem?_getD] using hnot13
                  simp [hnot13']
                rw [hcrlf]
                exact splitLines_at_lf blk i e len hie hlt he hlf hnoLF hnoCR
            | inr hcr =>
                obtain ⟨hnext, hlfnext⟩ := hnocr e hie hlt hcr
                have hcrlf : crlfNext blk e len = e + 1 := by
                  unfold crlfNext
                  have hcrU : blk.getD e 0 = (13 : UInt8) := by
                    apply UInt8.toNat_inj.mp
                    simpa [bAt] using hcr
                  have hlfU : blk.getD (e + 1) 0 = (10 : UInt8) := by
                    apply UInt8.toNat_inj.mp
                    simpa [bAt] using hlfnext
                  have hcrU' : blk[e]?.getD 0 = (13 : UInt8) := by
                    simpa [List.getD_eq_getElem?_getD] using hcrU
                  have hlfU' : blk[e + 1]?.getD 0 = (10 : UInt8) := by
                    simpa [List.getD_eq_getElem?_getD] using hlfU
                  simp [hnext, hcrU', hlfU']
                  omega
                rw [hcrlf]
                have hnoCRle : ∀ k, i ≤ k → k ≤ e → bAt blk k ≠ 10 := by
                  intro k hik hke h10
                  by_cases hklt : k < e
                  · exact hnoLF k hik hklt h10
                  · have hkeq : k = e := by omega
                    subst k
                    have h10e : bAt blk e = 10 := by simpa using h10
                    have hcr_e : bAt blk e = 13 := by simpa [e] using hcr
                    omega
                exact splitLines_at_crlf blk i e len hie hnext he hcr hlfnext hnoCRle
          have hcnge := Obj.C.Proofs.crlfNext_ge blk e len
          have hcnlt := Obj.C.Proofs.crlfNext_lt_len blk hlt
          have hcnle := Obj.C.Proofs.crlfNext_le_len blk hlt
          have hrest := ih (len - (crlfNext blk e len + 1)) (by omega) (crlfNext blk e len + 1) (by omega)
            (by
              intro k hk1 hk2 h13
              exact hnocr k (by omega) (by omega) h13) rfl
          rw [hline']
          simp only [List.map_cons]
          rw [hsplit]
          cases hR : splitLines (bytesOf blk (crlfNext blk e len + 1) len) with
          | nil =>
              have hnonnil : 0 < (splitLines (bytesOf blk (crlfNext blk e len + 1) len)).length := by
                exact Obj.splitLines_nonempty _
              rw [hR] at hnonnil
              simp at hnonnil
          | cons x xs =>
              rw [hR] at hrest
              rw [hrest]
              have hieq : i + (e - i) = e := by omega
              rw [hieq]
              simp [dropTrailingEmpty, hR]
      · have heq : i = len := by omega
        subst i
        simp [lineIndexAux, bytesOf, splitLines, splitBy, stripCR, dropTrailingEmpty]

theorem toks_AtTok (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    ∀ t ∈ toks blk p e, AtTok blk t.1 e := by
  rw [toks]
  split
  · next h =>
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨by omega, fun _ => h.2⟩
      · have hsk : skipM blk (tokendM blk p e) e ≤ e := skipM_le blk _ e (tokendM_le blk p e hp)
        exact toks_AtTok blk (skipM blk (tokendM blk p e) e) e hsk t ht
  · simp
termination_by e - p
decreasing_by
  by_cases hcond : p < e ∧ isSp (bAt blk p) = false
  · have hgt := tokendM_gt blk p e hcond.1 hcond.2
    have hge := skipM_ge blk (tokendM blk p e) e
    have hps : p < skipM blk (tokendM blk p e) e := by omega
    exact Nat.sub_lt_sub_left hcond.1 hps
  · by_cases hp' : p < e
    · have hsp : isSp (bAt blk p) = true := by
        cases hs : isSp (bAt blk p) <;> simp_all
      have hstep : skipM blk p e = skipM blk (p + 1) e := by
        unfold skipM
        rw [upTo_step (fun x => isSp (bAt blk x)) p e ⟨hp', hsp⟩]
      have hge2 := skipM_ge blk (p + 1) e
      have ht0 : tokendM blk p e = p := by
        unfold tokendM
        rw [upTo_stop]
        intro hcon
        rw [hsp] at hcon
        simp at hcon
      have hps : p < skipM blk p e := by rw [hstep]; omega
      rw [ht0]
      exact Nat.sub_lt_sub_left hp' hps
    · omega

end Obj.Core
