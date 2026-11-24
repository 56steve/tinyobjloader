import Obj.Core.TokenBridge
import Obj.C.Proofs.ObjNextEol
import Obj.C.Proofs.ObjLineIndex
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

end Obj.Core
