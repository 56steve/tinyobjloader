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

end Obj.Core
