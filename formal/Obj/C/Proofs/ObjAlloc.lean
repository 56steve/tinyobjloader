import Obj.C.Proofs.ObjVecReserve
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Allocation interface

The C allocator is indirect (`a->alloc`, `a->realloc`, …) and outside the
translated core.  These definitions capture the *contract* an allocator must
satisfy; the growable vec proofs consume it without inspecting the callbacks.
-/

/-- One allocation step: a fresh block `ndb` of exactly `bytes` bytes appears,
    all other blocks are unchanged. -/
structure AllocRel (pre post : Mem) (bytes ndb : Nat) (ndblk : Block) : Prop where
  size : ndblk.length = bytes
  mem : post ndb = some ndblk
  frame : ∀ b, b ≠ ndb → post b = pre b

/-- A (nondeterministic) allocator satisfying `AllocRel`, or failure (`none`). -/
def Allocator := Mem → Nat → Option (Nat × Block × Mem)

def AllocatorOk (A : Allocator) : Prop :=
  ∀ m bytes, ∀ r, A m bytes = some r →
    ∃ (ndb : Nat) (ndblk : Block) (post : Mem),
      (ndb, ndblk, post) = r ∧ ndblk.length = bytes ∧ post ndb = some ndblk ∧
      ∀ b, b ≠ ndb → post b = m b

theorem AllocRel.length {pre post : Mem} {bytes ndb : Nat} {ndblk : Block}
    (h : AllocRel pre post bytes ndb ndblk) : ndblk.length = bytes := h.size

theorem AllocRel.at {pre post : Mem} {bytes ndb : Nat} {ndblk : Block}
    (h : AllocRel pre post bytes ndb ndblk) : post ndb = some ndblk := h.mem

theorem AllocRel.frame_at {pre post : Mem} {bytes ndb b : Nat} {ndblk : Block}
    (h : AllocRel pre post bytes ndb ndblk) (hb : b ≠ ndb) : post b = pre b :=
  h.frame b hb

theorem AllocatorOk.spec {A : Allocator} (hA : AllocatorOk A) {m bytes ndb ndblk post}
    (hr : A m bytes = some (ndb, ndblk, post)) :
    ndblk.length = bytes ∧ post ndb = some ndblk ∧ ∀ b, b ≠ ndb → post b = m b := by
  obtain ⟨b', blk', post', heq, hsz, hmem, hfr⟩ := hA m bytes _ hr
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
  exact ⟨hsz, hmem, hfr⟩

end Obj.C.Proofs
