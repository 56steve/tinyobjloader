import Obj.Core.HTok
import Obj.Mesh
/-!
# Tokenization bridge (foundation)

Shared facts relating the C core's byte spans to the pure byte-list model.
The full record-to-`parseObj` topology bridge is still open; these lemmas are
the reusable first layer.
-/
namespace Obj.Core
open Obj.C
open Obj

/-- Bytes `[p, e)` of a block as a pure byte list. -/
def bytesOf (blk : Block) (p e : Nat) : List Nat :=
  (List.range (e - p)).map (fun i => bAt blk (p + i))

theorem bytesOf_append (blk : Block) (p e : Nat) (hp : p ≤ e) (he : e < blk.length) :
    bytesOf blk p e ++ [bAt blk e] = bytesOf blk p (e + 1) := by
  unfold bytesOf
  have h1 : e + 1 - p = (e - p) + 1 := by omega
  rw [h1, List.range_succ, List.map_append]
  have heq : p + (e - p) = e := by omega
  simp [heq]

theorem isSp_eq_scanSpace (c : Nat) : isSp c = scanSpace c := by rfl

theorem bAt_eq_getD (blk : Block) (i : Nat) : bAt blk i = (blk.getD i 0).toNat := rfl

end Obj.Core

namespace Obj

theorem splitBy_cons_space (p : Nat → Bool) (c : Nat) (cs : List Nat) (hc : p c = true) :
    splitBy p (c :: cs) = [] :: splitBy p cs := by
  simp [splitBy, hc]

theorem splitBy_all_nosep (p : Nat → Bool) (l : List Nat) (hl : ∀ x ∈ l, p x = false) :
    splitBy p l = [l] := by
  unfold splitBy
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : p x = false := hl x (by simp)
      simp [hx, ih (fun y hy => hl y (by simp [hy]))]

theorem dropWhile_head_stop {p : Nat → Bool} {l : List Nat} {sep : Nat} {rest : List Nat}
    (h : l.dropWhile p = sep :: rest) : p sep = false := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.dropWhile_cons] at h
      by_cases hx : p x = true
      · rw [if_pos hx] at h
        exact ih h
      · rw [if_neg hx] at h
        cases hp : p x <;> simp_all

theorem takeWhile_all (p : Nat → Bool) (l : List Nat) :
    ∀ x ∈ l.takeWhile p, p x = true := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      rw [List.takeWhile_cons]
      by_cases hy : p y = true
      · rw [if_pos hy]
        intro x hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hy
        · exact ih x hmem
      · rw [if_neg hy]
        simp

theorem splitBy_cons_nonspace (p : Nat → Bool) (c : Nat) (cs : List Nat) (hc : p c = false) :
    splitBy p (c :: cs) = match cs.dropWhile (fun x => !p x) with
      | [] => [[c] ++ cs.takeWhile (fun x => !p x)]
      | sep :: rest => (c :: cs.takeWhile (fun x => !p x)) :: splitBy p rest := by
  let t := cs.takeWhile (fun x => !p x)
  let d := cs.dropWhile (fun x => !p x)
  have hcs : t ++ d = cs := by
    simpa [t, d] using (List.takeWhile_append_dropWhile (p := fun x => !p x) (l := cs))
  have ht : ∀ x ∈ t, p x = false := by
    intro x hx
    have h := takeWhile_all (fun x => !p x) cs x (by simpa [t] using hx)
    simpa using h
  have hct : ∀ x ∈ c :: t, p x = false := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · exact ht x hx
  cases hd : d with
  | nil =>
      have hdp : cs.dropWhile (fun x => !p x) = [] := by simpa [d] using hd
      rw [hdp]
      calc
        splitBy p (c :: cs) = splitBy p (c :: (t ++ d)) := by rw [hcs]
        _ = splitBy p (c :: t) := by rw [hd]; simp
        _ = [c :: t] := splitBy_all_nosep p (c :: t) hct
        _ = [[c] ++ t] := by simp
  | cons sep rest =>
      have hdp : cs.dropWhile (fun x => !p x) = sep :: rest := by simpa [d] using hd
      have hpsep : p sep = true := by
        have hn : (!p sep) = false := dropWhile_head_stop (p := fun x => !p x) hdp
        simpa using hn
      have hceq : c :: cs = (c :: t) ++ sep :: rest := by
        calc
          c :: cs = c :: (t ++ d) := by rw [hcs]
          _ = (c :: t) ++ sep :: rest := by rw [hd]; rfl
      rw [hceq, hdp]
      simpa [t] using (splitBy_append_sep p (c :: t) rest sep hct hpsep)

theorem tokens_cons_nonspace (c : Nat) (cs : List Nat) (hc : scanSpace c = false) :
    tokens (c :: cs) = (c :: cs.takeWhile (fun x => !scanSpace x)) ::
      tokens (cs.dropWhile (fun x => !scanSpace x)) := by
  rw [tokens, splitBy_cons_nonspace scanSpace c cs hc]
  cases hd : cs.dropWhile (fun x => !scanSpace x) with
  | nil =>
      simp [tokens, hd, splitBy]
  | cons sep rest =>
      have hsep : scanSpace sep = true := by
        have hn : (!scanSpace sep) = false := dropWhile_head_stop (p := fun x => !scanSpace x) hd
        simpa using hn
      simp [hsep, tokens]
      rw [splitBy_cons_space scanSpace sep rest hsep]
      simp

theorem tokens_dropWhile_space (l : List Nat) :
    tokens l = tokens (l.dropWhile scanSpace) := by
  unfold tokens
  induction l with
  | nil => rfl
  | cons c cs ih =>
      by_cases hc : scanSpace c
      · rw [splitBy_cons_space scanSpace c cs hc]
        simp
        simpa [List.dropWhile, hc] using ih
      · simp [List.dropWhile, hc]

end Obj
