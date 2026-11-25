import Obj.Core.HTok
import Obj.Core.LineBnd
import Obj.C.Gen
import Obj.Core.HLine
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

theorem bytesOf_singleton (blk : Obj.C.Block) (p : Nat) :
    bytesOf blk p (p + 1) = [bAt blk p] := by
  unfold bytesOf
  simp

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

namespace Obj.Core

theorem bytesOf_cons (blk : Obj.C.Block) (p e : Nat) (hp : p < e) :
    bytesOf blk p e = bAt blk p :: bytesOf blk (p + 1) e := by
  unfold bytesOf
  have hlen : e - p = 1 + (e - (p + 1)) := by omega
  rw [hlen, List.range_add]
  simp only [List.range_one, List.map_cons, List.nil_append, List.cons_append, List.map_map, Function.comp_apply, Nat.add_zero]
  have hmap : (List.range (e - (p + 1))).map (fun x => bAt blk (p + (1 + x))) =
      (List.range (e - (p + 1))).map (fun x => bAt blk (p + 1 + x)) := by
    apply List.map_congr_left
    intro a ha
    congr 1
    omega
  change bAt blk p :: (List.range (e - (p + 1))).map (fun x => bAt blk (p + (1 + x))) =
    bAt blk p :: (List.range (e - (p + 1))).map (fun x => bAt blk (p + 1 + x))
  rw [hmap]

end Obj.Core

namespace Obj.Core

theorem bytesOf_split (blk : Obj.C.Block) (p q e : Nat) (hpq : p ≤ q) (hqe : q ≤ e) :
    bytesOf blk p q ++ bytesOf blk q e = bytesOf blk p e := by
  unfold bytesOf
  have hlen : e - p = (q - p) + (e - q) := by omega
  rw [hlen, List.range_add]
  simp only [List.map_append, List.map_map]
  change (List.range (q - p)).map (fun i => bAt blk (p + i)) ++
      (List.range (e - q)).map (fun i => bAt blk (q + i)) =
    (List.range (q - p)).map (fun i => bAt blk (p + i)) ++
      (List.range (e - q)).map (fun i => bAt blk (p + (q - p + i)))
  congr 1
  apply List.map_congr_left
  intro a ha
  congr 1
  omega

theorem upTo_self (c : Nat → Bool) (p : Nat) : upTo c p p = p := by
  rw [upTo]
  simp

theorem bytesOf_takeWhile (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    (bytesOf blk p e).takeWhile (fun c => !scanSpace c) = bytesOf blk p (tokendM blk p e) := by
  induction hlen : e - p using Nat.strongRecOn generalizing p with
  | _ d ih =>
      by_cases hpe : p = e
      · subst e
        simp [bytesOf, tokendM, upTo_self]
      · have hplt : p < e := by omega
        by_cases hsp : isSp (bAt blk p) = true
        · have ht0 : tokendM blk p e = p := by
            unfold tokendM
            apply upTo_stop
            simp [hsp]
          rw [ht0]
          rw [bytesOf_cons blk p e hplt]
          have hnspf : (!(scanSpace (bAt blk p))) = false := by simpa [isSp_eq_scanSpace] using hsp
          rw [List.takeWhile_cons]
          simp [hnspf, bytesOf]
        · have hstep : tokendM blk p e = tokendM blk (p + 1) e := by
            unfold tokendM
            apply upTo_step
            exact ⟨hplt, by simpa [isSp_eq_scanSpace] using hsp⟩
          rw [bytesOf_cons blk p e hplt]
          simp only [List.takeWhile_cons]
          have hnsp : (!(scanSpace (bAt blk p))) = true := by simpa [isSp_eq_scanSpace] using hsp
          rw [if_pos hnsp, hstep]
          have htd : p < tokendM blk (p + 1) e := by
            have hge := tokendM_ge blk (p + 1) e
            omega
          rw [bytesOf_cons blk p (tokendM blk (p + 1) e) htd]
          congr 1
          exact ih (e - (p + 1)) (by omega) (p + 1) (by omega) rfl

theorem bytesOf_dropWhile (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    (bytesOf blk p e).dropWhile scanSpace = bytesOf blk (skipM blk p e) e := by
  induction hlen : e - p using Nat.strongRecOn generalizing p with
  | _ d ih =>
      by_cases hpe : p = e
      · subst e
        simp [bytesOf, skipM, upTo_self]
      · have hplt : p < e := by omega
        by_cases hsp : isSp (bAt blk p) = true
        · have hstep : skipM blk p e = skipM blk (p + 1) e := by
            unfold skipM
            apply upTo_step
            exact ⟨hplt, hsp⟩
          rw [bytesOf_cons blk p e hplt]
          simp only [List.dropWhile_cons]
          rw [if_pos (by simpa [isSp_eq_scanSpace] using hsp)]
          rw [hstep]
          exact ih (e - (p + 1)) (by omega) (p + 1) (by omega) rfl
        · have ht0 : skipM blk p e = p := by
            unfold skipM
            apply upTo_stop
            simp [hsp]
          rw [ht0]
          rw [bytesOf_cons blk p e hplt]
          have hf : scanSpace (bAt blk p) = false := by simpa [isSp_eq_scanSpace] using hsp
          rw [List.dropWhile_cons]
          simp [hf]

end Obj.Core

namespace Obj.Core

/-- Dropping the non-blank prefix of `[p,e)` leaves the bytes from the first
    blank (`tokendM`) to `e`.  Unlike `takeWhile`, this needs no hypothesis: at
    a blank the drop stops immediately and the whole span remains. -/
theorem bytesOf_dropWhile_nsp (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    (bytesOf blk p e).dropWhile (fun c => !scanSpace c) = bytesOf blk (tokendM blk p e) e := by
  induction hlen : e - p using Nat.strongRecOn generalizing p with
  | _ d ih =>
      by_cases hpe : p = e
      · subst e
        simp [bytesOf, tokendM, upTo_self]
      · have hplt : p < e := by omega
        by_cases hsp : isSp (bAt blk p) = true
        · have ht0 : tokendM blk p e = p := by
            unfold tokendM
            apply upTo_stop
            simp [hsp]
          rw [ht0]
          rw [bytesOf_cons blk p e hplt]
          rw [List.dropWhile_cons]
          have hnspf : (!(scanSpace (bAt blk p))) = false := by simpa [isSp_eq_scanSpace] using hsp
          rw [if_neg (by simpa using hnspf)]
        · have hstep : tokendM blk p e = tokendM blk (p + 1) e := by
            unfold tokendM
            apply upTo_step
            exact ⟨hplt, by simpa [isSp_eq_scanSpace] using hsp⟩
          rw [bytesOf_cons blk p e hplt]
          simp only [List.dropWhile_cons]
          have hnsp : (!(scanSpace (bAt blk p))) = true := by simpa [isSp_eq_scanSpace] using hsp
          rw [if_pos hnsp]
          rw [hstep]
          exact ih (e - (p + 1)) (by omega) (p + 1) (by omega) rfl

/-- `tokens` of a span starting at a token: first token bytes, then the rest. -/
theorem tokens_bytesOf_first (blk : Obj.C.Block) (p e : Nat) (hp : p < e)
    (hns : isSp (bAt blk p) = false) :
    tokens (bytesOf blk p e) = bytesOf blk p (tokendM blk p e) ::
      tokens (bytesOf blk (tokendM blk p e) e) := by
  have hqgt : p < tokendM blk p e := tokendM_gt blk p e hp hns
  have hstep : tokendM blk p e = tokendM blk (p + 1) e := by
    unfold tokendM
    apply upTo_step
    exact ⟨hp, by simpa [isSp_eq_scanSpace] using hns⟩
  rw [bytesOf_cons blk p e hp]
  rw [tokens_cons_nonspace (bAt blk p) (bytesOf blk (p + 1) e)
    (by simpa [isSp_eq_scanSpace] using hns)]
  congr 1
  · rw [bytesOf_cons blk p (tokendM blk p e) hqgt]
    congr 1
    rw [hstep, bytesOf_takeWhile blk (p + 1) e (by omega)]
  · rw [bytesOf_dropWhile_nsp blk (p + 1) e (by omega), hstep]

end Obj.Core

namespace Obj.Core

/-- `toks` over a span starting at a token agrees with the pure `tokens` model
    of the same bytes. -/
def toks_bytes_atTok_aux (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e)
    (he : e ≤ blk.length) (hat : AtTok blk p e) :
    (toks blk p e).map (fun t => bytesOf blk t.1 t.2) = tokens (bytesOf blk p e) := by
  by_cases hpe : p = e
  · subst e
    simp [toks_nil, bytesOf, tokens, splitBy]
  · have hplt : p < e := by omega
    have hns : isSp (bAt blk p) = false := hat.2 hplt
    have hqle : tokendM blk p e ≤ e := tokendM_le blk p e (Nat.le_of_lt hplt)
    have hpgtq : p < tokendM blk p e := tokendM_gt blk p e hplt hns
    have hqple : skipM blk (tokendM blk p e) e ≤ e := skipM_le blk _ e hqle
    have hqge : tokendM blk p e ≤ skipM blk (tokendM blk p e) e := skipM_ge blk (tokendM blk p e) e
    rw [toks_cons blk p e hplt hns]
    simp only [List.map_cons]
    rw [tokens_bytesOf_first blk p e hplt hns]
    have hrest : tokens (bytesOf blk (tokendM blk p e) e) =
        tokens (bytesOf blk (skipM blk (tokendM blk p e) e) e) := by
      rw [tokens_dropWhile_space, bytesOf_dropWhile blk (tokendM blk p e) e hqle]
    rw [hrest]
    rw [toks_bytes_atTok_aux blk (skipM blk (tokendM blk p e) e) e hqple he
      (atTok_skip blk (tokendM blk p e) e hqle)]
termination_by e - p
decreasing_by omega

theorem toks_bytes_atTok (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e)
    (he : e ≤ blk.length) (hat : AtTok blk p e) :
    (toks blk p e).map (fun t => bytesOf blk t.1 t.2) = tokens (bytesOf blk p e) :=
  toks_bytes_atTok_aux blk p e hp he hat

end Obj.Core

namespace Obj.Core

/-- `upTo` reaches the end exactly when the predicate holds at every index in
    the interval. -/
def upTo_eq_end_iff_aux (c : Nat → Bool) (x n : Nat) (hx : x ≤ n) :
    upTo c x n = n ↔ ∀ i, x ≤ i → i < n → c i = true := by
  by_cases hxn : x = n
  · subst n
    simp [upTo_self]
    intro i hxi hil
    omega
  · have hlt : x < n := by omega
    by_cases hcx : c x = true
    · rw [upTo_step c x n ⟨hlt, hcx⟩]
      constructor
      · intro h i hxi hin
        by_cases hix : i = x
        · subst i; exact hcx
        · exact (upTo_eq_end_iff_aux c (x + 1) n (by omega)).1 h i (by omega) hin
      · intro h
        exact (upTo_eq_end_iff_aux c (x + 1) n (by omega)).2 (fun i hxi hin => h i (by omega) hin)
    · constructor
      · intro h
        have hs : upTo c x n = x := upTo_stop c x n (by
          intro hcon; exact hcx hcon.2)
        omega
      · intro h
        exfalso
        exact hcx (h x (by omega) hlt)

theorem upTo_eq_end_iff (c : Nat → Bool) (x n : Nat) (hx : x ≤ n) :
    upTo c x n = n ↔ ∀ i, x ≤ i → i < n → c i = true :=
  upTo_eq_end_iff_aux c x n hx

/-- `kwM` is true exactly when the span has the literal's length and bytes. -/
theorem kwM_true_iff (blk L : Obj.C.Block) (p e o wn : Nat) (hp : p ≤ e) :
    kwM blk L p e o wn = true ↔
      e - p = wn ∧ bytesOf blk p e = (List.range wn).map (fun i => bAt L (o + i)) := by
  unfold kwM
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    have hlen : e - p = wn := by simpa using h.1
    have hall : upTo (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn = wn := by simpa using h.2
    refine ⟨hlen, ?_⟩
    unfold bytesOf
    rw [← hlen]
    apply List.map_congr_left
    intro i hi
    have hi' : i < wn := by
      rw [hlen] at hi
      simpa using hi
    have heq := (upTo_eq_end_iff (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn (by omega)).1 hall i (by omega) hi'
    simpa using heq
  · rintro ⟨hlen, hbytes⟩
    simp only [Bool.and_eq_true]
    constructor
    · simpa using hlen
    · have hup : upTo (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn = wn := by
        apply (upTo_eq_end_iff (fun i => bAt blk (p + i) == bAt L (o + i)) 0 wn (by omega)).2
        intro i hi hiwn
        have hm := congrArg (fun l : List Nat => l[i]?) hbytes
        simp only [bytesOf] at hm
        rw [hlen] at hm
        simp only [List.getElem?_map, List.getElem?_range, hiwn, Option.map_some, Option.some.injEq] at hm
        simpa using hm
      simpa using hup

theorem kwM_v_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 21 1 = true ↔ bytesOf blk p e = kw "v" := by
  rw [kwM_true_iff blk Obj.C.Gen.literals p e 21 1 hp]
  have hlit : bAt Obj.C.Gen.literals 21 = (kw "v").getD 0 0 := by decide
  constructor
  · rintro ⟨hlen, hb⟩
    have heq : e = p + 1 := by omega
    subst e
    simpa [bytesOf_singleton, hlit, kw] using hb
  · intro h
    have hbl : (bytesOf blk p e).length = 1 := by rw [h]; decide
    have hlen : e - p = 1 := by simpa [bytesOf] using hbl
    refine ⟨hlen, ?_⟩
    have heq : e = p + 1 := by omega
    subst e
    simpa [bytesOf_singleton, hlit, kw] using h

end Obj.Core

namespace Obj.Core

/-- A line whose first token is `v` is dispatched by `lineM` to the vertex
    handler, which increments the vertex count and emits exactly one `v`
    record (warnings, if any, have a different kind). -/
theorem setD_kind (r : Rec) (a v : Nat) : (r.setD a v).kind = r.kind := by
  unfold Rec.setD
  split <;> rfl

theorem setDs_kind (r : Rec) (a : Nat) (xs : List Nat) : (setDs r a xs).kind = r.kind := by
  induction xs generalizing r a with
  | nil => rfl
  | cons v vs ih =>
      calc
        (setDs r a (v :: vs)).kind = (setDs (Rec.setD r a v) (a + 1) vs).kind := rfl
        _ = (Rec.setD r a v).kind := ih (Rec.setD r a v) (a + 1)
        _ = r.kind := setD_kind r a v

theorem lineM_v_records (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hplt : p < e) (he : e ≤ blk.length) (hat : AtTok blk p e)
    (hkw : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 21 1 = true) (hcap : σ.nv < LV)
    (hnotcomment : bAt blk p ≠ 35)
    (hroom : e - p ≤ LL ∧ e - p ≤ 2 ^ 30) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ r.2.1.nv = σ.nv + 1 ∧
      (r.2.2.filter (fun q => q.kind % 4294967296 = 1)).length = 1 := by
  have hskip : skipM blk p e = p := by
    unfold skipM
    apply upTo_stop
    by_cases hpe : p = e
    · omega
    · intro hcon
      have hf := hat.2 (by omega : p < e)
      cases hs : isSp (bAt blk p) <;> simp_all
  dsimp only
  unfold lineM
  simp only [hskip]
  rw [if_neg (by omega : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))]
  rw [if_neg (by omega : ¬ e ≤ p)]
  rw [if_neg hnotcomment]
  simp only [kwCodeM]
  rw [if_pos hkw]
  -- now in the `v` branch
  unfold vM
  by_cases hnv : LV ≤ σ.nv
  · omega
  · simp [hnv]
    have hw : ∀ w : Rec, w ∈ (if (realsM blk 8 (tokendM blk p e) e).1.length < 3 then [warnRec 1 σ.line] else []) →
        w.kind % 4294967296 ≠ (1 : Nat) := by
      intro w hw
      by_cases h3 : (realsM blk 8 (tokendM blk p e) e).1.length < 3 <;> simp [h3] at hw ⊢
      subst w
      simp [warnRec, recInit]
    have hwarn : (List.filter (fun q => decide (q.kind % 4294967296 = 1))
        (if (realsM blk 8 (tokendM blk p e) e).1.length < 3 then [warnRec 1 σ.line] else [])).length = 0 := by
      by_cases h3 : (realsM blk 8 (tokendM blk p e) e).1.length < 3
      · simp [h3, hw (warnRec 1 σ.line) (by simp [h3])]
      · simp [h3]
    have hvrec : (List.filter (fun q => decide (q.kind % 4294967296 = 1))
        [vRec (realsM blk 8 (tokendM blk p e) e).1]).length = 1 := by
      simp [vRec, recInit, setDs_kind]
    omega

end Obj.Core

namespace Obj.Core

/-- A keyword matcher with the wrong literal length fails. -/
theorem kwM_len_false (blk L : Obj.C.Block) (p e o wn wn' : Nat) (hp : p ≤ e)
    (hlen : e - p = wn') (hne : wn ≠ wn') : kwM blk L p e o wn = false := by
  cases hk : kwM blk L p e o wn with
  | false => rfl
  | true =>
      have ht := (kwM_true_iff blk L p e o wn hp).1 hk
      obtain ⟨h1, -⟩ := ht
      omega

/-- Literal block bytes for each keyword used by `kwCodeM`. -/
@[mc] theorem lit_vn : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (23 + i)) = kw "vn" := by decide
@[mc] theorem lit_vt : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (26 + i)) = kw "vt" := by decide

theorem kwM_vn_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 23 2 = true ↔ bytesOf blk p e = kw "vn" := by
  rw [kwM_true_iff blk Obj.C.Gen.literals p e 23 2 hp]
  constructor
  · rintro ⟨hlen, hb⟩
    have hlit : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (23 + i)) = kw "vn" := by decide
    simpa [hlen, hlit] using hb
  · intro h
    have hbl : (bytesOf blk p e).length = 2 := by rw [h]; decide
    have hlen : e - p = 2 := by simpa [bytesOf] using hbl
    refine ⟨hlen, ?_⟩
    have hlit : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (23 + i)) = kw "vn" := by decide
    simpa [hlen, hlit] using h

theorem kwM_vt_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 26 2 = true ↔ bytesOf blk p e = kw "vt" := by
  rw [kwM_true_iff blk Obj.C.Gen.literals p e 26 2 hp]
  constructor
  · rintro ⟨hlen, hb⟩
    have hlit : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (26 + i)) = kw "vt" := by decide
    simpa [hlen, hlit] using hb
  · intro h
    have hbl : (bytesOf blk p e).length = 2 := by rw [h]; decide
    have hlen : e - p = 2 := by simpa [bytesOf] using hbl
    refine ⟨hlen, ?_⟩
    have hlit : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (26 + i)) = kw "vt" := by decide
    simpa [hlen, hlit] using h

/-- Common `lineM` dispatch for `vn` / `vt`: the matching record is emitted and
    the corresponding counter increases by one. -/
theorem lineM_vn_records (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hplt : p < e) (he : e ≤ blk.length) (hat : AtTok blk p e)
    (hkw : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 23 2 = true)
    (hnotcomment : bAt blk p ≠ 35)
    (hroom : e - p ≤ LL ∧ e - p ≤ 2 ^ 30) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ r.2.1.nvn = σ.nvn + 1 ∧ r.2.2.length = 1 ∧ (∀ q ∈ r.2.2, q.kind % 4294967296 = 3) := by
  have hskip : skipM blk p e = p := by
    unfold skipM; apply upTo_stop
    by_cases hpe : p = e
    · omega
    · intro hcon
      have hf := hat.2 (by omega : p < e)
      cases hs : isSp (bAt blk p) <;> simp_all
  have hlen2 : tokendM blk p e - p = 2 := by
    have hb : bytesOf blk p (tokendM blk p e) = kw "vn" := (kwM_vn_iff blk p (tokendM blk p e) (tokendM_ge blk p e)).1 hkw
    have hbl : (bytesOf blk p (tokendM blk p e)).length = 2 := by rw [hb]; decide
    simpa [bytesOf] using hbl
  have hnotv : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 21 1 = false :=
    kwM_len_false blk Obj.C.Gen.literals p (tokendM blk p e) 21 1 2 (by omega) hlen2 (by decide)
  dsimp only
  unfold lineM
  simp only [hskip]
  rw [if_neg (by omega : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))]
  rw [if_neg (by omega : ¬ e ≤ p)]
  rw [if_neg hnotcomment]
  rw [show kwCodeM blk p (tokendM blk p e) = 2 by simp [kwCodeM, hnotv, hkw]]
  simp [vnRec, recInit, setDs_kind]

theorem lineM_vt_records (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hplt : p < e) (he : e ≤ blk.length) (hat : AtTok blk p e)
    (hkw : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 26 2 = true)
    (hnotcomment : bAt blk p ≠ 35)
    (hroom : e - p ≤ LL ∧ e - p ≤ 2 ^ 30) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ r.2.1.nvt = σ.nvt + 1 ∧ r.2.2.length = 1 ∧ (∀ q ∈ r.2.2, q.kind % 4294967296 = 2) := by
  have hskip : skipM blk p e = p := by
    unfold skipM; apply upTo_stop
    by_cases hpe : p = e
    · omega
    · intro hcon
      have hf := hat.2 (by omega : p < e)
      cases hs : isSp (bAt blk p) <;> simp_all
  have hlen2 : tokendM blk p e - p = 2 := by
    have hb : bytesOf blk p (tokendM blk p e) = kw "vt" := (kwM_vt_iff blk p (tokendM blk p e) (tokendM_ge blk p e)).1 hkw
    have hbl : (bytesOf blk p (tokendM blk p e)).length = 2 := by rw [hb]; decide
    simpa [bytesOf] using hbl
  have hnotv : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 21 1 = false :=
    kwM_len_false blk Obj.C.Gen.literals p (tokendM blk p e) 21 1 2 (by omega) hlen2 (by decide)
  dsimp only
  unfold lineM
  simp only [hskip]
  rw [if_neg (by omega : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))]
  rw [if_neg (by omega : ¬ e ≤ p)]
  rw [if_neg hnotcomment]
  have hbvt : bytesOf blk p (tokendM blk p e) = kw "vt" :=
    (kwM_vt_iff blk p (tokendM blk p e) (tokendM_ge blk p e)).1 hkw
  have hnotvn : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 23 2 = false := by
    cases hm : kwM blk Obj.C.Gen.literals p (tokendM blk p e) 23 2 with
    | false => rfl
    | true =>
        have hbvn := (kwM_vn_iff blk p (tokendM blk p e) (tokendM_ge blk p e)).1 hm
        have hcon : kw "vn" = kw "vt" := by rw [← hbvn, hbvt]
        simp [kw] at hcon
  rw [show kwCodeM blk p (tokendM blk p e) = 3 by simp [kwCodeM, hnotv, hnotvn, hkw]]
  simp [vtRec, recInit, setDs_kind]

end Obj.Core

namespace Obj.Core

/-- Generic form of `kwM_true_iff` for an arbitrary literal byte list. -/
theorem kwM_lit_iff (blk : Obj.C.Block) (p e o wn : Nat) (lit : List Nat) (hp : p ≤ e)
    (hlit : (List.range wn).map (fun i => bAt Obj.C.Gen.literals (o + i)) = lit) :
    kwM blk Obj.C.Gen.literals p e o wn = true ↔
      e - p = wn ∧ bytesOf blk p e = lit := by
  rw [kwM_true_iff blk Obj.C.Gen.literals p e o wn hp]
  rw [← hlit]

/-- A keyword matcher fails when its literal differs from the span bytes. -/
theorem bytesOf_length (blk : Obj.C.Block) (p e : Nat) : (bytesOf blk p e).length = e - p := by
  simp [bytesOf]

theorem kwM_lit_bytes_iff (blk : Obj.C.Block) (p e o wn : Nat) (lit : List Nat) (hp : p ≤ e)
    (hlit : (List.range wn).map (fun i => bAt Obj.C.Gen.literals (o + i)) = lit)
    (hll : lit.length = wn) :
    kwM blk Obj.C.Gen.literals p e o wn = true ↔ bytesOf blk p e = lit := by
  rw [kwM_lit_iff blk p e o wn lit hp hlit]
  constructor
  · rintro ⟨-, hb⟩
    exact hb
  · intro hb
    refine ⟨?_, hb⟩
    have : (bytesOf blk p e).length = lit.length := by rw [hb]
    rw [bytesOf_length, hll] at this
    exact this

theorem kwM_ne_of_bytes (blk : Obj.C.Block) (p e o wn : Nat) (lit lit' : List Nat) (hp : p ≤ e)
    (hlit : (List.range wn).map (fun i => bAt Obj.C.Gen.literals (o + i)) = lit)
    (hb : bytesOf blk p e = lit') (hne : lit' ≠ lit) :
    kwM blk Obj.C.Gen.literals p e o wn = false := by
  cases hk : kwM blk Obj.C.Gen.literals p e o wn with
  | false => rfl
  | true =>
      have ht := (kwM_lit_iff blk p e o wn lit hp hlit).1 hk
      have hEq : lit' = lit := by rw [← hb, ht.2]
      exact False.elim (hne hEq)

/-- Keyword byte literals used by `kwCodeM`. -/
theorem lit_f : (List.range 1).map (fun i => bAt Obj.C.Gen.literals (29 + i)) = kw "f" := by decide
theorem lit_g : (List.range 1).map (fun i => bAt Obj.C.Gen.literals (38 + i)) = kw "g" := by decide
theorem lit_o : (List.range 1).map (fun i => bAt Obj.C.Gen.literals (40 + i)) = kw "o" := by decide
theorem lit_s : (List.range 1).map (fun i => bAt Obj.C.Gen.literals (42 + i)) = kw "s" := by decide
theorem lit_usemtl : (List.range 6).map (fun i => bAt Obj.C.Gen.literals (44 + i)) = kw "usemtl" := by decide
theorem lit_mtllib : (List.range 6).map (fun i => bAt Obj.C.Gen.literals (51 + i)) = kw "mtllib" := by decide

theorem kwM_f_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 29 1 = true ↔ bytesOf blk p e = kw "f" :=
  kwM_lit_bytes_iff blk p e 29 1 (kw "f") hp lit_f (by decide)

theorem kwM_g_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 38 1 = true ↔ bytesOf blk p e = kw "g" :=
  kwM_lit_bytes_iff blk p e 38 1 (kw "g") hp lit_g (by decide)

theorem kwM_o_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 40 1 = true ↔ bytesOf blk p e = kw "o" :=
  kwM_lit_bytes_iff blk p e 40 1 (kw "o") hp lit_o (by decide)

theorem kwM_s_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 42 1 = true ↔ bytesOf blk p e = kw "s" :=
  kwM_lit_bytes_iff blk p e 42 1 (kw "s") hp lit_s (by decide)

theorem kwM_usemtl_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 44 6 = true ↔ bytesOf blk p e = kw "usemtl" :=
  kwM_lit_bytes_iff blk p e 44 6 (kw "usemtl") hp lit_usemtl (by decide)

theorem kwM_mtllib_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 51 6 = true ↔ bytesOf blk p e = kw "mtllib" :=
  kwM_lit_bytes_iff blk p e 51 6 (kw "mtllib") hp lit_mtllib (by decide)

end Obj.Core

namespace Obj.Core

/-- `scanIdxM` and `scanIntM` scan the same cursor and digits; the former
    returns a (sign, magnitude) pair, the latter the signed value. -/
theorem scanIdxM_signed (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    (match scanIdxM blk p e with
      | none => none
      | some (q, neg, mag) => some (q, if neg = 1 then -((mag : Nat) : Int) else (mag : Int))) =
      scanIntM blk p e := by
  unfold scanIdxM scanIntM
  by_cases hA : e ≤ skipM blk p e
  · simp [hA]
  · simp only [hA, ↓reduceIte]
    by_cases hD : digendM blk
        (if bAt blk (skipM blk p e) = 43 ∨ bAt blk (skipM blk p e) = 45
          then skipM blk p e + 1 else skipM blk p e) e =
        (if bAt blk (skipM blk p e) = 43 ∨ bAt blk (skipM blk p e) = 45
          then skipM blk p e + 1 else skipM blk p e)
    · simp [hD]
    · simp [hD]

end Obj.Core

namespace Obj.Core

end Obj.Core

namespace Obj.Core

/-- `digvalSatM` with an arbitrary starting accumulator. -/
def digSatAcc (blk : Obj.C.Block) (p q a : Nat) : Nat :=
  foldUp (fun _ => true) (satStep blk) p q a

theorem digSatAcc_eq_fold (blk : Obj.C.Block) (p q a : Nat) (hpq : p ≤ q) (ha : a ≤ 2147483647) :
    digSatAcc blk p q a = (bytesOf blk p q).foldl scanIntStep a := by
  induction hlen : q - p using Nat.strongRecOn generalizing p a with
  | _ d ih =>
      by_cases hpe : p = q
      · subst q
        simp [digSatAcc, foldUp, bytesOf]
      · have hlt : p < q := by omega
        rw [bytesOf_cons blk p q hlt]
        simp only [List.foldl_cons]
        unfold digSatAcc
        rw [foldUp_step (fun _ => true) (satStep blk) p q a (by simp [hlt])]
        have hstep : satStep blk a p = scanIntStep a (bAt blk p) := by
          unfold satStep scanIntStep
          by_cases h : a < 2147483647
          · simp [h, Nat.min_comm]
          · have haeq : a = 2147483647 := by omega
            subst a
            simp only [if_neg h]
            rw [Nat.min_eq_left]
            exact Nat.le_trans (by decide : 2147483647 ≤ 21474836470) (Nat.le_add_right _ _)
        rw [hstep]
        have hrec := ih (q - (p + 1)) (by omega) (p + 1) (scanIntStep a (bAt blk p)) (by omega) (by exact Nat.min_le_left _ _) rfl
        unfold digSatAcc at hrec
        rw [← hrec]

theorem digvalSatM_eq_fold (blk : Obj.C.Block) (p q : Nat) (hpq : p ≤ q) :
    digvalSatM blk p q = (bytesOf blk p q).foldl scanIntStep 0 := by
  unfold digvalSatM
  simpa [digSatAcc] using digSatAcc_eq_fold blk p q 0 hpq

end Obj.Core

namespace Obj.Core

theorem isDg_eq_scanDigit (c : Nat) : isDg c = scanDigit c := by
  simp [isDg, scanDigit]

/-- The C digit cursor is `p` plus the length of the pure digit prefix. -/
theorem digendM_eq_take (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    digendM blk p e = p + ((bytesOf blk p e).takeWhile scanDigit).length := by
  induction hlen : e - p using Nat.strongRecOn generalizing p with
  | _ d ih =>
      by_cases hpe : p = e
      · subst e
        simp [digendM, upTo_self, bytesOf]
      · have hlt : p < e := by omega
        by_cases hdg : isDg (bAt blk p) = true
        · unfold digendM
          rw [upTo_step (fun x => isDg (bAt blk x)) p e ⟨hlt, hdg⟩]
          rw [bytesOf_cons blk p e hlt]
          simp only [List.takeWhile_cons]
          rw [if_pos (by simpa [isDg_eq_scanDigit] using hdg)]
          simp only [List.length_cons]
          have hrec := ih (e - (p + 1)) (by omega) (p + 1) (by omega) rfl
          unfold digendM at hrec
          omega
        · unfold digendM
          rw [upTo_stop (fun x => isDg (bAt blk x)) p e (by simpa [hlt, hdg])]
          rw [bytesOf_cons blk p e hlt]
          simp only [List.takeWhile_cons]
          rw [if_neg (by simpa [isDg_eq_scanDigit] using hdg)]
          simp

end Obj.Core

namespace Obj.Core

theorem bytesOf_take_prefix (blk : Obj.C.Block) (p q e : Nat) (hpq : p ≤ q) (hqe : q ≤ e) :
    (bytesOf blk p e).take (q - p) = bytesOf blk p q := by
  have hsp := bytesOf_split blk p q e hpq hqe
  rw [← bytesOf_length blk p q]
  rw [← hsp]
  exact List.take_left

end Obj.Core

namespace Obj.Core

end Obj.Core

namespace Obj.Core

theorem i32rep_neg (v : Nat) (hv : v ≤ 2147483647) :
    i32rep (-(v : Int)) = (2 ^ 32 - v) % 2 ^ 32 := by
  unfold i32rep Obj.C.IntTy.wrap
  simp only [Obj.C.IntTy.modulus]
  by_cases h0 : v = 0
  · subst v
    simp
  · have hcast : ((2 : Nat) ^ 32 : Int) = (2 : Int) ^ 32 := by decide
    change ((-(v : Int)) % (2 : Int) ^ 32).toNat = (2 ^ 32 - v) % 2 ^ 32
    have h1 : (-(v : Int)) % (2 : Int) ^ 32 = (2 : Int) ^ 32 - (v : Int) := by omega
    rw [h1]
    have h2 : ((2 : Int) ^ 32 - (v : Int)).toNat = (2 : Nat) ^ 32 - v := by omega
    rw [h2]
    rw [Nat.mod_eq_of_lt]
    omega

end Obj.Core

namespace Obj.Core

theorem i32rep_nat (v : Nat) : i32rep (v : Int) = v % 2 ^ 32 := by
  unfold i32rep Obj.C.IntTy.wrap
  simp only [Obj.C.IntTy.modulus]
  change (((v : Int) % (2 : Int) ^ 32).toNat) = v % 2 ^ 32
  have hy : 0 ≤ (2 : Int) ^ 32 := by decide
  rw [Int.toNat_emod (by omega) hy]
  have hcast : ((2 : Int) ^ 32).toNat = 2 ^ 32 := by decide
  rw [hcast]
  simp

end Obj.Core

namespace Obj.Core

private theorem i32rep_neg_one : i32rep (-1 : Int) = 4294967295 := by
  have h := i32rep_neg 1 (by omega : 1 ≤ 2147483647)
  rw [show (-1 : Int) = -((1 : Nat) : Int) by rfl, h]

theorem fixM_stored (neg mag n : Nat) (hneg : neg ≤ 1) (hmag : mag ≤ 2147483647) :
    let z : Int := if neg = 1 then -((mag : Nat) : Int) else (mag : Int)
    ((fixM neg mag n).1 = (resolveIndex z n).isSome) ∧
      ((fixM neg mag n).2 = i32rep (storedIndex z n)) := by
  unfold fixM
  by_cases h0 : mag = 0
  · subst mag
    have hz : (if neg = 1 then -((0 : Nat) : Int) else ((0 : Nat) : Int)) = 0 := by split <;> simp
    simp [hz, resolveIndex, storedIndex, i32rep_neg_one]
  · by_cases hn0 : neg = 0
    · subst neg
      simp only [if_false, ↓reduceIte, h0]
      have hposNat : 0 < mag := by omega
      have hpos : 0 < (mag : Int) := by omega
      have hmcast : (mag : Int) - 1 = ((mag - 1 : Nat) : Int) := by omega
      simp [resolveIndex, storedIndex, h0, hposNat, hpos, hmcast, i32rep_nat]
    · have hn1 : neg = 1 := by omega
      subst neg
      simp only [if_true, ↓reduceIte]
      by_cases hlt : n < mag
      · have hzneg : ¬ (0 ≤ (n : Int) + -((mag : Nat) : Int)) := by omega
        have hznotpos : ¬ 0 < -((mag : Nat) : Int) := by omega
        have hznotzero : -((mag : Nat) : Int) ≠ 0 := by omega
        have hmnotneg : ¬ (mag : Int) < 0 := by omega
        have hposNat : 0 < mag := by omega
        simp [h0, hlt, resolveIndex, storedIndex, hzneg, hznotpos, hznotzero, hmnotneg, hposNat, i32rep_neg_one]
      · have hzpos : 0 ≤ (n : Int) + -((mag : Nat) : Int) := by omega
        have hznotpos : ¬ 0 < -((mag : Nat) : Int) := by omega
        have hznotzero : -((mag : Nat) : Int) ≠ 0 := by omega
        have hmnotneg : ¬ (mag : Int) < 0 := by omega
        have hposNat : 0 < mag := by omega
        have hncast : (n : Int) + -((mag : Nat) : Int) = ((n - mag : Nat) : Int) := by omega
        simp [h0, hlt, resolveIndex, storedIndex, hzpos, hznotpos, hznotzero, hmnotneg, hposNat, hncast, i32rep_nat]


theorem scanInt_pure_of_none (blk : Obj.C.Block) (p e : Nat) (hp : p < e)
    (he : e ≤ blk.length) (hat : AtTok blk p e) (h : scanIntM blk p e = none) :
    scanInt (bytesOf blk p e) 0 = (false, 0, 0) := by
  have hskip : skipM blk p e = p := by
    unfold skipM; apply upTo_stop
    intro hcon
    have hf := hat.2 hp
    cases hs : isSp (bAt blk p) <;> simp_all
  have hnsp : scanSpace (bAt blk p) = false := by
    simpa [isSp_eq_scanSpace] using hat.2 hp
  unfold scanIntM at h
  rw [hskip] at h
  simp only [↓reduceIte] at h
  by_cases hsign : bAt blk p = 43 ∨ bAt blk p = 45
  · simp [hsign] at h
    have hdigend : digendM blk (p + 1) e = p + 1 := h hp
    unfold scanInt
    rw [bytesOf_cons blk p e hp]
    simp [hnsp, hsign]
    have hd : (bytesOf blk (p + 1) e).takeWhile scanDigit = [] := by
      have hg := digendM_eq_take blk (p + 1) e (by omega)
      rw [hdigend] at hg
      have hlen : ((bytesOf blk (p + 1) e).takeWhile scanDigit).length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero hlen
    cases hL : bytesOf blk (p + 1) e with
    | nil => simp
    | cons b bs =>
        have hnondig : scanDigit b = false := by
          have ht : (b :: bs).takeWhile scanDigit = [] := by simpa [hL] using hd
          cases hb : scanDigit b <;> simp [hb] at ht ⊢
        simp [hL, hnondig, scanIntDigits]
  · simp [hsign] at h
    have hdigend : digendM blk p e = p := h hp
    unfold scanInt
    rw [bytesOf_cons blk p e hp]
    have hlen : ((bytesOf blk p e).takeWhile scanDigit).length = 0 := by
      have hg := digendM_eq_take blk p e (by omega)
      rw [hdigend] at hg
      omega
    have hd0 : (bytesOf blk p e).takeWhile scanDigit = [] := List.eq_nil_of_length_eq_zero hlen
    rw [bytesOf_cons blk p e hp] at hd0
    have hnondig : scanDigit (bAt blk p) = false := by
      cases hb : scanDigit (bAt blk p) <;> simp [hb] at hd0 ⊢
    simp [hnsp, hsign, hnondig, scanIntDigits]



theorem scanDigits_takeWhile (bytes : List Nat) (acc : Nat) :
    scanDigits bytes acc = scanDigits (bytes.takeWhile scanDigit) acc := by
  induction bytes generalizing acc with
  | nil => rfl
  | cons b bs ih =>
      by_cases hb : scanDigit b = true
      · simp [List.takeWhile_cons, hb, scanDigits, ih]
      · have hb' : ¬(48 ≤ b ∧ b ≤ 57) := by simpa [scanDigit] using hb
        simp [List.takeWhile_cons, hb, scanDigits, hb']

theorem scanInt_pure_of_some (blk : Obj.C.Block) (p e : Nat) (hp : p < e)
    (he : e ≤ blk.length) (hat : AtTok blk p e) {q : Nat} {z : Int}
    (h : scanIntM blk p e = some (q, z)) :
    scanInt (bytesOf blk p e) 0 = (true, z, q - p) := by
  have hskip : skipM blk p e = p := by
    unfold skipM; apply upTo_stop
    intro hcon
    have hf := hat.2 hp
    cases hs : isSp (bAt blk p) <;> simp_all
  have hnsp : scanSpace (bAt blk p) = false := by
    simpa [isSp_eq_scanSpace] using hat.2 hp
  unfold scanIntM at h
  rw [hskip] at h
  simp only [↓reduceIte] at h
  by_cases hsign : bAt blk p = 43 ∨ bAt blk p = 45
  · simp [hsign] at h
    rcases h with ⟨_, hnodig, hqeq, hz⟩
    subst q
    let q := digendM blk (p+1) e
    have hge : p+1 ≤ q := digendM_ge blk (p+1) e
    have hle : q ≤ e := digendM_le blk (p+1) e (by omega)
    have hg := digendM_eq_take blk (p+1) e (by omega)
    have hpref := bytesOf_take_prefix blk (p+1) q e hge hle
    have hlen : q - (p+1) = ((bytesOf blk (p+1) e).takeWhile scanDigit).length := by
      dsimp [q]
      rw [hg]
      omega
    rw [hlen] at hpref
    have htwd := List.takeWhile_append_dropWhile (p := scanDigit) (l := bytesOf blk (p+1) e)
    rw [← (List.takeWhile_append_dropWhile (p := scanDigit) (l := bytesOf blk (p + 1) e))] at hpref
    have hidx : (List.takeWhile scanDigit
          (List.takeWhile scanDigit (bytesOf blk (p + 1) e) ++
            List.dropWhile scanDigit (bytesOf blk (p + 1) e))).length =
        (List.takeWhile scanDigit (bytesOf blk (p + 1) e)).length := by simp
    rw [hidx] at hpref
    rw [List.take_append_of_le_length (by omega)] at hpref
    rw [List.take_length] at hpref
    have hdq : bytesOf blk (p+1) q = (bytesOf blk (p+1) e).takeWhile scanDigit := hpref.symm
    have hmag : digvalSatM blk (p+1) q = scanIntFold (bytesOf blk (p+1) e) 0 := by
      rw [digvalSatM_eq_fold blk (p+1) q (by omega), hdq]
      rfl
    have hmag2 : scanIntFold (bytesOf blk (p+1) e) 0 =
        (scanDigits ((bytesOf blk (p+1) e).takeWhile scanDigit) 0).2 := by
      rw [← scanDigits_value_exact, scanDigits_takeWhile]
    have hcount : (scanDigits (bytesOf blk (p+1) e) 0).1 =
        ((bytesOf blk (p+1) e).takeWhile scanDigit).length := scanDigits_count_exact _ _
    unfold scanInt
    rw [bytesOf_cons blk p e hp]
    simp [hnsp, hsign, scanIntDigits, scanIntSignedValue, hmag, hmag2, hcount, hz]
    cases hL : bytesOf blk (p + 1) e with
    | nil =>
        have hdg : digendM blk (p + 1) e = p + 1 := by
          rw [digendM_eq_take blk (p + 1) e (by omega)]
          simp [hL]
        exact (hnodig hdg).elim
    | cons b bs =>
        have hb : scanDigit b = true := by
          have hgL := digendM_eq_take blk (p + 1) e (by omega)
          rw [hL] at hgL
          cases hbx : scanDigit b <;> simp [hbx] at hgL ⊢
          · exact (hnodig hgL).elim
        have hmag3 : digvalSatM blk (p + 1) (digendM blk (p + 1) e) = (scanDigits (b :: bs) 0).2 := by
          rw [hmag, hmag2]
          simp [hL, hb]
          exact congrArg Prod.snd (by simpa [hb] using (scanDigits_takeWhile (b :: bs) 0).symm)
        have hz' : (if bAt blk p = 45 then -((scanDigits (b :: bs) 0).2 : Int)
            else ((scanDigits (b :: bs) 0).2 : Int)) = z := by
          simpa [hmag3] using hz
        have hg' : digendM blk (p + 1) e = p + 1 + ((List.takeWhile scanDigit bs).length + 1) := by
          simpa [hL, hb] using hg
        simp [hz', hb]
        omega
  · simp [hsign] at h
    rcases h with ⟨_, hnodig, hqeq, hz⟩
    subst q
    let q := digendM blk p e
    have hge : p ≤ q := digendM_ge blk p e
    have hle : q ≤ e := digendM_le blk p e (by omega)
    have hg := digendM_eq_take blk p e (by omega)
    have hpref := bytesOf_take_prefix blk p q e hge hle
    have hlen : q - p = ((bytesOf blk p e).takeWhile scanDigit).length := by
      dsimp [q]
      rw [hg]
      omega
    rw [hlen] at hpref
    rw [← (List.takeWhile_append_dropWhile (p := scanDigit) (l := bytesOf blk p e))] at hpref
    have hidx : (List.takeWhile scanDigit
          (List.takeWhile scanDigit (bytesOf blk p e) ++
            List.dropWhile scanDigit (bytesOf blk p e))).length =
        (List.takeWhile scanDigit (bytesOf blk p e)).length := by simp
    rw [hidx] at hpref
    rw [List.take_append_of_le_length (by omega)] at hpref
    rw [List.take_length] at hpref
    have hdq : bytesOf blk p q = (bytesOf blk p e).takeWhile scanDigit := hpref.symm
    have hmag : digvalSatM blk p q = scanIntFold (bytesOf blk p e) 0 := by
      rw [digvalSatM_eq_fold blk p q (by omega), hdq]
      rfl
    have hmag2 : scanIntFold (bytesOf blk p e) 0 =
        (scanDigits ((bytesOf blk p e).takeWhile scanDigit) 0).2 := by
      rw [← scanDigits_value_exact, scanDigits_takeWhile]
    unfold scanInt
    simp [hnsp, hsign, scanIntDigits, scanIntSignedValue, hmag, hmag2, hz]
    cases hL : bytesOf blk p e with
    | nil =>
        have hdg : digendM blk p e = p := by
          rw [digendM_eq_take blk p e (by omega)]
          simp [hL]
        exact (hnodig hdg).elim
    | cons b bs =>
        have hb : scanDigit b = true := by
          have hgL := digendM_eq_take blk p e (by omega)
          rw [hL] at hgL
          cases hbx : scanDigit b <;> simp [hbx] at hgL ⊢
          · exact (hnodig hgL).elim
        have hmag3 : digvalSatM blk p (digendM blk p e) = (scanDigits (b :: bs) 0).2 := by
          rw [hmag, hmag2]
          simp [hL, hb]
          exact congrArg Prod.snd (by simpa [hb] using (scanDigits_takeWhile (b :: bs) 0).symm)
        have hnot45 : bAt blk p ≠ 45 := by
          intro h45
          exact hsign (Or.inr h45)
        have hz' : ((scanDigits (b :: bs) 0).2 : Int) = z := by
          simpa [hmag3, hnot45] using hz
        have hb_eq : b = bAt blk p := by
          rw [bytesOf_cons blk p e hp] at hL
          cases hL
          rfl
        subst b
        simp [hnsp, hsign, hz', hb]
        have hg' : digendM blk p e = p + ((List.takeWhile scanDigit bs).length + 1) := by
          simpa [hL, hb] using hg
        have hcount' : (scanDigits (bAt blk p :: bs) 0).fst =
            (List.takeWhile scanDigit bs).length + 1 := by
          rw [scanDigits_count_exact]
          simp [hb]
        constructor
        · intro hp45
          exact False.elim (hsign (Or.inr hp45))
        · rw [hcount', hg']
          omega


theorem scanIntM_eq_scanInt (blk : Obj.C.Block) (p e : Nat) (hp : p < e)
    (he : e ≤ blk.length) (hat : AtTok blk p e) :
    match scanIntM blk p e with
    | none => scanInt (bytesOf blk p e) 0 = (false, 0, 0)
    | some (q, z) => scanInt (bytesOf blk p e) 0 = (true, z, q - p) := by
  cases h : scanIntM blk p e with
  | none => simpa [h] using scanInt_pure_of_none blk p e hp he hat h
  | some r =>
      simpa [h] using scanInt_pure_of_some blk p e hp he hat (q := r.1) (z := r.2) h

end Obj.Core

namespace Obj.Core

def signed32' (x : Nat) : Int := if x < 2147483648 then (x : Int) else (x : Int) - 4294967296

/-- The signed interpretation of the stored 32-bit representation recovers
    any index in the signed 32-bit range. -/
theorem signed32_i32rep (z : Int) (hlo : -2147483647 ≤ z) (hhi : z < 2147483648) :
    signed32' (i32rep z) = z := by
  by_cases hz : 0 ≤ z
  · have hzcast : z = (z.toNat : Int) := by omega
    have hzN : (i32rep z) = z.toNat := by
      rw [show i32rep z = i32rep (z.toNat : Int) from congrArg i32rep hzcast]
      rw [i32rep_nat]
      rw [Nat.mod_eq_of_lt (by omega : z.toNat < 2 ^ 32)]
    rw [hzN]
    have hzlt : z.toNat < 2147483648 := by omega
    have hzt : (z.toNat : Int) = z := by omega
    rw [signed32']
    simp [hzlt, hzt]
  · have hzneg : z < 0 := by omega
    have hm : -z ≤ 2147483647 := by omega
    have hm0 : -z ≠ 0 := by omega
    let m : Nat := (-z).toNat
    have hmcast : (m : Int) = -z := by
      simp [m, Int.toNat_of_nonneg (by omega : 0 ≤ -z)]
    have hz_eq : z = -((m : Int)) := by omega
    have hi : i32rep z = (2 ^ 32 - m) % 2 ^ 32 := by
      rw [hz_eq]
      exact i32rep_neg m (by omega)
    rw [hi]
    have hmpos : 0 < m := by omega
    have hmlt : m < 2 ^ 32 := by omega
    have hmod : (2 ^ 32 - m) % 2 ^ 32 = 2 ^ 32 - m := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hge2 : 2147483648 ≤ 2 ^ 32 - m := by omega
    -- signed32 of a large value subtracts 2^32
    rw [signed32']
    simp only [if_neg (by omega : ¬ 2 ^ 32 - m < 2147483648)]
    have hcast : ((2 ^ 32 - m : Nat) : Int) = 4294967296 - (m : Int) := by omega
    rw [hcast, hmcast]
    omega


/-- scanIdxM success determines the pure scanInt result. -/
theorem scanIdxM_scanInt_some (blk : Obj.C.Block) (q te : Nat) (hq : q ≤ te) (he : te ≤ blk.length)
    (hat : AtTok blk q te) {q' neg mag : Nat}
    (h : scanIdxM blk q te = some (q', neg, mag)) :
    scanInt (bytesOf blk q te) 0 =
      (true, (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)), q' - q) := by
  have hs0 := scanIdxM_signed blk q te hq
  rw [h] at hs0
  have hs : scanIntM blk q te = some (q', if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) := hs0.symm
  by_cases hqt : q = te
  · subst te
    have hnone : scanIdxM blk q q = none := by simp [scanIdxM, skipM, upTo_self]
    rw [hnone] at h
    cases h
  · have hlt : q < te := by omega
    exact scanInt_pure_of_some blk q te hlt he hat hs

/-- scanIdxM failure determines the pure scanInt failure. -/
theorem scanIdxM_scanInt_none (blk : Obj.C.Block) (q te : Nat) (hq : q ≤ te) (he : te ≤ blk.length)
    (hat : AtTok blk q te) (h : scanIdxM blk q te = none) :
    scanInt (bytesOf blk q te) 0 = (false, 0, 0) := by
  have hs0 := scanIdxM_signed blk q te hq
  rw [h] at hs0
  have hs : scanIntM blk q te = none := hs0.symm
  by_cases hqt : q = te
  · subst te
    simp [scanInt, bytesOf]
  · have hlt : q < te := by omega
    exact scanInt_pure_of_none blk q te hlt he hat hs



theorem bytesOf_drop (blk : Obj.C.Block) (q e k : Nat) (hk : q + k ≤ e) :
    (bytesOf blk q e).drop k = bytesOf blk (q + k) e := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ] at hk
      rw [bytesOf_cons blk q e (by omega)]
      rw [List.drop_cons (by omega : 0 < k + 1)]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (q + 1) (by omega)

theorem bytesOf_get (blk : Obj.C.Block) (q e k : Nat) (hk : q + k < e) :
    (bytesOf blk q e)[k]? = some (bAt blk (q + k)) := by
  induction k generalizing q with
  | zero =>
      rw [bytesOf_cons blk q e (by omega)]
      simp
  | succ k ih =>
      rw [bytesOf_cons blk q e (by omega)]
      simp only [List.getElem?_cons_succ]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (q + 1) (by omega)


theorem cornerPartM_eq_scanIdx (blk : Obj.C.Block) (q te num : Nat) (hq : q ≤ te)
    (he : te ≤ blk.length) (hns : q < te → isSp (bAt blk q) = false)
    (hnum : num < 2147483648) :
    let r := cornerPartM blk q te num
    let s := scanIdx (bytesOf blk q te) 0 num
    r.1 = q + s.2 ∧
      (match r.2 with | none => s.1 = -1 | some v => signed32' v = s.1) := by
  unfold cornerPartM
  by_cases hend : te ≤ q
  · have hqt : q = te := by omega
    subst te
    simp [scanIdx, bytesOf, scanInt]
  · have hlt : q < te := by omega
    have hnsp : isSp (bAt blk q) = false := hns hlt
    by_cases hslash : bAt blk q = 47
    · have h47 : scanSpace (47 : Nat) = false := by decide
      have h47d : scanDigit (47 : Nat) = false := by decide
      simp [hslash, hnsp, scanIdx, scanInt, bytesOf_cons blk q te hlt, scanIntDigits, h47, h47d]
    · simp [hend, hslash]
      cases hs : scanIdxM blk q te with
      | none =>
          have hsi := scanIdxM_scanInt_none blk q te hq he ⟨by omega, hns⟩ hs
          simp [hs, scanIdx, hsi]
      | some r =>
          rcases r with ⟨r', neg, mag⟩
          have hsi := scanIdxM_scanInt_some blk q te hq he ⟨by omega, hns⟩ hs
          have hbounds := scanIdxM_bounds blk q te r' neg mag hs hq
          have hq_le_r : q ≤ r' := scanIdxM_ge blk q te r' neg mag hs
          have hzrange := scanInt_success_value_range (bytesOf blk q te) 0 hsi
          have hzlo : -(2147483647 : Int) ≤ (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) := by
            simpa [hsi] using hzrange.1
          have hzhi0 : (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) ≤ 2147483647 := by
            simpa [hsi] using hzrange.2
          have hzhi : (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) < 2147483648 := by omega
          have hfix := fixM_stored neg mag num hbounds.1 hbounds.2.1
          dsimp only at hfix
          have hfix2 : (fixM neg mag num).2 = i32rep (storedIndex
              (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) num) := hfix.2
          simp [hs, scanIdx, hsi, hfix2]
          constructor
          · omega
          · have hstlo0 : -1 ≤ storedIndex (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) num :=
              storedIndex_ge _ _
            have hstlo : -2147483647 ≤ storedIndex (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) num := by omega
            have hnumi : (num : Int) < 2147483648 := by omega
            have hsthi : storedIndex (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) num < 2147483648 :=
              by
                have hni : (num : Int) < 2147483648 := by omega
                unfold storedIndex resolveIndex
                by_cases hp : 0 < (if neg = 1 then -((mag : Nat) : Int) else (mag : Int))
                · simp [hp]
                  omega
                · by_cases hz0 : (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) = 0
                  · simp [hp, hz0]
                  · by_cases hnpos : 0 ≤ (num : Int) + (if neg = 1 then -((mag : Nat) : Int) else (mag : Int))
                    · simp [hp, hz0, hnpos]
                      omega
                    · simp [hp, hz0, hnpos]
            exact signed32_i32rep _ hstlo hsthi


theorem skipM_idem (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    skipM blk (skipM blk p e) e = skipM blk p e := by
  let q := skipM blk p e
  have hqle : q ≤ e := by simpa [q] using skipM_le blk p e hp
  have h : skipM blk q e = q := by
    unfold skipM
    apply upTo_stop
    by_cases hqe : e ≤ q
    · intro hcon
      omega
    · have hns := skipM_ns blk p e (by omega : skipM blk p e < e)
      intro hcon
      have ht : isSp (bAt blk (skipM blk p e)) = true := by simpa [q] using hcon.2
      rw [ht] at hns
      cases hns
  simpa [q] using h


def cornerTailPure (tok : List Nat) (nvt nvn : Nat) : Int × Int × Nat :=
  let r := scanIdx tok 1 nvt
  let n := if tok[r.2]? == some 47 then (scanIdx tok (r.2 + 1) nvn).1 else -1
  (r.1, n, r.2)

theorem cornerTailM_eq (blk : Obj.C.Block) (q e nvt nvn : Nat) (hq : q < e)
    (he : e ≤ blk.length) (hslash : bAt blk q = 47)
    (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648)
    (hns1 : q + 1 < e → isSp (bAt blk (q + 1)) = false)
    (hnoblank : ∀ k, q + 1 ≤ k → k < e → isSp (bAt blk k) = false) :
    let t := cornerTailM blk q e nvt nvn
    let p := cornerTailPure (bytesOf blk q e) nvt nvn
    (match t.1 with | none => p.1 = -1 | some v => signed32' v = p.1) ∧
    (match t.2 with | none => p.2.1 = -1 | some v => signed32' v = p.2.1) := by
  let tok := bytesOf blk q e
  let cp := cornerPartM blk (q + 1) e nvt
  let s := scanIdx (bytesOf blk (q + 1) e) 0 nvt
  have hcp := cornerPartM_eq_scanIdx blk (q + 1) e nvt (by omega) he
    (fun hlt => hns1 (by omega)) hnvt
  dsimp only at hcp
  have htokdrop : tok.drop 1 = bytesOf blk (q + 1) e := by
    simpa [tok] using bytesOf_drop blk q e 1 (by omega)
  have hsidx : scanIdx tok 1 nvt = (s.1, 1 + s.2) := by
    rw [scanIdx_drop, htokdrop]
  have hcp_cur : cp.1 = q + (scanIdx tok 1 nvt).2 := by
    rw [hsidx]
    simpa [cp, s, Nat.add_assoc] using hcp.1
  have hcp_val : match cp.2 with
      | none => (scanIdx tok 1 nvt).1 = -1
      | some v => signed32' v = (scanIdx tok 1 nvt).1 := by
    cases hcn : cp.2 with
    | none =>
        have h := hcp.2
        simp [cp, hcn] at h
        simpa [cp, hcn, s, hsidx] using h
    | some v =>
        have h := hcp.2
        simpa [cp, hcn, s, hsidx] using h
  by_cases hend : e ≤ cp.1
  · have hnone : tok[(scanIdx tok 1 nvt).2]? = none := by
      exact List.getElem?_eq_none (by
        rw [show tok.length = e - q by simpa [tok] using bytesOf_length blk q e]
        omega)
    unfold cornerTailM cornerTailPure
    rw [if_neg (by omega : ¬ e ≤ q)]
    simp [hslash, cp, hend, hnone]
    constructor
    · simpa [tok] using hcp_val
    · intro hcon
      have hn : (bytesOf blk q e)[(scanIdx (bytesOf blk q e) 1 nvt).2]? = none := by simpa [tok] using hnone
      rw [hn] at hcon
      cases hcon
  · by_cases hslash2 : bAt blk cp.1 = 47
    · have hget : tok[(scanIdx tok 1 nvt).2]? = some 47 := by
        have hidx : cp.1 - q = (scanIdx tok 1 nvt).2 := by omega
        rw [← hidx]
        simpa [tok, hslash2, Nat.add_sub_of_le (by omega : q ≤ cp.1)] using bytesOf_get blk q e (cp.1 - q) (by omega)
      have hdrop : tok.drop ((scanIdx tok 1 nvt).2 + 1) = bytesOf blk (cp.1 + 1) e := by
        have hd := bytesOf_drop blk q e ((scanIdx tok 1 nvt).2 + 1) (by omega)
        have hqadd : q + ((scanIdx tok 1 nvt).2 + 1) = cp.1 + 1 := by omega
        rw [hqadd] at hd
        simpa [tok] using hd
      let cn := cornerPartM blk (cp.1 + 1) e nvn
      let sn := scanIdx (bytesOf blk (cp.1 + 1) e) 0 nvn
      have hcnpart := cornerPartM_eq_scanIdx blk (cp.1 + 1) e nvn (by omega) he
        (fun hlt => hnoblank (cp.1 + 1) (by omega) (by omega)) hnvn
      dsimp only at hcnpart
      have hsnidx : scanIdx tok ((scanIdx tok 1 nvt).2 + 1) nvn =
          (sn.1, (scanIdx tok 1 nvt).2 + 1 + sn.2) := by
        rw [scanIdx_drop, hdrop]
      have hcn_val : match cn.2 with
          | none => (scanIdx tok ((scanIdx tok 1 nvt).2 + 1) nvn).1 = -1
          | some v => signed32' v = (scanIdx tok ((scanIdx tok 1 nvt).2 + 1) nvn).1 := by
        cases hcv : cn.2 with
        | none =>
            have h := hcnpart.2
            simp [cn, hcv] at h
            simpa [cn, hcv, sn, hsnidx] using h
        | some v =>
            have h := hcnpart.2
            simpa [cn, hcv, sn, hsnidx] using h
      unfold cornerTailM cornerTailPure
      rw [if_neg (by omega : ¬ e ≤ q)]
      simp [hslash, cp, hend, hslash2, hget, hsnidx, cn]
      have hget' : (bytesOf blk q e)[(scanIdx (bytesOf blk q e) 1 nvt).2]? = some 47 := by simpa [tok] using hget
      constructor
      · simpa [tok] using hcp_val
      · simp [hget'] at hcn_val ⊢
        have hsn_fst : (scanIdx (bytesOf blk q e) ((scanIdx (bytesOf blk q e) 1 nvt).2 + 1) nvn).1 = sn.1 := by
          simpa [tok] using congrArg Prod.fst hsnidx
        rw [hsn_fst]
        simpa [cp, cn, tok, hsnidx] using hcn_val
    · have hget : tok[(scanIdx tok 1 nvt).2]? = some (bAt blk cp.1) := by
        have hidx : cp.1 - q = (scanIdx tok 1 nvt).2 := by omega
        rw [← hidx]
        simpa [tok, hslash2, Nat.add_sub_of_le (by omega : q ≤ cp.1)] using bytesOf_get blk q e (cp.1 - q) (by omega)
      unfold cornerTailM cornerTailPure
      rw [if_neg (by omega : ¬ e ≤ q)]
      simp [hslash, cp, hend, hslash2, hget]
      constructor
      · simpa [tok] using hcp_val
      · have hget' : (bytesOf blk q e)[(scanIdx (bytesOf blk q e) 1 nvt).2]? = some (bAt blk cp.1) := by simpa [tok] using hget
        intro hc
        rw [hget'] at hc
        simp [hslash2] at hc


end Obj.Core
namespace Obj

theorem storedIndex_lt_of (idx : Int) (n : Nat) (hidx : idx ≤ 2147483647) (hn : n < 2147483648) :
    storedIndex idx n < 2147483648 := by
  have hni : (n : Int) < 2147483648 := by omega
  unfold storedIndex resolveIndex
  by_cases hp : 0 < idx
  · simp [hp]
    omega
  · by_cases hz : idx = 0
    · simp [hp, hz]
    · by_cases hn' : 0 ≤ (n : Int) + idx
      · simp [hp, hz, hn']
        omega
      · simp [hp, hz, hn']



end Obj

namespace Obj.Core

theorem parseCornerN_vertex (tok : List Nat) (nv nvt nvn : Nat) :
    match scanInt tok 0 with
    | (false, _, _) => parseCornerN tok nv nvt nvn = (Idx.none, false)
    | (true, vi, c) =>
        (parseCornerN tok nv nvt nvn).1.v = storedIndex vi nv ∧
        (parseCornerN tok nv nvt nvn).2 = (resolveIndex vi nv).isSome := by
  unfold parseCornerN
  cases hs : scanInt tok 0 with
  | mk f rest =>
      rcases rest with ⟨vi, c⟩
      cases f
      · simp [hs]
      · by_cases hslash : tok[c]? == some 47 <;> simp [hs, hslash]


theorem cornerIdx_vertex (blk : Obj.C.Block) (q e nv nvt nvn : Nat) (hq : q < e)
    (he : e ≤ blk.length) (hat : AtTok blk q e) (hnv : nv < 2147483648)
    (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648) :
    let ci := cornerIdx blk q e nv nvt nvn
    let pc := parseCornerN (bytesOf blk q e) nv nvt nvn
    ci.1 = pc.2 ∧ signed32' ci.2.1 = pc.1.v := by
  cases hs : scanIdxM blk q e with
  | none =>
      have hsi := scanIdxM_scanInt_none blk q e (by omega) he (by omega) hs
      unfold cornerIdx
      rw [hs]
      have hpv := parseCornerN_vertex (bytesOf blk q e) nv nvt nvn
      rw [hsi] at hpv
      simp at hpv
      rw [hpv]
      simp [signed32', NEG1, Idx.none]
  | some r =>
      rcases r with ⟨q', neg, mag⟩
      have hsi := scanIdxM_scanInt_some blk q e (by omega) he (by omega) (q' := q') (neg := neg) (mag := mag) hs
      have hbounds := scanIdxM_bounds blk q e q' neg mag hs (by omega)
      have hzrange := scanInt_success_value_range (bytesOf blk q e) 0 hsi
      have hzlo : -(2147483647 : Int) ≤ (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) := by simpa [hsi] using hzrange.1
      have hzhi0 : (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) ≤ 2147483647 := by simpa [hsi] using hzrange.2
      have hfix := fixM_stored neg mag nv hbounds.1 hbounds.2.1
      have hsthi : storedIndex (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) nv < 2147483648 :=
        Obj.storedIndex_lt_of _ _ hzhi0 hnv
      unfold cornerIdx
      simp [hs]
      have hpv := parseCornerN_vertex (bytesOf blk q e) nv nvt nvn
      rw [hsi] at hpv
      simp at hpv
      constructor
      · rw [hpv.2]
        exact hfix.1
      · rw [hpv.1, hfix.2]
        exact signed32_i32rep _ (by have := storedIndex_ge (if neg = 1 then -((mag : Nat) : Int) else (mag : Int)) nv; omega) hsthi


theorem parseCornerN_tail (tok : List Nat) (nvt nvn : Nat) {vi : Int} {c : Nat}
    (h : scanInt tok 0 = (true, vi, c))
    (hslash : tok[c]? == some 47)
    (hc : c + 1 < tok.length) (hne : ¬ tok[c + 1]? == some 47) :
    (parseCornerN tok 0 nvt nvn).1.t = (cornerTailPure (tok.drop c) nvt nvn).1 ∧
    (parseCornerN tok 0 nvt nvn).1.n = (cornerTailPure (tok.drop c) nvt nvn).2.1 := by
  have hne2 : tok[c + 1] ≠ 47 := by
    have hget := List.getElem?_eq_getElem (l := tok) (i := c + 1) hc
    rw [hget] at hne
    simp at hne
    exact hne
  unfold parseCornerN
  rw [h]
  dsimp only
  simp [hslash, hc, hne, hne2, cornerTailPure]
  rw [scanIdx_drop tok (c + 1) nvt]
  rw [scanIdx_drop (tok.drop c) 1 nvt]
  simp only [List.drop_drop]
  let r := (scanIdx (List.drop (c + 1) tok) 0 nvt).2
  have hidx : c + 1 + r = c + (1 + r) := by omega
  rw [hidx]
  by_cases hget47 : tok[c + (1 + r)]? = some 47
  · simp [hget47]
    rw [scanIdx_drop tok (c + (1 + r) + 1) nvn]
    rw [scanIdx_drop (List.drop c tok) (1 + r + 1) nvn]
    have hdeq : (List.drop c tok).drop (1 + r + 1) = List.drop (c + (1 + r) + 1) tok := by simp [List.drop_drop, Nat.add_assoc]
    rw [hdeq]
    simp [r, hget47]
  · simp [r, hget47]



theorem parseCornerN_tail_slash (tok : List Nat) (nvt nvn : Nat) {vi : Int} {c : Nat}
    (h : scanInt tok 0 = (true, vi, c))
    (hslash : tok[c]? = some 47)
    (hc : c + 1 < tok.length) (hslash2 : tok[c + 1]? = some 47) :
    (parseCornerN tok 0 nvt nvn).1.t = (cornerTailPure (tok.drop c) nvt nvn).1 ∧
    (parseCornerN tok 0 nvt nvn).1.n = (cornerTailPure (tok.drop c) nvt nvn).2.1 := by
  have hslashb : tok[c]? == some 47 := by simp [hslash]
  have hslash2b : tok[c + 1]? == some 47 := by simp [hslash2]
  have hne : ¬ tok[c + 1]? != some 47 := by simp [hslash2]
  unfold parseCornerN
  rw [h]
  dsimp only
  simp [hslashb, hslash2b, hne, cornerTailPure]
  have hfirst : scanIdx (tok.drop c) 1 nvt = (-1, 1) := by
    rw [scanIdx_drop]
    simp only [List.drop_drop, Nat.add_assoc]
    have hget : (tok.drop (c + 1))[0]? = some 47 := by simpa using hslash2
    have htw : (tok.drop (c + 1)).takeWhile scanSpace = [] := by
      cases hd : tok.drop (c + 1) with
      | nil => simp [hd] at hget
      | cons a as =>
          have ha : a = 47 := by simpa [hd] using hget
          simp [hd, ha, scanSpace]
    have hgetAt : (tok.drop (c + 1))[(tok.drop (c + 1)).takeWhile scanSpace |>.length]? =
        some 47 := by simpa [htw] using hget
    have hfail := scanInt_delimiter_failure_at (tok.drop (c + 1)) 47 hgetAt
      (by decide) (by decide)
    simp [scanIdx, hfail, htw]
  rw [hfirst]
  simp only [Nat.add_zero, Nat.zero_add]
  simp [hslash2]
  rw [scanIdx_drop tok (c + 2) nvn]
  rw [scanIdx_drop (tok.drop c) 2 nvn]
  simp [List.drop_drop, Nat.add_assoc]

theorem parseCornerN_tn_eq (tok : List Nat) (a a' nvt nvn : Nat) :
    (parseCornerN tok a nvt nvn).1.t = (parseCornerN tok a' nvt nvn).1.t ∧
    (parseCornerN tok a nvt nvn).1.n = (parseCornerN tok a' nvt nvn).1.n := by
  unfold parseCornerN
  cases hs : scanInt tok 0 with
  | mk f rest =>
      rcases rest with ⟨vi, c⟩
      cases f
      · simp [hs]
      · by_cases hslash : tok[c]? == some 47 <;> simp [hs, hslash]

theorem cornerIdx_eq_parseCornerN (blk : Obj.C.Block) (q e nv nvt nvn : Nat) (hq : q < e)
    (he : e ≤ blk.length) (hat : AtTok blk q e) (hnv : nv < 2147483648)
    (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648)
    (hnoblank : ∀ k, q + 1 ≤ k → k < e → isSp (bAt blk k) = false) :
    let ci := cornerIdx blk q e nv nvt nvn
    let pc := parseCornerN (bytesOf blk q e) nv nvt nvn
    ci.1 = pc.2 ∧
      signed32' ci.2.1 = pc.1.v ∧
      signed32' ci.2.2.2 = pc.1.t ∧
      signed32' ci.2.2.1 = pc.1.n := by
  have hvert := cornerIdx_vertex blk q e nv nvt nvn hq he hat hnv hnvt hnvn
  dsimp only at hvert
  constructor
  · exact hvert.1
  constructor
  · exact hvert.2
  · cases hs : scanIdxM blk q e with
    | none =>
        have hsi := scanIdxM_scanInt_none blk q e (by omega) he hat hs
        have hpv := parseCornerN_vertex (bytesOf blk q e) nv nvt nvn
        rw [hsi] at hpv
        simp at hpv
        rw [hpv]
        unfold cornerIdx
        simp [hs, signed32', NEG1, Idx.none]
    | some r =>
        rcases r with ⟨q', neg, mag⟩
        have hsi := scanIdxM_scanInt_some blk q e (by omega) he hat (q' := q') (neg := neg) (mag := mag) hs
        have hqge := scanIdxM_ge blk q e q' neg mag hs
        have hqle := (scanIdxM_bounds blk q e q' neg mag hs hat.1).2.2
        let c := q' - q
        have hcq : q + c = q' := by omega
        have htokdrop : (bytesOf blk q e).drop c = bytesOf blk q' e := by
          have hd := bytesOf_drop blk q e c (by omega)
          simpa [hcq] using hd
        by_cases hltq : q' = e
        · have hgt : (bytesOf blk q e)[c]? = none := by
            exact List.getElem?_eq_none (by
              rw [bytesOf_length]
              omega)
          unfold parseCornerN
          rw [hsi]
          simp [hgt]
          have hgt' : (bytesOf blk q e)[e - q]? = none := by simpa [c, hltq] using hgt
          unfold cornerIdx
          simp [hs, hltq, signed32', NEG1, cornerTailM, hgt']
        · have hltqe : q' < e := by omega
          by_cases hslash : bAt blk q' = 47
          · have hget : (bytesOf blk q e)[c]? = some 47 := by
              change (bytesOf blk q e)[q' - q]? = some 47
              have hqadd : q + (q' - q) = q' := by omega
              simpa [hslash, hqadd] using bytesOf_get blk q e (q' - q) (by omega)
            have hctail := cornerTailM_eq blk q' e nvt nvn hltqe he hslash hnvt hnvn
              (fun hlt => hnoblank (q' + 1) (by omega) (by
                    have hlen := bytesOf_length blk q e
                    omega))
              (fun k hk1 hk2 => hnoblank k (by omega) (by omega))
            dsimp only at hctail
            have hslash' : (bytesOf blk q e)[c]? == some 47 := by simpa [hget]
            by_cases hc1 : c + 1 < (bytesOf blk q e).length
            · by_cases hslash2 : (bytesOf blk q e)[c + 1]? == some 47
              · have hget2 : (bytesOf blk q e)[c + 1]? = some 47 := by
                  simpa using hslash2
                have hptail := parseCornerN_tail_slash (bytesOf blk q e) nvt nvn hsi hget hc1 hget2
                rw [htokdrop] at hptail
                have hb2 : bAt blk (q' + 1) = 47 := by
                  have hg := bytesOf_get blk q e (c + 1) (by
                    have hlen := bytesOf_length blk q e
                    omega)
                  have hqadd : q + (c + 1) = q' + 1 := by omega
                  simpa [hget2, hqadd] using hg.symm
                have hpart : cornerPartM blk (q' + 1) e nvt = (q' + 1, none) := by
                  unfold cornerPartM
                  have hc1' : c + 1 < e - q := by simpa [bytesOf_length] using hc1
                  have hlt : q' + 1 < e := by omega
                  simp [hb2, hlt]
                have hnone1 : (cornerTailM blk q' e nvt nvn).1 = none := by
                  unfold cornerTailM
                  have hc1' : c + 1 < e - q := by simpa [bytesOf_length] using hc1
                  have hle : ¬ e ≤ q' + 1 := by omega
                  have hle0 : ¬ e ≤ q' := by omega
                  simp [hslash, hpart, hle, hle0, hltqe, hb2]
                have ht1 : (cornerTailPure (bytesOf blk q' e) nvt nvn).1 = -1 := by
                  have hh := hctail.1
                  rw [hnone1] at hh
                  exact hh
                have ht2 : signed32' ((cornerTailM blk q' e nvt nvn).2.getD NEG1) =
                    (cornerTailPure (bytesOf blk q' e) nvt nvn).2.1 := by
                  cases h : (cornerTailM blk q' e nvt nvn).2 with
                  | none =>
                      have hh := hctail.2
                      simp [h] at hh ⊢
                      simpa [signed32', NEG1] using hh.symm
                  | some v =>
                      have hh := hctail.2
                      simp [h] at hh ⊢
                      exact hh
                have htn := parseCornerN_tn_eq (bytesOf blk q e) nv 0 nvt nvn
                unfold cornerIdx
                simp [hs, hnone1, ht1, ht2, signed32', NEG1]
                constructor
                · rw [htn.1]
                  exact ht1.symm.trans hptail.1.symm
                · rw [htn.2]
                  exact ht2.trans hptail.2.symm
              · have hne : ¬ (bytesOf blk q e)[c + 1]? == some 47 := by
                  simpa using hslash2
                have hptail := parseCornerN_tail (bytesOf blk q e) nvt nvn hsi hslash' hc1 hne
                rw [htokdrop] at hptail
                have ht1 : signed32' ((cornerTailM blk q' e nvt nvn).1.getD NEG1) =
                    (cornerTailPure (bytesOf blk q' e) nvt nvn).1 := by
                  cases h : (cornerTailM blk q' e nvt nvn).1 with
                  | none =>
                      have hh := hctail.1
                      simp [h] at hh ⊢
                      simpa [signed32', NEG1] using hh.symm
                  | some v =>
                      have hh := hctail.1
                      simp [h] at hh ⊢
                      exact hh
                have ht2 : signed32' ((cornerTailM blk q' e nvt nvn).2.getD NEG1) =
                    (cornerTailPure (bytesOf blk q' e) nvt nvn).2.1 := by
                  cases h : (cornerTailM blk q' e nvt nvn).2 with
                  | none =>
                      have hh := hctail.2
                      simp [h] at hh ⊢
                      simpa [signed32', NEG1] using hh.symm
                  | some v =>
                      have hh := hctail.2
                      simp [h] at hh ⊢
                      exact hh
                have htn := parseCornerN_tn_eq (bytesOf blk q e) nv 0 nvt nvn
                unfold cornerIdx
                simp [hs, ht1, ht2]
                constructor
                · rw [htn.1]
                  exact hptail.1.symm
                · rw [htn.2]
                  exact hptail.2.symm
            · -- no texcoord chars; both tails absent
              have hq'1 : e ≤ q' + 1 := by
                have hlen := bytesOf_length blk q e
                omega
              have hnone_tail : cornerTailM blk q' e nvt nvn = (none, none) := by
                unfold cornerTailM
                simp [hslash, hq'1, cornerPartM]
              have hget'' : (bytesOf blk q e)[q' - q]? = some 47 := by simpa [c] using hget
              have hgt2 : (bytesOf blk q e)[c + 1]? = none := by
                have hlen := bytesOf_length blk q e
                apply List.getElem?_eq_none
                omega
              have hgt2' : (bytesOf blk q e)[q' - q + 1]? = none := by simpa [c] using hgt2
              have hc1' : ¬ q' - q + 1 < (bytesOf blk q e).length := by simpa [c] using hc1
              unfold parseCornerN
              rw [hsi]
              simp [hget'', hgt2', hc1']
              unfold cornerIdx
              simp [hs, hnone_tail, signed32', NEG1]
          · have hget' : (bytesOf blk q e)[c]? = some (bAt blk q') := by
              change (bytesOf blk q e)[q' - q]? = some (bAt blk q')
              have hqadd : q + (q' - q) = q' := by omega
              simpa [hqadd] using bytesOf_get blk q e (q' - q) (by omega)
            have hnone_tail : cornerTailM blk q' e nvt nvn = (none, none) := by
              unfold cornerTailM
              simp [hslash]
            have hget'' : (bytesOf blk q e)[q' - q]? = some (bAt blk q') := hget'
            unfold parseCornerN
            rw [hsi]
            simp [hget'', hslash, hcq]
            unfold cornerIdx
            simp [hs, hnone_tail, signed32', NEG1]


theorem i32rep_signed32' (x : Nat) (hx : x < 2 ^ 32) : i32rep (signed32' x) = x := by
  unfold signed32'
  by_cases h : x < 2147483648
  · rw [if_pos h]
    rw [i32rep_nat]
    rw [Nat.mod_eq_of_lt hx]
  · rw [if_neg h]
    have hxlo : 2147483648 ≤ x := by omega
    have hpNat : 2 ^ 32 = 4294967296 := by decide
    have h31 : x - 2147483648 < 2147483648 := by omega
    -- use wrap arithmetic: i32rep of (x-2^32) = x
    unfold i32rep Obj.C.IntTy.wrap
    simp only [Obj.C.IntTy.modulus]
    change ((((x : Int) - 4294967296) % (2 : Int) ^ 32).toNat) = x
    have hp : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [hp]
    have hmod : ((x : Int) - 4294967296) % 4294967296 = (x : Int) := by omega
    rw [hmod]
    simp


theorem crM_fields (blk : Obj.C.Block) (q te nv nvt nvn : Nat) (hq : q < te)
    (hte : te ≤ blk.length) (hat : AtTok blk q te) (hnv : nv < 2147483648)
    (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648)
    (hnoblank : ∀ k, q + 1 ≤ k → k < te → isSp (bAt blk k) = false) :
    let ci := cornerIdx blk q te nv nvt nvn
    let pc := parseCornerN (bytesOf blk q te) nv nvt nvn
    ci.2.1 = i32rep pc.1.v ∧ ci.2.2.1 = i32rep pc.1.n ∧ ci.2.2.2 = i32rep pc.1.t := by
  have hci := cornerIdx_eq_parseCornerN blk q te nv nvt nvn hq hte hat hnv hnvt hnvn hnoblank
  dsimp only at hci
  have hlt := cornerIdx_lt blk q te nv nvt nvn
  constructor
  · rw [← hci.2.1]
    exact (i32rep_signed32' _ hlt.1).symm
  constructor
  · rw [← hci.2.2.2]
    exact (i32rep_signed32' _ hlt.2.1).symm
  · rw [← hci.2.2.1]
    exact (i32rep_signed32' _ hlt.2.2).symm

end Obj.Core
namespace Obj.Core

theorem crM_record (blk : Obj.C.Block) (q te : Nat) (σ : CSt) (kind : Nat) :
    let c := cornerIdx blk q te σ.nv σ.nvt σ.nvn
    let r := crM blk q te σ kind true
    r.1 = (if c.2.1 < 2 ^ 31 ∧ c.2.1 < σ.nv then 1 else 0) ∧
    r.2.2 = (if c.1 then [] else [warnRec 2 σ.line]) ++
      [crRec kind c.2.1 c.2.2.1 c.2.2.2] := by
  unfold crM
  simp


theorem fM_effect (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LA : Nat) :
    let ts := toks blk (skipM blk p e) e
    let c := cornersM blk 4 (decide (3 ≤ ts.length)) ts σ 1
    if LA < ts.length then
      fM blk p e σ LA = (false, { σ with err := 7 }, [])
    else if ts.length < 3 then
      fM blk p e σ LA = (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [warnRec 3 c.2.1.line])
    else
      fM blk p e σ LA = (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [fRec ts.length c.1 c.2.1]) := by
  dsimp only
  by_cases hLA : LA < (toks blk (skipM blk p e) e).length
  · simp [fM, hLA]
  · by_cases h3 : (toks blk (skipM blk p e) e).length < 3
    · have hnot3 : ¬ 3 ≤ (toks blk (skipM blk p e) e).length := by omega
      simp [fM, hLA, h3, hnot3]
    · have h3' : 3 ≤ (toks blk (skipM blk p e) e).length := by omega
      simp [fM, hLA, h3, h3']

theorem fRec_code (n all : Nat) (σ : CSt) : (fRec n all σ).code = n % 2 ^ 32 := by rfl

theorem toks_len_eq_tokens (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) (he : e ≤ blk.length) :
    (toks blk (skipM blk p e) e).length = (tokens (bytesOf blk (skipM blk p e) e)).length := by
  have h := toks_bytes_atTok blk (skipM blk p e) e (skipM_le blk p e hp) he
    (atTok_skip blk p e hp)
  simpa using congrArg List.length h


def cornerRecsOf (blk : Obj.C.Block) (kind : Nat) (keep : Bool) :
    List (Nat × Nat) → CSt → List Rec
  | [], σ => []
  | (q, te) :: ts, σ =>
      (crM blk q te σ kind keep).2.2 ++
        cornerRecsOf blk kind keep ts (crM blk q te σ kind keep).2.1

theorem cornersM_recs (blk : Obj.C.Block) (kind : Nat) (keep : Bool)
    (ts : List (Nat × Nat)) (σ : CSt) (acc : Nat) :
    (cornersM blk kind keep ts σ acc).2.2 = cornerRecsOf blk kind keep ts σ := by
  induction ts generalizing σ acc with
  | nil => rfl
  | cons t ts ih =>
      simp only [cornersM, cornerRecsOf]
      rw [ih]


def cornerFields (r : Rec) : Option (Nat × Nat × Nat) :=
  if r.kind % 4294967296 = 4 then some (r.i0, r.i1, r.i2) else none

def pcFields (blk : Obj.C.Block) (q te nv nvt nvn : Nat) : Nat × Nat × Nat :=
  let pc := parseCornerN (bytesOf blk q te) nv nvt nvn
  (i32rep pc.1.v, i32rep pc.1.n, i32rep pc.1.t)

theorem cornerRecsOf_fields (blk : Obj.C.Block) (ts : List (Nat × Nat)) (σ : CSt)
    (hnv : σ.nv < 2147483648) (hnvt : σ.nvt < 2147483648) (hnvn : σ.nvn < 2147483648)
    (hcond : ∀ t ∈ ts, t.1 < t.2 ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
      (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false) ∧
      (∀ k, t.1 ≤ k → k + 1 < t.2 → bAt blk k = 47 → bAt blk (k + 1) ≠ 47)) :
    (cornerRecsOf blk 4 true ts σ).filterMap cornerFields =
      ts.map (fun t => pcFields blk t.1 t.2 σ.nv σ.nvt σ.nvn) := by
  induction ts generalizing σ with
  | nil => simp [cornerRecsOf]
  | cons t ts ih =>
      have ht := hcond t (by simp)
      rcases ht with ⟨hlt, hte, hat, hnoblank, _⟩
      have hrest := ih (crM blk t.1 t.2 σ 4 true).2.1
        (by
          have hst := (crM_nrec blk t.1 t.2 σ 4 true).1
          rw [hst]
          simp
          omega)
        (by
          have hst := (crM_nrec blk t.1 t.2 σ 4 true).1
          rw [hst]
          simp
          omega)
        (by
          have hst := (crM_nrec blk t.1 t.2 σ 4 true).1
          rw [hst]
          simp
          omega)
        (by
          intro t' ht'
          exact hcond t' (by simp [ht']))
      have hrec := crM_record blk t.1 t.2 σ 4
      dsimp only at hrec
      have hf := crM_fields blk t.1 t.2 σ.nv σ.nvt σ.nvn hlt hte hat hnv hnvt hnvn hnoblank
      dsimp only at hf
      have hst := (crM_nrec blk t.1 t.2 σ 4 true).1
      rw [hst] at hrest
      simp at hrest
      simp only [cornerRecsOf]
      rw [hst]
      rw [hrec.2]
      simp [cornerFields, crRec, recInit, warnRec, hf, hrest, pcFields]


theorem lineM_f_records (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p)) (hnotend : e ≤ skipM blk p e → False)
    (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hcode : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 4)
    (hLA : ¬ LA < (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length) :
    let q := skipM blk p e
    let te := tokendM blk q e
    let ts := toks blk (skipM blk te e) e
    let c := cornersM blk 4 (decide (3 ≤ ts.length)) ts σ 1
    if ts.length < 3 then
      lineM blk p e σ LV LA LL =
        (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [warnRec 3 c.2.1.line])
    else
      lineM blk p e σ LV LA LL =
        (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [fRec ts.length c.1 c.2.1]) := by
  dsimp only
  unfold lineM
  rw [if_neg hroom]
  rw [if_neg hnotend]
  rw [if_neg hnotcomment]
  simp [hcode]
  simpa [hLA] using fM_effect blk (tokendM blk (skipM blk p e) e) e σ LA


theorem kwCodeM_f (blk : Obj.C.Block) (q te : Nat) (hq : q ≤ te)
    (hkw : kwM blk Obj.C.Gen.literals q te 29 1 = true) : kwCodeM blk q te = 4 := by
  have hlen : te - q = 1 := by
    have h := (kwM_true_iff blk Obj.C.Gen.literals q te 29 1 hq).1 hkw
    exact h.1
  have hfbytes : bytesOf blk q te = kw "f" := (kwM_f_iff blk q te hq).1 hkw
  have hnotv : kwM blk Obj.C.Gen.literals q te 21 1 = false := by
    cases hv : kwM blk Obj.C.Gen.literals q te 21 1 with
    | false => rfl
    | true =>
        have hvbytes : bytesOf blk q te = kw "v" := (kwM_v_iff blk q te hq).1 hv
        rw [hvbytes] at hfbytes
        simp [kw] at hfbytes
  have hnotvn : kwM blk Obj.C.Gen.literals q te 23 2 = false :=
    kwM_len_false blk Obj.C.Gen.literals q te 23 2 1 hq hlen (by decide)
  have hnotvt : kwM blk Obj.C.Gen.literals q te 26 2 = false :=
    kwM_len_false blk Obj.C.Gen.literals q te 26 2 1 hq hlen (by decide)
  unfold kwCodeM
  simp [hnotv, hnotvn, hnotvt, hkw]


theorem lineM_f_of_kw (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p)) (hnotend : e ≤ skipM blk p e → False)
    (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Obj.C.Gen.literals (skipM blk p e)
      (tokendM blk (skipM blk p e) e) 29 1 = true)
    (hLA : ¬ LA < (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length) :
    let q := skipM blk p e
    let te := tokendM blk q e
    let ts := toks blk (skipM blk te e) e
    let c := cornersM blk 4 (decide (3 ≤ ts.length)) ts σ 1
    if ts.length < 3 then
      lineM blk p e σ LV LA LL =
        (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [warnRec 3 c.2.1.line])
    else
      lineM blk p e σ LV LA LL =
        (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [fRec ts.length c.1 c.2.1]) := by
  apply lineM_f_records blk p e σ LV LA LL hroom hnotend hnotcomment _ hLA
  apply kwCodeM_f
  exact tokendM_ge blk (skipM blk p e) e
  exact hkw

theorem lineM_f_pure (blk : Obj.C.Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (he : e ≤ blk.length)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False)
    (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Obj.C.Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 29 1 = true)
    (hLA : ¬ LA < (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length)
    (h3 : 3 ≤ (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length)
    (hnv : σ.nv < 2147483648) (hnvt : σ.nvt < 2147483648) (hnvn : σ.nvn < 2147483648)
    (hcond : ∀ t ∈ toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e,
      t.1 < t.2 ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
      (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false) ∧
      (∀ k, t.1 ≤ k → k + 1 < t.2 → bAt blk k = 47 → bAt blk (k + 1) ≠ 47)) :
    let q := skipM blk p e
    let te := tokendM blk q e
    let st := skipM blk te e
    let cts := toks blk st e
    let ts := tokens (bytesOf blk st e)
    let cs := ts.map (fun t => parseCornerN t σ.nv σ.nvt σ.nvn)
    let r := lineM blk p e σ LV LA LL
    cts.map (fun t => bytesOf blk t.1 t.2) = ts ∧
      (r.2.2.filterMap cornerFields =
        cs.map (fun c => (i32rep c.1.v, i32rep c.1.n, i32rep c.1.t))) := by
  dsimp only
  have htok := toks_bytes_atTok blk (skipM blk (tokendM blk (skipM blk p e) e) e) e
    (skipM_le blk _ e (tokendM_le blk _ e (skipM_le blk p e hp))) he
    (atTok_skip blk _ e (tokendM_le blk _ e (skipM_le blk p e hp)))
  constructor
  · exact htok
  · have hlf := lineM_f_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkw hLA
    rw [if_neg (by omega : ¬ (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length < 3)] at hlf
    rw [hlf]
    rw [show decide (3 ≤ (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length) = true by simp [h3]]
    rw [cornersM_recs]
    dsimp only
    rw [List.filterMap_append]
    simp [cornerFields, fRec, recInit]
    have hfields := cornerRecsOf_fields blk
      (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) σ hnv hnvt hnvn hcond
    rw [hfields]
    let pureFields := fun t : List Nat =>
      (i32rep (parseCornerN t σ.nv σ.nvt σ.nvn).1.v,
       i32rep (parseCornerN t σ.nv σ.nvt σ.nvn).1.n,
       i32rep (parseCornerN t σ.nv σ.nvt σ.nvn).1.t)
    have htok' := congrArg (List.map pureFields) htok
    have hmap : List.map (fun t : Nat × Nat => pureFields (bytesOf blk t.1 t.2))
        (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) =
      List.map pureFields (List.map (fun t : Nat × Nat => bytesOf blk t.1 t.2)
        (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e)) :=
      (List.map_map (g := pureFields) (f := fun t : Nat × Nat => bytesOf blk t.1 t.2)).symm
    change List.map (fun t : Nat × Nat => pureFields (bytesOf blk t.1 t.2))
      (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) = _
    exact hmap.trans htok'

end Obj.Core

namespace Obj

end Obj

