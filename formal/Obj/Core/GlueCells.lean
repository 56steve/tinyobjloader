import Obj.Core.Glue
/-!
# From the glue's writes to the tessellator's input cells

`spliceB B [(0·W, b₀), (1·W, b₁), …]` (equal widths `W`) leaves cell `j` holding `b_j`.
-/
namespace Obj.Core
open Obj.C

theorem spliceB_consec (W : Nat) (bs : Nat → Block) (hW : ∀ j, (bs j).length = W) (B : Block) :
    ∀ n, n * W ≤ B.length → ∀ j, j < n →
      ((spliceB B ((List.range n).map fun i => (i * W, bs i))).drop (j * W)).take W = bs j := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro hn j hj
    rw [List.range_succ, List.map_append, spliceB_append]
    simp only [List.map_cons, List.map_nil, spliceB]
    have hlen : (spliceB B ((List.range n).map fun i => (i * W, bs i))).length = B.length := by
      apply spliceB_len
      intro w hw
      simp only [List.mem_map, List.mem_range] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      simp only [hW]
      have : (i + 1) * W ≤ n * W := Nat.mul_le_mul_right _ hi
      have : n * W ≤ (n + 1) * W := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at *; omega
    have hb : n * W + (bs n).length ≤ (spliceB B ((List.range n).map fun i => (i * W, bs i))).length := by
      rw [hlen, hW]; rw [Nat.add_mul] at hn; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hjn : j * W + W ≤ n * W := by
        have := Nat.mul_le_mul_right W (show j + 1 ≤ n by omega); rw [Nat.add_mul] at this; omega
      rw [read_prefix _ _ _ hb _ _ hjn]
      exact ih (by have : n * W ≤ (n + 1) * W := Nat.mul_le_mul_right _ (by omega); omega) j hj
    · have := splice_inside _ (j * W) (bs j) hb
      rw [hW] at this; exact this


theorem getD_app_left {α} (l l' : List α) (n : Nat) (d : α) (h : n < l.length) : (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_app_right {α} (l l' : List α) (n : Nat) (d : α) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- Face arities, posok flags and flattened corner index triples, in record order. -/
def arities (rs : List Rec) : List Nat :=
  rs.filterMap fun r => if r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5 then some (r.code % 2 ^ 32) else none
def posoks (rs : List Rec) : List Nat :=
  rs.filterMap fun r => if r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5 then
    some (if r.i0 % 2 ^ 32 ≠ 0 then 1 else 0) else none
def cornerList (rs : List Rec) : List Nat :=
  rs.flatMap fun r => if r.kind % 2 ^ 32 = 4 then [r.i0 % 2 ^ 32, r.i1 % 2 ^ 32, r.i2 % 2 ^ 32] else []

theorem arities_snoc (rs : List Rec) (r : Rec) : arities (rs ++ [r]) =
    arities rs ++ (if r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5 then [r.code % 2 ^ 32] else []) := by
  unfold arities; rw [List.filterMap_append]; congr 1; simp only [List.filterMap_cons, List.filterMap_nil]; split_ifs <;> rfl
theorem posoks_snoc (rs : List Rec) (r : Rec) : posoks (rs ++ [r]) =
    posoks rs ++ (if r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5 then [if r.i0 % 2 ^ 32 ≠ 0 then 1 else 0] else []) := by
  unfold posoks; rw [List.filterMap_append]; congr 1; simp only [List.filterMap_cons, List.filterMap_nil]; split_ifs <;> rfl
theorem cornerList_snoc (rs : List Rec) (r : Rec) : cornerList (rs ++ [r]) =
    cornerList rs ++ (if r.kind % 2 ^ 32 = 4 then [r.i0 % 2 ^ 32, r.i1 % 2 ^ 32, r.i2 % 2 ^ 32] else []) := by
  unfold cornerList; rw [List.flatMap_append]; simp

theorem map_range_snoc_eq (n : Nat) (f g : Nat → Nat × Block) (x : Nat × Block) (hfg : ∀ i, i < n → f i = g i)
    (hx : g n = x) : (List.range n).map f ++ [x] = (List.range (n + 1)).map g := by
  rw [List.range_succ, List.map_append]; congr 1
  · exact List.map_congr_left (fun i hi => hfg i (List.mem_range.mp hi))
  · simp [hx]

theorem gRun_lists (rs : List Rec) :
    (gRun rs).jf = (arities rs).length ∧ (posoks rs).length = (arities rs).length ∧
    3 * (gRun rs).ic = (cornerList rs).length ∧
    (gRun rs).aw = (List.range (gRun rs).jf).map (fun j => (j * 4, encodeLE 4 ((arities rs).getD j 0))) ∧
    (gRun rs).pw = (List.range (gRun rs).jf).map (fun j => (j * 1, encodeLE 1 ((posoks rs).getD j 0))) ∧
    (gRun rs).cw = (List.range (3 * (gRun rs).ic)).map (fun i => (i * 4, encodeLE 4 ((cornerList rs).getD i 0))) := by
  induction rs using List.reverseRecOn with
  | nil => simp [gRun, gInit, arities, posoks, cornerList]
  | append_singleton rs r ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    rw [gRun_snoc, arities_snoc, posoks_snoc, cornerList_snoc]
    unfold gStep
    by_cases hk4 : r.kind % 2 ^ 32 = 4
    · have hc : ¬ (r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5) := fun h => h.1 hk4
      simp only [if_pos hk4, if_neg hc, List.append_nil, List.length_append, List.length_cons, List.length_nil]
      refine ⟨h1, h2, by omega, h4, h5, ?_⟩
      rw [h6, show 3 * ((gRun rs).ic + 1) = 3 * (gRun rs).ic + 1 + 1 + 1 by ring]
      rw [show [((3 * (gRun rs).ic + 0) * 4, encodeLE 4 (r.i0 % 2 ^ 32)),
          ((3 * (gRun rs).ic + 1) * 4, encodeLE 4 (r.i1 % 2 ^ 32)),
          ((3 * (gRun rs).ic + 2) * 4, encodeLE 4 (r.i2 % 2 ^ 32))] =
          [((3 * (gRun rs).ic + 0) * 4, encodeLE 4 (r.i0 % 2 ^ 32))] ++
          [((3 * (gRun rs).ic + 1) * 4, encodeLE 4 (r.i1 % 2 ^ 32))] ++
          [((3 * (gRun rs).ic + 2) * 4, encodeLE 4 (r.i2 % 2 ^ 32))] by rfl]
      rw [← List.append_assoc, ← List.append_assoc]
      rw [map_range_snoc_eq _ _ (fun i => (i * 4, encodeLE 4 ((cornerList rs ++ [r.i0 % 2 ^ 32, r.i1 % 2 ^ 32,
          r.i2 % 2 ^ 32]).getD i 0))) _ (fun i hi => by rw [getD_app_left _ _ _ _ (by omega)])
          (by beta_reduce; rw [getD_app_right _ _ _ _ (by omega), ← h3]; simp)]
      rw [map_range_snoc_eq _ _ _ _ (fun i hi => rfl) (by beta_reduce; rw [getD_app_right _ _ _ _ (by omega), ← h3]; simp)]
      rw [map_range_snoc_eq _ _ _ _ (fun i hi => rfl) (by
        beta_reduce; rw [getD_app_right _ _ _ _ (by omega), ← h3, show 3 * (gRun rs).ic + 1 + 1 - 3 * (gRun rs).ic = 2 by omega]
        simp)]
    · rw [if_neg hk4]
      by_cases hk5 : r.kind % 2 ^ 32 = 5
      · have hc : r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5 := ⟨hk4, hk5⟩
        simp only [if_pos hk5, if_pos hc, if_neg hk4, List.append_nil, List.length_append, List.length_cons,
          List.length_nil]
        refine ⟨by omega, by omega, h3, ?_, ?_, h6⟩
        · rw [h4, map_range_snoc_eq _ _ (fun j => (j * 4, encodeLE 4 ((arities rs ++ [r.code % 2 ^ 32]).getD j 0)))
            _ (fun i hi => by rw [getD_app_left _ _ _ _ (by omega)])
            (by beta_reduce; rw [getD_app_right _ _ _ _ (by omega), ← h1]; simp)]
        · rw [h5, map_range_snoc_eq _ _ (fun j => (j * 1, encodeLE 1 ((posoks rs ++
              [if r.i0 % 2 ^ 32 ≠ 0 then 1 else 0]).getD j 0)))
            _ (fun i hi => by rw [getD_app_left _ _ _ _ (by omega)])
            (by beta_reduce; rw [getD_app_right _ _ _ _ (by omega), h2, ← h1]; simp)]
      · have hc : ¬ (r.kind % 2 ^ 32 ≠ 4 ∧ r.kind % 2 ^ 32 = 5) := fun h => hk5 h.2
        simp only [if_neg hk5, if_neg hc, if_neg hk4, List.append_nil]
        exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem getD_lt (l : List Nat) (j B : Nat) (hB : 0 < B) (h : ∀ x ∈ l, x < B) : l.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : l[j]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? hj)

theorem arities_lt (rs : List Rec) : ∀ x ∈ arities rs, x < 2 ^ 32 := by
  intro x hx; unfold arities at hx; simp only [List.mem_filterMap] at hx
  obtain ⟨r, -, hr⟩ := hx; split at hr <;> [cases hr; cases hr]; exact Nat.mod_lt _ (by decide)
theorem posoks_lt (rs : List Rec) : ∀ x ∈ posoks rs, x < 256 := by
  intro x hx; unfold posoks at hx; simp only [List.mem_filterMap] at hx
  obtain ⟨r, -, hr⟩ := hx; split at hr <;> [cases hr; cases hr]; split <;> omega
theorem cornerList_lt (rs : List Rec) : ∀ x ∈ cornerList rs, x < 2 ^ 32 := by
  intro x hx; unfold cornerList at hx; simp only [List.mem_flatMap] at hx
  obtain ⟨r, -, hr⟩ := hx; split at hr
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Nat.mod_lt _ (by decide)
  · simp at hr

/-- **The glue's output, as the batch tessellator's input cells.** -/
theorem glue_cells (rs : List Rec) (C A Q : Block)
    (hCl : 12 * (gRun rs).ic ≤ C.length) (hAl : 4 * (gRun rs).jf ≤ A.length) (hQl : (gRun rs).jf ≤ Q.length) :
    (∀ j, j < (gRun rs).jf → Cell (spliceB A (gRun rs).aw) (j * 4) 4 ((arities rs).getD j 0)) ∧
    (∀ j, j < (gRun rs).jf → Cell (spliceB Q (gRun rs).pw) j 1 ((posoks rs).getD j 0)) ∧
    (∀ i, i < (gRun rs).ic → Cell (spliceB C (gRun rs).cw) ((i * 3) * 4) 4 ((cornerList rs).getD (3 * i) 0)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := gRun_lists rs
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun i hi => ?_⟩
  · have hlen : (spliceB A (gRun rs).aw).length = A.length := spliceB_len A _ (fun w hw => by
      have := (gRun_bounds rs).2.1 w hw; omega)
    refine ⟨by rw [hlen]; omega, ?_, getD_lt _ _ _ (by decide) (arities_lt rs)⟩
    rw [h4]
    exact spliceB_consec 4 (fun j => encodeLE 4 ((arities rs).getD j 0)) (fun _ => encodeLE_length 4 _) A
      (gRun rs).jf (by omega) j hj
  · have hlen : (spliceB Q (gRun rs).pw).length = Q.length := spliceB_len Q _ (fun w hw => by
      have := (gRun_bounds rs).2.2 w hw; omega)
    refine ⟨by rw [hlen]; omega, ?_, getD_lt _ _ _ (by decide) (posoks_lt rs)⟩
    rw [h5]
    have := spliceB_consec 1 (fun j => encodeLE 1 ((posoks rs).getD j 0)) (fun _ => encodeLE_length 1 _) Q
      (gRun rs).jf (by omega) j hj
    simpa using this
  · have hlen : (spliceB C (gRun rs).cw).length = C.length := spliceB_len C _ (fun w hw => by
      have := (gRun_bounds rs).1 w hw; omega)
    refine ⟨by rw [hlen]; omega, ?_, getD_lt _ _ _ (by decide) (cornerList_lt rs)⟩
    rw [h6]
    have := spliceB_consec 4 (fun i => encodeLE 4 ((cornerList rs).getD i 0)) (fun _ => encodeLE_length 4 _) C
      (3 * (gRun rs).ic) (by omega) (3 * i) (by omega)
    rw [show i * 3 * 4 = 3 * i * 4 by ring]; exact this

end Obj.Core
