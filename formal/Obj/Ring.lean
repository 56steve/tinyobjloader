import Obj.Tess

/-!
  Pure 2D ring model for the ear-clipping path of `tobj_tess_run2d`.

  The ear-clipping loop (`tobj_tess_run2d_loop3`) keeps the surviving corners in
  a circular ring stored as two `uint32_t[n]` arrays (`nxt`/`prv`) and clips one
  corner per iteration.  The abstract view used here is:

  * `nxt`/`prv` are functions `Nat → Nat` agreeing with a single cycle through
    the survivors (the arrays are only ever *read* at survivor indices),
  * the survivors are a list `R` (in cycle order, starting at the current
    corner `cur`), formally `CycleFrom NX R.length cur = R`,
  * `RingInv` collects everything the loop needs to preserve.

  `rotate` is "advance `cur`" (no writes); `unlink` is "clip `cur`" (the ring
  then starts at its successor).  The preservation lemmas `RingInv_rotate` /
  `RingInv_unlink` need no list-index arithmetic: every obligation is a
  membership, injectivity, or cycle-iteration fact.
-/

namespace Obj

/-- `k` iterations of `f` from `x`. -/
def iterNX (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => f (iterNX f k x)

theorem iterNX_zero (f : Nat → Nat) (x : Nat) : iterNX f 0 x = x := rfl

theorem iterNX_succ (f : Nat → Nat) (k x : Nat) :
    iterNX f (k + 1) x = f (iterNX f k x) := rfl

/-- Shifting the starting point by one step is one more iteration. -/
theorem iterNX_shift (f : Nat → Nat) (k x : Nat) :
    iterNX f k (f x) = iterNX f (k + 1) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show f (iterNX f k (f x)) = f (iterNX f (k + 1) x)
    rw [ih]

/-- The list of `k` successive vertices from `x` (inclusive): `x, f x, …`. -/
def CycleFrom (f : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => x :: CycleFrom f k (f x)

theorem cycleFrom_length (f : Nat → Nat) (k x : Nat) :
    (CycleFrom f k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [CycleFrom, ih]

theorem cycleFrom_succ (f : Nat → Nat) (k x : Nat) :
    CycleFrom f (k + 1) x = x :: CycleFrom f k (f x) := rfl

/-- Dropping the head of a cycle fragment of length `k+1` gives the fragment of
    length `k` from the successor. -/
theorem cycleFrom_tail (f : Nat → Nat) (k x : Nat) :
    (CycleFrom f (k + 1) x).drop 1 = CycleFrom f k (f x) := by
  rw [cycleFrom_succ]
  rfl

/-- `CycleFrom` as a `map` of the iterate. -/
theorem cycleFrom_eq_map (f : Nat → Nat) (k x : Nat) :
    CycleFrom f k x = (List.range k).map (fun t => iterNX f t x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [cycleFrom_succ, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp, iterNX_zero]
    congr 1
    apply List.map_congr_left
    intro t _
    show iterNX f t (f x) = iterNX f (Nat.succ t) x
    exact iterNX_shift f t x

/-- A cycle fragment extends by its final iterate. -/
theorem cycleFrom_snoc (f : Nat → Nat) (k x : Nat) :
    CycleFrom f (k + 1) x = CycleFrom f k x ++ [iterNX f k x] := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [cycleFrom_succ, ih, cycleFrom_succ, iterNX_shift]
    simp

/-- The `t`-th element of the fragment is the `t`-th iterate. -/
theorem cycleFrom_getElem (f : Nat → Nat) (k x t : Nat) (ht : t < k) :
    (CycleFrom f k x)[t]? = some (iterNX f t x) := by
  rw [cycleFrom_eq_map, List.getElem?_map, List.getElem?_range ht]
  rfl

/-- Membership in a fragment is being one of its iterates. -/
theorem mem_cycleFrom (f : Nat → Nat) (k x : Nat) :
    ∀ y ∈ CycleFrom f k x, ∃ t, t < k ∧ y = iterNX f t x := by
  induction k generalizing x with
  | zero => intro y hy; simp [CycleFrom] at hy
  | succ k ih =>
    intro y hy
    rw [cycleFrom_succ, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨t, ht, hy⟩ := ih (f x) y hy
      exact ⟨t + 1, by omega, hy.trans (iterNX_shift f t x)⟩

/-- Iterates agree when the functions agree on the uses. -/
theorem iterNX_congr (f f' : Nat → Nat) (k x : Nat)
    (h : ∀ t, t < k → f' (iterNX f t x) = f (iterNX f t x)) :
    iterNX f' k x = iterNX f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterNX_succ, iterNX_succ, ih (x := x) (fun t ht => h t (by omega))]
    exact h k (by omega)

/-- If `f'` agrees with `f` on the uses of the fragment, the fragments agree. -/
theorem cycleFrom_congr (f f' : Nat → Nat) (k x : Nat)
    (h : ∀ t, t + 1 < k → f' (iterNX f t x) = f (iterNX f t x)) :
    CycleFrom f' k x = CycleFrom f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [cycleFrom_succ, cycleFrom_succ]
    congr 1
    cases k with
    | zero => rfl
    | succ k =>
      have hx : f' x = f x := by
        have h0 := h 0 (by omega)
        rw [show iterNX f 0 x = x from rfl] at h0
        exact h0
      rw [hx]
      apply ih
      intro t ht
      rw [iterNX_shift]
      exact h (t + 1) (by omega)

/-- Well-formed ear-clipping ring: the survivors form one cycle starting at
    `cur`, are distinct and in range, and `S`/`P` are the successor/predecessor
    arrays, inverse to each other on the ring. -/
def RingInv (S P : Nat → Nat) (n cur : Nat) (R : List Nat) : Prop :=
  CycleFrom S R.length cur = R ∧
  R.Nodup ∧
  (∀ x ∈ R, x < n) ∧
  S (iterNX S (R.length - 1) cur) = cur ∧
  (∀ x ∈ R, P x ∈ R) ∧
  (∀ x ∈ R, P (S x) = x) ∧
  (∀ x ∈ R, S (P x) = x)

/-- The last vertex of the ring (`prev`). -/
def ringLast (S : Nat → Nat) (cur n : Nat) : Nat := iterNX S (n - 1) cur

/-- The `k`-th iterate is a vertex of the fragment. -/
theorem mem_cycleFrom_iter (f : Nat → Nat) (k x t : Nat) (ht : t < k) :
    iterNX f t x ∈ CycleFrom f k x := by
  rw [cycleFrom_eq_map]
  exact List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩

/-- Structural split of a ring at its head. -/
theorem RingInv_data {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hL : 1 ≤ R.length) :
    R = cur :: CycleFrom S (R.length - 1) (S cur) := by
  obtain ⟨hcyc, _⟩ := h
  have hsucc := cycleFrom_succ S (R.length - 1) cur
  rw [show (R.length - 1) + 1 = R.length from by omega] at hsucc
  exact hcyc.symm.trans hsucc

/-- `S` maps ring elements into the ring (cycle closure). -/
theorem RingInv.succ_mem {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hL : 2 ≤ R.length) : ∀ x ∈ R, S x ∈ R := by
  obtain ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩ := h
  have hdata : RingInv S P n cur R := ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩
  have hsplit : R = cur :: CycleFrom S (R.length - 1) (S cur) := RingInv_data hdata (by omega)
  intro x hx
  have hx' : x ∈ cur :: CycleFrom S (R.length - 1) (S cur) := hsplit ▸ hx
  rw [List.mem_cons] at hx'
  cases hx' with
  | inl hxcur =>
      have hxc : x = cur := hxcur
      rw [hxc]
      have hmem : S cur ∈ CycleFrom S (R.length - 1) (S cur) :=
        mem_cycleFrom_iter S (R.length - 1) (S cur) 0 (by omega)
      exact hsplit.symm ▸ List.mem_cons_of_mem cur hmem
  | inr hx' =>
      obtain ⟨t, ht, hxt⟩ := mem_cycleFrom S (R.length - 1) (S cur) x hx'
      subst hxt
      have hstep : iterNX S (t + 1) (S cur) = S (iterNX S t (S cur)) := iterNX_succ S t (S cur)
      rw [← hstep]
      by_cases hlast : t + 1 < R.length - 1
      · have hmem : iterNX S (t + 1) (S cur) ∈ CycleFrom S (R.length - 1) (S cur) :=
          mem_cycleFrom_iter S (R.length - 1) (S cur) (t + 1) hlast
        exact hsplit.symm ▸ List.mem_cons_of_mem cur hmem
      · -- the last element of the tail: its successor is `cur`
        have ht' : t = R.length - 2 := by omega
        subst ht'
        rw [show R.length - 2 + 1 = R.length - 1 from by omega]
        rw [iterNX_shift]
        rw [show R.length - 1 + 1 = R.length from by omega]
        rw [show R.length = (R.length - 1) + 1 from by omega, iterNX_succ, hclose]
        exact hsplit.symm ▸ List.mem_cons_self

/-- `P` is the inverse of `S` on ring elements: equal `S`-images give equal
    arguments. -/
theorem RingInv.succ_inj {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) {x y : Nat} (hx : x ∈ R) (hy : y ∈ R)
    (heq : S x = S y) : x = y := by
  have h1 := h.2.2.2.2.2.1 x hx
  have h2 := h.2.2.2.2.2.1 y hy
  rw [heq] at h1
  rw [h1] at h2
  exact h2

/-- The predecessor of `cur` is the last element of the ring list. -/
theorem RingInv.pred_cur {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hL : 1 ≤ R.length) :
    P cur = iterNX S (R.length - 1) cur := by
  obtain ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩ := h
  have hdata : RingInv S P n cur R := ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩
  have hsplit : R = cur :: CycleFrom S (R.length - 1) (S cur) := RingInv_data hdata hL
  have hcurmem : cur ∈ R := hsplit.symm ▸ List.mem_cons_self
  have hlastmem : iterNX S (R.length - 1) cur ∈ R := by
    have h' : iterNX S (R.length - 1) cur ∈ CycleFrom S R.length cur :=
      mem_cycleFrom_iter S R.length cur (R.length - 1) (by omega)
    exact Eq.mp (congrArg (fun Z => iterNX S (R.length - 1) cur ∈ Z) hcyc) h'
  have e1 : S (P cur) = S (iterNX S (R.length - 1) cur) := by
    rw [hSP cur hcurmem, hclose]
  have hP1 := hPS (P cur) (hPmem cur hcurmem)
  have hP2 := hPS (iterNX S (R.length - 1) cur) hlastmem
  rw [e1] at hP1
  rw [hP1] at hP2
  exact hP2

/-- Advance the current corner by one position (no writes): the ring list
    rotates left by one. -/
def rotate (R : List Nat) : List Nat := R.drop 1 ++ R.take 1

theorem rotate_length (R : List Nat) : (rotate R).length = R.length := by
  cases R <;> simp [rotate]

/-- Repeated forward rotation of a ring list. -/
def rotateBy : Nat → List Nat → List Nat
  | 0, R => R
  | k + 1, R => rotate (rotateBy k R)

theorem rotateBy_length (k : Nat) (R : List Nat) :
    (rotateBy k R).length = R.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rotateBy, rotate_length, ih]

theorem mem_rotate_iff (R : List Nat) (x : Nat) :
    x ∈ rotate R ↔ x ∈ R := by
  cases R with
  | nil => simp [rotate]
  | cons a tail => simp [rotate, or_comm]

theorem mem_rotateBy_iff (k : Nat) (R : List Nat) (x : Nat) :
    x ∈ rotateBy k R ↔ x ∈ R := by
  induction k with
  | zero => simp [rotateBy]
  | succ k ih => simp [rotateBy, mem_rotate_iff, ih]

theorem RingInv_rotate {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hL : 2 ≤ R.length) : RingInv S P n (S cur) (rotate R) := by
  obtain ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩ := h
  have hdata : RingInv S P n cur R := ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩
  have hsplit : R = cur :: CycleFrom S (R.length - 1) (S cur) := RingInv_data hdata (by omega)
  -- presentation of an `R` element
  have hsplitR : ∀ y, y ∈ R → y = cur ∨ y ∈ CycleFrom S (R.length - 1) (S cur) :=
    fun y hy => List.mem_cons.mp (hsplit ▸ hy)
  have hcurmem : cur ∈ R := hsplit.symm ▸ List.mem_cons_self
  have hcurtail : cur ∉ CycleFrom S (R.length - 1) (S cur) := by
    have hcons : (cur :: CycleFrom S (R.length - 1) (S cur)).Nodup := hsplit ▸ hnodup
    exact (List.nodup_cons.mp hcons).1
  have htailnodup : (CycleFrom S (R.length - 1) (S cur)).Nodup := by
    have hcons : (cur :: CycleFrom S (R.length - 1) (S cur)).Nodup := hsplit ▸ hnodup
    exact (List.nodup_cons.mp hcons).2
  have hlenRot : (rotate R).length = R.length := by
    simp [rotate, List.length_take]
    omega
  have hrot : rotate R = CycleFrom S (R.length - 1) (S cur) ++ [cur] := by
    show R.drop 1 ++ R.take 1 = _
    have hdrop : R.drop 1 = CycleFrom S (R.length - 1) (S cur) :=
      (congrArg (List.drop 1) hsplit).trans (by rfl)
    have htake : R.take 1 = [cur] :=
      (congrArg (List.take 1) hsplit).trans (by rfl)
    rw [hdrop, htake]
  have hlastrot : iterNX S (R.length - 1) (S cur) = cur := by
    rw [show R.length - 1 = (R.length - 2) + 1 from by omega, iterNX_succ]
    rw [iterNX_shift, show R.length - 2 + 1 = R.length - 1 from by omega]
    exact hclose
  have hprevT : P cur ∈ CycleFrom S (R.length - 1) (S cur) := by
    have h1 : P cur = iterNX S (R.length - 2) (S cur) := by
      rw [hdata.pred_cur (by omega)]
      rw [show R.length - 1 = R.length - 2 + 1 from by omega]
      exact (iterNX_shift S (R.length - 2) cur).symm
    rw [h1]
    exact mem_cycleFrom_iter S (R.length - 1) (S cur) (R.length - 2) (by omega)
  have hrotmem : ∀ y, y ∈ rotate R → y ∈ CycleFrom S (R.length - 1) (S cur) ∨ y = cur := by
    intro y hy
    have hy' : y ∈ CycleFrom S (R.length - 1) (S cur) ++ [cur] := hrot ▸ hy
    rw [List.mem_append, List.mem_singleton] at hy'
    exact hy'
  have hmemR : ∀ y, y ∈ CycleFrom S (R.length - 1) (S cur) → y ∈ R :=
    fun y hy => hsplit.symm ▸ List.mem_cons_of_mem cur hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cycle
    rw [hlenRot, show R.length = (R.length - 1) + 1 from by omega, cycleFrom_snoc,
      hlastrot, hrot]
  · -- distinctness
    rw [hrot, List.nodup_append]
    refine ⟨htailnodup, by rw [List.nodup_cons]; exact ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    intro hc
    exact hcurtail (hc ▸ ha)
  · -- bounds
    intro x hx
    rcases hrotmem x hx with hx | hx
    · exact hbnd x (hmemR x hx)
    · rw [hx]; exact hbnd cur hcurmem
  · -- closure
    rw [hlenRot, hlastrot]
  · -- predecessor membership
    intro x hx
    rcases hrotmem x hx with hx | hx
    · have hPxR : P x ∈ R := hPmem x (hmemR x hx)
      rw [hrot, List.mem_append, List.mem_singleton]
      rcases hsplitR (P x) hPxR with hpc | hpt
      · exact Or.inr hpc
      · exact Or.inl hpt
    · rw [hx, hrot, List.mem_append, List.mem_singleton]
      exact Or.inl hprevT
  · -- `P (S x) = x`
    intro x hx
    rcases hrotmem x hx with hx | hx
    · exact hPS x (hmemR x hx)
    · rw [hx]; exact hPS cur hcurmem
  · -- `S (P x) = x`
    intro x hx
    rcases hrotmem x hx with hx | hx
    · exact hSP x (hmemR x hx)
    · rw [hx]
      exact hSP cur hcurmem

/-- Repeatedly rotating a valid ring keeps its invariant, with the head at the
    corresponding successor iterate. -/
theorem RingInv_rotateBy {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hLen : 2 ≤ R.length) (k : Nat) :
    RingInv S P n (iterNX S k cur) (rotateBy k R) := by
  induction k with
  | zero => simpa [rotateBy, iterNX] using h
  | succ k ih =>
      simp only [rotateBy, iterNX_succ]
      exact RingInv_rotate ih (by simpa [rotateBy_length] using hLen)

/-- From any two vertices of a valid ring, the forward successor chain reaches
    the target at a unique first distance shorter than one full circuit. -/
theorem RingInv.chain_between {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hLen : 2 ≤ R.length)
    {start target : Nat} (hstart : start ∈ R) (htarget : target ∈ R) :
    ∃ T, T < R.length ∧ iterNX S T start = target ∧
      (∀ t < T, iterNX S t start ≠ target) ∧
      (∀ t ≤ T, iterNX S t start < n) := by
  have hstartCycle : start ∈ CycleFrom S R.length cur := by
    have heq : start ∈ CycleFrom S R.length cur ↔ start ∈ R :=
      ⟨fun hs => h.1 ▸ hs, fun hs => h.1.symm ▸ hs⟩
    exact heq.mpr hstart
  obtain ⟨k, hk, hstartEq⟩ := mem_cycleFrom S R.length cur start hstartCycle
  subst start
  have hrot := RingInv_rotateBy h hLen k
  have htargetRot : target ∈ rotateBy k R := (mem_rotateBy_iff k R target).2 htarget
  have hrotCycle : CycleFrom S R.length (iterNX S k cur) = rotateBy k R := by
    simpa [rotateBy_length] using hrot.1
  have htargetCycle : target ∈ CycleFrom S R.length (iterNX S k cur) := by
    have heq : target ∈ CycleFrom S R.length (iterNX S k cur) ↔
        target ∈ rotateBy k R :=
      ⟨fun hs => hrotCycle ▸ hs, fun hs => hrotCycle.symm ▸ hs⟩
    exact heq.mpr htargetRot
  obtain ⟨T, hT, htargetEq⟩ :=
    mem_cycleFrom S R.length (iterNX S k cur) target htargetCycle
  have htargetEq' : iterNX S T (iterNX S k cur) = target := htargetEq.symm
  have hfirst : ∀ t < T, iterNX S t (iterNX S k cur) ≠ target := by
    intro t ht heq
    have hidxT : (CycleFrom S R.length (iterNX S k cur))[T]? =
        some (iterNX S T (iterNX S k cur)) := cycleFrom_getElem S R.length
          (iterNX S k cur) T hT
    have hidx : (CycleFrom S R.length (iterNX S k cur))[t]? =
        (CycleFrom S R.length (iterNX S k cur))[T]? := by
      rw [cycleFrom_getElem S R.length (iterNX S k cur) t (by omega), hidxT,
        heq, htargetEq']
    have hnodup : (CycleFrom S R.length (iterNX S k cur)).Nodup := by
      rw [hrotCycle]
      exact hrot.2.1
    have hpos : t < (CycleFrom S R.length (iterNX S k cur)).length := by
      rw [cycleFrom_length]
      omega
    have := (List.Nodup.getElem?_inj (xs := CycleFrom S R.length (iterNX S k cur))
      (i := t) (j := T) hpos hnodup).mp hidx
    omega
  have hbound : ∀ t ≤ T, iterNX S t (iterNX S k cur) < n := by
    intro t ht
    have hmem : iterNX S t (iterNX S k cur) ∈
        CycleFrom S R.length (iterNX S k cur) :=
      mem_cycleFrom_iter S R.length (iterNX S k cur) t (by omega)
    have hmemRot : iterNX S t (iterNX S k cur) ∈ rotateBy k R := hrotCycle ▸ hmem
    exact hrot.2.2.1 _ hmemRot
  exact ⟨T, hT, htargetEq', hfirst, hbound⟩

/-- Delete the current corner: the ring then starts at its successor. -/
def unlink (R : List Nat) : List Nat := R.drop 1

/-- Unlinking the head removes exactly one corner from a valid ring. -/
theorem RingInv.unlink_length {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hL : 2 ≤ R.length) :
    (unlink R).length + 1 = R.length := by
  have hsplit := RingInv_data h (by omega)
  have htail : unlink R = CycleFrom S (R.length - 1) (S cur) :=
    (congrArg (List.drop 1) hsplit).trans (by rfl)
  rw [htail, cycleFrom_length]
  omega

/-- A ring invariant paired with loop3's `remaining` count. -/
def RingCountInv (S P : Nat → Nat) (n remaining cur : Nat) (R : List Nat) : Prop :=
  RingInv S P n cur R ∧ remaining = R.length ∧ remaining ≤ n

/-- Clipping preserves the ring invariant: the two array stores are exactly
    `nxt[prev] := next` and `prv[next] := prev`. -/
theorem RingInv_unlink {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (h : RingInv S P n cur R) (hL : 2 ≤ R.length) :
    RingInv (fun i => if i = P cur then S cur else S i)
      (fun i => if i = S cur then P cur else P i) n (S cur) (unlink R) := by
  obtain ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩ := h
  have hdata : RingInv S P n cur R := ⟨hcyc, hnodup, hbnd, hclose, hPmem, hPS, hSP⟩
  have hsplit : R = cur :: CycleFrom S (R.length - 1) (S cur) := RingInv_data hdata (by omega)
  have hsplitR : ∀ y, y ∈ R → y = cur ∨ y ∈ CycleFrom S (R.length - 1) (S cur) :=
    fun y hy => List.mem_cons.mp (hsplit ▸ hy)
  have hcurmem : cur ∈ R := hsplit.symm ▸ List.mem_cons_self
  have hprevm : P cur ∈ R := hPmem cur hcurmem
  have hprev : P cur = iterNX S (R.length - 1) cur := hdata.pred_cur (by omega)
  have hcurtail : cur ∉ CycleFrom S (R.length - 1) (S cur) := by
    have hcons : (cur :: CycleFrom S (R.length - 1) (S cur)).Nodup := hsplit ▸ hnodup
    exact (List.nodup_cons.mp hcons).1
  have htailnodup : (CycleFrom S (R.length - 1) (S cur)).Nodup := by
    have hcons : (cur :: CycleFrom S (R.length - 1) (S cur)).Nodup := hsplit ▸ hnodup
    exact (List.nodup_cons.mp hcons).2
  have htail : unlink R = CycleFrom S (R.length - 1) (S cur) :=
    (congrArg (List.drop 1) hsplit).trans (by rfl)
  have hUlen : (unlink R).length = R.length - 1 := by rw [htail, cycleFrom_length]
  have hmemT : ∀ y, y ∈ CycleFrom S (R.length - 1) (S cur) → y ∈ R :=
    fun y hy => hsplit.symm ▸ List.mem_cons_of_mem cur hy
  have hTmem : ∀ y, y ∈ unlink R → y ∈ CycleFrom S (R.length - 1) (S cur) := by
    intro y hy; rw [htail] at hy; exact hy
  -- the last element of the tail is `P cur`
  have hlastT : iterNX S (R.length - 2) (S cur) = P cur := by
    have hshift : iterNX S (R.length - 2) (S cur) = iterNX S (R.length - 1) cur := by
      rw [iterNX_shift, show R.length - 2 + 1 = R.length - 1 from by omega]
    exact hshift.trans hprev.symm
  have hprevT : P cur ∈ unlink R := by
    rw [htail]
    have hmem := mem_cycleFrom_iter S (R.length - 1) (S cur) (R.length - 2) (by omega)
    rw [hlastT] at hmem
    exact hmem
  -- the store at `P cur` is invisible to the new cycle
  have hne_iter : ∀ t, t + 1 < R.length - 1 → iterNX S t (S cur) ≠ P cur := by
    intro t ht hcont
    have hidx1 : (CycleFrom S R.length cur)[t + 1]? = some (iterNX S t (S cur)) := by
      have hstep : iterNX S (t + 1) cur = iterNX S t (S cur) := (iterNX_shift S t cur).symm
      rw [← hstep]
      exact cycleFrom_getElem S R.length cur (t + 1) (by omega)
    have hidx2 : (CycleFrom S R.length cur)[R.length - 1]? = some (P cur) := by
      rw [hprev]
      exact cycleFrom_getElem S R.length cur (R.length - 1) (by omega)
    have hnodupC : (CycleFrom S R.length cur).Nodup := by
      rw [hcyc]; exact hnodup
    have hcont' : (CycleFrom S R.length cur)[t + 1]? =
        (CycleFrom S R.length cur)[R.length - 1]? := by
      rw [hidx1, hidx2, hcont]
    have hpos : t + 1 < (CycleFrom S R.length cur).length := by
      rw [cycleFrom_length]; omega
    have := (List.Nodup.getElem?_inj (xs := CycleFrom S R.length cur) (i := t + 1)
      (j := R.length - 1) hpos hnodupC).mp hcont'
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cycle
    rw [hUlen, htail]
    exact cycleFrom_congr S (fun i => if i = P cur then S cur else S i) (R.length - 1) (S cur)
      (fun t ht => by rw [if_neg (hne_iter t ht)])
  · rw [htail]; exact htailnodup
  · -- bounds
    intro x hx
    exact hbnd x (hmemT x (hTmem x hx))
  · -- closure
    rw [hUlen]
    have hcongr : iterNX (fun i => if i = P cur then S cur else S i) (R.length - 2) (S cur)
        = iterNX S (R.length - 2) (S cur) := by
      apply iterNX_congr
      intro t ht
      rw [if_neg]
      exact fun hcont => hne_iter t (by omega) hcont
    rw [show R.length - 1 - 1 = R.length - 2 from by omega, hcongr, hlastT]
    simp
  · -- predecessor membership under the new arrays
    intro x hx
    have hxT := hTmem x hx
    have hxR : x ∈ R := hmemT x hxT
    by_cases hxn : x = S cur
    · rw [hxn]
      dsimp only
      rw [if_pos rfl]
      exact hprevT
    · dsimp only
      rw [if_neg hxn, htail]
      have hPxR : P x ∈ R := hPmem x hxR
      rcases hsplitR (P x) hPxR with hpc | hpt
      · exfalso
        have h1 : S (P x) = x := hSP x hxR
        rw [hpc] at h1
        exact hxn h1.symm
      · exact hpt
  · -- `P' (S' x) = x`
    intro x hx
    have hxT := hTmem x hx
    have hxR : x ∈ R := hmemT x hxT
    have hxne : x ≠ cur := fun hc => hcurtail (hc ▸ hxT)
    by_cases hxp : x = P cur
    · rw [hxp]
      dsimp only
      rw [if_pos rfl, if_pos rfl]
    · dsimp only
      rw [if_neg hxp]
      have hSxR : S x ∈ R := hdata.succ_mem (by omega) x hxR
      have hSx : S x ≠ S cur := fun heq => hxne (hdata.succ_inj hxR hcurmem heq)
      rw [if_neg hSx]
      exact hPS x hxR
  · -- `S' (P' x) = x`
    intro x hx
    have hxT := hTmem x hx
    have hxR : x ∈ R := hmemT x hxT
    have hxne : x ≠ cur := fun hc => hcurtail (hc ▸ hxT)
    by_cases hxn : x = S cur
    · rw [hxn]
      dsimp only
      rw [if_pos rfl, if_pos rfl]
    · dsimp only
      rw [if_neg hxn]
      have hPxR : P x ∈ R := hPmem x hxR
      have hPx : P x ≠ P cur := by
        intro heq
        have h1 : S (P x) = x := hSP x hxR
        have h2 : S (P cur) = cur := hSP cur hcurmem
        rw [heq] at h1
        rw [h1] at h2
        exact hxne h2
      rw [if_neg hPx]
      exact hSP x hxR

/-- A non-clipping advance preserves both the ring and its remaining count. -/
theorem RingCountInv.rotate {S P : Nat → Nat} {n remaining cur : Nat} {R : List Nat}
    (h : RingCountInv S P n remaining cur R) (hL : 2 ≤ R.length) :
    RingCountInv S P n remaining (S cur) (rotate R) := by
  rcases h with ⟨hRing, hCount⟩
  rcases hCount with ⟨hCount, hBound⟩
  exact ⟨RingInv_rotate hRing hL, by rw [rotate_length, ← hCount], hBound⟩

/-- A clip unlinks one corner and decrements the remaining count in lockstep. -/
theorem RingCountInv.unlink {S P : Nat → Nat} {n remaining cur : Nat} {R : List Nat}
    (h : RingCountInv S P n remaining cur R) (hL : 2 ≤ R.length) :
    RingCountInv
      (fun i => if i = P cur then S cur else S i)
      (fun i => if i = S cur then P cur else P i)
      n (remaining - 1) (S cur) (unlink R) := by
  rcases h with ⟨hRing, hCount⟩
  rcases hCount with ⟨hCount, hBound⟩
  refine ⟨RingInv_unlink hRing hL, ?_, ?_⟩
  rw [hCount]
  have hlen := RingInv.unlink_length hRing hL
  omega
  omega

end Obj
