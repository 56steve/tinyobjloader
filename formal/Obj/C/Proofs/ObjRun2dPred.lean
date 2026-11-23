import Obj.C.Proofs.ObjRun2dLoop1
import Obj.Ring
namespace Obj.C.Proofs
open Obj.C Obj

/-- `iter f t x = f^[t] x`, applying `f` after the recursive call. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => f (iter f t x)

theorem iter_eq_iterNX (f : Nat → Nat) (t x : Nat) :
    iter f t x = iterNX f t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [iter, iterNX, ih]

/-- The predecessor loop's fixed-length chain premises follow from the ring
    invariant for any start and target among the active vertices. -/
theorem pred_chain_from_ring {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (hRing : RingInv S P n cur R) (hLen : 2 ≤ R.length)
    {start target : Nat} (hstart : start ∈ R) (htarget : target ∈ R) :
    ∃ T, T < R.length ∧ iter S T start = target ∧
      (∀ t < T, iter S t start ≠ target) ∧
      (∀ t ≤ T, iter S t start < n) := by
  obtain ⟨T, hT, hTarget, hMin, hBound⟩ :=
    RingInv.chain_between hRing hLen hstart htarget
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · simpa [iter_eq_iterNX] using hTarget
  · intro t ht heq
    apply hMin t ht
    simpa [iter_eq_iterNX] using heq
  · intro t ht
    simpa [iter_eq_iterNX] using hBound t ht

/-- Packaged result of the loop2 predecessor search: a finite first-hit chain,
    its generated execution and blocker flag, and preservation of local 27. -/
def PredSearchResult (s : State) (R : List Nat) (nx : Nat → Nat)
    (start endv : Nat) (Gv : Nat → Bool) : Prop :=
  ∃ T sf, T < R.length ∧ iter nx T start = endv ∧
    ExS Gen.prog s Gen.tobj_tess_run2d_loop2 .normal sf ∧
    sf.locals 28 = some (boolVal ((List.range T).any (fun t => Gv (iter nx t start)))) ∧
    sf.locals 27 = s.locals 27 ∧ sf.mem = s.mem ∧ sf.ro = s.ro ∧
    sf.locals 15 = s.locals 15 ∧ sf.locals 16 = s.locals 16 ∧
    sf.locals 17 = s.locals 17 ∧ sf.locals 18 = s.locals 18 ∧
    sf.locals 20 = s.locals 20 ∧ sf.locals 2 = s.locals 2 ∧
    sf.locals 0 = s.locals 0 ∧ sf.locals 6 = s.locals 6 ∧
    sf.locals 8 = s.locals 8 ∧ sf.locals 19 = s.locals 19

theorem ne_u32 (a b : Nat) :
    evalBin .ne (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (decide (a ≠ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind]

/-- Guard of `tobj_tess_run2d_loop2`: `cur != end`. -/
def predGuard : Expr := .bin .ne (some ⟨32, false⟩) (.var 29) (.var 19)

/-- Body of `tobj_tess_run2d_loop2` (the predecessor search). -/
def predBody : Stmt :=
  .seq (.ite (.land (.call 28 [(.var 0), (.var 29)]) (.call 46 [(.call 47 [(.var 0), (.var 29)]),
      (.var 21), (.var 22), (.var 23), (.var 8), (.var 26)]))
    (.seq (.set 28 (.const (.int ⟨32, true⟩ 1))) .brk) .skip)
    (.set 29 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 29) 4)))

theorem pred_eq : Gen.tobj_tess_run2d_loop2 =
    .loop (.ite predGuard predBody .brk) .skip := by
  rfl


/-- The locals and memory that the predecessor-search condition reads: fixed through the loop. -/
def PredFixed (m : Mem) (L0 L8 L19 L21 L22 L23 L26 : Option Val) (st : State) : Prop :=
  st.mem = m ∧ st.locals 0 = L0 ∧ st.locals 8 = L8 ∧ st.locals 19 = L19 ∧ st.locals 21 = L21 ∧
  st.locals 22 = L22 ∧ st.locals 23 = L23 ∧ st.locals 26 = L26

/-- One induction over the remaining steps `k` of the predecessor search.  The chain is
    `cur_t = nx^[t] start`; the loop stops at `cur = endv` (`cur_T = endv`) or at the first `t`
    with `Gv (cur_t) = true` (then flag `28 := 1` and `break`). -/
theorem pred_aux (m : Mem) (L0 L8 L19 L21 L22 L23 L26 : Option Val) (n T start endv : Nat)
    (nx : Nat → Nat) (Gv : Nat → Bool)
    (hT : iter nx T start = endv) (hmin : ∀ t < T, iter nx t start ≠ endv)
    (hbound : ∀ t ≤ T, iter nx t start < n)
    (hL19 : L19 = some (.int ⟨32, false⟩ endv))
    (hcond : ∀ v, v < n → ∀ st, PredFixed m L0 L8 L19 L21 L22 L23 L26 st →
      st.locals 29 = some (.int ⟨32, false⟩ v) →
      EvE Gen.prog st (.land (.call 28 [(.var 0), (.var 29)]) (.call 46 [(.call 47 [(.var 0), (.var 29)]),
        (.var 21), (.var 22), (.var 23), (.var 8), (.var 26)])) (boolVal (Gv v)))
    (hnext : ∀ v, v < n → ∀ st, PredFixed m L0 L8 L19 L21 L22 L23 L26 st →
      st.locals 29 = some (.int ⟨32, false⟩ v) →
      EvE Gen.prog st (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 29) 4))
        (.int ⟨32, false⟩ (nx v))) :
    ∀ k, ∀ st, PredFixed m L0 L8 L19 L21 L22 L23 L26 st →
      st.locals 29 = some (.int ⟨32, false⟩ (iter nx (T - k) start)) →
      st.locals 28 = some (.int ⟨32, true⟩ 0) → k ≤ T →
      (∀ t < T - k, Gv (iter nx t start) = false) →
      ∃ sf, ExS Gen.prog st Gen.tobj_tess_run2d_loop2 .normal sf ∧
        sf.locals 28 = some (.int ⟨32, true⟩
          (if (List.range T).any (fun t => Gv (iter nx t start)) then 1 else 0)) ∧
        sf.locals 27 = st.locals 27 ∧ sf.mem = st.mem ∧ sf.ro = st.ro ∧
        sf.locals 15 = st.locals 15 ∧ sf.locals 16 = st.locals 16 ∧
        sf.locals 17 = st.locals 17 ∧ sf.locals 18 = st.locals 18 ∧
        sf.locals 20 = st.locals 20 ∧ sf.locals 2 = st.locals 2 ∧
        sf.locals 0 = st.locals 0 ∧ sf.locals 6 = st.locals 6 ∧
        sf.locals 8 = st.locals 8 ∧ sf.locals 19 = st.locals 19 := by
  intro k
  induction k with
  | zero =>
    intro st hfx hcur h28 _ hgood
    rw [Nat.sub_zero, hT] at hcur
    rw [pred_eq]
    have hany : (List.range T).any (fun t => Gv (iter nx t start)) = false := by
      rw [List.any_eq_false]
      intro t ht
      rw [List.mem_range] at ht
      simp [hgood t (by omega)]
    have l19 : st.locals 19 = some (.int ⟨32, false⟩ endv) := by rw [hfx.2.2.2.1, hL19]
    have hguard : EvE Gen.prog st predGuard (boolVal false) :=
      EvE.bin (EvE.var hcur) (EvE.var l19) (by rw [ne_u32]; simp)
    refine ⟨st, ExS.loop_brk (ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      ExS.brk), ?_⟩
    simp [h28, hany]
  | succ k ih =>
    intro st hfx hcur h28 hk hgood
    have hlt : T - (k + 1) < T := by omega
    have hne : iter nx (T - (k + 1)) start ≠ endv := hmin _ hlt
    have l19 : st.locals 19 = some (.int ⟨32, false⟩ endv) := by rw [hfx.2.2.2.1, hL19]
    have hguard : EvE Gen.prog st predGuard (boolVal true) :=
      EvE.bin (EvE.var hcur) (EvE.var l19) (by rw [ne_u32]; simp [hne])
    have hC := hcond _ (hbound _ (by omega)) st hfx hcur
    rw [pred_eq]
    by_cases hg : Gv (iter nx (T - (k + 1)) start) = true
    · -- the predecessor is found: flag := 1 and break
      let st1 : State := { st with locals := st.locals.upd 28 (.int ⟨32, true⟩ 1) }
      have hset : ExS Gen.prog st (.set 28 (.const (.int ⟨32, true⟩ 1))) .normal st1 :=
        ExS.set (EvE.const _)
      have hin : ExS Gen.prog st (.seq (.set 28 (.const (.int ⟨32, true⟩ 1))) .brk) .brk st1 :=
        ExS.seq hset ExS.brk
      have hcI : ExS Gen.prog st (.ite (.land (.call 28 [(.var 0), (.var 29)]) (.call 46
          [(.call 47 [(.var 0), (.var 29)]), (.var 21), (.var 22), (.var 23), (.var 8), (.var 26)]))
          (.seq (.set 28 (.const (.int ⟨32, true⟩ 1))) .brk) .skip) .brk st1 :=
        ExS.ite (p := Gen.prog) hC (bc := true) (by rw [truthy_boolVal_cdx, hg]) hin
      have hbodyP : ExS Gen.prog st predBody .brk st1 := ExS.seq_brk hcI
      have hgI : ExS Gen.prog st (.ite predGuard predBody .brk) .brk st1 :=
        ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbodyP
      have hany : (List.range T).any (fun t => Gv (iter nx t start)) = true := by
        rw [List.any_eq_true]
        exact ⟨T - (k + 1), List.mem_range.mpr hlt, hg⟩
      refine ⟨st1, ExS.loop_brk hgI, ?_⟩
      simp [st1, Locals.upd, hany]
    · -- not a predecessor: continue with the successor
      have hg' : Gv (iter nx (T - (k + 1)) start) = false := by
        cases h : Gv (iter nx (T - (k + 1)) start)
        · rfl
        · exact absurd h hg
      have hcI : ExS Gen.prog st (.ite (.land (.call 28 [(.var 0), (.var 29)]) (.call 46
          [(.call 47 [(.var 0), (.var 29)]), (.var 21), (.var 22), (.var 23), (.var 8), (.var 26)]))
          (.seq (.set 28 (.const (.int ⟨32, true⟩ 1))) .brk) .skip) .normal st :=
        ExS.ite (p := Gen.prog) hC (bc := false) (by rw [truthy_boolVal_cdx, hg']) ExS.skip
      have hnE := hnext _ (hbound _ (by omega)) st hfx hcur
      have hset29 : ExS Gen.prog st (.set 29 (.load (.int ⟨32, false⟩) (.index (.load .ptr
          (.field (.var 0) 8)) (.var 29) 4))) .normal
          { st with locals := st.locals.upd 29 (.int ⟨32, false⟩ (nx (iter nx (T - (k + 1)) start))) } :=
        ExS.set hnE
      have hbodyN : ExS Gen.prog st predBody .normal
          { st with locals := st.locals.upd 29 (.int ⟨32, false⟩ (nx (iter nx (T - (k + 1)) start))) } :=
        ExS.seq hcI hset29
      have hgN : ExS Gen.prog st (.ite predGuard predBody .brk) .normal
          { st with locals := st.locals.upd 29 (.int ⟨32, false⟩ (nx (iter nx (T - (k + 1)) start))) } :=
        ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbodyN
      have hnx : nx (iter nx (T - (k + 1)) start) = iter nx (T - k) start := by
        rw [show T - k = (T - (k + 1)) + 1 from by omega]
        rfl
      have hfx' : PredFixed m L0 L8 L19 L21 L22 L23 L26
          { st with locals := st.locals.upd 29 (.int ⟨32, false⟩ (nx (iter nx (T - (k + 1)) start))) } := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfx
        refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Locals.upd, *]
      obtain ⟨sf, hloop, hflag, h27, hmem, hro, h15, h16, h17, h18, h20, h2,
        h0, h6, h8, h19⟩ := ih
        { st with locals := st.locals.upd 29 (.int ⟨32, false⟩ (nx (iter nx (T - (k + 1)) start))) }
        hfx' (by simp [Locals.upd, hnx]) (by simp [Locals.upd, h28]) (by omega)
        (fun t ht => by
          by_cases htl : t < T - (k + 1)
          · exact hgood t htl
          · have : t = T - (k + 1) := by omega
            subst this
            exact hg')
      have h27' : sf.locals 27 = st.locals 27 := by
        simpa [Locals.upd] using h27
      have hmem' : sf.mem = st.mem := by simpa [Locals.upd] using hmem
      have hro' : sf.ro = st.ro := by simpa [Locals.upd] using hro
      have h15' : sf.locals 15 = st.locals 15 := by simpa [Locals.upd] using h15
      have h16' : sf.locals 16 = st.locals 16 := by simpa [Locals.upd] using h16
      have h17' : sf.locals 17 = st.locals 17 := by simpa [Locals.upd] using h17
      have h18' : sf.locals 18 = st.locals 18 := by simpa [Locals.upd] using h18
      have h20' : sf.locals 20 = st.locals 20 := by simpa [Locals.upd] using h20
      have h2' : sf.locals 2 = st.locals 2 := by simpa [Locals.upd] using h2
      have h0' : sf.locals 0 = st.locals 0 := by simpa [Locals.upd] using h0
      have h6' : sf.locals 6 = st.locals 6 := by simpa [Locals.upd] using h6
      have h8' : sf.locals 8 = st.locals 8 := by simpa [Locals.upd] using h8
      have h19' : sf.locals 19 = st.locals 19 := by simpa [Locals.upd] using h19
      exact ⟨sf, ExS.loop_next hgN (Or.inl rfl) ExS.skip hloop,
        hflag, h27', hmem', hro', h15', h16', h17', h18', h20', h2',
        h0', h6', h8', h19'⟩

/-- **`tobj_tess_run2d_loop2`** (predecessor search).  Starting at `cur = start` with flag `0`,
    the loop walks the chain `cur_t = nx^[t] start` until `cur = endv` or the first `t` whose vertex
    passes the condition `Gv`; the final flag is `1` iff some visited vertex passes it. -/
theorem run2d_pred_loop (m : Mem) (L0 L8 L19 L21 L22 L23 L26 : Option Val) (n T start endv : Nat)
    (nx : Nat → Nat) (Gv : Nat → Bool) (s : State)
    (hT : iter nx T start = endv) (hmin : ∀ t < T, iter nx t start ≠ endv)
    (hbound : ∀ t ≤ T, iter nx t start < n)
    (hL19 : L19 = some (.int ⟨32, false⟩ endv))
    (hcond : ∀ v, v < n → ∀ st, PredFixed m L0 L8 L19 L21 L22 L23 L26 st →
      st.locals 29 = some (.int ⟨32, false⟩ v) →
      EvE Gen.prog st (.land (.call 28 [(.var 0), (.var 29)]) (.call 46 [(.call 47 [(.var 0), (.var 29)]),
        (.var 21), (.var 22), (.var 23), (.var 8), (.var 26)])) (boolVal (Gv v)))
    (hnext : ∀ v, v < n → ∀ st, PredFixed m L0 L8 L19 L21 L22 L23 L26 st →
      st.locals 29 = some (.int ⟨32, false⟩ v) →
      EvE Gen.prog st (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 29) 4))
        (.int ⟨32, false⟩ (nx v)))
    (hfx : PredFixed m L0 L8 L19 L21 L22 L23 L26 s)
    (hcur : s.locals 29 = some (.int ⟨32, false⟩ start))
    (h28 : s.locals 28 = some (.int ⟨32, true⟩ 0)) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_run2d_loop2 .normal sf ∧
      sf.locals 28 = some (.int ⟨32, true⟩
        (if (List.range T).any (fun t => Gv (iter nx t start)) then 1 else 0)) ∧
      sf.locals 27 = s.locals 27 ∧ sf.mem = s.mem ∧ sf.ro = s.ro ∧
      sf.locals 15 = s.locals 15 ∧ sf.locals 16 = s.locals 16 ∧
      sf.locals 17 = s.locals 17 ∧ sf.locals 18 = s.locals 18 ∧
      sf.locals 20 = s.locals 20 ∧ sf.locals 2 = s.locals 2 ∧
      sf.locals 0 = s.locals 0 ∧ sf.locals 6 = s.locals 6 ∧
      sf.locals 8 = s.locals 8 ∧ sf.locals 19 = s.locals 19 := by
  have hstart : s.locals 29 = some (.int ⟨32, false⟩ (iter nx (T - T) start)) := by
    simpa [iter] using hcur
  obtain ⟨sf, hloop, hflag, h27, hmem, hro, h15, h16, h17, h18, h20, h2,
    h0, h6, h8, h19⟩ :=
    pred_aux m L0 L8 L19 L21 L22 L23 L26 n T start endv nx Gv hT hmin hbound hL19 hcond hnext
      T s hfx hstart h28 (Nat.le_refl T) (fun t ht => absurd ht (by omega))
  exact ⟨sf, hloop, hflag, h27, hmem, hro, h15, h16, h17, h18, h20, h2,
    h0, h6, h8, h19⟩

end Obj.C.Proofs
