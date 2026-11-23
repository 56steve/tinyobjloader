import Obj.C.Proofs.ObjPointInTri
import Obj.C.Proofs.ObjTessCoreErr
import Obj.Ring
namespace Obj.C.Proofs
open Obj.C Obj

/-- The concatenated `u32` little-endian encodings of `f 0 … f (j-1)`. -/
def enc4 (f : Nat → Nat) (j : Nat) : Block := (List.range j).flatMap (fun i => encodeLE 4 (f i))

theorem enc4_succ (f : Nat → Nat) (j : Nat) :
    enc4 f (j+1) = enc4 f j ++ encodeLE 4 (f j) := by
  unfold enc4
  rw [List.range_succ, List.flatMap_append]
  simp

theorem enc4_length (f : Nat → Nat) (j : Nat) : (enc4 f j).length = 4 * j := by
  induction j with
  | zero => simp [enc4]
  | succ k ih =>
    rw [enc4_succ, List.length_append, ih, encodeLE_length]
    omega

/-- Writing one `u32` cell of an array block keeps the array's `enc4` picture. -/
theorem block_cell_step (B : Block) (no j : Nat) (f : Nat → Nat)
    (hB : no + 4 * (j + 1) ≤ B.length) :
    (B.take no ++ enc4 f j ++ B.drop (no + 4 * j)).take (no + 4 * j)
        ++ encodeLE 4 (f j)
        ++ (B.take no ++ enc4 f j ++ B.drop (no + 4 * j)).drop (no + 4 * j + 4)
      = B.take no ++ enc4 f (j+1) ++ B.drop (no + 4 * (j+1)) := by
  have hl1 : (B.take no ++ enc4 f j).length = no + 4 * j := by
    simp [List.length_take, enc4_length]; omega
  have hA : (B.take no ++ enc4 f j ++ B.drop (no + 4 * j)).take (no + 4 * j)
      = B.take no ++ enc4 f j := by
    rw [List.take_left' hl1]
  have hD : (B.take no ++ enc4 f j ++ B.drop (no + 4 * j)).drop (no + 4 * j + 4)
      = (B.drop (no + 4 * j)).drop 4 := by
    rw [show no + 4 * j + 4 = (B.take no ++ enc4 f j).length + 4 from by omega,
      List.drop_length_add_append]
  rw [hA, hD, enc4_succ, show no + 4 * (j+1) = no + 4 * j + 4 from by omega, List.drop_drop]
  simp [List.append_assoc]


theorem sub_u32_ok (a b : Nat) (h : b ≤ a) :
    evalBin .sub (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (a - b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind, h]

/-- Loop guard `j < n` (u32). -/
def initGuard : Expr := .bin .lt (some ⟨32, false⟩) (.var 10) (.var 1)

/-- Counter step `j := (u32)(j + 1)` (the `set 10` of loop0). -/
def initStep : Stmt :=
  .set 10 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 10))
    (.const (.int ⟨32, false⟩ 1))))

/-- The loop body: `nxt[j] = (j+1) % n`, `prv[j] = (j + n - 1) % n`. -/
def initBody : Stmt :=
  .seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 10) 4)
      (.bin .mod (some ⟨32, false⟩) (.bin .add (some ⟨32, false⟩) (.var 10)
        (.const (.int ⟨32, false⟩ 1))) (.var 1)))
    (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 10) 4)
      (.bin .mod (some ⟨32, false⟩) (.bin .sub (some ⟨32, false⟩) (.bin .add (some ⟨32, false⟩)
        (.var 10) (.var 1)) (.const (.int ⟨32, false⟩ 1))) (.var 1)))

theorem initLoop_eq : Gen.tobj_tess_run2d_loop0 =
    .loop (.ite initGuard initBody .brk) initStep := by
  rfl

/-- The `nxt` / `prv` array values after `j` iterations. -/
def nxtVal (n : Nat) (i : Nat) : Nat := (i + 1) % n
def prvVal (n : Nat) (i : Nat) : Nat := (i + n - 1) % n

theorem iter_nxtVal_of_lt (n t : Nat) (hn : 0 < n) (ht : t < n) :
    iterNX (nxtVal n) t 0 = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ht' : t < n := by omega
      rw [iterNX_succ, ih ht']
      exact Nat.mod_eq_of_lt (by omega)

theorem prvVal_nxtVal (n x : Nat) (hn : 0 < n) (hx : x < n) :
    prvVal n (nxtVal n x) = x := by
  by_cases hlast : x + 1 = n
  · have hprev : prvVal n 0 = n - 1 := by
      unfold prvVal
      rw [show 0 + n - 1 = n - 1 from by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [show nxtVal n x = 0 from by
      unfold nxtVal
      rw [hlast, Nat.mod_self]]
    rw [hprev]
    omega
  · have hnext : x + 1 < n := by omega
    have hsum : x + 1 + n - 1 = x + n := by omega
    unfold prvVal nxtVal
    rw [Nat.mod_eq_of_lt hnext, hsum, Nat.add_mod]
    simp [Nat.mod_eq_of_lt hx]

theorem nxtVal_prvVal (n x : Nat) (hn : 0 < n) (hx : x < n) :
    nxtVal n (prvVal n x) = x := by
  by_cases hx0 : x = 0
  · subst x
    have hprev : prvVal n 0 = n - 1 := by
      unfold prvVal
      rw [show 0 + n - 1 = n - 1 from by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hprev]
    have hsum : n - 1 + 1 = n := by omega
    unfold nxtVal
    rw [hsum, Nat.mod_self]
  · have hxpos : 1 ≤ x := by omega
    have hsum : x + n - 1 = (x - 1) + n := by omega
    have hprev : prvVal n x = x - 1 := by
      unfold prvVal
      rw [hsum, Nat.add_mod]
      simp [Nat.mod_eq_of_lt (show x - 1 < n by omega)]
    rw [hprev]
    unfold nxtVal
    rw [Nat.sub_add_cancel hxpos]
    exact Nat.mod_eq_of_lt hx

theorem ringInv_init (n : Nat) (hn : 0 < n) :
    RingInv (nxtVal n) (prvVal n) n 0 (List.range n) := by
  have hmap : (List.range n).map (fun t => iterNX (nxtVal n) t 0) = List.range n := by
    calc
      (List.range n).map (fun t => iterNX (nxtVal n) t 0) =
          (List.range n).map id := by
        apply List.map_congr_left
        intro t ht
        change iterNX (nxtVal n) t 0 = t
        exact iter_nxtVal_of_lt n t hn (List.mem_range.mp ht)
      _ = List.range n := List.map_id _
  have hcycle : CycleFrom (nxtVal n) n 0 = List.range n := by
    rw [cycleFrom_eq_map]
    exact hmap
  refine ⟨by simpa using hcycle, List.nodup_range, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact List.mem_range.mp hx
  · have hlast : iterNX (nxtVal n) (n - 1) 0 = n - 1 :=
      iter_nxtVal_of_lt n (n - 1) hn (by omega)
    simp only [List.length_range]
    rw [hlast]
    unfold nxtVal
    rw [show n - 1 + 1 = n from by omega, Nat.mod_self]
  · intro x hx
    exact List.mem_range.mpr (Nat.mod_lt _ hn)
  · intro x hx
    exact prvVal_nxtVal n x hn (List.mem_range.mp hx)
  · intro x hx
    exact nxtVal_prvVal n x hn (List.mem_range.mp hx)

/-- The loop0 initialization gives loop3's ring invariant and initializes
    `remaining` to the number of polygon corners. -/
theorem ringCountInv_init (n : Nat) (hn : 0 < n) :
    RingCountInv (nxtVal n) (prvVal n) n n 0 (List.range n) := by
  exact ⟨ringInv_init n hn, by simp, Nat.le_refl n⟩

theorem cur_len (B : Block) (no j : Nat) (f : Nat → Nat) (h : no + 4 * j ≤ B.length) :
    (B.take no ++ enc4 f j ++ B.drop (no + 4 * j)).length = B.length := by
  simp only [List.length_append, List.length_take, List.length_drop, enc4_length]
  omega

theorem nxt_full (n : Nat) (hn : 0 < n) : nxtVal n = fun i => (i + 1) % n := rfl

/-- **`tobj_tess_run2d` loop 0**: `nxt[j] = (j+1)%n`, `prv[j] = (j+n-1)%n` for `j < n`, written
    through the `nxt` array at `(nb, no)` and the `prv` array at `(vb, vo)`. -/
theorem run2d_init_loop (m : Mem) (wb nb no vb vo : Nat) (wblk Bn Bv : Block) (n : Nat)
    (hn : 0 < n) (hn2 : n < 2147483648)
    (hwm : m wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr vb vo)))
    (hnb : nb < 4294967295) (hno : no < 4294967296) (hvb : vb < 4294967295)
    (hvo : vo < 4294967296)
    (hBn : m nb = some Bn) (hBv : m vb = some Bv)
    (hnlen : no + 4 * n ≤ Bn.length) (hvlen : vo + 4 * n ≤ Bv.length)
    (hwn : wb ≠ nb) (hwv : wb ≠ vb) (hnv : nb ≠ vb)
    (s : State) (h0 : s.locals 0 = some (.ptr wb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h10 : s.locals 10 = some (.int ⟨32, false⟩ 0)) (hmem : s.mem = m) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_run2d_loop0 .normal sf ∧
      sf.mem nb = some (Bn.take no ++ enc4 (nxtVal n) n ++ Bn.drop (no + 4 * n)) ∧
      sf.mem vb = some (Bv.take vo ++ enc4 (prvVal n) n ++ Bv.drop (vo + 4 * n)) ∧
      (∀ b, b ≠ nb → b ≠ vb → sf.mem b = m b) := by
  rw [initLoop_eq]
  let P : Nat → State → Prop := fun k st => k ≤ n ∧ st.locals 0 = some (.ptr wb 0) ∧
    st.locals 1 = some (.int ⟨32, false⟩ n) ∧ st.locals 10 = some (.int ⟨32, false⟩ (n - k)) ∧
    st.ro = false ∧
    st.mem nb = some (Bn.take no ++ enc4 (nxtVal n) (n - k) ++ Bn.drop (no + 4 * (n - k))) ∧
    st.mem vb = some (Bv.take vo ++ enc4 (prvVal n) (n - k) ++ Bv.drop (vo + 4 * (n - k))) ∧
    (∀ b, b ≠ nb → b ≠ vb → st.mem b = m b)
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl n, h0, h1, ?_, hro, ?_, ?_, fun b _ _ => by rw [hmem]⟩
    · rw [show n - n = 0 from by omega]; exact h10
    · rw [show n - n = 0 from by omega, hmem, hBn]
      simp [enc4, List.take_append_drop]
    · rw [show n - n = 0 from by omega, hmem, hBv]
      simp [enc4, List.take_append_drop]
  have hstep' : ∀ k st, P (k+1) st → ∃ sA sB,
      ExS Gen.prog st (.ite initGuard initBody .brk) .normal sA ∧
      ExS Gen.prog sA initStep .normal sB ∧ P k sB := by
    intro k st hs
    obtain ⟨hk, l0s, l1s, l10s, hros, hnbs, hvbs, hother⟩ := hs
    obtain ⟨j, hj⟩ : ∃ j, j = n - (k+1) := ⟨_, rfl⟩
    rw [← hj] at l10s hnbs hvbs
    have hjn : j < n := by omega
    have hguard : EvE Gen.prog st initGuard (boolVal true) :=
      EvE.bin (EvE.var l10s) (EvE.var l1s) (by rw [lt_u32]; simp [hjn])
    have hwst : st.mem wb = some wblk := by rw [hother wb hwn hwv]; exact hwm
    have hcur_n : no + 4 * j ≤ (Bn.take no ++ enc4 (nxtVal n) j ++ Bn.drop (no + 4 * j)).length := by
      rw [cur_len _ _ _ _ (by omega)]; omega
    have hcur_v : vo + 4 * j ≤ (Bv.take vo ++ enc4 (prvVal n) j ++ Bv.drop (vo + 4 * j)).length := by
      rw [cur_len _ _ _ _ (by omega)]; omega
    -- store 1: nxt[j] = (j+1) % n
    have hf8 : EvE Gen.prog st (.field (.var 0) 8) (.ptr wb 8) :=
      fa_at st (.var 0) wb 8 wblk (EvE.var l0s) hwst (by omega)
    have hld8 : load st.mem .ptr (.ptr wb 8) = .ok (.ptr nb no) :=
      load_ptr_at_drop st.mem wb 8 wblk nb no hwst hnb hno (by omega) hc8
    have hnp : EvE Gen.prog st (.load .ptr (.field (.var 0) 8)) (.ptr nb no) :=
      EvE.load hf8 hld8
    have hadA : EvE Gen.prog st (.index (.load .ptr (.field (.var 0) 8)) (.var 10) 4)
        (.ptr nb (no + 4 * j)) :=
      EvE.index hnp (EvE.var l10s) (by
        rw [if_neg (by decide)]
        unfold ptrAddN
        simp only [hnbs]
        rw [if_pos (by omega), Nat.mul_comm])
    have hvA : EvE Gen.prog st (.bin .mod (some ⟨32, false⟩) (.bin .add (some ⟨32, false⟩) (.var 10)
        (.const (.int ⟨32, false⟩ 1))) (.var 1)) (.int ⟨32, false⟩ (nxtVal n j)) :=
      EvE.bin (EvE.bin (EvE.var l10s) (EvE.const _) (add_u32 j 1 (by omega))) (EvE.var l1s)
        (mod_u32 _ _ (by omega))
    have hoA : no + 4 * j + 4 ≤ (Bn.take no ++ enc4 (nxtVal n) j ++ Bn.drop (no + 4 * j)).length := by
      rw [cur_len _ _ _ _ (by omega)]; omega
    obtain ⟨sA, hstA, hmemA, hroA, hlocA⟩ := store_intK_exs st ⟨32, false⟩ 4 (by decide) _ _ nb
      (no + 4 * j) (Bn.take no ++ enc4 (nxtVal n) j ++ Bn.drop (no + 4 * j)) (nxtVal n j)
      hadA hvA hnbs hoA hros
    have hnv' : vb ≠ nb := Ne.symm hnv
    have hnbA : sA.mem nb = some (Bn.take no ++ enc4 (nxtVal n) (j+1) ++ Bn.drop (no + 4 * (j+1))) := by
      rw [hmemA]
      simp only [Mem.upd, if_true]
      rw [block_cell_step Bn no j (nxtVal n) (by omega)]
    have hvbA : sA.mem vb = some (Bv.take vo ++ enc4 (prvVal n) j ++ Bv.drop (vo + 4 * j)) := by
      rw [hmemA]
      simp only [Mem.upd, hnv', if_false]
      exact hvbs
    have hotherA : ∀ b, b ≠ nb → b ≠ vb → sA.mem b = m b := by
      intro b h1 h2
      rw [hmemA]
      simp only [Mem.upd, h1, if_false]
      exact hother b h1 h2
    have hwA : sA.mem wb = some wblk := by rw [hotherA wb hwn hwv]; exact hwm
    have hlA0 : sA.locals 0 = some (.ptr wb 0) := by rw [hlocA]; exact l0s
    have hlA1 : sA.locals 1 = some (.int ⟨32, false⟩ n) := by rw [hlocA]; exact l1s
    have hlA10 : sA.locals 10 = some (.int ⟨32, false⟩ j) := by rw [hlocA]; exact l10s
    have hf16 : EvE Gen.prog sA (.field (.var 0) 16) (.ptr wb 16) :=
      fa_at sA (.var 0) wb 16 wblk (EvE.var hlA0) hwA (by omega)
    have hld16 : load sA.mem .ptr (.ptr wb 16) = .ok (.ptr vb vo) :=
      load_ptr_at_drop sA.mem wb 16 wblk vb vo hwA hvb hvo (by omega) hc16
    have hpv : EvE Gen.prog sA (.load .ptr (.field (.var 0) 16)) (.ptr vb vo) :=
      EvE.load hf16 hld16
    have hadB : EvE Gen.prog sA (.index (.load .ptr (.field (.var 0) 16)) (.var 10) 4)
        (.ptr vb (vo + 4 * j)) :=
      EvE.index hpv (EvE.var hlA10) (by
        rw [if_neg (by decide)]
        unfold ptrAddN
        simp only [hvbA]
        rw [if_pos (by omega), Nat.mul_comm])
    have hvB : EvE Gen.prog sA (.bin .mod (some ⟨32, false⟩) (.bin .sub (some ⟨32, false⟩)
        (.bin .add (some ⟨32, false⟩) (.var 10) (.var 1)) (.const (.int ⟨32, false⟩ 1))) (.var 1))
        (.int ⟨32, false⟩ (prvVal n j)) :=
      EvE.bin (EvE.bin (EvE.bin (EvE.var hlA10) (EvE.var hlA1) (add_u32 j n (by omega)))
        (EvE.const _) (sub_u32_ok (j + n) 1 (by omega))) (EvE.var hlA1)
        (mod_u32 _ _ (by omega))
    have hoB : vo + 4 * j + 4 ≤ (Bv.take vo ++ enc4 (prvVal n) j ++ Bv.drop (vo + 4 * j)).length := by
      rw [cur_len _ _ _ _ (by omega)]; omega
    obtain ⟨sB, hstB, hmemB, hroB, hlocB⟩ := store_intK_exs sA ⟨32, false⟩ 4 (by decide) _ _ vb
      (vo + 4 * j) (Bv.take vo ++ enc4 (prvVal n) j ++ Bv.drop (vo + 4 * j)) (prvVal n j)
      hadB hvB hvbA hoB (hroA.trans hros)
    have hnbB : sB.mem nb = some (Bn.take no ++ enc4 (nxtVal n) (j+1) ++ Bn.drop (no + 4 * (j+1))) := by
      rw [hmemB]
      simp only [Mem.upd, hnv, if_false]
      exact hnbA
    have hvbB : sB.mem vb = some (Bv.take vo ++ enc4 (prvVal n) (j+1) ++ Bv.drop (vo + 4 * (j+1))) := by
      rw [hmemB]
      simp only [Mem.upd, if_true]
      rw [block_cell_step Bv vo j (prvVal n) (by omega)]
    have hotherB : ∀ b, b ≠ nb → b ≠ vb → sB.mem b = m b := by
      intro b h1 h2
      rw [hmemB]
      simp only [Mem.upd, h2, if_false]
      exact hotherA b h1 h2
    have hlB10 : sB.locals 10 = some (.int ⟨32, false⟩ j) := by rw [hlocB]; exact hlA10
    have hlB0 : sB.locals 0 = some (.ptr wb 0) := by rw [hlocB]; exact hlA0
    have hlB1 : sB.locals 1 = some (.int ⟨32, false⟩ n) := by rw [hlocB]; exact hlA1
    -- counter: j := j + 1
    have hcnt : EvE Gen.prog sB (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 1)))) (.int ⟨32, false⟩ (j + 1)) :=
      EvE.cast (EvE.bin (EvE.cast (EvE.var hlB10) (cast_u32 j (by omega))) (EvE.const _)
        (add_u32 j 1 (by omega))) (cast_u32 (j + 1) (by omega))
    have hsC : ExS Gen.prog sB initStep .normal
        { sB with locals := sB.locals.upd 10 (.int ⟨32, false⟩ (j + 1)) } := by
      unfold initStep
      exact ExS.set hcnt
    have hif : ExS Gen.prog st (.ite initGuard initBody .brk) .normal sB :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) (ExS.seq hstA hstB)
    refine ⟨sB, { sB with locals := sB.locals.upd 10 (.int ⟨32, false⟩ (j + 1)) }, hif, hsC, ?_⟩
    refine ⟨by omega, ?_, ?_, ?_, hroB.trans (hroA.trans hros), ?_, ?_, ?_⟩
    · simp [Locals.upd, hlB0]
    · simp [Locals.upd, hlB1]
    · simp only [Locals.upd, if_true]
      rw [show n - k = j + 1 from by omega]
    · rw [show n - k = j + 1 from by omega]; exact hnbB
    · rw [show n - k = j + 1 from by omega]; exact hvbB
    · exact hotherB
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite initGuard initBody .brk) .brk s1 ∧
      (s1.mem nb = some (Bn.take no ++ enc4 (nxtVal n) n ++ Bn.drop (no + 4 * n)) ∧
       s1.mem vb = some (Bv.take vo ++ enc4 (prvVal n) n ++ Bv.drop (vo + 4 * n)) ∧
       (∀ b, b ≠ nb → b ≠ vb → s1.mem b = m b)) := by
    intro st hs
    obtain ⟨hk, l0s, l1s, l10s, hros, hnbs, hvbs, hother⟩ := hs
    rw [show n - 0 = n from by omega] at l10s hnbs hvbs
    have hguard : EvE Gen.prog st initGuard (boolVal false) :=
      EvE.bin (EvE.var l10s) (EvE.var l1s) (by rw [lt_u32]; simp)
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_⟩
    exact ⟨hnbs, hvbs, hother⟩
  exact ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun st => st.mem nb = some (Bn.take no ++ enc4 (nxtVal n) n ++ Bn.drop (no + 4 * n)) ∧
      st.mem vb = some (Bv.take vo ++ enc4 (prvVal n) n ++ Bv.drop (vo + 4 * n)) ∧
      (∀ b, b ≠ nb → b ≠ vb → st.mem b = m b))
    (n := n) (s := s) hinv0 hstep' hexit

end Obj.C.Proofs
