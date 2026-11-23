import Obj.C.Proofs.ObjScale2d
import Obj.C.Proofs.ObjOrient2d
import Obj.C.Proofs.ObjTessProject
namespace Obj.C.Proofs
open Obj.C Obj

theorem mod_u32 (a b : Nat) (hb : b ≠ 0) :
    evalBin .mod (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (a % b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind, hb]

/-- `p[2*v]` (`double` subscript, element `2*k`) at base `(b, o)`. -/
theorem idx_even_gen (s : State) (b o : Nat) (blk : Block) (v k : Nat)
    (hv : EvE Gen.prog s (.var 0) (.ptr b o)) (hm : s.mem b = some blk)
    (hk : EvE Gen.prog s (.var v) (.int ⟨32, false⟩ k))
    (hmul : 2 * k < 4294967296) (h2 : o + 16 * k ≤ blk.length) :
    EvE Gen.prog s (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var v)) 8)
      (.ptr b (o + 16 * k)) := by
  apply EvE.index hv
    (EvE.bin (EvE.cast (EvE.const _) cast_u32_two) hk (mul_u32 2 k hmul))
  rw [if_neg (by decide)]
  have h := ptrAddN_ok_at' s b o blk (2 * k * 8) hm (by omega)
  simpa [show o + 2 * k * 8 = o + 16 * k from by omega] using h

/-- `p[2*v + 1]` at base `(b, o)`. -/
theorem idx_odd_gen (s : State) (b o : Nat) (blk : Block) (v k : Nat)
    (hv : EvE Gen.prog s (.var 0) (.ptr b o)) (hm : s.mem b = some blk)
    (hk : EvE Gen.prog s (.var v) (.int ⟨32, false⟩ k))
    (hmul : 2 * k < 4294967296) (hadd : 2 * k + 1 < 4294967296)
    (h2 : o + 16 * k + 8 ≤ blk.length) :
    EvE Gen.prog s (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var v))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)
      (.ptr b (o + 16 * k + 8)) := by
  apply EvE.index hv
    (EvE.bin (EvE.bin (EvE.cast (EvE.const _) cast_u32_two) hk (mul_u32 2 k hmul))
      (EvE.cast (EvE.const _) cast_u32_one) (add_u32 _ _ hadd))
  rw [if_neg (by decide)]
  have h := ptrAddN_ok_at' s b o blk ((2 * k + 1) * 8) hm (by omega)
  simpa [show o + (2 * k + 1) * 8 = o + 16 * k + 8 from by omega] using h

/-- The body of `tobj_tess_signed_area`'s loop: `j = (i+1) % n`, then
    `a += x_i*y_j + -(x_j*y_i)`, with all arithmetic in the binary64 model. -/
def saBody : Stmt :=
  .seq (.set 4 (.bin .mod (some ⟨32, false⟩) (.bin .add (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ 1))) (.var 1)))
    (.set 2 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2))
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.load .f64 (.index (.var 0) (.bin .mul (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 3)) 8))
          (.load .f64 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
            (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 4))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)))
        (.un .neg ⟨64, false⟩ (.bin .mul (some ⟨64, false⟩)
          (.load .f64 (.index (.var 0) (.bin .mul (some ⟨32, false⟩)
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 4)) 8))
          (.load .f64 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
            (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 3))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)))))))))

theorem saLoop_eq : Gen.tobj_tess_signed_area_loop0 =
    .loop (.ite ScaleGuard saBody .brk) ScaleStep := by
  rfl

/-! ### Model -/

/-- The `i`-th term of the shoelace sum with `j = (i+1) % n` (binary64 operations). -/
def saTerm (g : Nat → Nat × Nat) (n i : Nat) : Nat :=
  F64.addBits (F64.mulBits (g i).1 (g ((i+1) % n)).2)
    (F64.negBits (F64.mulBits (g ((i+1) % n)).1 (g i).2))

/-- Fold of `saTerm` over the first `k` indices, starting from `a0`. -/
def saFold (g : Nat → Nat × Nat) (n a0 k : Nat) : Nat :=
  (List.range k).foldl (fun a i => F64.addBits a (saTerm g n i)) a0

theorem saFold_succ (g : Nat → Nat × Nat) (n a0 k : Nat) :
    saFold g n a0 (k+1) = F64.addBits (saFold g n a0 k) (saTerm g n k) := by
  unfold saFold
  rw [List.range_succ, List.foldl_append]
  rfl

/-! ### One iteration -/

theorem sa_body (s : State) (b o : Nat) (blk : Block) (n i j acc xi yi xj yj : Nat)
    (hj : j = (i+1) % n)
    (l0 : s.locals 0 = some (.ptr b o)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ i)) (l2 : s.locals 2 = some (.f64 acc))
    (hmb : s.mem b = some blk) (hro : s.ro = s.ro) (hi : i < n) (hn : n < 2147483648)
    (hlen : o + 16 * n ≤ blk.length)
    (hxi : load s.mem .f64 (.ptr b (o + 16 * i)) = .ok (.f64 xi))
    (hyi : load s.mem .f64 (.ptr b (o + 16 * i + 8)) = .ok (.f64 yi))
    (hxj : load s.mem .f64 (.ptr b (o + 16 * j)) = .ok (.f64 xj))
    (hyj : load s.mem .f64 (.ptr b (o + 16 * j + 8)) = .ok (.f64 yj)) :
    ∃ s', ExS Gen.prog s saBody .normal s' ∧
      s'.locals 2 = some (.f64 (F64.addBits acc
        (F64.addBits (F64.mulBits xi yj) (F64.negBits (F64.mulBits xj yi))))) ∧
      (∀ k, k ≠ 2 → k ≠ 4 → s'.locals k = s.locals k) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hjn : j < n := by rw [hj]; exact Nat.mod_lt _ (by omega)
  have hmodv : evalBin .mod (some ⟨32, false⟩) (.int ⟨32, false⟩ (i + 1)) (.int ⟨32, false⟩ n)
      = .ok (.int ⟨32, false⟩ j) := by
    rw [hj]; exact mod_u32 _ _ (by omega)
  have h4 : EvE Gen.prog s (.bin .mod (some ⟨32, false⟩) (.bin .add (some ⟨32, false⟩) (.var 3)
      (.const (.int ⟨32, false⟩ 1))) (.var 1)) (.int ⟨32, false⟩ j) :=
    EvE.bin (EvE.bin (EvE.var l3) (EvE.const _) (add_u32 i 1 (by omega))) (EvE.var l1) hmodv
  let sA : State := { s with locals := s.locals.upd 4 (.int ⟨32, false⟩ j) }
  have hset4 : ExS Gen.prog s (.set 4 (.bin .mod (some ⟨32, false⟩) (.bin .add (some ⟨32, false⟩)
      (.var 3) (.const (.int ⟨32, false⟩ 1))) (.var 1))) .normal sA := ExS.set h4
  have l0A : sA.locals 0 = some (.ptr b o) := by simp [sA, Locals.upd, l0]
  have l1A : sA.locals 1 = some (.int ⟨32, false⟩ n) := by simp [sA, Locals.upd, l1]
  have l3A : sA.locals 3 = some (.int ⟨32, false⟩ i) := by simp [sA, Locals.upd, l3]
  have l2A : sA.locals 2 = some (.f64 acc) := by simp [sA, Locals.upd, l2]
  have l4A : sA.locals 4 = some (.int ⟨32, false⟩ j) := by simp [sA, Locals.upd]
  have hmbA : sA.mem b = some blk := hmb
  have hXi : EvE Gen.prog sA (.load .f64 (.index (.var 0) (.bin .mul (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 3)) 8)) (.f64 xi) :=
    EvE.load (idx_even_gen sA b o blk 3 i (EvE.var l0A) hmbA (EvE.var l3A) (by omega) (by omega)) hxi
  have hYi : EvE Gen.prog sA (.load .f64 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 3))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)) (.f64 yi) :=
    EvE.load (idx_odd_gen sA b o blk 3 i (EvE.var l0A) hmbA (EvE.var l3A) (by omega) (by omega)
      (by omega)) hyi
  have hXj : EvE Gen.prog sA (.load .f64 (.index (.var 0) (.bin .mul (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 4)) 8)) (.f64 xj) :=
    EvE.load (idx_even_gen sA b o blk 4 j (EvE.var l0A) hmbA (EvE.var l4A) (by omega) (by omega)) hxj
  have hYj : EvE Gen.prog sA (.load .f64 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 4))
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)) (.f64 yj) :=
    EvE.load (idx_odd_gen sA b o blk 4 j (EvE.var l0A) hmbA (EvE.var l4A) (by omega) (by omega)
      (by omega)) hyj
  have mA := EvE.bin hXi hYj (evalBin_f64_mul xi yj)
  have mB := EvE.bin hXj hYi (evalBin_f64_mul xj yi)
  have nB := EvE.un mB (evalUn_f64_neg (F64.mulBits xj yi))
  have sum := EvE.bin mA nB (evalBin_f64_add (F64.mulBits xi yj) (F64.negBits (F64.mulBits xj yi)))
  have cs := EvE.cast sum (evalCast_f64_self _)
  have cacc : EvE Gen.prog sA (.cast ⟨64, false⟩ (.var 2)) (.f64 acc) :=
    EvE.cast (EvE.var l2A) (evalCast_f64_self acc)
  have sum2 := EvE.bin cacc cs (evalBin_f64_add acc _)
  have fin := EvE.cast sum2 (evalCast_f64_self _)
  have hset2 := ExS.set (p := Gen.prog) (i := 2) fin
  refine ⟨{ sA with locals := sA.locals.upd 2 (.f64
      (F64.addBits acc (F64.addBits (F64.mulBits xi yj) (F64.negBits (F64.mulBits xj yi))))) },
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold saBody
    exact ExS.seq hset4 hset2
  · simp [Locals.upd, sA]
  · intro k hk2 hk4
    simp [Locals.upd, sA, hk2, hk4]
  · rfl
  · rfl

/-! ### The loop -/

theorem sa_loop (g : Nat → Nat × Nat) (m : Mem) (b o : Nat) (blk : Block) (n : Nat)
    (hn : 0 < n) (hn2 : n < 2147483648)
    (hblk : m b = some blk) (hlen : o + 16 * n ≤ blk.length)
    (hload : ∀ i, i < n → load m .f64 (.ptr b (o + 16 * i)) = .ok (.f64 (g i).1) ∧
      load m .f64 (.ptr b (o + 16 * i + 8)) = .ok (.f64 (g i).2))
    (s : State) (h0 : s.locals 0 = some (.ptr b o))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h3 : s.locals 3 = some (.int ⟨32, false⟩ 0))
    (h2 : s.locals 2 = some (.f64 0))
    (hmem : s.mem = m) (hro : s.ro = s.ro) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_signed_area_loop0 .normal sf ∧
      sf.locals 2 = some (.f64 (saFold g n 0 n)) ∧ sf.mem = m := by
  rw [saLoop_eq]
  let P : Nat → State → Prop := fun j st => j ≤ n ∧ st.locals 0 = some (.ptr b o) ∧ st.mem = m ∧
    st.locals 1 = some (.int ⟨32, false⟩ n) ∧ st.locals 3 = some (.int ⟨32, false⟩ (n - j)) ∧
    st.locals 2 = some (.f64 (saFold g n 0 (n - j))) ∧ st.ro = st.ro
  have hfold0 : saFold g n 0 (n - n) = 0 := by
    unfold saFold; rw [show n - n = 0 from by omega]; rfl
  have hinv0 : P n s := ⟨by omega, h0, hmem, h1, by rw [show n - n = 0 from by omega]; exact h3,
    by rw [hfold0]; exact h2, rfl⟩
  have hstep' : ∀ j st, P (j+1) st → ∃ sA sB,
      ExS Gen.prog st (.ite ScaleGuard saBody .brk) .normal sA ∧
      ExS Gen.prog sA ScaleStep .normal sB ∧ P j sB := by
    intro j st hs
    obtain ⟨hjle, l0s, hms, l1s, l3s, l2s, hros⟩ := hs
    have hi : n - (j+1) < n := by omega
    have hguard : EvE Gen.prog st ScaleGuard (boolVal true) :=
      guard_true st n (j+1) l1s l3s (by omega) hjle
    obtain ⟨hxi, hyi⟩ := hload (n - (j+1)) hi
    have hjn : (n - (j+1) + 1) % n < n := Nat.mod_lt _ (by omega)
    obtain ⟨hxj, hyj⟩ := hload ((n - (j+1) + 1) % n) hjn
    have hmb : st.mem b = some blk := by rw [hms]; exact hblk
    obtain ⟨sA0, hbody, l2A, huntA, hmA, hroA⟩ :=
      sa_body st b o blk n (n - (j+1)) ((n - (j+1) + 1) % n) (saFold g n 0 (n - (j+1)))
        (g (n - (j+1))).1 (g (n - (j+1))).2 (g ((n - (j+1) + 1) % n)).1 (g ((n - (j+1) + 1) % n)).2
        rfl l0s l1s l3s l2s hmb hros hi hn2 (by omega)
        (by rw [hms]; exact hxi) (by rw [hms]; exact hyi)
        (by rw [hms]; exact hxj) (by rw [hms]; exact hyj)
    have hif : ExS Gen.prog st (.ite ScaleGuard saBody .brk) .normal sA0 :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    have l0A : sA0.locals 0 = some (.ptr b o) := by
      rw [huntA 0 (by omega) (by omega)]; exact l0s
    have l1A : sA0.locals 1 = some (.int ⟨32, false⟩ n) := by
      rw [huntA 1 (by omega) (by omega)]; exact l1s
    have l3A : sA0.locals 3 = some (.int ⟨32, false⟩ (n - (j+1))) := by
      rw [huntA 3 (by omega) (by omega)]; exact l3s
    have hsucc : n - j = (n - (j+1)) + 1 := by omega
    have l2Post : sA0.locals 2 = some (.f64 (saFold g n 0 (n - j))) := by
      rw [l2A, hsucc, saFold_succ]
      rfl
    obtain ⟨s2, hinc, l3B, huntB, hmB, hroB⟩ := scaleStep_exs sA0 n j hn2 (by omega) l3A
    refine ⟨sA0, s2, hif, hinc, ?_⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; exact l0A
    · rw [hmB, hmA, hms]
    · rw [huntB 1 (by omega)]; exact l1A
    · exact l3B
    · rw [huntB 2 (by omega)]; exact l2Post
    · rfl
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite ScaleGuard saBody .brk) .brk s1 ∧
      s1.locals 2 = some (.f64 (saFold g n 0 n)) ∧ s1.mem = m := by
    intro st hs
    obtain ⟨hjle, l0s, hms, l1s, l3s, l2s, hros⟩ := hs
    have hguard : EvE Gen.prog st ScaleGuard (boolVal false) :=
      guard_false st n l1s l3s
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_⟩
    · rw [show n - 0 = n from by omega] at l2s; exact l2s
    · exact hms
  exact ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun st => st.locals 2 = some (.f64 (saFold g n 0 n)) ∧ st.mem = m)
    (n := n) (s := s) hinv0 hstep' hexit

/-- **`tobj_tess_signed_area`** (fid 44): the shoelace fold over the `n` points at `(b, o)`,
    then the return value `0.5 * a` in binary64. -/
theorem tobj_tess_signed_area_refines (m : Mem) (b o : Nat) (blk : Block) (g : Nat → Nat × Nat)
    (n : Nat) (hn : 0 < n) (hn2 : n < 2147483648) (ro : Bool)
    (hblk : m b = some blk) (hlen : o + 16 * n ≤ blk.length)
    (hload : ∀ i, i < n → load m .f64 (.ptr b (o + 16 * i)) = .ok (.f64 (g i).1) ∧
      load m .f64 (.ptr b (o + 16 * i + 8)) = .ok (.f64 (g i).2)) :
    ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_signed_area.params [.ptr b o, .int ⟨32, false⟩ n], m, ro⟩
      Gen.tobj_tess_signed_area.body
      (.ret (some (.f64 (F64.mulBits 4602678819172646912 (saFold g n 0 n))))) sf := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_signed_area.params
    [.ptr b o, .int ⟨32, false⟩ n], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr b o) := by
    simp [s0, frameLocals, Gen.tobj_tess_signed_area, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, false⟩ n) := by
    simp [s0, frameLocals, Gen.tobj_tess_signed_area, List.idxOf?, List.findIdx?, List.findIdx?.go]
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.f64 0) }
  have hset2 : ExS Gen.prog s0 (.set 2 (.const (.f64 0))) .normal s1 := ExS.set (EvE.const _)
  have l0' : s1.locals 0 = some (.ptr b o) := by simp [s1, Locals.upd, l0]
  have l1' : s1.locals 1 = some (.int ⟨32, false⟩ n) := by simp [s1, Locals.upd, l1]
  have l2' : s1.locals 2 = some (.f64 0) := by simp [s1, Locals.upd]
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, false⟩ 0) }
  have hcast : EvE Gen.prog s1 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) cast_u32_zero
  have hset3 : ExS Gen.prog s1 (.set 3 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s2 :=
    ExS.set hcast
  have l0'' : s2.locals 0 = some (.ptr b o) := by simp [s2, Locals.upd, l0']
  have l1'' : s2.locals 1 = some (.int ⟨32, false⟩ n) := by simp [s2, Locals.upd, l1']
  have l2'' : s2.locals 2 = some (.f64 0) := by simp [s2, Locals.upd, l2']
  have l3'' : s2.locals 3 = some (.int ⟨32, false⟩ 0) := by simp [s2, Locals.upd]
  obtain ⟨sf, hloop, hl2, hmf⟩ := sa_loop g m b o blk n hn hn2 hblk hlen hload s2 l0'' l1'' l3'' l2''
    rfl rfl
  have hret : EvE Gen.prog sf (.bin .mul (some ⟨64, false⟩) (.const (.f64 4602678819172646912))
      (.var 2)) (.f64 (F64.mulBits 4602678819172646912 (saFold g n 0 n))) :=
    EvE.bin (EvE.const _) (EvE.var hl2) (evalBin_f64_mul _ _)
  refine ⟨sf, ?_⟩
  have hbody : Gen.tobj_tess_signed_area.body = .seq (.set 2 (.const (.f64 0)))
      (.seq (.seq (.set 3 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_signed_area_loop0)
        (.ret (some (.bin .mul (some ⟨64, false⟩) (.const (.f64 4602678819172646912)) (.var 2))))) := rfl
  rw [hbody]
  exact ExS.seq hset2 (ExS.seq (ExS.seq hset3 hloop) (ExS.ret hret))

end Obj.C.Proofs
