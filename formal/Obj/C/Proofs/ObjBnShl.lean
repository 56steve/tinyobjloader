import Mathlib.Tactic
import Obj.C.Proofs.ObjBnMulPow10
import Obj.C.Proofs.ObjFrame
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_shl` (fid 67): `a <<= k`

The bit stage (`bits = k % 32 ≠ 0`) computes exactly the cells and carries of
`tobj_bn_mul_small` with `m = 2^bits`: each new limb is
`((v << bits) mod 2^32) | carry`, and the two operands occupy disjoint bits. The
limb stage moves limbs up by `limbs = k / 32` and clears the bottom. -/

theorem u32_bor_val (a b : Nat) :
    evalBin .bor (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b) =
      .ok (.int ⟨32, false⟩ (a ||| b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

theorem u32_shl_val (v b : Nat) (hb : b < 32) :
    evalBin .shl (some ⟨32, false⟩) (.int ⟨32, false⟩ v) (.int ⟨32, true⟩ b) =
      .ok (.int ⟨32, false⟩ ((v * 2 ^ b) % 4294967296)) := by
  have hbT : (⟨32, true⟩ : IntTy).toInt b = (b : Int) := by
    simp [IntTy.toInt]; omega
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp only [binInt, intOf, hbT, guard, Res.bind_eq, Res.bind_ok, pure]
  have hg : (decide (0 ≤ (b : Int)) && decide ((b : Int) < ((32 : Nat) : Int))) = true := by
    simp; omega
  simp only [hg, ite_true, Int.toNat_natCast]
  rfl

theorem u64_shr_val (v k : Nat) (hk : k < 64) :
    evalBin .shr (some ⟨64, false⟩) (.int ⟨64, false⟩ v) (.int ⟨32, true⟩ k) =
      .ok (.int ⟨64, false⟩ (v / 2 ^ k)) := by
  have hkT : (⟨32, true⟩ : IntTy).toInt k = (k : Int) := by
    simp [IntTy.toInt]; omega
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp only [binInt, intOf, hkT, guard, Res.bind_eq, Res.bind_ok, pure]
  have hg : (decide (0 ≤ (k : Int)) && decide ((k : Int) < ((64 : Nat) : Int))) = true := by
    simp; omega
  simp only [hg, ite_true, Int.toNat_natCast]
  rfl

/-- The two parts of `v · 2^b` split at bit 32. -/
theorem shl_split (v c b : Nat) (hb : b < 32) (hv : v < 4294967296) (hc : c < 2 ^ b) :
    (v * 2 ^ b) % 4294967296 ||| c = (v * 2 ^ b + c) % 4294967296 ∧
      v / 2 ^ (32 - b) = (v * 2 ^ b + c) / 4294967296 := by
  set P := 2 ^ (32 - b) with hP
  set Q := 2 ^ b with hQ
  have hPQ : P * Q = 4294967296 := by
    rw [hP, hQ, ← pow_add, show 32 - b + b = 32 from by omega]; norm_num
  have hQpos : 0 < Q := by positivity
  have hPpos : 0 < P := by positivity
  obtain ⟨q, r, hr, hvqr⟩ : ∃ q r, r < P ∧ v = q * P + r :=
    ⟨v / P, v % P, Nat.mod_lt _ hPpos, (Nat.div_add_mod' v P).symm⟩
  have hvQ : v * Q = q * 4294967296 + r * Q := by rw [hvqr, ← hPQ]; ring
  have hrQ : r * Q + c < 4294967296 := by
    have : (r + 1) * Q ≤ P * Q := Nat.mul_le_mul_right _ hr
    nlinarith
  have hmod1 : (v * Q) % 4294967296 = r * Q := by
    rw [hvQ, Nat.mul_comm q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hmod2 : (v * Q + c) % 4294967296 = r * Q + c := by
    rw [hvQ, Nat.add_assoc, Nat.mul_comm q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hrQ
  have hdiv : (v * Q + c) / 4294967296 = q := by
    rw [hvQ, Nat.add_assoc, Nat.mul_comm q, Nat.mul_add_div (by norm_num),
      Nat.div_eq_of_lt hrQ, Nat.add_zero]
  have hq : v / P = q := by
    rw [hvqr, Nat.add_comm, Nat.add_mul_div_right _ _ hPpos, Nat.div_eq_of_lt hr, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · rw [hmod1, hmod2, hQ, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hc r]
  · rw [hdiv, hq]

/-- With `m = 2^b` every carry stays below `2^b`. -/
theorem bmCarry_lt_pow (L : Nat → Nat) (b : Nat) (hb : b < 32)
    (hL : ∀ x, x < 64 → L x < 4294967296) : ∀ i, i ≤ 64 → bmCarry L (2 ^ b) i < 2 ^ b
  | 0 => by intro _; simp [bmCarry]
  | i + 1 => by
    intro hi
    have ih := bmCarry_lt_pow L b hb hL i (by omega)
    have hLi := hL i (by omega)
    simp only [bmCarry]
    have hQ : 0 < 2 ^ b := by positivity
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    have : (L i + 1) * 2 ^ b ≤ 4294967296 * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    nlinarith

def bshBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
    (.seq (.set 6 (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 5) 4)))
      (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 5) 4)
          (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩) (.var 6) (.var 3)) (.var 4)))
        (.set 4 (.cast ⟨32, false⟩ (.bin .shr (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 6))
          (.bin .sub (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 32)) (.var 3))))))) .brk

def bshStep : Stmt :=
  .set 5 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5))
    (.const (.int ⟨32, true⟩ 1))))

theorem bsh_loop0_ast : Gen.tobj_bn_shl_loop0 = .loop bshBody bshStep := rfl

def BshInv (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (b n : Nat) (j : Nat)
    (s : State) : Prop :=
  j ≤ n ∧ s.locals 0 = some (.ptr ab 0) ∧ s.locals 3 = some (.int ⟨32, true⟩ b) ∧
  s.locals 4 = some (.int ⟨32, false⟩ (bmCarry L (2 ^ b) (n - j))) ∧
  s.locals 5 = some (.int ⟨32, true⟩ (n - j)) ∧ s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧
    BnCells b' (bmCellsAt L (2 ^ b) (n - j)) 64 ∧ BnCount b' n) ∧
  ∀ x, x ≠ ab → s.mem x = mm x

theorem bsh_loop0 (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (b n : Nat)
    (hlen : 260 ≤ blk.length) (hb1 : 1 ≤ b) (hb : b < 32) (hn64 : n ≤ 64)
    (hLb : ∀ x, x < 64 → L x < 4294967296)
    (s1 : State) (hinv : BshInv mm ab blk L b n n s1) :
    ∃ sf, ExS Gen.prog s1 (.loop bshBody bshStep) .normal sf ∧ BshInv mm ab blk L b n 0 sf := by
  have hstep : ∀ k s, BshInv mm ab blk L b n (k + 1) s → ∃ s1 s2,
      ExS Gen.prog s bshBody .normal s1 ∧ ExS Gen.prog s1 bshStep .normal s2 ∧
      BshInv mm ab blk L b n k s2 := by
    intro k s hs
    obtain ⟨hk, l0, l3, l4, l5, hro, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
    generalize hid : n - (k + 1) = i at l4 l5 hcells
    have hi : i < n := by omega
    have hi64 : i < 64 := by omega
    have hbl' : 260 ≤ b'.length := by omega
    have hc := bmCarry_lt_pow L b hb hLb i (by omega)
    have hcB : bmCarry L (2 ^ b) i < 4294967296 :=
      lt_of_lt_of_le hc (by calc 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
                              _ = 4294967296 := by norm_num)
    have hLi := hLb i hi64
    have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hmb (by omega))
        (load_i32_at s.mem ab 256 b' n hmb (by omega) hcnt (by omega))
    have hg := EvE.bin (p := Gen.prog) (EvE.var l5) hnE (i32_lt_val i n (by omega) (by omega))
    rw [show decide (i < n) = true from by simpa using hi] at hg
    have hidx := bn_limb_index s 0 ab b' i l0 hmb hbl' hi64 5 l5
    have hcell_i : bmCellsAt L (2 ^ b) i i = L i := by simp [bmCellsAt]
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 5) 4))
        (.int ⟨32, false⟩ (L i)) := by
      have := EvE.load hidx (load_u32_at s.mem ab (4 * i) b' (bmCellsAt L (2 ^ b) i i) hmb (by omega)
        (hcells i hi64) (by rw [hcell_i]; exact hLi))
      rwa [hcell_i] at this
    let s1 : State := { s with locals := s.locals.upd 6 (.int ⟨32, false⟩ (L i)) }
    have hS1 : ExS Gen.prog s (.set 6 (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 5) 4)))
        .normal s1 := ExS.set hld
    have l6s1 : s1.locals 6 = some (.int ⟨32, false⟩ (L i)) := by simp [s1, Locals.upd]
    have l3s1 : s1.locals 3 = some (.int ⟨32, true⟩ b) := by simpa [s1, Locals.upd] using l3
    have l4s1 : s1.locals 4 = some (.int ⟨32, false⟩ (bmCarry L (2 ^ b) i)) := by
      simpa [s1, Locals.upd] using l4
    have l0s1 : s1.locals 0 = some (.ptr ab 0) := by simpa [s1, Locals.upd] using l0
    have l5s1 : s1.locals 5 = some (.int ⟨32, true⟩ i) := by simpa [s1, Locals.upd] using l5
    obtain ⟨hor, hdv⟩ := shl_split (L i) (bmCarry L (2 ^ b) i) b hb hLi hc
    let nv := (L i * 2 ^ b + bmCarry L (2 ^ b) i) % 4294967296
    have hvE : EvE Gen.prog s1 (.bin .bor (some ⟨32, false⟩)
        (.bin .shl (some ⟨32, false⟩) (.var 6) (.var 3)) (.var 4)) (.int ⟨32, false⟩ nv) := by
      have := EvE.bin (p := Gen.prog) (EvE.bin (EvE.var l6s1) (EvE.var l3s1) (u32_shl_val (L i) b hb))
        (EvE.var l4s1) (u32_bor_val _ _)
      rwa [hor] at this
    have hidx1 := bn_limb_index s1 0 ab b' i l0s1 hmb hbl' hi64 5 l5s1
    have hst := store_int s1.mem ab (4 * i) b' hmb ⟨32, false⟩ nv (by simp [IntTy.bytes]; omega)
    let b2 := splice b' (4 * i) (encodeLE 4 nv)
    let s2 : State := { s1 with mem := s1.mem.upd ab b2 }
    have hS2 : ExS Gen.prog s1 (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 5) 4)
        (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩) (.var 6) (.var 3)) (.var 4)))
        .normal s2 := ExS.store hidx1 hvE hro (by simpa [IntTy.bytes] using hst)
    have l6s2 : s2.locals 6 = some (.int ⟨32, false⟩ (L i)) := l6s1
    have l3s2 : s2.locals 3 = some (.int ⟨32, true⟩ b) := l3s1
    have hsub := EvE.bin (p := Gen.prog) (EvE.const (s := s2) (.int ⟨32, true⟩ 32)) (EvE.var l3s2)
      (i32_sub_val 32 b (by omega) (by omega) (by omega))
    let nc := (L i * 2 ^ b + bmCarry L (2 ^ b) i) / 4294967296
    have hcE : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.bin .shr (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 6)) (.bin .sub (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 32)) (.var 3))))
        (.int ⟨32, false⟩ nc) := by
      have h1 := EvE.bin (EvE.cast (EvE.var l6s2) (cast_u64_u32_const (L i) hLi)) hsub
        (u64_shr_val (L i) (32 - b) (by omega))
      have h2 := EvE.cast h1 (cast_u32_u64 (L i / 2 ^ (32 - b)))
      have hlt : L i / 2 ^ (32 - b) < 4294967296 := lt_of_le_of_lt (Nat.div_le_self _ _) hLi
      rw [Nat.mod_eq_of_lt hlt, hdv] at h2
      exact h2
    let s3 : State := { s2 with locals := s2.locals.upd 4 (.int ⟨32, false⟩ nc) }
    have hS3 : ExS Gen.prog s2 (.set 4 (.cast ⟨32, false⟩ (.bin .shr (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.var 6)) (.bin .sub (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 32)) (.var 3)))))
        .normal s3 := ExS.set hcE
    have hbody : ExS Gen.prog s bshBody .normal s3 := by
      unfold bshBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true) (ExS.seq hS1 (ExS.seq hS2 hS3))
    have l5s3 : s3.locals 5 = some (.int ⟨32, true⟩ i) := by
      simpa [s3, s2, Locals.upd] using l5s1
    have hadd : EvE Gen.prog s3 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 5))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l5s3) (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    have hstepS : ExS Gen.prog s3 bshStep .normal
        { s3 with locals := s3.locals.upd 5 (.int ⟨32, true⟩ (i + 1)) } := by
      unfold bshStep
      exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    refine ⟨s3, _, hbody, hstepS, ?_⟩
    have e : n - k = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, hro, ⟨b2, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [s3, s2, Locals.upd] using l0s1
    · simpa [s3, s2, Locals.upd] using l3s1
    · simp only [s3, Locals.upd, e]; simp [bmCarry, nc]
    · simp [Locals.upd, e]
    · show (s1.mem.upd ab b2) ab = _
      exact Mem.upd_same _ _ _
    · show (splice b' (4 * i) (encodeLE 4 nv)).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro x hx
      rw [e]
      show bnLimbBytes (splice b' (4 * i) (encodeLE 4 nv)) x = _
      by_cases hxi : x = i
      · subst hxi
        rw [bnLimb_write_same b' x _ (by omega)]
        simp [bmCellsAt, nv]
      · rw [bnLimb_write_other b' i x _ (by omega) hxi, hcells x hx]
        simp only [bmCellsAt]
        by_cases hxl : x < i
        · simp [hxl, show x < i + 1 from by omega]
        · simp [hxl, show ¬ x < i + 1 from by omega]
    · show ((splice b' (4 * i) (encodeLE 4 nv)).drop 256).take 4 = _
      rw [bnCount_write_limb b' i _ hi64 hbl']; exact hcnt
    · intro x hx
      show (s1.mem.upd ab b2) x = _
      rw [Mem.upd_ne _ _ hx]; exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BshInv mm ab blk L b n) (Q := BshInv mm ab blk L b n 0) (n := n) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hk, l0, l3, l4, l5, hro, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
      have hbl' : 260 ≤ b'.length := by omega
      have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hmb (by omega))
          (load_i32_at s.mem ab 256 b' n hmb (by omega) hcnt (by omega))
      have hg := EvE.bin (p := Gen.prog) (EvE.var l5) hnE (i32_lt_val (n - 0) n (by omega) (by omega))
      rw [show decide (n - 0 < n) = false from by simp] at hg
      refine ⟨s, ?_, ⟨hk, l0, l3, l4, l5, hro, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩⟩
      unfold bshBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk)
  exact ⟨sf, hl, hq⟩

/-! #### Limb move: `for (i = n - 1; i >= 0; i--) d[i + limbs] = d[i];` -/

def bmvBody : Stmt :=
  .ite (.bin .ge (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 0)))
    (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.bin .add (some ⟨32, true⟩) (.var 7) (.var 2)) 4)
      (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 7) 4))) .brk

def bmvStep : Stmt :=
  .set 7 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 7))
    (.const (.int ⟨32, true⟩ 1))))

theorem bsh_loop1_ast : Gen.tobj_bn_shl_loop1 = .loop bmvBody bmvStep := rfl

/-- Cells after the move has handled source indices `≥ k`. -/
def bmvCells (M : Nat → Nat) (n lb k : Nat) (x : Nat) : Nat :=
  if k + lb ≤ x ∧ x < n + lb then M (x - lb) else M x

theorem i32_add_val (a b : Nat) (h : a + b < 2147483648) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (.int ⟨32, true⟩ (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind,
    show ¬ 2147483648 ≤ a from by omega, show ¬ 2147483648 ≤ b from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  have : ((a : Int) + b) % 4294967296 = ((a + b : Nat) : Int) := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
  rw [this]; simp; omega

theorem bmv_loop (ab : Nat) (M : Nat → Nat) (n lb : Nat) (hM : ∀ x, x < 64 → M x < 4294967296)
    (hfit : n + lb ≤ 64) :
    ∀ k s b', k ≤ n → s.locals 0 = some (.ptr ab 0) → s.locals 2 = some (.int ⟨32, true⟩ lb) →
      s.locals 7 = some (.int ⟨32, true⟩ (bcIdx k)) → s.ro = false →
      s.mem ab = some b' → 260 ≤ b'.length → BnCells b' (bmvCells M n lb k) 64 →
      ∃ s' b'', ExS Gen.prog s (.loop bmvBody bmvStep) .normal s' ∧
        s'.mem ab = some b'' ∧ b''.length = b'.length ∧ BnCells b'' (bmvCells M n lb 0) 64 ∧
        ((b''.drop 256).take 4 = (b'.drop 256).take 4) ∧
        (∀ x, x ≠ ab → s'.mem x = s.mem x) ∧ s'.locals 0 = s.locals 0 ∧
        s'.locals 2 = s.locals 2 ∧ s'.ro = s.ro := by
  intro k
  induction k with
  | zero =>
    intro s b' _ l0 l2 l7 hro hm hbl hc
    have hg : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 0)))
        (boolVal false) := by
      have := EvE.bin (p := Gen.prog) (EvE.var l7) (EvE.const _) (i32_ge0_val 0 (by omega))
      simpa using this
    have hb0 : ExS Gen.prog s bmvBody .brk s := by
      unfold bmvBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk
    exact ⟨s, b', ExS.loop_brk hb0, hm, rfl, hc, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    intro s b' hk l0 l2 l7 hro hm hbl hc
    have l7' : s.locals 7 = some (.int ⟨32, true⟩ k) := by simpa [bcIdx] using l7
    have hk64 : k < 64 := by omega
    have hg : EvE Gen.prog s (.bin .ge (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 0)))
        (boolVal true) := by
      have := EvE.bin (p := Gen.prog) (EvE.var l7) (EvE.const _) (i32_ge0_val (k + 1) (by omega))
      simpa using this
    have hsrc := bn_limb_index s 0 ab b' k l0 hm hbl hk64 7 l7'
    have hcellk : bmvCells M n lb (k + 1) k = M k := by
      simp [bmvCells, show ¬ (k + 1 + lb ≤ k) from by omega]
    have hld : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 7) 4))
        (.int ⟨32, false⟩ (M k)) := by
      have := EvE.load hsrc (load_u32_at s.mem ab (4 * k) b' (bmvCells M n lb (k + 1) k) hm (by omega)
        (hc k hk64) (by rw [hcellk]; exact hM k hk64))
      rwa [hcellk] at this
    have hpos : EvE Gen.prog s (.bin .add (some ⟨32, true⟩) (.var 7) (.var 2))
        (.int ⟨32, true⟩ (k + lb)) :=
      EvE.bin (EvE.var l7') (EvE.var l2) (i32_add_val k lb (by omega))
    have hdst := bn_limb_index_e s 0 ab b' (k + lb) _ l0 hm hbl (by omega) hpos
    have hst := store_int s.mem ab (4 * (k + lb)) b' hm ⟨32, false⟩ (M k) (by simp [IntTy.bytes]; omega)
    let b1 := splice b' (4 * (k + lb)) (encodeLE 4 (M k))
    let s1 : State := { s with mem := s.mem.upd ab b1 }
    have hb : ExS Gen.prog s bmvBody .normal s1 := by
      unfold bmvBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true)
        (ExS.store hdst hld hro (by simpa [IntTy.bytes] using hst))
    have hsub : EvE Gen.prog s1 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.var 7)) (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (bcIdx k)) := by
      have l7s1 : s1.locals 7 = some (.int ⟨32, true⟩ k) := l7'
      have h1 := EvE.bin (p := Gen.prog) (EvE.cast (EvE.var l7s1) (bnCast_i32_i32 k (by omega)))
        (EvE.const (.int ⟨32, true⟩ 1)) (i32_dec_idx (k + 1) (by omega) (by omega))
      simp only [Nat.add_sub_cancel] at h1
      refine EvE.cast h1 ?_
      unfold bcIdx; split
      · simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
      · exact bnCast_i32_i32 (k - 1) (by omega)
    let s2 : State := { s1 with locals := s1.locals.upd 7 (.int ⟨32, true⟩ (bcIdx k)) }
    have hst2 : ExS Gen.prog s1 bmvStep .normal s2 := by unfold bmvStep; exact ExS.set hsub
    have hb1l : 260 ≤ b1.length := by
      show 260 ≤ (splice b' (4 * (k + lb)) (encodeLE 4 (M k))).length
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    have hc1 : BnCells b1 (bmvCells M n lb k) 64 := by
      intro x hx
      show bnLimbBytes (splice b' (4 * (k + lb)) (encodeLE 4 (M k))) x = _
      by_cases hxe : x = k + lb
      · subst hxe
        rw [bnLimb_write_same b' _ _ (by omega)]
        simp [bmvCells, show k < n from by omega]
      · rw [bnLimb_write_other b' (k + lb) x _ (by omega) hxe, hc x hx]
        simp only [bmvCells]
        by_cases h1 : k + 1 + lb ≤ x ∧ x < n + lb
        · simp [h1, show k + lb ≤ x ∧ x < n + lb from ⟨by omega, h1.2⟩]
        · have h2 : ¬ (k + lb ≤ x ∧ x < n + lb) := by omega
          simp [h1, h2]
    obtain ⟨s', b'', hl, hm', hl', hc', hn', hfr, h0', h2', hro'⟩ :=
      ih s2 b1 (by omega) (by simpa [s2, s1, Locals.upd] using l0) (by simpa [s2, s1, Locals.upd] using l2)
        (by simp [s2, Locals.upd]) hro (Mem.upd_same _ _ _) hb1l hc1
    refine ⟨s', b'', ExS.loop_next hb (Or.inl rfl) hst2 hl, hm', ?_, hc', ?_, ?_, ?_, ?_, hro'⟩
    · rw [hl']
      show (splice b' (4 * (k + lb)) (encodeLE 4 (M k))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
    · rw [hn']
      show ((splice b' (4 * (k + lb)) (encodeLE 4 (M k))).drop 256).take 4 = _
      exact bnCount_write_limb b' (k + lb) _ (by omega) hbl
    · intro x hx
      rw [hfr x hx]
      show (s.mem.upd ab b1) x = _
      exact Mem.upd_ne _ _ hx
    · rw [h0']; simpa [s2, s1, Locals.upd] using l0
    · rw [h2']; simpa [s2, s1, Locals.upd] using l2

/-! #### Clear: `for (i = 0; i < limbs; i++) d[i] = 0u;` -/

def bclBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 8) (.var 2))
    (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 8) 4) (.const (.int ⟨32, false⟩ 0))) .brk

def bclStep : Stmt :=
  .set 8 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 8))
    (.const (.int ⟨32, true⟩ 1))))

theorem bsh_loop2_ast : Gen.tobj_bn_shl_loop2 = .loop bclBody bclStep := rfl

def bclCells (M : Nat → Nat) (i : Nat) (x : Nat) : Nat := if x < i then 0 else M x

def BclInv (mm : Mem) (ab : Nat) (blk : Block) (M : Nat → Nat) (lb : Nat) (j : Nat) (s : State) :
    Prop :=
  j ≤ lb ∧ s.locals 0 = some (.ptr ab 0) ∧ s.locals 2 = some (.int ⟨32, true⟩ lb) ∧
  s.locals 8 = some (.int ⟨32, true⟩ (lb - j)) ∧ s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧ BnCells b' (bclCells M (lb - j)) 64 ∧
    (b'.drop 256).take 4 = (blk.drop 256).take 4) ∧
  ∀ x, x ≠ ab → s.mem x = mm x

theorem bcl_loop (mm : Mem) (ab : Nat) (blk : Block) (M : Nat → Nat) (lb : Nat)
    (hlen : 260 ≤ blk.length) (hlb : lb ≤ 64) (s1 : State) (hinv : BclInv mm ab blk M lb lb s1) :
    ∃ sf, ExS Gen.prog s1 (.loop bclBody bclStep) .normal sf ∧ BclInv mm ab blk M lb 0 sf := by
  have hstep : ∀ j s, BclInv mm ab blk M lb (j + 1) s → ∃ s1 s2,
      ExS Gen.prog s bclBody .normal s1 ∧ ExS Gen.prog s1 bclStep .normal s2 ∧
      BclInv mm ab blk M lb j s2 := by
    intro j s hs
    obtain ⟨hj, l0, l2, l8, hro, ⟨b', hm, hbl, hc, hcnt⟩, hrest⟩ := hs
    generalize hid : lb - (j + 1) = i at l8 hc
    have hi : i < lb := by omega
    have hbl' : 260 ≤ b'.length := by omega
    have hg := EvE.bin (p := Gen.prog) (EvE.var l8) (EvE.var l2) (i32_lt_val i lb (by omega) (by omega))
    rw [show decide (i < lb) = true from by simpa using hi] at hg
    have hidx := bn_limb_index s 0 ab b' i l0 hm hbl' (by omega) 8 l8
    have hst := store_int s.mem ab (4 * i) b' hm ⟨32, false⟩ 0 (by simp [IntTy.bytes]; omega)
    let b1 := splice b' (4 * i) (encodeLE 4 0)
    let s1 : State := { s with mem := s.mem.upd ab b1 }
    have hb : ExS Gen.prog s bclBody .normal s1 := by
      unfold bclBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true)
        (ExS.store hidx (EvE.const _) hro (by simpa [IntTy.bytes] using hst))
    have l8s1 : s1.locals 8 = some (.int ⟨32, true⟩ i) := l8
    have hadd : EvE Gen.prog s1 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 8))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l8s1) (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    refine ⟨s1, _, hb, (by unfold bclStep; exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))), ?_⟩
    have e : lb - j = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, hro, ⟨b1, Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
    · simpa [s1, Locals.upd] using l0
    · simpa [s1, Locals.upd] using l2
    · simp [Locals.upd, e]
    · show (splice b' (4 * i) (encodeLE 4 0)).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro x hx
      rw [e]
      show bnLimbBytes (splice b' (4 * i) (encodeLE 4 0)) x = _
      by_cases hxi : x = i
      · subst hxi; rw [bnLimb_write_same b' x 0 (by omega)]; simp [bclCells]
      · rw [bnLimb_write_other b' i x 0 (by omega) hxi, hc x hx]
        simp only [bclCells]
        by_cases hxl : x < i
        · simp [hxl, show x < i + 1 from by omega]
        · simp [hxl, show ¬ x < i + 1 from by omega]
    · show ((splice b' (4 * i) (encodeLE 4 0)).drop 256).take 4 = _
      rw [bnCount_write_limb b' i 0 (by omega) hbl']; exact hcnt
    · intro x hx
      show (s.mem.upd ab b1) x = _
      rw [Mem.upd_ne _ _ hx]; exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BclInv mm ab blk M lb) (Q := BclInv mm ab blk M lb 0) (n := lb) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hj, l0, l2, l8, hro, hb, hrest⟩ := hs
      have hg := EvE.bin (p := Gen.prog) (EvE.var l8) (EvE.var l2)
        (i32_lt_val (lb - 0) lb (by omega) (by omega))
      rw [show decide (lb - 0 < lb) = false from by simp] at hg
      refine ⟨s, ?_, ⟨hj, l0, l2, l8, hro, hb, hrest⟩⟩
      unfold bclBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk)
  exact ⟨sf, hl, hq⟩

/-! #### Stage lemmas -/

theorem i32_ne_zero_val (a : Nat) (ha : a < 2147483648) :
    evalBin .ne (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 0) =
      .ok (boolVal (decide (a ≠ 0))) := i32_ne_val a 0 ha (by decide)

def bshBits : Stmt :=
  .ite (.bin .ne (some ⟨32, true⟩) (.var 3) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 4 (.const (.int ⟨32, false⟩ 0)))
      (.seq (.seq (.set 5 (.const (.int ⟨32, true⟩ 0))) (.loop bshBody bshStep))
        (.ite (.bin .ne (some ⟨32, false⟩) (.var 4) (.const (.int ⟨32, false⟩ 0)))
          (.seq (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
              (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) 4) (.var 4))
            (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
              (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
                (.const (.int ⟨32, true⟩ 1)))))) .skip))) .skip

/-- Cells and count after the bit stage. -/
def bshM1 (L : Nat → Nat) (b n : Nat) : Nat → Nat := if b = 0 then L else bmFinalCells L (2 ^ b) n
def bshN1 (L : Nat → Nat) (b n : Nat) : Nat := if b = 0 then n else bmFinalCount L (2 ^ b) n

theorem bsh_bits_exs (s : State) (ab : Nat) (blk : Block) (L : Nat → Nat) (b n : Nat)
    (l0 : s.locals 0 = some (.ptr ab 0)) (l3 : s.locals 3 = some (.int ⟨32, true⟩ b))
    (hro : s.ro = false) (hm : s.mem ab = some blk) (hlen : 260 ≤ blk.length)
    (hL : BnCells blk L 64) (hLb : ∀ x, x < 64 → L x < 4294967296) (hcnt : BnCount blk n)
    (hb : b < 32) (hn : n < 64) :
    ∃ s' b', ExS Gen.prog s bshBits .normal s' ∧ s'.mem ab = some b' ∧ b'.length = blk.length ∧
      BnCells b' (bshM1 L b n) 64 ∧ BnCount b' (bshN1 L b n) ∧
      (∀ x, x ≠ ab → s'.mem x = s.mem x) ∧ s'.locals 0 = s.locals 0 ∧
      s'.locals 2 = s.locals 2 ∧ s'.ro = s.ro := by
  have hne := EvE.bin (p := Gen.prog) (EvE.var l3) (EvE.const (.int ⟨32, true⟩ 0))
    (i32_ne_zero_val b (by omega))
  by_cases hb0 : b = 0
  · rw [show decide (b ≠ 0) = false from by simpa using hb0] at hne
    refine ⟨s, blk, ?_, hm, rfl, ?_, ?_, fun _ _ => rfl, rfl, rfl, rfl⟩
    · unfold bshBits; exact ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip
    · simpa [bshM1, hb0] using hL
    · simpa [bshN1, hb0] using hcnt
  · rw [show decide (b ≠ 0) = true from by simpa using hb0] at hne
    let s1 : State := { s with locals := s.locals.upd 4 (.int ⟨32, false⟩ 0) }
    let s2 : State := { s1 with locals := s1.locals.upd 5 (.int ⟨32, true⟩ 0) }
    have hinv : BshInv s.mem ab blk L b n n s2 := by
      refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, hro, ⟨blk, hm, rfl, ?_, hcnt⟩, fun _ _ => rfl⟩
      · simpa [s2, s1, Locals.upd] using l0
      · simpa [s2, s1, Locals.upd] using l3
      · simp [s2, s1, Locals.upd, bmCarry]
      · simp [s2, Locals.upd]
      · intro x hx; simpa [bmCellsAt] using hL x hx
    obtain ⟨sl, hloop, hq⟩ := bsh_loop0 s.mem ab blk L b n hlen (by omega) hb (by omega) hLb s2 hinv
    obtain ⟨_, l0l, _, l4l, _, hrol, ⟨bl, hml, hll, hcl, hnl⟩, hfrl⟩ := hq
    simp only [Nat.sub_zero] at l4l hcl
    have hbl : 260 ≤ bl.length := by omega
    have hc := bmCarry_lt_pow L b hb hLb n (by omega)
    have hcB : bmCarry L (2 ^ b) n < 4294967296 :=
      lt_of_lt_of_le hc (by calc 2 ^ b ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
                              _ = 4294967296 := by norm_num)
    have hne4 := EvE.bin (p := Gen.prog) (EvE.var l4l) (EvE.const (.int ⟨32, false⟩ 0))
      (ne_u32 (bmCarry L (2 ^ b) n) 0)
    have hl0s : sl.locals 0 = s.locals 0 := by rw [l0l]; exact l0.symm
    have hl2s : sl.locals 2 = s.locals 2 := by
      have := ExS.frame hloop 2 (by decide)
      rw [this]; simp [s2, s1, Locals.upd]
    by_cases hc0 : bmCarry L (2 ^ b) n = 0
    · rw [show decide (bmCarry L (2 ^ b) n ≠ 0) = false from by simpa using hc0] at hne4
      refine ⟨sl, bl, ?_, hml, hll, ?_, ?_, hfrl, hl0s, hl2s, by rw [hrol, hro]⟩
      · unfold bshBits
        refine ExS.ite hne (bc := true) (truthy_boolVal true) ?_
        exact ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.seq (ExS.set (EvE.const _)) hloop)
          (ExS.ite hne4 (bc := false) (truthy_boolVal false) ExS.skip))
      · intro x hx; rw [hcl x hx]; simp [bshM1, hb0, bmFinalCells, hc0]
      · simpa [bshN1, hb0, bmFinalCount, hc0] using hnl
    · rw [show decide (bmCarry L (2 ^ b) n ≠ 0) = true from by simpa using hc0] at hne4
      have hnE : EvE Gen.prog sl (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at sl (.var 0) ab 256 bl (EvE.var l0l) hml (by omega))
          (load_i32_at sl.mem ab 256 bl n hml (by omega) hnl (by omega))
      have hidx := bn_limb_index_e sl 0 ab bl n _ l0l hml hbl hn hnE
      have hst := store_int sl.mem ab (4 * n) bl hml ⟨32, false⟩ (bmCarry L (2 ^ b) n)
        (by simp [IntTy.bytes]; omega)
      let b1 := splice bl (4 * n) (encodeLE 4 (bmCarry L (2 ^ b) n))
      let t1 : State := { sl with mem := sl.mem.upd ab b1 }
      have hT1 : ExS Gen.prog sl (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0)
          (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) 4) (.var 4)) .normal t1 :=
        ExS.store hidx (EvE.var l4l) hrol (by simpa [IntTy.bytes] using hst)
      have hb1l : 260 ≤ b1.length := by
        show 260 ≤ (splice bl (4 * n) (encodeLE 4 (bmCarry L (2 ^ b) n))).length
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
      have hm1 : t1.mem ab = some b1 := Mem.upd_same _ _ _
      have hn1 : BnCount b1 n := by
        show ((splice bl (4 * n) (encodeLE 4 (bmCarry L (2 ^ b) n))).drop 256).take 4 = _
        rw [bnCount_write_limb bl n _ hn hbl]; exact hnl
      have l0t1 : t1.locals 0 = some (.ptr ab 0) := l0l
      have hnE1 : EvE Gen.prog t1 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at t1 (.var 0) ab 256 b1 (EvE.var l0t1) hm1 (by omega))
          (load_i32_at t1.mem ab 256 b1 n hm1 (by omega) hn1 (by omega))
      have hval : EvE Gen.prog t1 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256))) (.const (.int ⟨32, true⟩ 1))))
          (.int ⟨32, true⟩ (n + 1)) :=
        EvE.cast (EvE.bin (EvE.cast hnE1 (bnCast_i32_i32 n (by omega))) (EvE.const _)
          (i32_add1_val n (by omega))) (bnCast_i32_i32 (n + 1) (by omega))
      have hst2 := store_int t1.mem ab 256 b1 hm1 ⟨32, true⟩ (n + 1) (by simp [IntTy.bytes]; omega)
      let b2 := splice b1 256 (encodeLE 4 (n + 1))
      have hT2 : ExS Gen.prog t1 (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
            (.const (.int ⟨32, true⟩ 1))))) .normal { t1 with mem := t1.mem.upd ab b2 } :=
        ExS.store (fa_at t1 (.var 0) ab 256 b1 (EvE.var l0t1) hm1 (by omega)) hval hrol
          (by simpa [IntTy.bytes] using hst2)
      refine ⟨{ t1 with mem := t1.mem.upd ab b2 }, b2, ?_, Mem.upd_same _ _ _, ?_, ?_, ?_, ?_,
        hl0s, hl2s, by show sl.ro = s.ro; rw [hrol, hro]⟩
      · unfold bshBits
        exact ExS.ite hne (bc := true) (truthy_boolVal true)
          (ExS.seq (ExS.set (EvE.const _)) (ExS.seq (ExS.seq (ExS.set (EvE.const _)) hloop)
            (ExS.ite hne4 (bc := true) (truthy_boolVal true) (ExS.seq hT1 hT2))))
      · show (splice b1 256 (encodeLE 4 (n + 1))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]
        show (splice bl (4 * n) (encodeLE 4 (bmCarry L (2 ^ b) n))).length = _
        rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hll
      · intro x hx
        show bnLimbBytes (splice b1 256 (encodeLE 4 (n + 1))) x = _
        rw [bnLimb_write_count b1 x _ hx hb1l]
        show bnLimbBytes (splice bl (4 * n) (encodeLE 4 (bmCarry L (2 ^ b) n))) x = _
        by_cases hxn : x = n
        · subst hxn
          rw [bnLimb_write_same bl x _ (by omega)]
          simp [bshM1, hb0, bmFinalCells, hc0, hn]
        · rw [bnLimb_write_other bl n x _ (by omega) hxn, hcl x hx]
          simp [bshM1, hb0, bmFinalCells, hxn]
      · simpa [bshN1, hb0, bmFinalCount, hc0, hn] using bnCount_write_same b1 (n + 1) hb1l
      · intro x hx
        show (t1.mem.upd ab b2) x = _
        rw [Mem.upd_ne _ _ hx]
        show (sl.mem.upd ab b1) x = _
        rw [Mem.upd_ne _ _ hx]; exact hfrl x hx

def bshLimbs : Stmt :=
  .ite (.bin .ne (some ⟨32, true⟩) (.var 2) (.const (.int ⟨32, true⟩ 0)))
    (.seq (.seq (.set 7 (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
          (.const (.int ⟨32, true⟩ 1)))) (.loop bmvBody bmvStep))
      (.seq (.seq (.set 8 (.const (.int ⟨32, true⟩ 0))) (.loop bclBody bclStep))
        (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
          (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
            (.cast ⟨32, true⟩ (.var 2))))))) .skip

def bshF (M : Nat → Nat) (n lb : Nat) : Nat → Nat :=
  if lb = 0 then M else bclCells (bmvCells M n lb 0) lb

theorem bsh_limbs_exs (s : State) (ab : Nat) (blk : Block) (M : Nat → Nat) (n lb : Nat)
    (l0 : s.locals 0 = some (.ptr ab 0)) (l2 : s.locals 2 = some (.int ⟨32, true⟩ lb))
    (hro : s.ro = false) (hm : s.mem ab = some blk) (hlen : 260 ≤ blk.length)
    (hM : BnCells blk M 64) (hMb : ∀ x, x < 64 → M x < 4294967296) (hcnt : BnCount blk n)
    (hn1 : 1 ≤ n) (hfit : n + lb ≤ 64) :
    ∃ s' b', ExS Gen.prog s bshLimbs .normal s' ∧ s'.mem ab = some b' ∧ b'.length = blk.length ∧
      BnCells b' (bshF M n lb) 64 ∧ BnCount b' (n + lb) ∧
      (∀ x, x ≠ ab → s'.mem x = s.mem x) ∧ s'.locals 0 = s.locals 0 ∧ s'.ro = s.ro := by
  have hne := EvE.bin (p := Gen.prog) (EvE.var l2) (EvE.const (.int ⟨32, true⟩ 0))
    (i32_ne_zero_val lb (by omega))
  by_cases hl0 : lb = 0
  · rw [show decide (lb ≠ 0) = false from by simpa using hl0] at hne
    subst hl0
    refine ⟨s, blk, ?_, hm, rfl, by simpa [bshF] using hM, by simpa using hcnt, fun _ _ => rfl, rfl, rfl⟩
    unfold bshLimbs; exact ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip
  · rw [show decide (lb ≠ 0) = true from by simpa using hl0] at hne
    have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s (.var 0) ab 256 blk (EvE.var l0) hm (by omega))
        (load_i32_at s.mem ab 256 blk n hm (by omega) hcnt (by omega))
    have hsub : EvE Gen.prog s (.bin .sub (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (bcIdx n)) := by
      have := EvE.bin hnE (EvE.const (.int ⟨32, true⟩ 1)) (i32_sub_val n 1 (by omega) (by omega) (by omega))
      rw [show bcIdx n = n - 1 from by simp [bcIdx, show n ≠ 0 from by omega]]; exact this
    let s1 : State := { s with locals := s.locals.upd 7 (.int ⟨32, true⟩ (bcIdx n)) }
    have hc0 : BnCells blk (bmvCells M n lb n) 64 := by
      intro x hx; rw [hM x hx]; simp [bmvCells, show ¬ (n + lb ≤ x ∧ x < n + lb) from by omega]
    obtain ⟨s2, b2, hl1, hm2, hl2, hc2, hn2, hfr2, h02, h22, hro2⟩ :=
      bmv_loop ab M n lb hMb hfit n s1 blk (le_refl _) (by simpa [s1, Locals.upd] using l0)
        (by simpa [s1, Locals.upd] using l2) (by simp [s1, Locals.upd]) hro hm hlen hc0
    have l0s2 : s2.locals 0 = some (.ptr ab 0) := by rw [h02]; simpa [s1, Locals.upd] using l0
    have l2s2 : s2.locals 2 = some (.int ⟨32, true⟩ lb) := by rw [h22]; simpa [s1, Locals.upd] using l2
    have hro2' : s2.ro = false := by rw [hro2]; exact hro
    let s3 : State := { s2 with locals := s2.locals.upd 8 (.int ⟨32, true⟩ 0) }
    have hb2l : 260 ≤ b2.length := by omega
    have hinv : BclInv s2.mem ab b2 (bmvCells M n lb 0) lb lb s3 := by
      refine ⟨le_refl _, ?_, ?_, ?_, hro2', ⟨b2, hm2, rfl, ?_, rfl⟩, fun _ _ => rfl⟩
      · simpa [s3, Locals.upd] using l0s2
      · simpa [s3, Locals.upd] using l2s2
      · simp [s3, Locals.upd]
      · intro x hx; rw [hc2 x hx]; simp [bclCells]
    obtain ⟨s4, hl2', hq⟩ := bcl_loop s2.mem ab b2 (bmvCells M n lb 0) lb hb2l (by omega) s3 hinv
    obtain ⟨_, l04, l24, _, hro4, ⟨b4, hm4, hl4, hc4, hn4⟩, hfr4⟩ := hq
    rw [Nat.sub_zero] at hc4
    have hb4l : 260 ≤ b4.length := by omega
    have hcnt4 : BnCount b4 n := by
      show (b4.drop 256).take 4 = _
      rw [hn4, hn2]; exact hcnt
    have hnE4 : EvE Gen.prog s4 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s4 (.var 0) ab 256 b4 (EvE.var l04) hm4 (by omega))
        (load_i32_at s4.mem ab 256 b4 n hm4 (by omega) hcnt4 (by omega))
    have hval : EvE Gen.prog s4 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256))) (.cast ⟨32, true⟩ (.var 2))))
        (.int ⟨32, true⟩ (n + lb)) :=
      EvE.cast (EvE.bin (EvE.cast hnE4 (bnCast_i32_i32 n (by omega)))
        (EvE.cast (EvE.var l24) (bnCast_i32_i32 lb (by omega))) (i32_add_val n lb (by omega)))
        (bnCast_i32_i32 (n + lb) (by omega))
    have hst := store_int s4.mem ab 256 b4 hm4 ⟨32, true⟩ (n + lb) (by simp [IntTy.bytes]; omega)
    let b5 := splice b4 256 (encodeLE 4 (n + lb))
    have hS : ExS Gen.prog s4 (.store (.int ⟨32, true⟩) (.field (.var 0) 256) (.cast ⟨32, true⟩
        (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
          (.cast ⟨32, true⟩ (.var 2))))) .normal { s4 with mem := s4.mem.upd ab b5 } :=
      ExS.store (fa_at s4 (.var 0) ab 256 b4 (EvE.var l04) hm4 (by omega)) hval hro4
        (by simpa [IntTy.bytes] using hst)
    refine ⟨{ s4 with mem := s4.mem.upd ab b5 }, b5, ?_, Mem.upd_same _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold bshLimbs
      exact ExS.ite hne (bc := true) (truthy_boolVal true)
        (ExS.seq (ExS.seq (ExS.set hsub) hl1) (ExS.seq (ExS.seq (ExS.set (EvE.const _)) hl2') hS))
    · show (splice b4 256 (encodeLE 4 (n + lb))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega), hl4, hl2]
    · intro x hx
      show bnLimbBytes (splice b4 256 (encodeLE 4 (n + lb))) x = _
      rw [bnLimb_write_count b4 x _ hx hb4l, hc4 x hx]
      simp [bshF, hl0]
    · exact bnCount_write_same b4 (n + lb) hb4l
    · intro x hx
      show (s4.mem.upd ab b5) x = _
      rw [Mem.upd_ne _ _ hx, hfr4 x hx, hfr2 x hx]
    · show s4.locals 0 = _; rw [l04, l0]
    · show s4.ro = _; rw [hro4, hro]

theorem i32_le_val (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .le (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (boolVal (decide (a ≤ b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind,
    show ¬ 2147483648 ≤ a from by omega, show ¬ 2147483648 ≤ b from by omega]

theorem i32_div32_val (a : Nat) (ha : a < 2147483648) :
    evalBin .div (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 32) =
      .ok (.int ⟨32, true⟩ (a / 32)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind, arith,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.wrap, show ¬ 2147483648 ≤ a from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2
  omega

theorem i32_mod32_val (a : Nat) (ha : a < 2147483648) :
    evalBin .mod (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 32) =
      .ok (.int ⟨32, true⟩ (a % 32)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.toInt, IntTy.modulus, Res.bind, arith,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, IntTy.wrap, show ¬ 2147483648 ≤ a from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  have ht : (a : Int).tmod 32 = ((a % 32 : Nat) : Int) := by
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  rw [ht]
  simp
  omega

/-! #### Values of the two stages -/

theorem bsh_bits_value (L : Nat → Nat) (b n : Nat) (hb : b < 32) (hn : n < 64)
    (hL : ∀ x, x < 64 → L x < bnB) (hN : BnNorm L n) :
    bnValF (bshM1 L b n) (bshN1 L b n) = bnValF L n * 2 ^ b ∧
      BnNorm (bshM1 L b n) (bshN1 L b n) ∧ bshN1 L b n ≤ n + 1 ∧
      (∀ x, x < 64 → bshM1 L b n x < bnB) := by
  have hpow : 2 ^ b < bnB := by
    calc 2 ^ b < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hb
      _ = bnB := by norm_num [bnB]
  have hret : bmRet L (2 ^ b) n = 1 := by simp [bmRet, show ¬ 64 ≤ n from by omega]
  by_cases hb0 : b = 0
  · subst hb0
    refine ⟨by simp [bshM1, bshN1], by simpa [bshM1, bshN1] using hN, by simp [bshN1],
      by simpa [bshM1] using hL⟩
  · simp only [bshM1, bshN1, hb0, if_false]
    refine ⟨bmFinal_value L _ n hret, bmFinal_norm L _ n (Nat.one_le_two_pow) hN hret, ?_,
      bmFinal_bound L _ n hpow hL (by omega)⟩
    unfold bmFinalCount; split <;> omega

theorem bshF_value (M : Nat → Nat) (n lb : Nat) :
    bnValF (bshF M n lb) (n + lb) = bnB ^ lb * bnValF M n := by
  by_cases hl : lb = 0
  · subst hl; simp [bshF]
  · rw [show n + lb = lb + n from by omega, bnValF_split]
    have h0 : bnValF (bshF M n lb) lb = 0 := by
      rw [bnValF_congr _ (fun _ => 0) lb (fun x hx => by simp [bshF, hl, bclCells, hx])]
      exact bnValF_zero_cells lb
    rw [h0, zero_add]
    congr 1
    apply bnValF_congr; intro i hi
    simp [bshF, hl, bclCells, bmvCells, show lb ≤ lb + i from by omega]
    intro h; omega

theorem bshF_bound (M : Nat → Nat) (n lb : Nat) (hM : ∀ x, x < 64 → M x < bnB)
    (hfit : n + lb ≤ 64) : ∀ x, x < 64 → bshF M n lb x < bnB := by
  intro x hx
  unfold bshF
  by_cases hl : lb = 0
  · simp only [hl, if_true]; exact hM x hx
  · simp only [hl, if_false, bclCells, bmvCells]
    split
    · decide
    · split
      · exact hM _ (by omega)
      · exact hM x hx

/-- Capacity: a value whose shift fits below `B^63` leaves room for the result. -/
theorem bsh_room (L : Nat → Nat) (n k : Nat) (hN : BnNorm L n) (hk : k < 1984)
    (hfit : bnValF L n * 2 ^ k < bnB ^ 63) : n + k / 32 + 1 ≤ 64 := by
  by_cases hn : n = 1
  · omega
  · have h2 : 2 ≤ n := by have := hN.1; omega
    have hlow := bnNorm_lower L n hN h2
    have hk32 : bnB ^ (k / 32) ≤ 2 ^ k := by
      calc bnB ^ (k / 32) = 2 ^ (32 * (k / 32)) := by rw [pow_mul]; norm_num [bnB]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le k 32)
    have : bnB ^ (n - 1 + k / 32) < bnB ^ 63 := by
      rw [pow_add]
      calc bnB ^ (n - 1) * bnB ^ (k / 32) ≤ bnValF L n * 2 ^ k := Nat.mul_le_mul hlow hk32
        _ < bnB ^ 63 := hfit
    have := (Nat.pow_lt_pow_iff_right (by norm_num [bnB] : (1 : Nat) < bnB)).mp this
    omega

/-- **`tobj_bn_shl` multiplies the represented value by `2^k`** (when the
    result fits below `B^63`). -/
theorem tobj_bn_shl_rep (mm : Mem) (ab : Nat) (blk : Block) (V k : Nat)
    (hmb : mm ab = some blk) (hrep : BnRep blk V) (hk : k < 1984)
    (hfit : V * 2 ^ k < bnB ^ 63) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_bn_shl.params [.ptr ab 0, .int ⟨32, true⟩ k], mm, false⟩
      Gen.tobj_bn_shl.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blk.length ∧ BnRep b' (V * 2 ^ k)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  obtain ⟨hlen, L, n, hL, hLb, hcnt, hN, hn64, hv⟩ := hrep
  let s0 : State := ⟨frameLocals Gen.tobj_bn_shl.params [.ptr ab 0, .int ⟨32, true⟩ k], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_shl, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ k) := by
    simp [s0, frameLocals, Gen.tobj_bn_shl, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hbody : Gen.tobj_bn_shl.body =
      .seq (.ite (.bin .le (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 0)))
          (.ret (some (.const (.int ⟨32, true⟩ 1)))) .skip)
        (.seq (.set 2 (.bin .div (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 32))))
          (.seq (.set 3 (.bin .mod (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 32))))
            (.seq (.ite (.bin .gt (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩)
                  (.bin .add (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.var 2))
                  (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 64)))
                (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)
              (.seq bshBits (.seq bshLimbs
                (.seq (.call none 61 [(.var 0)]) (.ret (some (.const (.int ⟨32, true⟩ 1)))))))))) := rfl
  rw [hbody]
  have hle := EvE.bin (p := Gen.prog) (EvE.var l1) (EvE.const (.int ⟨32, true⟩ 0))
    (i32_le_val k 0 (by omega) (by decide))
  by_cases hk0 : k = 0
  · subst hk0
    rw [show decide (0 ≤ 0) = true from rfl] at hle
    refine ⟨s0, ExS.seq_ret (ExS.ite hle (bc := true) (truthy_boolVal true) (ExS.ret (EvE.const _))),
      ⟨blk, hmb, rfl, hlen, L, n, hL, hLb, hcnt, hN, hn64, by simpa using hv⟩, fun _ _ => rfl⟩
  rw [show decide (k ≤ 0) = false from by simpa using hk0] at hle
  have hroom := bsh_room L n k hN hk (by rw [hv]; exact hfit)
  -- limbs / bits
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨32, true⟩ (k / 32)) }
  have hS1 : ExS Gen.prog s0 (.set 2 (.bin .div (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 32))))
      .normal s1 := ExS.set (EvE.bin (EvE.var l1) (EvE.const _) (i32_div32_val k (by omega)))
  have l1s1 : s1.locals 1 = some (.int ⟨32, true⟩ k) := by simpa [s1, Locals.upd] using l1
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ (k % 32)) }
  have hS2 : ExS Gen.prog s1 (.set 3 (.bin .mod (some ⟨32, true⟩) (.var 1) (.const (.int ⟨32, true⟩ 32))))
      .normal s2 := ExS.set (EvE.bin (EvE.var l1s1) (EvE.const _) (i32_mod32_val k (by omega)))
  have l0s2 : s2.locals 0 = some (.ptr ab 0) := by simpa [s2, s1, Locals.upd] using l0
  have l2s2 : s2.locals 2 = some (.int ⟨32, true⟩ (k / 32)) := by simp [s2, s1, Locals.upd]
  have l3s2 : s2.locals 3 = some (.int ⟨32, true⟩ (k % 32)) := by simp [s2, Locals.upd]
  -- capacity check
  have hnE : EvE Gen.prog s2 (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
    EvE.load (fa_at s2 (.var 0) ab 256 blk (EvE.var l0s2) hmb (by omega))
      (load_i32_at s2.mem ab 256 blk n hmb (by omega) hcnt (by omega))
  have hgt := EvE.bin (p := Gen.prog)
    (EvE.bin (EvE.bin hnE (EvE.var l2s2) (i32_add_val n (k / 32) (by omega))) (EvE.const _)
      (i32_add_val (n + k / 32) 1 (by omega)))
    (EvE.const (.int ⟨32, true⟩ 64)) (i32_gt_val (n + k / 32 + 1) 64 (by omega) (by decide))
  rw [show decide (n + k / 32 + 1 > 64) = false from by simp; omega] at hgt
  have hchk : ExS Gen.prog s2 (.ite (.bin .gt (some ⟨32, true⟩) (.bin .add (some ⟨32, true⟩)
      (.bin .add (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.var 2))
      (.const (.int ⟨32, true⟩ 1))) (.const (.int ⟨32, true⟩ 64)))
      (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) .normal s2 :=
    ExS.ite hgt (bc := false) (truthy_boolVal false) ExS.skip
  -- bit stage
  obtain ⟨s3, b3, hB, hm3, hl3, hc3, hn3, hfr3, h03, h23, hro3⟩ :=
    bsh_bits_exs s2 ab blk L (k % 32) n l0s2 l3s2 rfl hmb hlen hL hLb hcnt (by omega) (by omega)
  obtain ⟨hv1, hN1, hn1le, hb1⟩ := bsh_bits_value L (k % 32) n (by omega) (by omega) hLb hN
  -- limb stage
  have l0s3 : s3.locals 0 = some (.ptr ab 0) := by rw [h03]; exact l0s2
  have l2s3 : s3.locals 2 = some (.int ⟨32, true⟩ (k / 32)) := by rw [h23]; exact l2s2
  obtain ⟨s4, b4, hLm, hm4, hl4, hc4, hn4, hfr4, h04, hro4⟩ :=
    bsh_limbs_exs s3 ab b3 (bshM1 L (k % 32) n) (bshN1 L (k % 32) n) (k / 32) l0s3 l2s3
      (by rw [hro3]) hm3 (by omega) hc3 hb1 hn3 hN1.1 (by omega)
  -- trim
  have hFb := bshF_bound _ _ _ hb1 (by omega : bshN1 L (k % 32) n + k / 32 ≤ 64)
  obtain ⟨st, htr, ⟨bt, hmt, hlt, hct, hnt⟩, hfrt⟩ :=
    tobj_bn_trim_refines s4.mem ab b4 _ _ hm4 (by omega) hc4 hFb hn4 (by have := hN1.1; omega)
      (by omega)
  have l0s4 : s4.locals 0 = some (.ptr ab 0) := by rw [h04]; exact l0s3
  have hcall : ExS Gen.prog s4 (.call none 61 [(.var 0)]) .normal { s4 with mem := st.mem } :=
    bn_call_void (EvArgs.cons (EvE.var l0s4) EvArgs.nil) rfl rfl (by simpa [hro4, hro3] using htr)
  refine ⟨{ s4 with mem := st.mem }, ?_, ⟨bt, hmt, by rw [hlt, hl4, hl3], ?_⟩, ?_⟩
  · exact ExS.seq (ExS.ite hle (bc := false) (truthy_boolVal false) ExS.skip)
      (ExS.seq hS1 (ExS.seq hS2 (ExS.seq hchk (ExS.seq hB (ExS.seq hLm
        (ExS.seq hcall (ExS.ret (EvE.const _))))))))
  · refine ⟨by omega, _, _, hct, hFb, hnt, bnTrim_norm _ _ (by have := hN1.1; omega),
      le_trans (bnTrimLen_le _ _) (by omega), ?_⟩
    rw [bnTrim_value, bshF_value, hv1, hv]
    have hk' : k = 32 * (k / 32) + k % 32 := by omega
    conv_rhs => rw [hk', pow_add, pow_mul]
    norm_num [bnB]; ring
  · intro x hx
    show st.mem x = _
    rw [hfrt x hx, hfr4 x hx, hfr3 x hx]

end Obj.C.Proofs
