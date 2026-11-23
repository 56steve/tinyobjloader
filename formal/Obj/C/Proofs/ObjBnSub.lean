import Obj.C.Proofs.ObjBnValue
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_sub` (fid 69): `a -= b`

```
int64_t borrow = 0;
for (int i = 0; i < a->n; i++) {
  int64_t x = (int64_t)a->d[i] - (i < b->n ? (int64_t)b->d[i] : 0) - borrow;
  if (x < 0) { x += 0x100000000LL; borrow = 1; } else { borrow = 0; }
  a->d[i] = (uint32_t)x;
}
tobj_bn_trim(a);
``` -/

def i64v (z : Int) : Val := .int ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z)

theorem i64_rng_toInt (z : Int) (h : -9223372036854775808 ≤ z ∧ z ≤ 9223372036854775807) :
    IntTy.toInt ⟨64, true⟩ (IntTy.wrap ⟨64, true⟩ z) = z := toInt_i64_wrap z h

theorem i64_sub_val (a b : Int) (ha : -2^40 ≤ a ∧ a ≤ 2^40) (hb : -2^40 ≤ b ∧ b ≤ 2^40) :
    evalBin .sub (some ⟨64, true⟩) (i64v a) (i64v b) = .ok (i64v (a - b)) := by
  unfold i64v
  simp only [evalBin, isPtr, Bool.and_self, Bool.false_eq_true, if_false, evalBinInt, binInt, intOf,
    ite_true, Res.bind_eq, Res.bind_ok]
  rw [i64_rng_toInt a (by omega), i64_rng_toInt b (by omega)]
  simp [arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  omega

theorem bs_i64_add_val (a b : Int) (ha : -2^40 ≤ a ∧ a ≤ 2^40) (hb : -2^40 ≤ b ∧ b ≤ 2^40) :
    evalBin .add (some ⟨64, true⟩) (i64v a) (i64v b) = .ok (i64v (a + b)) := by
  unfold i64v
  simp only [evalBin, isPtr, Bool.and_self, Bool.false_eq_true, if_false, evalBinInt, binInt, intOf,
    ite_true, Res.bind_eq, Res.bind_ok]
  rw [i64_rng_toInt a (by omega), i64_rng_toInt b (by omega)]
  simp [arith, IntTy.inRange, IntTy.minVal, IntTy.maxVal]
  omega

theorem i64_lt0_val (a : Int) (ha : -2^40 ≤ a ∧ a ≤ 2^40) :
    evalBin .lt (some ⟨64, true⟩) (i64v a) (i64v 0) = .ok (boolVal (decide (a < 0))) := by
  unfold i64v
  simp only [evalBin, isPtr, Bool.and_self, Bool.false_eq_true, if_false, evalBinInt, binInt, intOf,
    ite_true, Res.bind_eq, Res.bind_ok]
  rw [i64_rng_toInt a (by omega), i64_rng_toInt 0 (by omega)]
  simp

theorem cast_i64_u32 (x : Nat) : evalCast ⟨64, true⟩ (.int ⟨32, false⟩ x) = .ok (i64v x) := by
  simp [evalCast, i64v]

theorem bs_cast_i64_i32 (c : Nat) (hc : c < 2147483648) :
    evalCast ⟨64, true⟩ (.int ⟨32, true⟩ c) = .ok (i64v c) := by
  simp [evalCast, i64v, IntTy.toInt, show ¬ 2147483648 ≤ c from by omega]

theorem cast_i64_i64 (z : Int) (h : -2^40 ≤ z ∧ z ≤ 2^40) :
    evalCast ⟨64, true⟩ (i64v z) = .ok (i64v z) := by
  unfold i64v
  simp only [evalCast, show (⟨64, true⟩ : IntTy).signed = true from rfl, if_true]
  rw [i64_rng_toInt z (by omega)]

theorem cast_u32_i64 (z : Int) (h0 : 0 ≤ z) (h1 : z < 4294967296) :
    evalCast ⟨32, false⟩ (i64v z) = .ok (.int ⟨32, false⟩ z.toNat) := by
  have hm : z % 18446744073709551616 = z := Int.emod_eq_of_lt h0 (by omega)
  simp [evalCast, i64v, IntTy.wrap, IntTy.modulus, IntTy.toInt, hm]
  split <;> omega

theorem i64_const_2p32 : (Val.int ⟨64, true⟩ 4294967296) = i64v 4294967296 := by
  simp [i64v, IntTy.wrap, IntTy.modulus]

/-- The subtrahend limb, zero above `b`'s count. -/
def bsB (LB : Nat → Nat) (nb i : Nat) : Nat := if i < nb then LB i else 0

def bsBorrow (LA LB : Nat → Nat) (nb : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if LA i < bsB LB nb i + bsBorrow LA LB nb i then 1 else 0

/-- The difference limb at `x`. -/
def bsDiff (LA LB : Nat → Nat) (nb x : Nat) : Nat :=
  if LA x < bsB LB nb x + bsBorrow LA LB nb x
  then LA x + 4294967296 - bsB LB nb x - bsBorrow LA LB nb x
  else LA x - bsB LB nb x - bsBorrow LA LB nb x

def bsCellsAt (LA LB : Nat → Nat) (nb i x : Nat) : Nat :=
  if x < i then bsDiff LA LB nb x else LA x

theorem bsBorrow_le (LA LB : Nat → Nat) (nb : Nat) : ∀ i, bsBorrow LA LB nb i ≤ 1
  | 0 => by simp [bsBorrow]
  | i + 1 => by simp only [bsBorrow]; split <;> omega

theorem bsDiff_lt (LA LB : Nat → Nat) (nb x : Nat) (hA : LA x < 4294967296)
    (hB : bsB LB nb x < 4294967296) : bsDiff LA LB nb x < 4294967296 := by
  have := bsBorrow_le LA LB nb x
  unfold bsDiff; split <;> omega

def bsBody : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var 3) (.load (.int ⟨32, true⟩) (.field (.var 0) 256)))
    (.seq (.set 4 (.bin .sub (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩)
          (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)))
          (.cond (.bin .lt (some ⟨32, true⟩) (.var 3) (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
            (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 3) 4)))
            (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))) (.var 2)))
      (.seq (.ite (.bin .lt (some ⟨64, true⟩) (.var 4) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.set 4 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.var 4))
              (.cast ⟨64, true⟩ (.const (.int ⟨64, true⟩ 4294967296))))))
            (.set 2 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))))
          (.set 2 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))))
        (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4) (.cast ⟨32, false⟩ (.var 4)))))
    .brk

def bsStep : Stmt :=
  .set 3 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
    (.const (.int ⟨32, true⟩ 1))))

theorem bs_loop_ast : Gen.tobj_bn_sub_loop0 = .loop bsBody bsStep := rfl

def BsInv (mm : Mem) (ab bb : Nat) (blkA blkB : Block) (LA LB : Nat → Nat) (na nb : Nat)
    (k : Nat) (s : State) : Prop :=
  k ≤ na ∧ s.locals 0 = some (.ptr ab 0) ∧ s.locals 1 = some (.ptr bb 0) ∧
  s.locals 2 = some (i64v (bsBorrow LA LB nb (na - k))) ∧
  s.locals 3 = some (.int ⟨32, true⟩ (na - k)) ∧ s.ro = false ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blkA.length ∧
    BnCells b' (bsCellsAt LA LB nb (na - k)) 64 ∧ BnCount b' na) ∧
  ∀ x, x ≠ ab → s.mem x = mm x

theorem bs_loop (mm : Mem) (ab bb : Nat) (blkA blkB : Block) (LA LB : Nat → Nat) (na nb : Nat)
    (hne : ab ≠ bb) (hmB : mm bb = some blkB) (hlA : 260 ≤ blkA.length) (hlB : 260 ≤ blkB.length)
    (hLA : ∀ x, x < 64 → LA x < 4294967296) (hLB : ∀ x, x < 64 → LB x < 4294967296)
    (hB : BnCells blkB LB 64) (hnB : BnCount blkB nb) (hna : na ≤ 64) (hnb : nb ≤ 64)
    (s1 : State) (hinv : BsInv mm ab bb blkA blkB LA LB na nb na s1) :
    ∃ sf, ExS Gen.prog s1 (.loop bsBody bsStep) .normal sf ∧
      BsInv mm ab bb blkA blkB LA LB na nb 0 sf := by
  have hstep : ∀ k s, BsInv mm ab bb blkA blkB LA LB na nb (k + 1) s → ∃ s1 s2,
      ExS Gen.prog s bsBody .normal s1 ∧ ExS Gen.prog s1 bsStep .normal s2 ∧
      BsInv mm ab bb blkA blkB LA LB na nb k s2 := by
    intro k s hs
    obtain ⟨hk, l0, l1, l2, l3, hro, ⟨b', hma, hbl, hcells, hcnt⟩, hrest⟩ := hs
    generalize hid : na - (k + 1) = i at l2 l3 hcells
    have hi : i < na := by omega
    have hi64 : i < 64 := by omega
    have hbl' : 260 ≤ b'.length := by omega
    have hmb : s.mem bb = some blkB := by rw [hrest bb (Ne.symm hne)]; exact hmB
    have hbor := bsBorrow_le LA LB nb i
    have hLAi := hLA i hi64
    have hBi : bsB LB nb i < 4294967296 := by
      unfold bsB; split
      · exact hLB i hi64
      · omega
    have hnaE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ na) :=
      EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hma (by omega))
        (load_i32_at s.mem ab 256 b' na hma (by omega) hcnt (by omega))
    have hnbE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 1) 256)) (.int ⟨32, true⟩ nb) :=
      EvE.load (fa_at s (.var 1) bb 256 blkB (EvE.var l1) hmb (by omega))
        (load_i32_at s.mem bb 256 blkB nb hmb (by omega) hnB (by omega))
    have hg := EvE.bin (p := Gen.prog) (EvE.var l3) hnaE (i32_lt_val i na (by omega) (by omega))
    rw [show decide (i < na) = true from by simpa using hi] at hg
    have hidxA := bn_limb_index s 0 ab b' i l0 hma hbl' hi64 3 l3
    have hcA : bsCellsAt LA LB nb i i = LA i := by simp [bsCellsAt]
    have hldA : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4))
        (.int ⟨32, false⟩ (LA i)) := by
      have := EvE.load hidxA (load_u32_at s.mem ab (4 * i) b' (bsCellsAt LA LB nb i i) hma (by omega)
        (hcells i hi64) (by rw [hcA]; exact hLAi))
      rwa [hcA] at this
    -- the subtrahend limb
    have hbE : EvE Gen.prog s (.cond (.bin .lt (some ⟨32, true⟩) (.var 3)
          (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
        (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 3) 4)))
        (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) (i64v (bsB LB nb i)) := by
      have hlt := EvE.bin (p := Gen.prog) (EvE.var l3) hnbE (i32_lt_val i nb (by omega) (by omega))
      refine EvE.cond hlt (truthy_boolVal _) ?_
      by_cases hib : i < nb
      · simp only [hib, decide_true, ite_true]
        have hidxB := bn_limb_index s 1 bb blkB i l1 hmb hlB hi64 3 l3
        have hldB := EvE.load hidxB (load_u32_at s.mem bb (4 * i) blkB (LB i) hmb (by omega)
          (hB i hi64) (hLB i hi64))
        rw [show bsB LB nb i = LB i from by simp [bsB, hib]]
        exact EvE.cast hldB (cast_i64_u32 (LB i))
      · simp only [hib, decide_false, if_false]
        rw [show bsB LB nb i = 0 from by simp [bsB, hib]]
        exact EvE.cast (EvE.const _) (bs_cast_i64_i32 0 (by decide))
    let x : Int := (LA i : Int) - (bsB LB nb i : Int) - (bsBorrow LA LB nb i : Int)
    have hxE : EvE Gen.prog s (.bin .sub (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩)
          (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)))
          (.cond (.bin .lt (some ⟨32, true⟩) (.var 3) (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
            (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 3) 4)))
            (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))) (.var 2)) (i64v x) := by
      have h1 := EvE.bin (EvE.cast hldA (cast_i64_u32 (LA i))) hbE
        (i64_sub_val (LA i) (bsB LB nb i) (by omega) (by omega))
      exact EvE.bin h1 (EvE.var l2) (i64_sub_val _ _ (by omega) (by omega))
    let s1 : State := { s with locals := s.locals.upd 4 (i64v x) }
    have hS1 : ExS Gen.prog s (.set 4 (.bin .sub (some ⟨64, true⟩) (.bin .sub (some ⟨64, true⟩)
          (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)))
          (.cond (.bin .lt (some ⟨32, true⟩) (.var 3) (.load (.int ⟨32, true⟩) (.field (.var 1) 256)))
            (.cast ⟨64, true⟩ (.load (.int ⟨32, false⟩) (.index (.field (.var 1) 0) (.var 3) 4)))
            (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))) (.var 2))) .normal s1 := ExS.set hxE
    have l4s1 : s1.locals 4 = some (i64v x) := by simp [s1, Locals.upd]
    have hz1 : EvE Gen.prog s1 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))) (i64v 0) :=
      EvE.cast (EvE.const _) (bs_cast_i64_i32 0 (by decide))
    have hlt0 := EvE.bin (p := Gen.prog) (EvE.var l4s1) hz1 (i64_lt0_val x (by omega))
    -- the borrow branch
    have hnew : ∃ s2, ExS Gen.prog s1
        (.ite (.bin .lt (some ⟨64, true⟩) (.var 4) (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.set 4 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, true⟩) (.cast ⟨64, true⟩ (.var 4))
              (.cast ⟨64, true⟩ (.const (.int ⟨64, true⟩ 4294967296))))))
            (.set 2 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1)))))
          (.set 2 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))) .normal s2 ∧
        s2.mem = s.mem ∧ s2.locals 0 = s.locals 0 ∧ s2.locals 1 = s.locals 1 ∧
        s2.locals 3 = s.locals 3 ∧ s2.ro = s.ro ∧
        s2.locals 4 = some (i64v (bsDiff LA LB nb i)) ∧
        s2.locals 2 = some (i64v (bsBorrow LA LB nb (i + 1))) := by
      by_cases hneg : x < 0
      · rw [show decide (x < 0) = true from by simpa using hneg] at hlt0
        have hc : EvE Gen.prog s1 (.cast ⟨64, true⟩ (.const (.int ⟨64, true⟩ 4294967296)))
            (i64v 4294967296) := by
          rw [i64_const_2p32]; exact EvE.cast (EvE.const _) (cast_i64_i64 _ (by norm_num))
        have hadd := EvE.bin (EvE.cast (EvE.var l4s1) (cast_i64_i64 x (by omega))) hc
          (bs_i64_add_val x 4294967296 (by omega) (by norm_num))
        let s1a : State := { s1 with locals := s1.locals.upd 4 (i64v (x + 4294967296)) }
        have hA : ExS Gen.prog s1 (.set 4 (.cast ⟨64, true⟩ (.bin .add (some ⟨64, true⟩)
            (.cast ⟨64, true⟩ (.var 4)) (.cast ⟨64, true⟩ (.const (.int ⟨64, true⟩ 4294967296))))))
            .normal s1a := ExS.set (EvE.cast hadd (cast_i64_i64 _ (by omega)))
        have hc1 : EvE Gen.prog s1a (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 1))) (i64v 1) :=
          EvE.cast (EvE.const _) (bs_cast_i64_i32 1 (by decide))
        refine ⟨_, ExS.ite hlt0 (bc := true) (truthy_boolVal true) (ExS.seq hA (ExS.set hc1)),
          rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
        · simp [s1a, s1, Locals.upd]
        · simp [s1a, s1, Locals.upd]
        · simp [s1a, s1, Locals.upd]
        · have hlt : LA i < bsB LB nb i + bsBorrow LA LB nb i := by omega
          simp only [s1a, s1, Locals.upd, bsDiff, hlt, if_true]
          rw [if_neg (by decide)]
          congr 2
          simp only [x]
          omega
        · have hlt : LA i < bsB LB nb i + bsBorrow LA LB nb i := by omega
          simp [s1a, s1, Locals.upd, bsBorrow, hlt]
      · rw [show decide (x < 0) = false from by simpa using hneg] at hlt0
        have hc0 : EvE Gen.prog s1 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))) (i64v 0) := hz1
        refine ⟨_, ExS.ite hlt0 (bc := false) (truthy_boolVal false) (ExS.set hc0),
          rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
        · simp [s1, Locals.upd]
        · simp [s1, Locals.upd]
        · simp [s1, Locals.upd]
        · have hge : ¬ LA i < bsB LB nb i + bsBorrow LA LB nb i := by omega
          simp only [s1, Locals.upd, bsDiff, hge, if_false]
          rw [if_neg (by decide), ite_true]
          congr 2
          simp only [x]
          omega
        · have hge : ¬ LA i < bsB LB nb i + bsBorrow LA LB nb i := by omega
          simp [s1, Locals.upd, bsBorrow, hge]
    obtain ⟨s2, hS2, hm2, h20, h21, h23, hro2, h24, h22⟩ := hnew
    have hdlt := bsDiff_lt LA LB nb i hLAi hBi
    have hma2 : s2.mem ab = some b' := by rw [hm2]; exact hma
    have l0s2 : s2.locals 0 = some (.ptr ab 0) := by rw [h20]; exact l0
    have l3s2 : s2.locals 3 = some (.int ⟨32, true⟩ i) := by rw [h23]; exact l3
    have hidx2 := bn_limb_index s2 0 ab b' i l0s2 hma2 hbl' hi64 3 l3s2
    have hcv : EvE Gen.prog s2 (.cast ⟨32, false⟩ (.var 4)) (.int ⟨32, false⟩ (bsDiff LA LB nb i)) := by
      have := EvE.cast (EvE.var (p := Gen.prog) h24) (cast_u32_i64 (bsDiff LA LB nb i) (by omega) (by omega))
      simpa using this
    have hst := store_int s2.mem ab (4 * i) b' hma2 ⟨32, false⟩ (bsDiff LA LB nb i)
      (by simp [IntTy.bytes]; omega)
    let b3 := splice b' (4 * i) (encodeLE 4 (bsDiff LA LB nb i))
    let s3 : State := { s2 with mem := s2.mem.upd ab b3 }
    have hS3 : ExS Gen.prog s2 (.store (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.var 3) 4)
        (.cast ⟨32, false⟩ (.var 4))) .normal s3 :=
      ExS.store hidx2 hcv (by rw [hro2]; exact hro) (by simpa [IntTy.bytes] using hst)
    have hbody : ExS Gen.prog s bsBody .normal s3 := by
      unfold bsBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true) (ExS.seq hS1 (ExS.seq hS2 hS3))
    have l3s3 : s3.locals 3 = some (.int ⟨32, true⟩ i) := l3s2
    have hadd : EvE Gen.prog s3 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var l3s3) (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    have hstepS : ExS Gen.prog s3 bsStep .normal
        { s3 with locals := s3.locals.upd 3 (.int ⟨32, true⟩ (i + 1)) } := by
      unfold bsStep
      exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    refine ⟨s3, _, hbody, hstepS, ?_⟩
    have e : na - k = i + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ⟨b3, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa [s3, Locals.upd] using l0s2
    · have : s2.locals 1 = some (.ptr bb 0) := by rw [h21]; exact l1
      simpa [s3, Locals.upd] using this
    · simpa [s3, Locals.upd, e] using h22
    · simp [Locals.upd, e]
    · show s2.ro = false; rw [hro2]; exact hro
    · show (s2.mem.upd ab b3) ab = _
      exact Mem.upd_same _ _ _
    · show (splice b' (4 * i) (encodeLE 4 (bsDiff LA LB nb i))).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro y hy
      rw [e]
      show bnLimbBytes (splice b' (4 * i) (encodeLE 4 (bsDiff LA LB nb i))) y = _
      by_cases hyi : y = i
      · subst hyi
        rw [bnLimb_write_same b' y _ (by omega)]
        simp [bsCellsAt]
      · rw [bnLimb_write_other b' i y _ (by omega) hyi, hcells y hy]
        simp only [bsCellsAt]
        by_cases hyl : y < i
        · simp [hyl, show y < i + 1 from by omega]
        · simp [hyl, show ¬ y < i + 1 from by omega]
    · show ((splice b' (4 * i) (encodeLE 4 (bsDiff LA LB nb i))).drop 256).take 4 = _
      rw [bnCount_write_limb b' i _ hi64 hbl']; exact hcnt
    · intro y hy
      show (s2.mem.upd ab b3) y = _
      rw [Mem.upd_ne _ _ hy, hm2]; exact hrest y hy
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := BsInv mm ab bb blkA blkB LA LB na nb) (Q := BsInv mm ab bb blkA blkB LA LB na nb 0)
    (n := na) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hk, l0, l1, l2, l3, hro, ⟨b', hma, hbl, hcells, hcnt⟩, hrest⟩ := hs
      have hbl' : 260 ≤ b'.length := by omega
      have hnaE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ na) :=
        EvE.load (fa_at s (.var 0) ab 256 b' (EvE.var l0) hma (by omega))
          (load_i32_at s.mem ab 256 b' na hma (by omega) hcnt (by omega))
      have hg := EvE.bin (p := Gen.prog) (EvE.var l3) hnaE (i32_lt_val (na - 0) na (by omega) (by omega))
      rw [show decide (na - 0 < na) = false from by simp] at hg
      refine ⟨s, ?_, ⟨hk, l0, l1, l2, l3, hro, ⟨b', hma, hbl, hcells, hcnt⟩, hrest⟩⟩
      unfold bsBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk)
  exact ⟨sf, hl, hq⟩

/-- **`tobj_bn_sub` refines the borrow chain.** For distinct 260-byte blocks
    (limbs `LA`/`LB`, counts `1 ≤ na`, `nb ≤ 64`), the body leaves `a` with limbs
    `bsCellsAt LA LB nb na` and the trimmed count; `b` and every other block are
    unchanged. -/
theorem tobj_bn_sub_refines (mm : Mem) (ab bb : Nat) (blkA blkB : Block) (LA LB : Nat → Nat)
    (na nb : Nat) (hne : ab ≠ bb) (hmA : mm ab = some blkA) (hmB : mm bb = some blkB)
    (hlA : 260 ≤ blkA.length) (hlB : 260 ≤ blkB.length)
    (hA : BnCells blkA LA 64) (hB : BnCells blkB LB 64)
    (hLA : ∀ x, x < 64 → LA x < 4294967296) (hLB : ∀ x, x < 64 → LB x < 4294967296)
    (hnA : BnCount blkA na) (hnB : BnCount blkB nb) (hna1 : 1 ≤ na) (hna : na ≤ 64)
    (hnb : nb ≤ 64) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_bn_sub.params [.ptr ab 0, .ptr bb 0], mm, false⟩
      Gen.tobj_bn_sub.body .normal s' ∧
      (∃ b', s'.mem ab = some b' ∧ b'.length = blkA.length ∧
        BnCells b' (bsCellsAt LA LB nb na) 64 ∧
        BnCount b' (bnTrimLen (bsCellsAt LA LB nb na) na)) ∧
      (∀ x, x ≠ ab → s'.mem x = mm x) := by
  let s0 : State := ⟨frameLocals Gen.tobj_bn_sub.params [.ptr ab 0, .ptr bb 0], mm, false⟩
  have l0 : s0.locals 0 = some (.ptr ab 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_sub, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr bb 0) := by
    simp [s0, frameLocals, Gen.tobj_bn_sub, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hS0 : ExS Gen.prog s0 (.set 2 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0)))) .normal
      { s0 with locals := s0.locals.upd 2 (i64v 0) } :=
    ExS.set (EvE.cast (EvE.const _) (bs_cast_i64_i32 0 (by decide)))
  let s1 : State := { s0 with locals := s0.locals.upd 2 (i64v 0) }
  have hS1 : ExS Gen.prog s1 (.set 3 (.const (.int ⟨32, true⟩ 0))) .normal
      { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) } := ExS.set (EvE.const _)
  let s2 : State := { s1 with locals := s1.locals.upd 3 (.int ⟨32, true⟩ 0) }
  have hinv : BsInv mm ab bb blkA blkB LA LB na nb na s2 := by
    refine ⟨Nat.le_refl _, ?_, ?_, ?_, ?_, rfl, ⟨blkA, hmA, rfl, ?_, hnA⟩, fun _ _ => rfl⟩
    · simpa [s2, s1, Locals.upd] using l0
    · simpa [s2, s1, Locals.upd] using l1
    · simp [s2, s1, Locals.upd, bsBorrow]
    · simp [s2, Locals.upd]
    · intro x hx; simpa [bsCellsAt] using hA x hx
  obtain ⟨sl, hl, hq⟩ := bs_loop mm ab bb blkA blkB LA LB na nb hne hmB hlA hlB hLA hLB hB hnB
    hna hnb s2 hinv
  obtain ⟨_, l0l, _, _, _, hrol, ⟨bl, hml, hll, hcl, hnl⟩, hfrl⟩ := hq
  simp only [Nat.sub_zero] at hcl
  have hCb : ∀ x, x < 64 → bsCellsAt LA LB nb na x < 4294967296 := by
    intro x hx
    unfold bsCellsAt; split
    · apply bsDiff_lt _ _ _ _ (hLA x hx)
      unfold bsB; split
      · exact hLB x hx
      · omega
    · exact hLA x hx
  obtain ⟨st, htr, ⟨bt, hmt, hlt, hct, hnt⟩, hfrt⟩ :=
    tobj_bn_trim_refines sl.mem ab bl (bsCellsAt LA LB nb na) na hml (by omega) hcl hCb hnl hna1 hna
  have hcall : ExS Gen.prog sl (.call none 61 [(.var 0)]) .normal { sl with mem := st.mem } :=
    bn_call_void (EvArgs.cons (EvE.var l0l) EvArgs.nil) rfl rfl (by simpa [hrol] using htr)
  have hbody : Gen.tobj_bn_sub.body =
      .seq (.set 2 (.cast ⟨64, true⟩ (.const (.int ⟨32, true⟩ 0))))
        (.seq (.seq (.set 3 (.const (.int ⟨32, true⟩ 0))) (.loop bsBody bsStep))
          (.call none 61 [(.var 0)])) := rfl
  refine ⟨{ sl with mem := st.mem }, ?_, ⟨bt, hmt, by rw [hlt, hll], hct, hnt⟩, ?_⟩
  · rw [hbody]; exact ExS.seq hS0 (ExS.seq (ExS.seq hS1 hl) hcall)
  · intro x hx
    show st.mem x = _
    rw [hfrt x hx]; exact hfrl x hx

/-! #### Value of the difference -/

theorem bsDiff_eq (LA LB : Nat → Nat) (nb x : Nat) (hBx : bsB LB nb x < 4294967296) :
    bsDiff LA LB nb x + bsB LB nb x + bsBorrow LA LB nb x =
      LA x + bsBorrow LA LB nb (x + 1) * bnB := by
  have hb := bsBorrow_le LA LB nb x
  have hB : bnB = 4294967296 := rfl
  by_cases h : LA x < bsB LB nb x + bsBorrow LA LB nb x
  · have e1 : bsDiff LA LB nb x = LA x + 4294967296 - bsB LB nb x - bsBorrow LA LB nb x := by
      simp [bsDiff, h]
    have e2 : bsBorrow LA LB nb (x + 1) = 1 := by simp [bsBorrow, h]
    rw [e1, e2, hB]
    omega
  · have e1 : bsDiff LA LB nb x = LA x - bsB LB nb x - bsBorrow LA LB nb x := by
      simp [bsDiff, h]
    have e2 : bsBorrow LA LB nb (x + 1) = 0 := by simp [bsBorrow, h]
    rw [e1, e2]; omega

/-- The borrow identity of schoolbook subtraction. -/
theorem bsBorrow_value (LA LB : Nat → Nat) (nb : Nat)
    (hBb : ∀ x, bsB LB nb x < 4294967296) : ∀ n,
    bnValF (bsCellsAt LA LB nb n) n + bnValF (bsB LB nb) n =
      bnValF LA n + bsBorrow LA LB nb n * bnB ^ n
  | 0 => by simp [bnValF, bsBorrow]
  | n + 1 => by
    have ih := bsBorrow_value LA LB nb hBb n
    have hc : bnValF (bsCellsAt LA LB nb (n + 1)) n = bnValF (bsCellsAt LA LB nb n) n :=
      bnValF_congr _ _ n (fun i hi => by
        simp [bsCellsAt, hi, show i < n + 1 from by omega])
    have hcn : bsCellsAt LA LB nb (n + 1) n = bsDiff LA LB nb n := by simp [bsCellsAt]
    simp only [bnValF, hc, hcn]
    have he := bsDiff_eq LA LB nb n (hBb n)
    rw [pow_succ]
    have key := congrArg (fun t : Nat => t * bnB ^ n) he
    ring_nf at key ih ⊢
    linarith

theorem bsB_value (LB : Nat → Nat) (nb : Nat) : ∀ n, nb ≤ n → bnValF (bsB LB nb) n = bnValF LB nb
  | 0 => by intro h; have : nb = 0 := by omega
            subst this; rfl
  | n + 1 => by
    intro h
    by_cases hn : nb = n + 1
    · subst hn
      exact bnValF_congr _ _ _ (fun i hi => by simp [bsB, hi])
    · have ih := bsB_value LB nb n (by omega)
      simp [bnValF, ih, bsB, show ¬ n < nb from by omega]

/-- **`a - b` for `b ≤ a`.** -/
theorem bnSub_value (LA LB : Nat → Nat) (na nb : Nat) (hnb : nb ≤ na)
    (hLA : ∀ x, x < na → LA x < bnB) (hLB : ∀ x, x < nb → LB x < bnB)
    (hle : bnValF LB nb ≤ bnValF LA na) :
    bnValF (bsCellsAt LA LB nb na) na = bnValF LA na - bnValF LB nb := by
  have hBb : ∀ x, bsB LB nb x < 4294967296 := by
    intro x; unfold bsB; split
    · rename_i h; exact hLB x h
    · decide
  have hid := bsBorrow_value LA LB nb hBb na
  rw [bsB_value LB nb na hnb] at hid
  have hbor : bsBorrow LA LB nb na = 0 := by
    have hb := bsBorrow_le LA LB nb na
    by_contra h0
    have h1 : bsBorrow LA LB nb na = 1 := by omega
    rw [h1, one_mul] at hid
    have hc : bnValF (bsCellsAt LA LB nb na) na < bnB ^ na := by
      apply bnValF_lt; intro x hx
      unfold bsCellsAt; rw [if_pos hx]
      exact bsDiff_lt LA LB nb x (hLA x hx) (hBb x)
    have := bnValF_lt LA na hLA
    omega
  rw [hbor] at hid
  omega

end Obj.C.Proofs
