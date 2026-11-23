import Obj.C.Proofs.ObjEmitFace
import Obj.C.Proofs.ObjFmtUint
import Obj.C.Proofs.ObjMemcpy
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_tess_align` and `tobj_tess_scratch_size`

`tobj_tess_align(x, a) = (x + (a-1)) & ~(a-1)` on `uint64_t`, and
`tobj_tess_scratch_size(n)` is the sum of five aligned blocks.  The refinements
below assume no u64 wrap-around (`x + (a-1) < 2^64`, `1 ≤ a`), which the
callers discharge from `n < 2^32`. -/

/-- Pure model of `tobj_tess_align` on `uint64_t`. -/
def alignU (x a : Nat) : Nat := (x + (a - 1)) &&& (18446744073709551615 - (a - 1))

theorem alignU_le (x a : Nat) : alignU x a ≤ x + (a - 1) :=
  Nat.and_le_left

/-- Clearing the low four bits after adding fifteen rounds `x` upward to the
    next multiple of sixteen, provided the u64 addition has not wrapped. -/
theorem alignU_ge_16 (x : Nat) (hx : x + 15 < 18446744073709551616) :
    x ≤ alignU x 16 := by
  have hmask : 18446744073709551615 - (16 - 1) = 2 ^ 64 - 16 := by decide
  have hround (y : Nat) (hy : y < 2 ^ 64) :
      y &&& (2 ^ 64 - 16) = (y / 16) * 16 := by
    have hpow : 16 = 2 ^ 4 := by decide
    have hdiv : (y &&& (2 ^ 64 - 16)) / 16 = y / 16 := by
      rw [hpow, Nat.and_div_two_pow]
      have hmaskDiv : (2 ^ 64 - 16) / 2 ^ 4 = 2 ^ 60 - 1 := by decide
      rw [hmaskDiv]
      have hyq : y / 2 ^ 4 < 2 ^ 60 := by omega
      simpa using Nat.and_two_pow_sub_one_of_lt_two_pow hyq
    have hmod : (y &&& (2 ^ 64 - 16)) % 16 = 0 := by
      rw [hpow, Nat.and_mod_two_pow]
      simp
    have hdecomp := Nat.div_add_mod (y &&& (2 ^ 64 - 16)) 16
    omega
  have hrounded : alignU x 16 = ((x + 15) / 16) * 16 := by
    unfold alignU
    rw [hmask]
    exact hround (x + 15) hx
  rw [hrounded]
  have hmod := Nat.mod_lt (x + 15) (by decide : 0 < 16)
  have hdecomp := Nat.div_add_mod (x + 15) 16
  omega

theorem evalBin_band_u64 (a b : Nat) :
    evalBin .band (some ⟨64, false⟩) (.int u64 a) (.int u64 b)
      = .ok (.int u64 (a &&& b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, u64, IntTy.modulus, Res.bind]

theorem evalUn_bnot_u64 (a : Nat) (h : a < 18446744073709551616) :
    evalUn .bnot u64 (.int u64 a) = .ok (.int u64 (18446744073709551615 - a)) := by
  simp [evalUn, intOf, u64, IntTy.modulus, Res.bind]

theorem cast_u64_i32_const (c : Nat) (h : c < 2147483648) :
    evalCast ⟨64, false⟩ (.int ⟨32, true⟩ c) = .ok (.int u64 c) := by
  simp [evalCast, u64, IntTy.modulus, IntTy.wrap, IntTy.toInt]
  omega

/-- **`tobj_tess_align` refines `alignU`.**  The translated body
    `(x + (a-1)) & ~(a-1)` returns the pure u64 model. -/
theorem tobj_tess_align_refines (m : Mem) (x a : Nat) (ro : Bool)
    (ha : 1 ≤ a) (hx : x + (a - 1) < 18446744073709551616) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_align.params [.int u64 x, .int u64 a], m, ro⟩
      Gen.tobj_tess_align.body (.ret (some (.int u64 (alignU x a))))
      ⟨frameLocals Gen.tobj_tess_align.params [.int u64 x, .int u64 a], m, ro⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_align.params [.int u64 x, .int u64 a], m, ro⟩
  have l0 : s0.locals 0 = some (.int u64 x) := by
    simp [s0, frameLocals, Gen.tobj_tess_align, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u64 a) := by
    simp [s0, frameLocals, Gen.tobj_tess_align, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hv0 : EvE Gen.prog s0 (.var 0) (.int u64 x) := EvE.var l0
  have hv1 : EvE Gen.prog s0 (.var 1) (.int u64 a) := EvE.var l1
  have hc1 : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))) (.int u64 1) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega))
  have he1 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩) (.var 1)
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) (.int u64 (a - 1)) :=
    EvE.bin hv1 hc1 (u64_sub_val a 1 ha)
  have he2 : EvE Gen.prog s0 (.bin .add (some ⟨64, false⟩) (.var 0)
      (.bin .sub (some ⟨64, false⟩) (.var 1)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
      (.int u64 (x + (a - 1))) :=
    EvE.bin hv0 he1 (u64_add_val x (a - 1) hx)
  have he3 : EvE Gen.prog s0 (.un .bnot ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩) (.var 1)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
      (.int u64 (18446744073709551615 - (a - 1))) :=
    EvE.un he1 (evalUn_bnot_u64 (a - 1) (by omega))
  have he4 : EvE Gen.prog s0 (.bin .band (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 0)
        (.bin .sub (some ⟨64, false⟩) (.var 1)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
      (.un .bnot ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩) (.var 1)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))))
      (.int u64 (alignU x a)) :=
    EvE.bin he2 he3 (evalBin_band_u64 _ _)
  have hbody : Gen.tobj_tess_align.body = .ret (some (.bin .band (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 0)
        (.bin .sub (some ⟨64, false⟩) (.var 1)
          (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
      (.un .bnot ⟨64, false⟩ (.bin .sub (some ⟨64, false⟩) (.var 1)
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))))) := rfl
  rw [hbody]
  exact ExS.ret he4

/-- `tobj_tess_align(e0, e1)` as an expression call. -/
theorem tobj_tess_align_call (s : State) (e0 e1 : Expr) (x a : Nat)
    (he0 : EvE Gen.prog s e0 (.int u64 x)) (he1 : EvE Gen.prog s e1 (.int u64 a))
    (ha : 1 ≤ a) (hx : x + (a - 1) < 18446744073709551616) :
    EvE Gen.prog s (.call Gen.fid_tobj_tess_align [e0, e1]) (.int u64 (alignU x a)) :=
  EvE.call (EvArgs.cons he0 (EvArgs.cons he1 EvArgs.nil)) rfl rfl
    (tobj_tess_align_refines s.mem x a true ha hx)

/-- The pure model of `tobj_tess_scratch_size(n)`. -/
def scratchRef (n : Nat) : Nat :=
  alignU 32 16 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16
    + alignU ((n + 7) / 8) 16

/-- The scratch allocation always covers the 32-byte work header plus the point
    region (`16n`) and one aligned slack region. This is the capacity bound the
    projection call needs (`32 + 16n + 16 ≤ blk.length`). -/
theorem scratchRef_ge (n : Nat) (hn : 4 ≤ n) (hnb : n * 16 + 15 < 18446744073709551616) :
    32 + 16 * n + 16 ≤ scratchRef n := by
  unfold scratchRef
  have h1 : alignU 32 16 = 32 := by decide
  have h2 : n * 2 * 8 ≤ alignU (n * 2 * 8) 16 := alignU_ge_16 _ (by omega)
  have h3 : 16 ≤ alignU (n * 4) 16 :=
    Nat.le_trans (by omega : 16 ≤ n * 4) (alignU_ge_16 _ (by omega))
  rw [h1]
  omega

/-- One assignment `dst := e` with `e` evaluated to `v`; frame facts. -/
theorem setV_exs (s : State) (dst : Nat) (e : Expr) (v : Val)
    (he : EvE Gen.prog s e v) :
    ∃ s', ExS Gen.prog s (.set dst e) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals dst = some v ∧
      (∀ t, t ≠ dst → s'.locals t = s.locals t) := by
  refine ⟨{ locals := s.locals.upd dst v, mem := s.mem, ro := s.ro },
    ExS.set (p := Gen.prog) he, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

/-- **`tobj_tess_scratch_size` refines `scratchRef`.**  Six sequential
    assignments (`sn = n`, five `tobj_tess_align` calls) then the five-term sum.
    Needs only `n < 2^32` (no u64 wrap anywhere). -/
theorem tobj_tess_scratch_size_refines (m : Mem) (n : Nat) (ro : Bool)
    (hn : n < 4294967296) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_scratch_size.params [.int ⟨32, false⟩ n], m, ro⟩
      Gen.tobj_tess_scratch_size.body (.ret (some (.int u64 (scratchRef n))))
      s' := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_scratch_size.params [.int ⟨32, false⟩ n], m, ro⟩
  have l0 : s0.locals 0 = some (.int ⟨32, false⟩ n) := by
    simp [s0, frameLocals, Gen.tobj_tess_scratch_size, List.idxOf?, List.findIdx?,
      List.findIdx?.go]
  -- 1: sn = (uint64_t)n
  have E1 : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.var 0)) (.int u64 n) :=
    EvE.cast (EvE.var l0) (cast_u64_u32 n hn)
  obtain ⟨s1, h1, hm1, hr1, l1, k1⟩ := setV_exs s0 1 _ _ E1
  have l0_1 : s1.locals 0 = some (.int ⟨32, false⟩ n) := (k1 0 (by omega)).trans l0
  -- 2: base = align(32, 16)
  have E2 : EvE Gen.prog s1 (.call Gen.fid_tobj_tess_align
      [(.const (.int ⟨64, false⟩ 32)), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU 32 16)) :=
    tobj_tess_align_call s1 _ _ 32 16 (EvE.const _)
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s2, h2, hm2, hr2, l2, k2⟩ := setV_exs s1 2 _ _ E2
  have l1_2 : s2.locals 1 = some (.int u64 n) := (k2 1 (by omega)).trans l1
  -- 3: align(sn * 2 * 8, 16)
  have E3 : EvE Gen.prog s2 (.call Gen.fid_tobj_tess_align
      [(.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2))))
        (.const (.int ⟨64, false⟩ 8))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU (n * 2 * 8) 16)) :=
    tobj_tess_align_call s2 _ _ (n * 2 * 8) 16
      (EvE.bin (EvE.bin (EvE.var l1_2)
        (EvE.cast (EvE.const _) (cast_u64_u32 2 (by omega)))
        (u64_mul_val n 2 (by omega)))
        (EvE.const _) (u64_mul_val (n * 2) 8 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s3, h3, hm3, hr3, l3, k3⟩ := setV_exs s2 3 _ _ E3
  have l1_3 : s3.locals 1 = some (.int u64 n) := (k3 1 (by omega)).trans l1_2
  have l2_3 : s3.locals 2 = some (.int u64 (alignU 32 16)) := (k3 2 (by omega)).trans l2
  -- 4: align(sn * 4, 16)
  have E4 : EvE Gen.prog s3 (.call Gen.fid_tobj_tess_align
      [(.bin .mul (some ⟨64, false⟩) (.var 1) (.const (.int ⟨64, false⟩ 4))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU (n * 4) 16)) :=
    tobj_tess_align_call s3 _ _ (n * 4) 16
      (EvE.bin (EvE.var l1_3) (EvE.const _) (u64_mul_val n 4 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s4, h4, hm4, hr4, l4, k4⟩ := setV_exs s3 4 _ _ E4
  have l1_4 : s4.locals 1 = some (.int u64 n) := (k4 1 (by omega)).trans l1_3
  have l2_4 : s4.locals 2 = some (.int u64 (alignU 32 16)) := (k4 2 (by omega)).trans l2_3
  have l3_4 : s4.locals 3 = some (.int u64 (alignU (n * 2 * 8) 16)) := (k4 3 (by omega)).trans l3
  -- 5: align(sn * 4, 16)
  have E5 : EvE Gen.prog s4 (.call Gen.fid_tobj_tess_align
      [(.bin .mul (some ⟨64, false⟩) (.var 1) (.const (.int ⟨64, false⟩ 4))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU (n * 4) 16)) :=
    tobj_tess_align_call s4 _ _ (n * 4) 16
      (EvE.bin (EvE.var l1_4) (EvE.const _) (u64_mul_val n 4 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s5, h5, hm5, hr5, l5, k5⟩ := setV_exs s4 5 _ _ E5
  have l1_5 : s5.locals 1 = some (.int u64 n) := (k5 1 (by omega)).trans l1_4
  have l2_5 : s5.locals 2 = some (.int u64 (alignU 32 16)) := (k5 2 (by omega)).trans l2_4
  have l3_5 : s5.locals 3 = some (.int u64 (alignU (n * 2 * 8) 16)) := (k5 3 (by omega)).trans l3_4
  have l4_5 : s5.locals 4 = some (.int u64 (alignU (n * 4) 16)) := (k5 4 (by omega)).trans l4
  -- 6: align((sn + 7) / 8, 16)
  have E6 : EvE Gen.prog s5 (.call Gen.fid_tobj_tess_align
      [(.bin .div (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 7))))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 8)))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU ((n + 7) / 8) 16)) :=
    tobj_tess_align_call s5 _ _ ((n + 7) / 8) 16
      (EvE.bin (EvE.bin (EvE.var l1_5)
        (EvE.cast (EvE.const _) (cast_u64_u32 7 (by omega)))
        (u64_add_val n 7 (by omega)))
        (EvE.cast (EvE.const _) (cast_u64_u32 8 (by omega)))
        (u64_div_val (n + 7) 8 (by omega) (by omega) (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s6, h6, hm6, hr6, l6, k6⟩ := setV_exs s5 6 _ _ E6
  have l2_6 : s6.locals 2 = some (.int u64 (alignU 32 16)) := (k6 2 (by omega)).trans l2_5
  have l3_6 : s6.locals 3 = some (.int u64 (alignU (n * 2 * 8) 16)) := (k6 3 (by omega)).trans l3_5
  have l4_6 : s6.locals 4 = some (.int u64 (alignU (n * 4) 16)) := (k6 4 (by omega)).trans l4_5
  have l5_6 : s6.locals 5 = some (.int u64 (alignU (n * 4) 16)) := (k6 5 (by omega)).trans l5
  -- return: ((((b0 + b1) + b2) + b3) + b4)
  have bd0 := alignU_le 32 16
  have bd1 := alignU_le (n * 2 * 8) 16
  have bd2 := alignU_le (n * 4) 16
  have bd3 := alignU_le (n * 4) 16
  have bd4 := alignU_le ((n + 7) / 8) 16
  have V0 : EvE Gen.prog s6 (.var 2) (.int u64 (alignU 32 16)) := EvE.var l2_6
  have V1 : EvE Gen.prog s6 (.var 3) (.int u64 (alignU (n * 2 * 8) 16)) := EvE.var l3_6
  have V2 : EvE Gen.prog s6 (.var 4) (.int u64 (alignU (n * 4) 16)) := EvE.var l4_6
  have V3 : EvE Gen.prog s6 (.var 5) (.int u64 (alignU (n * 4) 16)) := EvE.var l5_6
  have V4 : EvE Gen.prog s6 (.var 6) (.int u64 (alignU ((n + 7) / 8) 16)) := EvE.var l6
  have A1 : EvE Gen.prog s6 (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3))
      (.int u64 (alignU 32 16 + alignU (n * 2 * 8) 16)) :=
    EvE.bin V0 V1 (u64_add_val _ _ (by omega))
  have A2 : EvE Gen.prog s6 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩)
      (.var 2) (.var 3)) (.var 4))
      (.int u64 (alignU 32 16 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)) :=
    EvE.bin A1 V2 (u64_add_val _ _ (by omega))
  have A3 : EvE Gen.prog s6 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)) (.var 4)) (.var 5))
      (.int u64 (alignU 32 16 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16
        + alignU (n * 4) 16)) :=
    EvE.bin A2 V3 (u64_add_val _ _ (by omega))
  have A4 : EvE Gen.prog s6 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.var 2) (.var 3)) (.var 4))
      (.var 5)) (.var 6))
      (.int u64 (scratchRef n)) :=
    EvE.bin A3 V4 (u64_add_val _ _ (by omega))
  have hret := ExS.ret (p := Gen.prog) (s := s6) A4
  exact ⟨s6, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2 (ExS.seq (p := Gen.prog) h3
    (ExS.seq (p := Gen.prog) h4 (ExS.seq (p := Gen.prog) h5 (ExS.seq (p := Gen.prog) h6 hret)))))⟩

/-- `tobj_tess_scratch_size(e)` as an expression call. -/
theorem tobj_tess_scratch_size_call (s : State) (e : Expr) (n : Nat)
    (he : EvE Gen.prog s e (.int ⟨32, false⟩ n)) (hn : n < 4294967296) :
    EvE Gen.prog s (.call Gen.fid_tobj_tess_scratch_size [e]) (.int u64 (scratchRef n)) := by
  obtain ⟨s', h⟩ := tobj_tess_scratch_size_refines s.mem n true hn
  exact EvE.call (EvArgs.cons he EvArgs.nil) rfl rfl h

end Obj.C.Proofs
