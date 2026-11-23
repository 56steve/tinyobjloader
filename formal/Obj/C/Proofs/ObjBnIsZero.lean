import Obj.C.Proofs.ObjTessCoreErr
import Obj.C.Proofs.ObjParseCorner
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_bn_is_zero` (fid 62) — first refinement of the verified formatter

`tobj_bn_is_zero(const tobj_bn *a)` returns `a->n == 1 && a->d[0] == 0u`: the
fixed-capacity bignum holds a single zero limb.

The struct layout the translated body uses (`c2lean.py`'s `Layout` probe):
`d[0]` is a 4-byte `u32` at offset 0 and `n` is a 4-byte `int` at offset 256
(`TOBJ_BN_LIMBS = 64` limbs, so `d[63]` ends at 256). This file proves the
translated body returns exactly the pure predicate on those two cells — the
first piece of the `tobj_fmt_real` chain, and the one that pins the struct
layout the rest of the formatter proofs rely on. -/

/-- Pure model of `tobj_bn_is_zero`: one limb in use, and that limb is zero. -/
def bnIsZero (n limb0 : Nat) : Bool := decide (n = 1) && decide (limb0 = 0)

/-- `p[0]` where `p` is the `tobj_bn *` itself (`(.field (.var v) 0)` is the
    struct's base address). The translated limb access is a 4-byte `u32`. -/
theorem field_index0_at (s : State) (b : Nat) (blk : Block) (v : Nat)
    (hv : EvE Gen.prog s (.field (.var v) 0) (.ptr b 0)) (hm : s.mem b = some blk) :
    EvE Gen.prog s (.index (.field (.var v) 0) (.const (.int ⟨32, true⟩ 0)) 4)
      (.ptr b 0) := by
  refine EvE.index hv (EvE.const _) ?_
  have htoInt : IntTy.toInt ⟨32, true⟩ 0 = 0 := by simp [IntTy.toInt]
  show ptrAdd s.mem (.ptr b 0) (0 * (4 : Int)) = .ok (.ptr b (0 + 0 * 4))
  simp [ptrAdd, hm, htoInt]

/-- **`tobj_bn_is_zero` refines `bnIsZero`.**  Reading `a->n` (offset 256) and
    `a->d[0]` (offset 0) of a 260-byte `tobj_bn`, the translated body returns
    exactly `bnIsZero n d0` and touches nothing. -/
theorem tobj_bn_is_zero_refines (m : Mem) (ab n d0 : Nat) (blk : Block) (r : Bool)
    (hm : m ab = some blk) (hlen : 260 ≤ blk.length)
    (hnlt : n < 4294967296) (hn32 : n < 2147483648) (hd0lt : d0 < 4294967296)
    (hn : (blk.drop 256).take 4 = encodeLE 4 n)
    (hd : (blk.drop 0).take 4 = encodeLE 4 d0) :
    ExS Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      Gen.tobj_bn_is_zero.body
      (.ret (some (boolVal (bnIsZero n d0))))
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r } := by
  have l0 : (frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0]) 0
      = some (.ptr ab 0) := by
    simp [frameLocals, Gen.tobj_bn_is_zero, List.idxOf?]
  have hfield : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.field (.var 0) 256) (.ptr ab 256) :=
    fa_at _ (.var 0) ab 256 blk (EvE.var l0) hm (by omega)
  have hnE : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.load (.int ⟨32, true⟩) (.field (.var 0) 256)) (.int ⟨32, true⟩ n) :=
    EvE.load hfield (load_i32_at m ab 256 blk n hm hlen hn hnlt)
  have hbase : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.field (.var 0) 0) (.ptr ab 0) :=
    fa_at _ (.var 0) ab 0 blk (EvE.var l0) hm (by omega)
  have hidx : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.index (.field (.var 0) 0) (.const (.int ⟨32, true⟩ 0)) 4) (.ptr ab 0) :=
    field_index0_at _ ab blk 0 hbase hm
  have hdE : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.load (.int ⟨32, false⟩) (.index (.field (.var 0) 0) (.const (.int ⟨32, true⟩ 0)) 4))
      (.int ⟨32, false⟩ d0) :=
    EvE.load hidx (load_u32_at m ab 0 blk d0 hm (by omega) hd hd0lt)
  have h1 : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.bin .eq (some ⟨32, true⟩) (.load (.int ⟨32, true⟩) (.field (.var 0) 256))
        (.const (.int ⟨32, true⟩ 1))) (boolVal (decide (n = 1))) :=
    EvE.bin hnE (EvE.const _) (evalBin_eq_i32 n 1 hn32 (by omega))
  have h2 : EvE Gen.prog
      { locals := frameLocals Gen.tobj_bn_is_zero.params [.ptr ab 0], mem := m, ro := r }
      (.bin .eq (some ⟨32, false⟩) (.load (.int ⟨32, false⟩)
        (.index (.field (.var 0) 0) (.const (.int ⟨32, true⟩ 0)) 4))
        (.const (.int ⟨32, false⟩ 0))) (boolVal (decide (d0 = 0))) :=
    EvE.bin hdE (EvE.const _) (eq_u32 d0 0)
  -- `&&` short-circuits on the first conjunct, so case on `n = 1`.
  by_cases hn1 : n = 1
  · rw [show decide (n = 1) = true from by simp [hn1]] at h1
    by_cases hd0 : d0 = 0
    · rw [show decide (d0 = 0) = true from by simp [hd0]] at h2
      have hbv : bnIsZero n d0 = true := by simp [bnIsZero, hn1, hd0]
      rw [hbv]
      exact ExS.ret (EvE.land_true h1 (truthy_boolVal true) h2 (truthy_boolVal true))
    · rw [show decide (d0 = 0) = false from by simp [hd0]] at h2
      have hbv : bnIsZero n d0 = false := by simp [bnIsZero, hn1, hd0]
      rw [hbv]
      exact ExS.ret (EvE.land_true h1 (truthy_boolVal true) h2 (truthy_boolVal false))
  · rw [show decide (n = 1) = false from by simp [hn1]] at h1
    have hbv : bnIsZero n d0 = false := by simp [bnIsZero, hn1]
    rw [hbv]
    exact ExS.ret (EvE.land_false h1 (truthy_boolVal false))

end Obj.C.Proofs
