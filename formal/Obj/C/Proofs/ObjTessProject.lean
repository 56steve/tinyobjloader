import Obj.C.Proofs.ObjOutCells
import Obj.C.Proofs.ObjScale2d
import Obj.C.Proofs.ObjOrient2d
import Obj.C.Proofs.ObjIsFinite
import Obj.C.Proofs.ObjNextToken
import Obj.C.Proofs.ObjEmitFace
import Obj.C.Proofs.ObjWCell
namespace Obj.C.Proofs
open Obj.C Obj

/-! ## Support for `tobj_tess_project_f` / `tobj_tess_project_d`

Reusable definitions and lemmas for refining the translated projection
functions (`Gen.fid_tobj_tess_project_f`, fid 52, and `_d`, fid 53) and the
n=3 path of `tobj_tess_polygon_core_f/d`.

`tobj_tess_work` field 0 (byte offset 0, 8 bytes) holds `double *p2d`. -/

/-! ### Bit-pattern constants -/

def relNBits : Nat := 4337655138388951980 -- 1e-18 (`TOBJ_TESS_REL_N`)
def relBits  : Nat := 4472406533629990549 -- 1e-9  (`TOBJ_TESS_REL`)
def zeroF64  : Nat := 0
def oneF64   : Nat := 4607182418800017408 -- 1.0

/-! ### Float expression evaluation helpers -/

theorem evalBin_f64_mul_t (a b : Nat) :
    evalBin .mul (some ⟨64, false⟩) (.f64 a) (.f64 b) = .ok (.f64 (F64.mulBits a b)) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

theorem evalBin_f64_add_t (a b : Nat) :
    evalBin .add (some ⟨64, false⟩) (.f64 a) (.f64 b) = .ok (.f64 (F64.addBits a b)) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

theorem evalBin_f64_sub_t (a b : Nat) :
    evalBin .sub (some ⟨64, false⟩) (.f64 a) (.f64 b) = .ok (.f64 (F64.subBits a b)) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

theorem evalBin_f64_gt_none (a b : Nat) :
    evalBin .gt none (.f64 a) (.f64 b) =
      .ok (boolVal (!f64IsNaN a && !f64IsNaN b && decide (f64Key a > f64Key b))) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

/-! ### n=3 degeneracy (`tobj_tess_polygon_core`) -/

/-- `ar <= scale*scale*TOBJ_TESS_REL` with `ar = |orient2d(p0,p1,p2)|`. -/
def triDegenerate (ar scale : Nat) : Bool :=
  !f64IsNaN ar && !f64IsNaN (F64.mulBits (F64.mulBits scale scale) relBits) &&
    decide (f64Key ar ≤ f64Key (F64.mulBits (F64.mulBits scale scale) relBits))

theorem evalCast_i32_to_u32 (n : Nat) (h : n < 4294967296) :
    evalCast ⟨32, false⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, false⟩ n) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]; omega

theorem triDegenerate_eval (ar scale : Nat) :
    evalBin .le none (.f64 ar)
      (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)) =
    .ok (boolVal (triDegenerate ar scale)) := by
  simp [evalBin, isPtr, evalBinInt, binF64, triDegenerate, relBits]
  rfl

/-- n=3 status assignment in `tobj_tess_polygon_core_f/d`:
    `status = (tobj_tess_status)(ar <= scale*scale*TOBJ_TESS_REL ? 1 : 0)`.
    Local 14 = `ar`, local 15 = `scale`, local 12 = `status`. -/
theorem n3_degeneracy_status_exs (s : State) (ar scale : Nat)
    (l14 : s.locals 14 = some (.f64 ar)) (l15 : s.locals 15 = some (.f64 scale)) :
    ExS Gen.prog s
      (.set 12 (.cast ⟨32, false⟩
        (.cond (.bin .le none (.var 14)
          (.bin .mul (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15))
            (.const (.f64 4472406533629990549))))
          (.const (.int ⟨32, true⟩ 1))
          (.const (.int ⟨32, true⟩ 0)))))
      .normal
      { s with locals := s.locals.upd 12 (.int ⟨32, false⟩ (if triDegenerate ar scale then 1 else 0)) } := by
  have hv14 : EvE Gen.prog s (.var 14) (.f64 ar) := EvE.var l14
  have hv15 : EvE Gen.prog s (.var 15) (.f64 scale) := EvE.var l15
  have hrel : EvE Gen.prog s (.const (.f64 4472406533629990549)) (.f64 relBits) := EvE.const _
  have hsq : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15))
      (.f64 (F64.mulBits scale scale)) :=
    EvE.bin hv15 hv15 (evalBin_f64_mul_t scale scale)
  have heps : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549)))
      (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)) :=
    EvE.bin hsq hrel (evalBin_f64_mul_t _ _)
  have hcmp : EvE Gen.prog s (.bin .le none (.var 14)
      (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
      (boolVal (triDegenerate ar scale)) :=
    EvE.bin hv14 heps (triDegenerate_eval ar scale)
  by_cases hd : triDegenerate ar scale = true
  · have hcond : EvE Gen.prog s (.cond (.bin .le none (.var 14)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, true⟩ 1) := by
      have hcmp' : EvE Gen.prog s (.bin .le none (.var 14)
          (.bin .mul (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
          (boolVal true) := by simpa [hd] using hcmp
      exact EvE.cond hcmp' (truthy_boolVal true) (EvE.const _)
    have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.cond (.bin .le none (.var 14)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (.int ⟨32, false⟩ 1) :=
      EvE.cast hcond (evalCast_i32_to_u32 1 (by decide))
    simpa [hd] using (ExS.set (s := s) (i := 12) hcast)
  · have hdf : triDegenerate ar scale = false := by simpa using hd
    have hcond : EvE Gen.prog s (.cond (.bin .le none (.var 14)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, true⟩ 0) := by
      have hcmp' : EvE Gen.prog s (.bin .le none (.var 14)
          (.bin .mul (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
          (boolVal false) := by simpa [hdf] using hcmp
      exact EvE.cond hcmp' (truthy_boolVal false) (EvE.const _)
    have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.cond (.bin .le none (.var 14)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15)) (.const (.f64 4472406533629990549))))
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (.int ⟨32, false⟩ 0) :=
      EvE.cast hcond (evalCast_i32_to_u32 0 (by decide))
    simpa [hdf] using (ExS.set (s := s) (i := 12) hcast)


/-! ### `orient2d` on contiguous array points (offset form) -/

theorem index_const0_at (s : State) (b : Nat) (blk : Block) (v off : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b off)) (hm : s.mem b = some blk)
    (hbnd : off ≤ blk.length) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ 0)) 8) (.ptr b off) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ 0 = 0 := by simp [IntTy.toInt]
  simp [ptrAdd, hm, h1, hbnd]

theorem index_const1_at (s : State) (b : Nat) (blk : Block) (v off : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b off)) (hm : s.mem b = some blk)
    (hbnd : off + 8 ≤ blk.length) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ 1)) 8) (.ptr b (off + 8)) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ 1 = 1 := by simp [IntTy.toInt]
  simp [ptrAdd, hm, h1]
  rw [if_pos (show 0 ≤ (off : Int) + 8 ∧ (off : Int) + 8 ≤ (blk.length : Int) by constructor <;> omega)]
  rfl

theorem load_f64_at_off (m : Mem) (b off : Nat) (blk : Block) (bits : Nat)
    (hm : m b = some blk) (hbits : bits < 2 ^ 64)
    (hbytes : (blk.drop off).take 8 = encodeLE 8 bits) :
    load m .f64 (.ptr b off) = .ok (.f64 bits) := by
  have hlen : (encodeLE 8 bits).length = 8 := encodeLE_length 8 bits
  have ho : off + 8 ≤ blk.length := by
    have h2 : (blk.drop off).length = blk.length - off := List.length_drop
    have h4 : 8 ≤ (blk.drop off).length := by
      have h5 : (List.take 8 (blk.drop off)).length = 8 := by rw [hbytes, hlen]
      have h6 : (List.take 8 (blk.drop off)).length ≤ (blk.drop off).length :=
        List.length_take_le' 8 (blk.drop off)
      omega
    omega
  have hrb : readBytes m b off 8 = .ok (encodeLE 8 bits) := by
    simp only [readBytes, hm]
    rw [if_pos ho, hbytes]
  have hsz : Ty.size .f64 = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt hbits]
  rfl

/-- `tobj_orient2d` on point pointers at arbitrary offsets in blocks. -/
theorem tobj_orient2d_refines_at (m : Mem) (ab bb cb : Nat) (oa ob oc : Nat)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (ablk bblk cblk : Block) (ro : Bool)
    (hmab : m ab = some ablk) (hmbb : m bb = some bblk) (hmcb : m cb = some cblk)
    (ha0b : (ablk.drop oa).take 8 = encodeLE 8 a0)
    (ha1b : (ablk.drop (oa + 8)).take 8 = encodeLE 8 a1)
    (hb0b : (bblk.drop ob).take 8 = encodeLE 8 b0)
    (hb1b : (bblk.drop (ob + 8)).take 8 = encodeLE 8 b1)
    (hc0b : (cblk.drop oc).take 8 = encodeLE 8 c0)
    (hc1b : (cblk.drop (oc + 8)).take 8 = encodeLE 8 c1)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧
      c0 < 2 ^ 64 ∧ c1 < 2 ^ 64) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_orient2d.params [.ptr ab oa, .ptr bb ob, .ptr cb oc], m, ro⟩
      Gen.tobj_orient2d.body (.ret (some (.f64 (orient2dGen a0 a1 b0 b1 c0 c1))))
      ⟨frameLocals Gen.tobj_orient2d.params [.ptr ab oa, .ptr bb ob, .ptr cb oc], m, ro⟩ := by
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := hbits
  let s0 : State := ⟨frameLocals Gen.tobj_orient2d.params [.ptr ab oa, .ptr bb ob, .ptr cb oc], m, ro⟩
  change ExS Gen.prog s0 Gen.tobj_orient2d.body
    (.ret (some (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)))) s0
  have l0 : s0.locals 0 = some (.ptr ab oa) := by
    simp [s0, frameLocals, Gen.tobj_orient2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr bb ob) := by
    simp [s0, frameLocals, Gen.tobj_orient2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr cb oc) := by
    simp [s0, frameLocals, Gen.tobj_orient2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hv0 : EvE Gen.prog s0 (.var 0) (.ptr ab oa) := EvE.var l0
  have hv1 : EvE Gen.prog s0 (.var 1) (.ptr bb ob) := EvE.var l1
  have hv2 : EvE Gen.prog s0 (.var 2) (.ptr cb oc) := EvE.var l2
  have hoa : oa ≤ ablk.length := by
    have hlen : (encodeLE 8 a0).length = 8 := encodeLE_length 8 a0
    have h2 : (ablk.drop oa).length = ablk.length - oa := List.length_drop
    have h4 : 8 ≤ (ablk.drop oa).length := by
      have h5 : (List.take 8 (ablk.drop oa)).length = 8 := by rw [ha0b, hlen]
      have h6 : (List.take 8 (ablk.drop oa)).length ≤ (ablk.drop oa).length :=
        List.length_take_le' 8 (ablk.drop oa)
      omega
    omega
  have hoa1 : oa + 8 ≤ ablk.length := by
    have hlen : (encodeLE 8 a1).length = 8 := encodeLE_length 8 a1
    have h2 : (ablk.drop (oa + 8)).length = ablk.length - (oa + 8) := List.length_drop
    have h4 : 8 ≤ (ablk.drop (oa + 8)).length := by
      have h5 : (List.take 8 (ablk.drop (oa + 8))).length = 8 := by rw [ha1b, hlen]
      have h6 : (List.take 8 (ablk.drop (oa + 8))).length ≤ (ablk.drop (oa + 8)).length :=
        List.length_take_le' 8 (ablk.drop (oa + 8))
      omega
    omega
  have hob : ob ≤ bblk.length := by
    have hlen : (encodeLE 8 b0).length = 8 := encodeLE_length 8 b0
    have h2 : (bblk.drop ob).length = bblk.length - ob := List.length_drop
    have h4 : 8 ≤ (bblk.drop ob).length := by
      have h5 : (List.take 8 (bblk.drop ob)).length = 8 := by rw [hb0b, hlen]
      have h6 : (List.take 8 (bblk.drop ob)).length ≤ (bblk.drop ob).length :=
        List.length_take_le' 8 (bblk.drop ob)
      omega
    omega
  have hob1 : ob + 8 ≤ bblk.length := by
    have hlen : (encodeLE 8 b1).length = 8 := encodeLE_length 8 b1
    have h2 : (bblk.drop (ob + 8)).length = bblk.length - (ob + 8) := List.length_drop
    have h4 : 8 ≤ (bblk.drop (ob + 8)).length := by
      have h5 : (List.take 8 (bblk.drop (ob + 8))).length = 8 := by rw [hb1b, hlen]
      have h6 : (List.take 8 (bblk.drop (ob + 8))).length ≤ (bblk.drop (ob + 8)).length :=
        List.length_take_le' 8 (bblk.drop (ob + 8))
      omega
    omega
  have hoc : oc ≤ cblk.length := by
    have hlen : (encodeLE 8 c0).length = 8 := encodeLE_length 8 c0
    have h2 : (cblk.drop oc).length = cblk.length - oc := List.length_drop
    have h4 : 8 ≤ (cblk.drop oc).length := by
      have h5 : (List.take 8 (cblk.drop oc)).length = 8 := by rw [hc0b, hlen]
      have h6 : (List.take 8 (cblk.drop oc)).length ≤ (cblk.drop oc).length :=
        List.length_take_le' 8 (cblk.drop oc)
      omega
    omega
  have hoc1 : oc + 8 ≤ cblk.length := by
    have hlen : (encodeLE 8 c1).length = 8 := encodeLE_length 8 c1
    have h2 : (cblk.drop (oc + 8)).length = cblk.length - (oc + 8) := List.length_drop
    have h4 : 8 ≤ (cblk.drop (oc + 8)).length := by
      have h5 : (List.take 8 (cblk.drop (oc + 8))).length = 8 := by rw [hc1b, hlen]
      have h6 : (List.take 8 (cblk.drop (oc + 8))).length ≤ (cblk.drop (oc + 8)).length :=
        List.length_take_le' 8 (cblk.drop (oc + 8))
      omega
    omega
  have la0 : EvE Gen.prog s0 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))
      (.f64 a0) :=
    EvE.load (index_const0_at s0 ab ablk 0 oa hv0 hmab hoa)
      (load_f64_at_off m ab oa ablk a0 hmab ha0 ha0b)
  have la1 : EvE Gen.prog s0 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))
      (.f64 a1) :=
    EvE.load (index_const1_at s0 ab ablk 0 oa hv0 hmab hoa1)
      (load_f64_at_off m ab (oa + 8) ablk a1 hmab ha1 ha1b)
  have lb0 : EvE Gen.prog s0 (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
      (.f64 b0) :=
    EvE.load (index_const0_at s0 bb bblk 1 ob hv1 hmbb hob)
      (load_f64_at_off m bb ob bblk b0 hmbb hb0 hb0b)
  have lb1 : EvE Gen.prog s0 (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
      (.f64 b1) :=
    EvE.load (index_const1_at s0 bb bblk 1 ob hv1 hmbb hob1)
      (load_f64_at_off m bb (ob + 8) bblk b1 hmbb hb1 hb1b)
  have lc0 : EvE Gen.prog s0 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
      (.f64 c0) :=
    EvE.load (index_const0_at s0 cb cblk 2 oc hv2 hmcb hoc)
      (load_f64_at_off m cb oc cblk c0 hmcb hc0 hc0b)
  have lc1 : EvE Gen.prog s0 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
      (.f64 c1) :=
    EvE.load (index_const1_at s0 cb cblk 2 oc hv2 hmcb hoc1)
      (load_f64_at_off m cb (oc + 8) cblk c1 hmcb hc1 hc1b)
  have hsub1 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
      (.f64 (F64.subBits b0 a0)) := EvE.bin lb0 la0 (evalBin_f64_sub b0 a0)
  have hsub2 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
      (.f64 (F64.subBits c1 a1)) := EvE.bin lc1 la1 (evalBin_f64_sub c1 a1)
  have hsub3 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
      (.f64 (F64.subBits b1 a1)) := EvE.bin lb1 la1 (evalBin_f64_sub b1 a1)
  have hsub4 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
      (.f64 (F64.subBits c0 a0)) := EvE.bin lc0 la0 (evalBin_f64_sub c0 a0)
  have hmul1 : EvE Gen.prog s0 (.bin .mul (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))))
      (.f64 (F64.mulBits (F64.subBits b0 a0) (F64.subBits c1 a1))) :=
    EvE.bin hsub1 hsub2 (evalBin_f64_mul (F64.subBits b0 a0) (F64.subBits c1 a1))
  have hmul2 : EvE Gen.prog s0 (.bin .mul (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))))
      (.f64 (F64.mulBits (F64.subBits b1 a1) (F64.subBits c0 a0))) :=
    EvE.bin hsub3 hsub4 (evalBin_f64_mul (F64.subBits b1 a1) (F64.subBits c0 a0))
  have hneg : EvE Gen.prog s0 (.un .neg ⟨64, false⟩
      (.bin .mul (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
          (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
        (.bin .sub (some ⟨64, false⟩)
          (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
          (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))))
      (.f64 (F64.negBits (F64.mulBits (F64.subBits b1 a1) (F64.subBits c0 a0)))) :=
    EvE.un hmul2 (evalUn_f64_neg _)
  have hfinal : EvE Gen.prog s0 (.bin .add (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩)
        (.bin .sub (some ⟨64, false⟩)
          (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
          (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
        (.bin .sub (some ⟨64, false⟩)
          (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
          (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))))
      (.un .neg ⟨64, false⟩
        (.bin .mul (some ⟨64, false⟩)
          (.bin .sub (some ⟨64, false⟩)
            (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
            (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
          (.bin .sub (some ⟨64, false⟩)
            (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
            (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))))))
      (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)) :=
    EvE.bin hmul1 hneg (evalBin_f64_add _ _)
  have hbody : Gen.tobj_orient2d.body =
      .ret (some (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩)
          (.bin .sub (some ⟨64, false⟩)
            (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
            (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
          (.bin .sub (some ⟨64, false⟩)
            (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
            (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))))
        (.un .neg ⟨64, false⟩
          (.bin .mul (some ⟨64, false⟩)
            (.bin .sub (some ⟨64, false⟩)
              (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
              (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
            (.bin .sub (some ⟨64, false⟩)
              (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
              (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))))))) := rfl
  rw [hbody]
  exact ExS.ret hfinal

/-! ### Call-expression helpers for n=3 core composition -/

/-- `tobj_orient2d` as an expression call on offset pointer arguments. -/
theorem orient2d_call_at (s : State) (ab bb cb : Nat) (oa ob oc : Nat)
    (a0 a1 b0 b1 c0 c1 : Nat)
    (ablk bblk cblk : Block)
    (e1 e2 e3 : Expr)
    (he1 : EvE Gen.prog s e1 (.ptr ab oa)) (he2 : EvE Gen.prog s e2 (.ptr bb ob))
    (he3 : EvE Gen.prog s e3 (.ptr cb oc))
    (hmab : s.mem ab = some ablk) (hmbb : s.mem bb = some bblk) (hmcb : s.mem cb = some cblk)
    (ha0b : (ablk.drop oa).take 8 = encodeLE 8 a0)
    (ha1b : (ablk.drop (oa + 8)).take 8 = encodeLE 8 a1)
    (hb0b : (bblk.drop ob).take 8 = encodeLE 8 b0)
    (hb1b : (bblk.drop (ob + 8)).take 8 = encodeLE 8 b1)
    (hc0b : (cblk.drop oc).take 8 = encodeLE 8 c0)
    (hc1b : (cblk.drop (oc + 8)).take 8 = encodeLE 8 c1)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧
      c0 < 2 ^ 64 ∧ c1 < 2 ^ 64) :
    EvE Gen.prog s (.call Gen.fid_tobj_orient2d [e1, e2, e3])
      (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)) :=
  EvE.call (EvArgs.cons he1 (EvArgs.cons he2 (EvArgs.cons he3 EvArgs.nil)))
    rfl rfl
    (tobj_orient2d_refines_at s.mem ab bb cb oa ob oc a0 a1 b0 b1 c0 c1 ablk bblk cblk true
      hmab hmbb hmcb ha0b ha1b hb0b hb1b hc0b hc1b hbits)

/-- `tobj_dabs` as an expression call on an f64 argument. -/
theorem dabs_call_f64 (s : State) (e : Expr) (v : Nat)
    (he : EvE Gen.prog s e (.f64 v)) :
    EvE Gen.prog s (.call Gen.fid_tobj_dabs [e]) (.f64 (dabsBits v)) :=
  EvE.call (EvArgs.cons he EvArgs.nil) rfl rfl (tobj_dabs_refines s.mem v true)

/-- n=3 triangle area magnitude `ar = |orient2d(p0,p1,p2)|` as an expression call. -/
theorem n3_ar_call_at (s : State) (pb : Nat) (off0 off1 off2 : Nat)
    (p0x p0y p1x p1y p2x p2y : Nat)
    (pblk : Block)
    (e0 e1 e2 : Expr)
    (he0 : EvE Gen.prog s e0 (.ptr pb off0)) (he1 : EvE Gen.prog s e1 (.ptr pb off1))
    (he2 : EvE Gen.prog s e2 (.ptr pb off2))
    (hm : s.mem pb = some pblk)
    (hp0x : (pblk.drop off0).take 8 = encodeLE 8 p0x)
    (hp0y : (pblk.drop (off0 + 8)).take 8 = encodeLE 8 p0y)
    (hp1x : (pblk.drop off1).take 8 = encodeLE 8 p1x)
    (hp1y : (pblk.drop (off1 + 8)).take 8 = encodeLE 8 p1y)
    (hp2x : (pblk.drop off2).take 8 = encodeLE 8 p2x)
    (hp2y : (pblk.drop (off2 + 8)).take 8 = encodeLE 8 p2y)
    (hbits : p0x < 2 ^ 64 ∧ p0y < 2 ^ 64 ∧ p1x < 2 ^ 64 ∧ p1y < 2 ^ 64 ∧
      p2x < 2 ^ 64 ∧ p2y < 2 ^ 64) :
    EvE Gen.prog s (.call Gen.fid_tobj_dabs [.call Gen.fid_tobj_orient2d [e0, e1, e2]])
      (.f64 (dabsBits (orient2dGen p0x p0y p1x p1y p2x p2y))) :=
  dabs_call_f64 s _ _
    (orient2d_call_at s pb pb pb off0 off1 off2 p0x p0y p1x p1y p2x p2y pblk pblk pblk
      e0 e1 e2 he0 he1 he2 hm hm hm hp0x hp0y hp1x hp1y hp2x hp2y hbits)

/-- `isFiniteBits` agrees with the loader's finiteness condition for finite,
    non-huge bit patterns (no NaN, no inf, magnitude < 1e308). -/
theorem limit1e308_finite : f64IsNaN limit1e308 = false := by decide

theorem isFiniteBits_true_of_finite (a : Nat) (hnan : f64IsNaN a = false)
    (hdabsNan : f64IsNaN (dabsBits a) = false)
    (hlt : f64Key (dabsBits a) < f64Key limit1e308) :
    isFiniteBits a = true := by
  simp [isFiniteBits, hnan, hdabsNan, limit1e308_finite, hlt]

/-! ### Generic f64 max-step helper (arbitrary locals) -/

theorem maxStep_untouched (s : State) (vmax vx : Nat) (mx m : Nat)
    (hmx : f64IsNaN mx = false) (hm : f64IsNaN m = false)
    (lm : s.locals vmax = some (.f64 m)) (lx : s.locals vx = some (.f64 mx)) :
    ∃ s1, ExS Gen.prog s
      (.ite (.bin .gt none (.var vx) (.var vmax)) (.set vmax (.var vx)) .skip) .normal s1 ∧
      s1.locals vmax = some (.f64 (f64Max m mx)) ∧
      (∀ j, j ≠ vmax → s1.locals j = s.locals j) ∧ s1.mem = s.mem ∧ s1.ro = s.ro := by
  by_cases h : (!f64IsNaN mx && !f64IsNaN m && decide (f64Key mx > f64Key m)) = true
  · have hg : EvE Gen.prog s (.bin .gt none (.var vx) (.var vmax)) (boolVal true) := by
      have := EvE.bin (p := Gen.prog) (EvE.var lx) (EvE.var lm) (evalBin_f64_gt mx m)
      rwa [h] at this
    refine ⟨{ s with locals := s.locals.upd vmax (.f64 mx) },
      ExS.ite (p := Gen.prog) hg (bc := true) (truthy_boolVal true)
        (ExS.set (p := Gen.prog) (EvE.var lx)), ?_, ?_, rfl, rfl⟩
    · rw [show f64Max m mx = mx from by rw [f64Max_guard mx m hmx hm, h]; rfl]
      simp [Locals.upd]
    · intro j hj
      show (if j = vmax then some (Val.f64 mx) else s.locals j) = s.locals j
      rw [if_neg hj]
  · have hf : (!f64IsNaN mx && !f64IsNaN m && decide (f64Key mx > f64Key m)) = false := by
      simpa using h
    have hg : EvE Gen.prog s (.bin .gt none (.var vx) (.var vmax)) (boolVal false) := by
      have := EvE.bin (p := Gen.prog) (EvE.var lx) (EvE.var lm) (evalBin_f64_gt mx m)
      rwa [hf] at this
    refine ⟨s, ExS.ite (p := Gen.prog) hg (bc := false) (truthy_boolVal false)
      (ExS.skip (p := Gen.prog)), ?_, fun _ _ => rfl, rfl, rfl⟩
    rw [show f64Max m mx = m from by rw [f64Max_guard mx m hmx hm, hf]; rfl]
    exact lm

/-! ### `tobj_tess_project_f/d` loop 0: `coordmax = max |pts[i]|` -/

/-- Pure fold for loop 0: running max of `dabs` over `pts[0..k-1]`. -/
def coordMaxFold (g : Nat → Nat) (m0 : Nat) (k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => f64Max acc (dabsBits (g i))) m0

theorem coordMaxFold_zero (g : Nat → Nat) (m0 : Nat) : coordMaxFold g m0 0 = m0 := rfl

theorem coordMaxFold_succ (g : Nat → Nat) (m0 k : Nat) :
    coordMaxFold g m0 (k + 1) = f64Max (coordMaxFold g m0 k) (dabsBits (g k)) := by
  simp [coordMaxFold, List.range_succ, List.foldl_append]

theorem coordMaxFold_finite (g : Nat → Nat) (m0 n : Nat)
    (hm : f64IsNaN m0 = false) (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false) :
    f64IsNaN (coordMaxFold g m0 n) = false := by
  induction n generalizing m0 with
  | zero => simpa [coordMaxFold] using hm
  | succ k ih =>
    rw [coordMaxFold_succ]
    exact f64Max_finite _ _ (ih m0 hm) (hg k)

theorem index_f64_u32 (s : State) (pb : Nat) (pblk : Block) (baseVar idxVar : Nat)
    (i : Nat)
    (hb : EvE Gen.prog s (.var baseVar) (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hi : EvE Gen.prog s (.var idxVar) (.int ⟨32, false⟩ i))
    (hbound : i * 8 ≤ pblk.length) :
    EvE Gen.prog s (.index (.var baseVar) (.var idxVar) 8) (.ptr pb (i * 8)) := by
  apply EvE.index hb hi
  have hs : IntTy.signed ⟨32, false⟩ = false := rfl
  simp [hs, ptrAddN, hm, hbound]

/-- Loop 0 body (`tobj_tess_project_d`, elem 8): `a = dabs(pts[i]); if (a > coordmax) coordmax = a`.
    Locals: 0=pts, 8=coordmax, 9=i, 10=a. -/
def projLoop0BodyD : Stmt :=
  .seq (.set 10 (.call Gen.fid_tobj_dabs [(.load .f64 (.index (.var 0) (.var 9) 8))]))
    (.ite (.bin .gt none (.var 10) (.var 8)) (.set 8 (.var 10)) .skip)

theorem projLoop0D_ast : Gen.tobj_tess_project_d_loop0 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 9)
      (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
      projLoop0BodyD .brk)
    (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1))))) := rfl

/-- One iteration body of project loop 0 (double input, elem 8). -/
theorem projLoop0BodyD_exs (s : State) (pb : Nat) (pblk : Block) (i cm : Nat) (gi : Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (l8 : s.locals 8 = some (.f64 cm)) (l9 : s.locals 9 = some (.int ⟨32, false⟩ i))
    (hload : load s.mem .f64 (.ptr pb (i * 8)) = .ok (.f64 gi))
    (hcm : f64IsNaN cm = false) (hgi : f64IsNaN (dabsBits gi) = false)
    (hro : s.ro = false) (hbound : i * 8 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s projLoop0BodyD .normal s' ∧
      s'.locals 8 = some (.f64 (f64Max cm (dabsBits gi))) ∧
      (∀ j, j ≠ 8 → j ≠ 10 → s'.locals j = s.locals j) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 9) 8) (.ptr pb (i * 8)) :=
    index_f64_u32 s pb pblk 0 9 i (EvE.var l0) hm (EvE.var l9) hbound
  have hdabs : EvE Gen.prog s (.call Gen.fid_tobj_dabs [(.load .f64 (.index (.var 0) (.var 9) 8))])
      (.f64 (dabsBits gi)) :=
    dabs_call_f64 s (.load .f64 (.index (.var 0) (.var 9) 8)) gi (EvE.load hidx hload)
  let sA : State := { s with locals := s.locals.upd 10 (.f64 (dabsBits gi)) }
  have hset10 : ExS Gen.prog s
      (.set 10 (.call Gen.fid_tobj_dabs [(.load .f64 (.index (.var 0) (.var 9) 8))])) .normal sA :=
    ExS.set hdabs
  have l8A : sA.locals 8 = some (.f64 cm) := by
    show (if (8 : Nat) = 10 then some (Val.f64 (dabsBits gi)) else s.locals 8) = _
    rw [if_neg (by omega)]; exact l8
  have l10A : sA.locals 10 = some (.f64 (dabsBits gi)) := by
    show (if (10 : Nat) = 10 then some (Val.f64 (dabsBits gi)) else s.locals 10) = _
    rw [if_pos rfl]
  obtain ⟨sB, hmax, l8B, hunt, hmemB, hroB⟩ :=
    maxStep_untouched sA 8 10 (dabsBits gi) cm hgi hcm l8A l10A
  refine ⟨sB, ?_, l8B, ?_, hmemB, hroB⟩
  · unfold projLoop0BodyD
    exact ExS.seq hset10 hmax
  · intro j hj8 hj10
    rw [hunt j hj8]
    show (if j = 10 then some (Val.f64 (dabsBits gi)) else s.locals j) = s.locals j
    rw [if_neg hj10]

/-! ### `tobj_tess_project_d` loop 0 refinement -/

theorem mul_u32_3_n (n : Nat) (h : 3 * n < 4294967296) :
    evalBin .mul (some ⟨32, false⟩) (.int ⟨32, false⟩ 3) (.int ⟨32, false⟩ n)
      = .ok (.int ⟨32, false⟩ (3 * n)) :=
  mul_u32 3 n h

/-- The loop-0 guard `i < 3*n`, evaluated. -/
theorem proj0GuardD (s : State) (n i : Nat) (hn3 : 3 * n < 4294967296)
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l9 : s.locals 9 = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 9)
      (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
      (boolVal (decide (i < 3 * n))) :=
  EvE.bin (EvE.var l9) (EvE.bin (EvE.const _) (EvE.var l1) (mul_u32 3 n hn3))
    (lt_u32 i (3 * n))

/-- Loop-0 increment `i = (u32)((u32)i + 1)`. -/
theorem proj0StepD_exs (s : State) (i : Nat) (hi : i + 1 < 4294967296)
    (l9 : s.locals 9 = some (.int ⟨32, false⟩ i)) :
    ∃ s2, ExS Gen.prog s
      (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1))))) .normal s2 ∧
      s2.locals 9 = some (.int ⟨32, false⟩ (i + 1)) ∧
      (∀ k, k ≠ 9 → s2.locals k = s.locals k) ∧ s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 9)) (.int ⟨32, false⟩ i) :=
    EvE.cast (EvE.var l9) (cast_u32 i (by omega))
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.bin hc (EvE.const _) (add_u32 i 1 hi)
  have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.cast hadd (cast_u32 (i + 1) hi)
  refine ⟨{ s with locals := s.locals.upd 9 (.int ⟨32, false⟩ (i + 1)) },
    ExS.set hcast, ?_, ?_, rfl, rfl⟩
  · show (if (9 : Nat) = 9 then some (Val.int (IntTy.mk 32 false) (i + 1))
      else s.locals 9) = some (Val.int (IntTy.mk 32 false) (i + 1))
    rw [if_pos rfl]
  · intro k hk
    show (if k = 9 then some (Val.int (IntTy.mk 32 false) (i + 1)) else s.locals k)
      = s.locals k
    rw [if_neg hk]

/-- Loop-0 invariant: `j` iterations remain out of `3n`. -/
def Proj0Inv (m : Mem) (pb : Nat) (g : Nat → Nat) (n : Nat) (cx cy cz : Nat)
    (s0 : State) (j : Nat) (s : State) : Prop :=
  j ≤ 3 * n ∧ s.locals 0 = some (.ptr pb 0) ∧ s.mem = m ∧
  s.locals 1 = some (.int ⟨32, false⟩ n) ∧
  s.locals 5 = some (.f64 cx) ∧ s.locals 6 = some (.f64 cy) ∧
  s.locals 7 = some (.f64 cz) ∧
  s.locals 9 = some (.int ⟨32, false⟩ (3 * n - j)) ∧
  s.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n - j))) ∧ s.ro = false ∧
  (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → s.locals t = s0.locals t)

/-- **`tobj_tess_project_d` loop 0 refines the `coordmax` fold.** -/
theorem proj0_loopD (g : Nat → Nat) (m : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (cx cy cz : Nat)
    (hn3 : 3 * n < 4294967296)
    (hm : m pb = some pblk) (hlen : 24 * n ≤ pblk.length)
    (hload : ∀ i, i < 3 * n → load m .f64 (.ptr pb (i * 8)) = .ok (.f64 (g i)))
    (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h5 : s.locals 5 = some (.f64 cx)) (h6 : s.locals 6 = some (.f64 cy))
    (h7 : s.locals 7 = some (.f64 cz))
    (h9 : s.locals 9 = some (.int ⟨32, false⟩ 0))
    (h8 : s.locals 8 = some (.f64 0))
    (hmem : s.mem = m) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_project_d_loop0 .normal sf ∧
      sf.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      sf.locals 5 = some (.f64 cx) ∧ sf.locals 6 = some (.f64 cy) ∧
      sf.locals 7 = some (.f64 cz) ∧ sf.mem = m ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → sf.locals t = s.locals t) ∧
      sf.ro = false := by
  let P : Nat → State → Prop := fun j st => Proj0Inv m pb g n cx cy cz s j st
  have hfold0 : coordMaxFold g 0 (3 * n - 3 * n) = 0 := by
    have : 3 * n - 3 * n = 0 := by omega
    rw [this, coordMaxFold_zero]
  have hinv0 : P (3 * n) s := by
    refine ⟨by omega, h0, hmem, h1, h5, h6, h7, ?_, ?_, hro, ?_⟩
    · rw [show 3 * n - 3 * n = 0 from by omega]; exact h9
    · rw [hfold0]; exact h8
    · intro t _ _ _; rfl
  have hstep : ∀ j st, P (j + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        projLoop0BodyD .brk) .normal sA ∧
      ExS Gen.prog sA
        (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1))))) .normal sB ∧
      P j sB := by
    intro j st hs
    obtain ⟨hjle, l0s, hms, l1s, l5s, l6s, l7s, l9s, l8s, hros, frs⟩ := hs
    have hlt : 3 * n - (j + 1) < 3 * n := by omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        (boolVal true) := by
      have h := proj0GuardD st n (3 * n - (j + 1)) hn3 l1s l9s
      rw [decide_eq_true_eq.mpr hlt] at h
      exact h
    have hi : 3 * n - (j + 1) < 3 * n := hlt
    have hbound : (3 * n - (j + 1)) * 8 ≤ pblk.length := by omega
    have hld : load st.mem .f64 (.ptr pb ((3 * n - (j + 1)) * 8))
        = .ok (.f64 (g (3 * n - (j + 1)))) := by rw [hms]; exact hload _ hi
    have hstm : st.mem pb = some pblk := by rw [hms]; exact hm
    obtain ⟨sA, hbody, l8A, huntA, hmA, hroA⟩ :=
      projLoop0BodyD_exs st pb pblk (3 * n - (j + 1))
        (coordMaxFold g 0 (3 * n - (j + 1))) (g (3 * n - (j + 1)))
        l0s hstm l8s l9s hld
        (coordMaxFold_finite g 0 (3 * n - (j + 1)) rfl hg) (hg _) hros hbound
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        projLoop0BodyD .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    have l9A : sA.locals 9 = some (.int ⟨32, false⟩ (3 * n - (j + 1))) := by
      rw [huntA 9 (by omega) (by omega)]; exact l9s
    obtain ⟨sB, hinc, l9B, huntB, hmB, hroB⟩ :=
      proj0StepD_exs sA (3 * n - (j + 1)) (by omega) l9A
    refine ⟨sA, sB, hif, hinc, ?_⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; rw [huntA 0 (by omega) (by omega)]; exact l0s
    · rw [hmB, hmA]; exact hms
    · rw [huntB 1 (by omega)]; rw [huntA 1 (by omega) (by omega)]; exact l1s
    · rw [huntB 5 (by omega)]; rw [huntA 5 (by omega) (by omega)]; exact l5s
    · rw [huntB 6 (by omega)]; rw [huntA 6 (by omega) (by omega)]; exact l6s
    · rw [huntB 7 (by omega)]; rw [huntA 7 (by omega) (by omega)]; exact l7s
    · simpa [show 3 * n - (j + 1) + 1 = 3 * n - j from by omega] using l9B
    · rw [huntB 8 (by omega), l8A]
      congr 1
      rw [show 3 * n - j = 3 * n - (j + 1) + 1 from by omega, coordMaxFold_succ]
    · rw [hroB, hroA]; exact hros
    · intro t h8 h9 h10
      rw [huntB t (by omega), huntA t (by omega) (by omega)]
      exact frs t h8 h9 h10
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 9) (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        projLoop0BodyD .brk) .brk s1 ∧
      s1.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      s1.locals 5 = some (.f64 cx) ∧ s1.locals 6 = some (.f64 cy) ∧
      s1.locals 7 = some (.f64 cz) ∧ s1.mem = m ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → s1.locals t = s.locals t) ∧
      s1.ro = false := by
    intro st hs
    obtain ⟨hjle, l0s, hms, l1s, l5s, l6s, l7s, l9s, l8s, hros, frs⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        (boolVal false) := by
      have h := proj0GuardD st n (3 * n - 0) hn3 l1s (by rwa [show 3 * n - 0 = 3 * n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, l5s, l6s, l7s, by rw [hms], frs, hros⟩
    rw [show 3 * n - 0 = 3 * n from by omega] at l8s; exact l8s
  have hloop := ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun st => st.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      st.locals 5 = some (.f64 cx) ∧ st.locals 6 = some (.f64 cy) ∧
      st.locals 7 = some (.f64 cz) ∧ st.mem = m ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → st.locals t = s.locals t) ∧
      st.ro = false)
    (n := 3 * n) (s := s) hinv0 hstep hexit
  rw [projLoop0D_ast]
  exact hloop

/-! ### `tobj_tess_project_f` loop 0 (single-precision input, 4-byte stride) -/

/-- `pts[i]` subscript with element size `4` (`_f` variant). -/
theorem index_f64_u32_4 (s : State) (pb : Nat) (pblk : Block) (baseVar idxVar : Nat)
    (i : Nat)
    (hb : EvE Gen.prog s (.var baseVar) (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hi : EvE Gen.prog s (.var idxVar) (.int ⟨32, false⟩ i))
    (hbound : i * 4 ≤ pblk.length) :
    EvE Gen.prog s (.index (.var baseVar) (.var idxVar) 4) (.ptr pb (i * 4)) := by
  apply EvE.index hb hi
  have hs : IntTy.signed ⟨32, false⟩ = false := rfl
  simp [hs, ptrAddN, hm, hbound]

/-- Loop 0 body of `tobj_tess_project_f` (4-byte stride, `_f` variant). -/
def projLoop0BodyF : Stmt :=
  .seq (.set 10 (.call Gen.fid_tobj_dabs [(.load .f32 (.index (.var 0) (.var 9) 4))]))
    (.ite (.bin .gt none (.var 10) (.var 8)) (.set 8 (.var 10)) .skip)

theorem projLoop0F_ast : Gen.tobj_tess_project_f_loop0 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 9)
      (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
      projLoop0BodyF .brk)
    (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1))))) := rfl

theorem projLoop0BodyF_exs (s : State) (pb : Nat) (pblk : Block) (i cm : Nat) (gi : Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (l8 : s.locals 8 = some (.f64 cm)) (l9 : s.locals 9 = some (.int ⟨32, false⟩ i))
    (hload : load s.mem .f32 (.ptr pb (i * 4)) = .ok (.f64 gi))
    (hcm : f64IsNaN cm = false) (hgi : f64IsNaN (dabsBits gi) = false)
    (hro : s.ro = false) (hbound : i * 4 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s projLoop0BodyF .normal s' ∧
      s'.locals 8 = some (.f64 (f64Max cm (dabsBits gi))) ∧
      (∀ j, j ≠ 8 → j ≠ 10 → s'.locals j = s.locals j) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hidx : EvE Gen.prog s (.index (.var 0) (.var 9) 4) (.ptr pb (i * 4)) :=
    index_f64_u32_4 s pb pblk 0 9 i (EvE.var l0) hm (EvE.var l9) hbound
  have hdabs : EvE Gen.prog s (.call Gen.fid_tobj_dabs [(.load .f32 (.index (.var 0) (.var 9) 4))])
      (.f64 (dabsBits gi)) :=
    dabs_call_f64 s (.load .f32 (.index (.var 0) (.var 9) 4)) gi (EvE.load hidx hload)
  let sA : State := { s with locals := s.locals.upd 10 (.f64 (dabsBits gi)) }
  have hset10 : ExS Gen.prog s
      (.set 10 (.call Gen.fid_tobj_dabs [(.load .f32 (.index (.var 0) (.var 9) 4))])) .normal sA :=
    ExS.set hdabs
  have l8A : sA.locals 8 = some (.f64 cm) := by
    show (if (8 : Nat) = 10 then some (Val.f64 (dabsBits gi)) else s.locals 8) = _
    rw [if_neg (by omega)]; exact l8
  have l10A : sA.locals 10 = some (.f64 (dabsBits gi)) := by
    show (if (10 : Nat) = 10 then some (Val.f64 (dabsBits gi)) else s.locals 10) = _
    rw [if_pos rfl]
  obtain ⟨sB, hmax, l8B, hunt, hmemB, hroB⟩ :=
    maxStep_untouched sA 8 10 (dabsBits gi) cm hgi hcm l8A l10A
  refine ⟨sB, ?_, l8B, ?_, hmemB, hroB⟩
  · unfold projLoop0BodyF
    exact ExS.seq hset10 hmax
  · intro j hj8 hj10
    rw [hunt j hj8]
    show (if j = 10 then some (Val.f64 (dabsBits gi)) else s.locals j) = s.locals j
    rw [if_neg hj10]

/-- **`tobj_tess_project_f` loop 0 refines the `coordmax` fold.** -/
theorem proj0_loopF (g : Nat → Nat) (m : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (cx cy cz : Nat)
    (hn3 : 3 * n < 4294967296)
    (hm : m pb = some pblk) (hlen : 12 * n ≤ pblk.length)
    (hload : ∀ i, i < 3 * n → load m .f32 (.ptr pb (i * 4)) = .ok (.f64 (g i)))
    (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h5 : s.locals 5 = some (.f64 cx)) (h6 : s.locals 6 = some (.f64 cy))
    (h7 : s.locals 7 = some (.f64 cz))
    (h9 : s.locals 9 = some (.int ⟨32, false⟩ 0))
    (h8 : s.locals 8 = some (.f64 0))
    (hmem : s.mem = m) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_project_f_loop0 .normal sf ∧
      sf.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      sf.locals 5 = some (.f64 cx) ∧ sf.locals 6 = some (.f64 cy) ∧
      sf.locals 7 = some (.f64 cz) ∧ sf.mem = m ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → sf.locals t = s.locals t) ∧
      sf.ro = false := by
  let P : Nat → State → Prop := fun j st => Proj0Inv m pb g n cx cy cz s j st
  have hfold0 : coordMaxFold g 0 (3 * n - 3 * n) = 0 := by
    have : 3 * n - 3 * n = 0 := by omega
    rw [this, coordMaxFold_zero]
  have hinv0 : P (3 * n) s := by
    refine ⟨by omega, h0, hmem, h1, h5, h6, h7, ?_, ?_, hro, ?_⟩
    · rw [show 3 * n - 3 * n = 0 from by omega]; exact h9
    · rw [hfold0]; exact h8
    · intro t _ _ _; rfl
  have hstep : ∀ j st, P (j + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        projLoop0BodyF .brk) .normal sA ∧
      ExS Gen.prog sA
        (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 9)) (.const (.int ⟨32, false⟩ 1))))) .normal sB ∧
      P j sB := by
    intro j st hs
    obtain ⟨hjle, l0s, hms, l1s, l5s, l6s, l7s, l9s, l8s, hros, frs⟩ := hs
    have hlt : 3 * n - (j + 1) < 3 * n := by omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        (boolVal true) := by
      have h := proj0GuardD st n (3 * n - (j + 1)) hn3 l1s l9s
      rw [decide_eq_true_eq.mpr hlt] at h
      exact h
    have hi : 3 * n - (j + 1) < 3 * n := hlt
    have hbound : (3 * n - (j + 1)) * 4 ≤ pblk.length := by omega
    have hld : load st.mem .f32 (.ptr pb ((3 * n - (j + 1)) * 4))
        = .ok (.f64 (g (3 * n - (j + 1)))) := by rw [hms]; exact hload _ hi
    have hstm : st.mem pb = some pblk := by rw [hms]; exact hm
    obtain ⟨sA, hbody, l8A, huntA, hmA, hroA⟩ :=
      projLoop0BodyF_exs st pb pblk (3 * n - (j + 1))
        (coordMaxFold g 0 (3 * n - (j + 1))) (g (3 * n - (j + 1)))
        l0s hstm l8s l9s hld
        (coordMaxFold_finite g 0 (3 * n - (j + 1)) rfl hg) (hg _) hros hbound
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        projLoop0BodyF .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    have l9A : sA.locals 9 = some (.int ⟨32, false⟩ (3 * n - (j + 1))) := by
      rw [huntA 9 (by omega) (by omega)]; exact l9s
    obtain ⟨sB, hinc, l9B, huntB, hmB, hroB⟩ :=
      proj0StepD_exs sA (3 * n - (j + 1)) (by omega) l9A
    refine ⟨sA, sB, hif, hinc, ?_⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; rw [huntA 0 (by omega) (by omega)]; exact l0s
    · rw [hmB, hmA]; exact hms
    · rw [huntB 1 (by omega)]; rw [huntA 1 (by omega) (by omega)]; exact l1s
    · rw [huntB 5 (by omega)]; rw [huntA 5 (by omega) (by omega)]; exact l5s
    · rw [huntB 6 (by omega)]; rw [huntA 6 (by omega) (by omega)]; exact l6s
    · rw [huntB 7 (by omega)]; rw [huntA 7 (by omega) (by omega)]; exact l7s
    · simpa [show 3 * n - (j + 1) + 1 = 3 * n - j from by omega] using l9B
    · rw [huntB 8 (by omega), l8A]
      congr 1
      rw [show 3 * n - j = 3 * n - (j + 1) + 1 from by omega, coordMaxFold_succ]
    · rw [hroB, hroA]; exact hros
    · intro t h8 h9 h10
      rw [huntB t (by omega), huntA t (by omega) (by omega)]
      exact frs t h8 h9 h10
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 9) (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        projLoop0BodyF .brk) .brk s1 ∧
      s1.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      s1.locals 5 = some (.f64 cx) ∧ s1.locals 6 = some (.f64 cy) ∧
      s1.locals 7 = some (.f64 cz) ∧ s1.mem = m ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → s1.locals t = s.locals t) ∧
      s1.ro = false := by
    intro st hs
    obtain ⟨hjle, l0s, hms, l1s, l5s, l6s, l7s, l9s, l8s, hros, frs⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 9)
        (.bin .mul (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 3)) (.var 1)))
        (boolVal false) := by
      have h := proj0GuardD st n (3 * n - 0) hn3 l1s (by rwa [show 3 * n - 0 = 3 * n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, l5s, l6s, l7s, by rw [hms], frs, hros⟩
    rw [show 3 * n - 0 = 3 * n from by omega] at l8s; exact l8s
  have hloop := ExS.loop_decreasing_post (p := Gen.prog)
    (P := P) (Q := fun st => st.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      st.locals 5 = some (.f64 cx) ∧ st.locals 6 = some (.f64 cy) ∧
      st.locals 7 = some (.f64 cz) ∧ st.mem = m ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → st.locals t = s.locals t) ∧
      st.ro = false)
    (n := 3 * n) (s := s) hinv0 hstep hexit
  rw [projLoop0F_ast]
  exact hloop

/-! ### Storing doubles and indexing `w->p2d` -/

/-- Storing a `double` overwrites exactly its eight bytes. -/
theorem store_f64 (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk)
    (v : Nat) (h : o + 8 ≤ blk.length) :
    Obj.C.store m .f64 (.ptr b o) (.f64 v)
      = .ok (m.upd b (splice blk o (encodeLE 8 v))) := by
  have h' : o + (encodeLE 8 v).length ≤ blk.length := by
    rw [encodeLE_length]; exact h
  simpa [Obj.C.store] using writeBytes_eq m b o blk hm (encodeLE 8 v) h'

/-- `2*i` as a `u32`. -/
theorem mul2_u32 (i : Nat) (h : 2 * i < 4294967296) :
    evalBin .mul (some ⟨32, false⟩) (.int ⟨32, false⟩ 2) (.int ⟨32, false⟩ i)
      = .ok (.int ⟨32, false⟩ (2 * i)) :=
  mul_u32 2 i h

/-- `ptrAddN` at an in-bounds offset from an arbitrary (possibly non-zero)
    offset within a block. -/
theorem ptrAddN_ok_at (s : State) (b o : Nat) (blk : Block) (k : Nat)
    (hm : s.mem b = some blk) (hk : o + k ≤ blk.length) :
    ptrAddN s.mem (.ptr b o) k = .ok (.ptr b (o + k)) := by
  simp [ptrAddN, hm, hk]

/-- The base expression `w->p2d` with `w` held in an arbitrary local `v`:
    loads the pointer cell at the start of `w`. -/
theorem p2d_base_at (s : State) (v wb pb po : Nat) (tail : Block)
    (hv : EvE Gen.prog s (.var v) (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hb : pb < 4294967295) (ho : po < 4294967296) :
    EvE Gen.prog s (.load .ptr (.field (.var v) 0)) (.ptr pb po) := by
  have hfield : EvE Gen.prog s (.field (.var v) 0) (.ptr wb 0) :=
    EvE.field hv (ptrAddN_ok s wb (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) 0 hm (by omega))
  exact EvE.load hfield (load_ptr_cell s.mem wb pb po tail hm hb ho)

/-- The base expression `w->p2d` of the projection store: loads the pointer cell
    at the start of `w`. -/
theorem p2d_base (s : State) (wb pb po : Nat) (tail : Block)
    (l4 : s.locals 4 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hb : pb < 4294967295) (ho : po < 4294967296) :
    EvE Gen.prog s (.load .ptr (.field (.var 4) 0)) (.ptr pb po) :=
  p2d_base_at s 4 wb pb po tail (EvE.var l4) hm hb ho

/-- `w->p2d[2*k]` as a `double*` address `pb + po + 16k`. -/
theorem p2d_index0 (s : State) (wb pb po : Nat) (tail : Block) (pblk : Block) (k kvar : Nat)
    (l4 : s.locals 4 = some (.ptr wb 0))
    (lk : s.locals kvar = some (.int ⟨32, false⟩ k))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hk2 : 2 * k < 4294967296)
    (hbound : po + (2 * k) * 8 ≤ pblk.length) :
    EvE Gen.prog s
      (.index (.load .ptr (.field (.var 4) 0))
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))
          (.var kvar)) 8)
      (.ptr pb (po + 16 * k)) := by
  have hbase := p2d_base s wb pb po tail l4 hm hb ho
  have hidx : EvE Gen.prog s
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))
        (.var kvar)) (.int ⟨32, false⟩ (2 * k)) :=
    EvE.bin (EvE.cast (EvE.const _) cast_u32_two) (EvE.var lk) (mul2_u32 k hk2)
  apply EvE.index hbase hidx
  have hs : (⟨32, false⟩ : IntTy).signed = false := rfl
  rw [hs, if_neg (by decide)]
  rw [ptrAddN_ok_at s pb po pblk ((2 * k) * 8) hmpb (by omega)]
  exact congrArg (fun o => Res.ok (Val.ptr pb o)) (by omega)

/-- `2*k + 1` as a `u32`. -/
theorem mul2_add1_u32 (k : Nat) (h : 2 * k + 1 < 4294967296) :
    evalBin .add (some ⟨32, false⟩)
      (.int ⟨32, false⟩ (2 * k)) (.int ⟨32, false⟩ 1)
      = .ok (.int ⟨32, false⟩ (2 * k + 1)) := by
  rw [show (2 * k + 1) = 2 * k + 1 from rfl]; exact add_u32 (2 * k) 1 h

/-- `w->p2d[2*k + 1]` as a `double*` address `pb + po + 16k + 8`. -/
theorem p2d_index1 (s : State) (wb pb po : Nat) (tail : Block) (pblk : Block) (k kvar : Nat)
    (l4 : s.locals 4 = some (.ptr wb 0))
    (lk : s.locals kvar = some (.int ⟨32, false⟩ k))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hk2 : 2 * k < 4294967296) (hk21 : 2 * k + 1 < 4294967296)
    (hbound : po + ((2 * k + 1)) * 8 ≤ pblk.length) :
    EvE Gen.prog s
      (.index (.load .ptr (.field (.var 4) 0))
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))
            (.var kvar))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) 8)
      (.ptr pb (po + (16 * k + 8))) := by
  have hbase := p2d_base s wb pb po tail l4 hm hb ho
  have hmul : EvE Gen.prog s
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))
        (.var kvar)) (.int ⟨32, false⟩ (2 * k)) :=
    EvE.bin (EvE.cast (EvE.const _) cast_u32_two) (EvE.var lk) (mul2_u32 k hk2)
  have hidx : EvE Gen.prog s
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))
          (.var kvar))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (.int ⟨32, false⟩ (2 * k + 1)) :=
    EvE.bin hmul (EvE.cast (EvE.const _) cast_u32_one) (mul2_add1_u32 k hk21)
  apply EvE.index hbase hidx
  have hs : (⟨32, false⟩ : IntTy).signed = false := rfl
  rw [hs, if_neg (by decide)]
  rw [ptrAddN_ok_at s pb po pblk ((2 * k + 1) * 8) hmpb (by omega)]
  exact congrArg (fun o => Res.ok (Val.ptr pb o)) (by omega)

/-! ### `(double)`-of-`double` identity and the Newell loop spec -/

theorem evalCast_f64_self (bits : Nat) :
    evalCast ⟨64, false⟩ (.f64 bits) = .ok (.f64 bits) := by
  simp [evalCast]

/-- Pure Newell step: `nx += (ay-by)(az+bz)`, `ny += (az-bz)(ax+bx)`,
    `nz += (ax-bx)(ay+by)` where `ax..bz` are `pts` entries at `3k` / `3j`. -/
def newellStep (g : Nat → Nat) (n k : Nat) (acc : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let j := (k + 1) % n
  let ax := g (3 * k); let ay := g (3 * k + 1); let az := g (3 * k + 2)
  let bx := g (3 * j); let byy := g (3 * j + 1); let bz := g (3 * j + 2)
  (F64.addBits acc.1 (F64.mulBits (F64.subBits ay byy) (F64.addBits az bz)),
   F64.addBits acc.2.1 (F64.mulBits (F64.subBits az bz) (F64.addBits ax bx)),
   F64.addBits acc.2.2 (F64.mulBits (F64.subBits ax bx) (F64.addBits ay byy)))

/-- Fold of `newellStep` over `k = 0 .. m-1`. -/
def newellFold (g : Nat → Nat) (n : Nat) (acc : Nat × Nat × Nat) (m : Nat) : Nat × Nat × Nat :=
  (List.range m).foldl (fun a k => newellStep g n k a) acc

theorem newellFold_zero (g : Nat → Nat) (n : Nat) (acc : Nat × Nat × Nat) :
    newellFold g n acc 0 = acc := rfl

theorem newellFold_succ (g : Nat → Nat) (n : Nat) (acc : Nat × Nat × Nat) (m : Nat) :
    newellFold g n acc (m + 1) = newellStep g n m (newellFold g n acc m) := by
  simp [newellFold, List.range_succ, List.foldl_append]

/-! ### `pts[3*k + c]` addressing -/

theorem cast_u32_three : evalCast ⟨32, false⟩ (.int ⟨32, true⟩ 3) = .ok (.int ⟨32, false⟩ 3) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]

/-- Index expression `3*k` as a `u32`, at element size `elem`. -/
theorem pts_idx_mul (s : State) (pb : Nat) (pblk : Block) (elem kvar k : Nat)
    (hb : EvE Gen.prog s (.var 0) (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (lk : EvE Gen.prog s (.var kvar) (.int ⟨32, false⟩ k))
    (hk : 3 * k < 4294967296) (hbound : (3 * k) * elem ≤ pblk.length) :
    EvE Gen.prog s
      (.index (.var 0) (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))
        (.var kvar)) elem)
      (.ptr pb ((3 * k) * elem)) :=
  EvE.index hb
    (EvE.bin (EvE.cast (EvE.const _) cast_u32_three) lk (mul_u32 3 k hk))
    (by
      have hs : (⟨32, false⟩ : IntTy).signed = false := rfl
      rw [hs, if_neg (by decide)]
      rw [ptrAddN_ok s pb pblk ((3 * k) * elem) hm (by omega)])

/-- Index expression `3*k + 1`. -/
theorem pts_idx_add1 (s : State) (pb : Nat) (pblk : Block) (elem kvar k : Nat)
    (hb : EvE Gen.prog s (.var 0) (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (lk : EvE Gen.prog s (.var kvar) (.int ⟨32, false⟩ k))
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hbound : (3 * k + 1) * elem ≤ pblk.length) :
    EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))
          (.var kvar))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)
      (.ptr pb ((3 * k + 1) * elem)) :=
  EvE.index hb
    (EvE.bin (EvE.bin (EvE.cast (EvE.const _) cast_u32_three) lk (mul_u32 3 k hk))
      (EvE.cast (EvE.const _) cast_u32_one) (add_u32 (3 * k) 1 hk1))
    (by
      have hs : (⟨32, false⟩ : IntTy).signed = false := rfl
      rw [hs, if_neg (by decide)]
      rw [ptrAddN_ok s pb pblk ((3 * k + 1) * elem) hm (by omega)])

/-- Index expression `3*k + 2`. -/
theorem pts_idx_add2 (s : State) (pb : Nat) (pblk : Block) (elem kvar k : Nat)
    (hb : EvE Gen.prog s (.var 0) (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (lk : EvE Gen.prog s (.var kvar) (.int ⟨32, false⟩ k))
    (hk : 3 * k < 4294967296) (hk2 : 3 * k + 2 < 4294967296)
    (hbound : (3 * k + 2) * elem ≤ pblk.length) :
    EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))
          (.var kvar))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem)
      (.ptr pb ((3 * k + 2) * elem)) :=
  EvE.index hb
    (EvE.bin (EvE.bin (EvE.cast (EvE.const _) cast_u32_three) lk (mul_u32 3 k hk))
      (EvE.cast (EvE.const _) cast_u32_two) (add_u32 (3 * k) 2 hk2))
    (by
      have hs : (⟨32, false⟩ : IntTy).signed = false := rfl
      rw [hs, if_neg (by decide)]
      rw [ptrAddN_ok s pb pblk ((3 * k + 2) * elem) hm (by omega)])

/-! ### `tobj_tess_project_{d,f}` loop 1: Newell accumulation -/

/-- `j = (u32)((u32)k + 1) % n`, the body's `set 15`. -/
def proj1SetJ : Stmt :=
  .set 15 (.bin .mod (some ⟨32, false⟩)
    (.bin .add (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 1)))
    (.var 1))

/-- Loads of `a = pts[3k..3k+2]` (the body's `set 16..18`). -/
def proj1LoadsK (elem : Nat) : Stmt :=
  .seq (.set 16 (.load .f64 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14)) elem)))
  (.seq (.set 17 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)))
  (.set 18 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem))))

/-- Loads of `b = pts[3j..3j+2]` (the body's `set 19..21`). -/
def proj1LoadsJ (elem : Nat) : Stmt :=
  .seq (.set 19 (.load .f64 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15)) elem)))
  (.seq (.set 20 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)))
  (.set 21 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem))))

/-- `(ay - by) * (az + bz)` (local 17/20 and 18/21). -/
def proj1MulX : Expr :=
  .bin .mul (some ⟨64, false⟩)
    (.bin .sub (some ⟨64, false⟩) (.var 17) (.var 20))
    (.bin .add (some ⟨64, false⟩) (.var 18) (.var 21))

/-- `(az - bz) * (ax + bx)` (local 18/21 and 16/19). -/
def proj1MulY : Expr :=
  .bin .mul (some ⟨64, false⟩)
    (.bin .sub (some ⟨64, false⟩) (.var 18) (.var 21))
    (.bin .add (some ⟨64, false⟩) (.var 16) (.var 19))

/-- `(ax - bx) * (ay + by)` (local 16/19 and 17/20). -/
def proj1MulZ : Expr :=
  .bin .mul (some ⟨64, false⟩)
    (.bin .sub (some ⟨64, false⟩) (.var 16) (.var 19))
    (.bin .add (some ⟨64, false⟩) (.var 17) (.var 20))

/-- The three accumulator updates `nx += ...`, `ny += ...`, `nz += ...`. -/
def proj1AccD : Stmt :=
  .seq (.set 11 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 11)) (.cast ⟨64, false⟩ proj1MulX))))
  (.seq (.set 12 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 12)) (.cast ⟨64, false⟩ proj1MulY))))
  (.set 13 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ proj1MulZ)))))

/-- The loop-1 body at element size `elem`. -/
def proj1Body (elem : Nat) : Stmt :=
  .seq proj1SetJ (.seq (proj1LoadsK elem) (.seq (proj1LoadsJ elem) proj1AccD))

/-- `_f` variant of `proj1LoadsK`: 4-byte `float` loads (widened on load). -/
def proj1LoadsKF (elem : Nat) : Stmt :=
  .seq (.set 16 (.load .f32 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14)) elem)))
  (.seq (.set 17 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)))
  (.set 18 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem))))

/-- `_f` variant of `proj1LoadsJ`. -/
def proj1LoadsJF (elem : Nat) : Stmt :=
  .seq (.set 19 (.load .f32 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15)) elem)))
  (.seq (.set 20 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)))
  (.set 21 (.load .f32 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem))))

/-- `_f` loop-1 body. -/
def proj1BodyF (elem : Nat) : Stmt :=
  .seq proj1SetJ (.seq (proj1LoadsKF elem) (.seq (proj1LoadsJF elem) proj1AccD))

theorem proj1BodyD_ast : Gen.tobj_tess_project_d_loop1 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1)) (proj1Body 8) .brk)
      (.set 14 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 1))))) := rfl

theorem proj1BodyF_ast : Gen.tobj_tess_project_f_loop1 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1)) (proj1BodyF 4) .brk)
      (.set 14 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 1))))) := rfl

/-- `(u32)k + 1` and `% n`, as used for `j`. -/
theorem proj1_j_eval (s : State) (n k : Nat) (hn : n ≠ 0) (hk : k + 1 < 4294967296)
    (l14 : s.locals 14 = some (.int ⟨32, false⟩ k))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n)) :
    EvE Gen.prog s (.bin .mod (some ⟨32, false⟩)
      (.bin .add (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 1)))
      (.var 1)) (.int ⟨32, false⟩ ((k + 1) % n)) := by
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩) (.var 14)
      (.const (.int ⟨32, false⟩ 1))) (.int ⟨32, false⟩ (k + 1)) :=
    EvE.bin (EvE.var l14) (EvE.const _) (add_u32 k 1 hk)
  apply EvE.bin hadd (EvE.var l1)
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.modulus, Res.bind, hn]

/-- The `pts` value array description: `g t` lives at byte `t*elem`. -/
abbrev PtsLoad (m : Mem) (pb : Nat) (elem : Nat) (pblk : Block) (g : Nat → Nat) : Prop :=
  ∀ t, t * elem + elem ≤ pblk.length → load m .f64 (.ptr pb (t * elem)) = .ok (.f64 (g t))

/-- Composition of the three `a`-loads (`proj1LoadsK`). -/
theorem proj1_loadsK_exs (s : State) (pb : Nat) (pblk : Block) (elem k : Nat) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (l14 : s.locals 14 = some (.int ⟨32, false⟩ k))
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb elem pblk g)
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k) * elem + elem ≤ pblk.length) (hb1' : (3 * k + 1) * elem + elem ≤ pblk.length)
    (hb2' : (3 * k + 2) * elem + elem ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj1LoadsK elem) .normal s' ∧
      s'.locals 16 = some (.f64 (g (3 * k))) ∧
      s'.locals 17 = some (.f64 (g (3 * k + 1))) ∧
      s'.locals 18 = some (.f64 (g (3 * k + 2))) ∧
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → s'.locals j = s.locals j) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hk14 : EvE Gen.prog s (.var 14) (.int ⟨32, false⟩ k) := EvE.var l14
  have hidx0 := pts_idx_mul s pb pblk elem 14 k hv0 hm hk14 hk hb0
  have hidx1 := pts_idx_add1 s pb pblk elem 14 k hv0 hm hk14 hk hk1 hb1
  have hidx2 := pts_idx_add2 s pb pblk elem 14 k hv0 hm hk14 hk hk2 hb2
  -- set 16
  let s1 : State := { s with locals := s.locals.upd 16 (.f64 (g (3 * k))) }
  have h1 : ExS Gen.prog s (.set 16 (.load .f64 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14)) elem)))
      .normal s1 :=
    ExS.set (EvE.load hidx0 (hload (3 * k) hb0'))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by
    show (s.locals.upd 16 (.f64 (g (3 * k)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0
  have l14s1 : s1.locals 14 = some (.int ⟨32, false⟩ k) := by
    show (s.locals.upd 16 (.f64 (g (3 * k)))) 14 = _
    rw [Locals.upd_ne (h := by omega)]; exact l14
  have hidx1' := pts_idx_add1 s1 pb pblk elem 14 k (EvE.var l0s1) hm (EvE.var l14s1) hk hk1 hb1
  -- set 17
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.f64 (g (3 * k + 1))) }
  have h2 : ExS Gen.prog s1 (.set 17 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)))
      .normal s2 :=
    ExS.set (EvE.load hidx1' (hload (3 * k + 1) hb1'))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0s1
  have l14s2 : s2.locals 14 = some (.int ⟨32, false⟩ k) := by
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 14 = _
    rw [Locals.upd_ne (h := by omega)]; exact l14s1
  have hidx2' := pts_idx_add2 s2 pb pblk elem 14 k (EvE.var l0s2) hm (EvE.var l14s2) hk hk2 hb2
  -- set 18
  let s3 : State := { s2 with locals := s2.locals.upd 18 (.f64 (g (3 * k + 2))) }
  have h3 : ExS Gen.prog s2 (.set 18 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 14))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem)))
      .normal s3 :=
    ExS.set (EvE.load hidx2' (hload (3 * k + 2) hb2'))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold proj1LoadsK
    exact ExS.seq h1 (ExS.seq h2 h3)
  · show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) 16 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 16 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s.locals.upd 16 (.f64 (g (3 * k)))) 16 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) 17 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) 17 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) 18 = _
    rw [Locals.upd_same]
  · intro j hj16 hj17 hj18
    show (s2.locals.upd 18 (.f64 (g (3 * k + 2)))) j = s.locals j
    rw [Locals.upd_ne (h := hj18)]
    show (s1.locals.upd 17 (.f64 (g (3 * k + 1)))) j = s.locals j
    rw [Locals.upd_ne (h := hj17)]
    show (s.locals.upd 16 (.f64 (g (3 * k)))) j = s.locals j
    rw [Locals.upd_ne (h := hj16)]

/-- Composition of the three `b`-loads (`proj1LoadsJ`). -/
theorem proj1_loadsJ_exs (s : State) (pb : Nat) (pblk : Block) (elem j : Nat) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (l15 : s.locals 15 = some (.int ⟨32, false⟩ j))
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb elem pblk g)
    (hj : 3 * j < 4294967296) (hj1 : 3 * j + 1 < 4294967296)
    (hj2 : 3 * j + 2 < 4294967296)
    (hb0' : (3 * j) * elem + elem ≤ pblk.length) (hb1' : (3 * j + 1) * elem + elem ≤ pblk.length)
    (hb2' : (3 * j + 2) * elem + elem ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj1LoadsJ elem) .normal s' ∧
      s'.locals 19 = some (.f64 (g (3 * j))) ∧
      s'.locals 20 = some (.f64 (g (3 * j + 1))) ∧
      s'.locals 21 = some (.f64 (g (3 * j + 2))) ∧
      (∀ t, t ≠ 19 → t ≠ 20 → t ≠ 21 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hj15 : EvE Gen.prog s (.var 15) (.int ⟨32, false⟩ j) := EvE.var l15
  let s1 : State := { s with locals := s.locals.upd 19 (.f64 (g (3 * j))) }
  have h1 : ExS Gen.prog s (.set 19 (.load .f64 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15)) elem)))
      .normal s1 :=
    ExS.set (EvE.load (pts_idx_mul s pb pblk elem 15 j hv0 hm hj15 hj hb0) (hload (3 * j) hb0'))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by
    show (s.locals.upd 19 (.f64 (g (3 * j)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0
  have l15s1 : s1.locals 15 = some (.int ⟨32, false⟩ j) := by
    show (s.locals.upd 19 (.f64 (g (3 * j)))) 15 = _
    rw [Locals.upd_ne (h := by omega)]; exact l15
  let s2 : State := { s1 with locals := s1.locals.upd 20 (.f64 (g (3 * j + 1))) }
  have h2 : ExS Gen.prog s1 (.set 20 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) elem)))
      .normal s2 :=
    ExS.set (EvE.load
      (pts_idx_add1 s1 pb pblk elem 15 j (EvE.var l0s1) hm (EvE.var l15s1) hj hj1 hb1)
      (hload (3 * j + 1) hb1'))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 0 = _
    rw [Locals.upd_ne (h := by omega)]; exact l0s1
  have l15s2 : s2.locals 15 = some (.int ⟨32, false⟩ j) := by
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 15 = _
    rw [Locals.upd_ne (h := by omega)]; exact l15s1
  let s3 : State := { s2 with locals := s2.locals.upd 21 (.f64 (g (3 * j + 2))) }
  have h3 : ExS Gen.prog s2 (.set 21 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 15))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))) elem)))
      .normal s3 :=
    ExS.set (EvE.load
      (pts_idx_add2 s2 pb pblk elem 15 j (EvE.var l0s2) hm (EvE.var l15s2) hj hj2 hb2)
      (hload (3 * j + 2) hb2'))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold proj1LoadsJ
    exact ExS.seq h1 (ExS.seq h2 h3)
  · show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) 19 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 19 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s.locals.upd 19 (.f64 (g (3 * j)))) 19 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) 20 = _
    rw [Locals.upd_ne (h := by omega)]
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) 20 = _
    rw [Locals.upd_same]
  · show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) 21 = _
    rw [Locals.upd_same]
  · intro t ht19 ht20 ht21
    show (s2.locals.upd 21 (.f64 (g (3 * j + 2)))) t = s.locals t
    rw [Locals.upd_ne (h := ht21)]
    show (s1.locals.upd 20 (.f64 (g (3 * j + 1)))) t = s.locals t
    rw [Locals.upd_ne (h := ht20)]
    show (s.locals.upd 19 (.f64 (g (3 * j)))) t = s.locals t
    rw [Locals.upd_ne (h := ht19)]

/-- The three Newell accumulator updates. -/
theorem proj1_accD_exs (s : State) (g : Nat → Nat) (n k j : Nat) (nx ny nz : Nat)
    (hj : j = (k + 1) % n)
    (l11 : s.locals 11 = some (.f64 nx)) (l12 : s.locals 12 = some (.f64 ny))
    (l13 : s.locals 13 = some (.f64 nz))
    (l16 : s.locals 16 = some (.f64 (g (3 * k))))
    (l17 : s.locals 17 = some (.f64 (g (3 * k + 1))))
    (l18 : s.locals 18 = some (.f64 (g (3 * k + 2))))
    (l19 : s.locals 19 = some (.f64 (g (3 * j))))
    (l20 : s.locals 20 = some (.f64 (g (3 * j + 1))))
    (l21 : s.locals 21 = some (.f64 (g (3 * j + 2)))) :
    ∃ s', ExS Gen.prog s proj1AccD .normal s' ∧
      s'.locals 11 = some (.f64 (newellStep g n k (nx, ny, nz)).1) ∧
      s'.locals 12 = some (.f64 (newellStep g n k (nx, ny, nz)).2.1) ∧
      s'.locals 13 = some (.f64 (newellStep g n k (nx, ny, nz)).2.2) ∧
      (∀ t, t ≠ 11 → t ≠ 12 → t ≠ 13 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  let v11 : Nat := F64.addBits nx (F64.mulBits (F64.subBits (g (3 * k + 1)) (g (3 * j + 1)))
    (F64.addBits (g (3 * k + 2)) (g (3 * j + 2))))
  let v12 : Nat := F64.addBits ny (F64.mulBits (F64.subBits (g (3 * k + 2)) (g (3 * j + 2)))
    (F64.addBits (g (3 * k)) (g (3 * j))))
  let v13 : Nat := F64.addBits nz (F64.mulBits (F64.subBits (g (3 * k)) (g (3 * j)))
    (F64.addBits (g (3 * k + 1)) (g (3 * j + 1))))
  have hX : EvE Gen.prog s proj1MulX
      (.f64 (F64.mulBits (F64.subBits (g (3 * k + 1)) (g (3 * j + 1)))
        (F64.addBits (g (3 * k + 2)) (g (3 * j + 2))))) :=
    EvE.bin (EvE.bin (EvE.var l17) (EvE.var l20) (evalBin_f64_sub _ _))
      (EvE.bin (EvE.var l18) (EvE.var l21) (evalBin_f64_add _ _))
      (evalBin_f64_mul _ _)
  have h11e : EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 11)) (.cast ⟨64, false⟩ proj1MulX))) (.f64 v11) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var l11) (evalCast_f64_self nx))
      (EvE.cast hX (evalCast_f64_self _)) (evalBin_f64_add _ _)) (evalCast_f64_self _)
  let s1 : State := { s with locals := s.locals.upd 11 (.f64 v11) }
  have hstep1 : ExS Gen.prog s (.set 11 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 11)) (.cast ⟨64, false⟩ proj1MulX)))) .normal s1 :=
    ExS.set h11e
  have s16 : s1.locals 16 = some (.f64 (g (3 * k))) := by simpa [s1, Locals.upd_ne] using l16
  have s18 : s1.locals 18 = some (.f64 (g (3 * k + 2))) := by simpa [s1, Locals.upd_ne] using l18
  have s19 : s1.locals 19 = some (.f64 (g (3 * j))) := by simpa [s1, Locals.upd_ne] using l19
  have s21 : s1.locals 21 = some (.f64 (g (3 * j + 2))) := by simpa [s1, Locals.upd_ne] using l21
  have s12 : s1.locals 12 = some (.f64 ny) := by simpa [s1, Locals.upd_ne] using l12
  have hY : EvE Gen.prog s1 proj1MulY
      (.f64 (F64.mulBits (F64.subBits (g (3 * k + 2)) (g (3 * j + 2)))
        (F64.addBits (g (3 * k)) (g (3 * j))))) :=
    EvE.bin (EvE.bin (EvE.var s18) (EvE.var s21) (evalBin_f64_sub _ _))
      (EvE.bin (EvE.var s16) (EvE.var s19) (evalBin_f64_add _ _))
      (evalBin_f64_mul _ _)
  have h12e : EvE Gen.prog s1 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 12)) (.cast ⟨64, false⟩ proj1MulY))) (.f64 v12) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var s12) (evalCast_f64_self ny))
      (EvE.cast hY (evalCast_f64_self _)) (evalBin_f64_add _ _)) (evalCast_f64_self _)
  let s2 : State := { s1 with locals := s1.locals.upd 12 (.f64 v12) }
  have hstep2 : ExS Gen.prog s1 (.set 12 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 12)) (.cast ⟨64, false⟩ proj1MulY)))) .normal s2 :=
    ExS.set h12e
  have t16 : s2.locals 16 = some (.f64 (g (3 * k))) := by simpa [s2, s1, Locals.upd_ne] using l16
  have t19 : s2.locals 19 = some (.f64 (g (3 * j))) := by simpa [s2, s1, Locals.upd_ne] using l19
  have t17 : s2.locals 17 = some (.f64 (g (3 * k + 1))) := by simpa [s2, s1, Locals.upd_ne] using l17
  have t20 : s2.locals 20 = some (.f64 (g (3 * j + 1))) := by simpa [s2, s1, Locals.upd_ne] using l20
  have t13 : s2.locals 13 = some (.f64 nz) := by simpa [s2, s1, Locals.upd_ne] using l13
  have hZ : EvE Gen.prog s2 proj1MulZ
      (.f64 (F64.mulBits (F64.subBits (g (3 * k)) (g (3 * j)))
        (F64.addBits (g (3 * k + 1)) (g (3 * j + 1))))) :=
    EvE.bin (EvE.bin (EvE.var t16) (EvE.var t19) (evalBin_f64_sub _ _))
      (EvE.bin (EvE.var t17) (EvE.var t20) (evalBin_f64_add _ _))
      (evalBin_f64_mul _ _)
  have h13e : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ proj1MulZ))) (.f64 v13) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var t13) (evalCast_f64_self nz))
      (EvE.cast hZ (evalCast_f64_self _)) (evalBin_f64_add _ _)) (evalCast_f64_self _)
  let s3 : State := { s2 with locals := s2.locals.upd 13 (.f64 v13) }
  have hstep3 : ExS Gen.prog s2 (.set 13 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 13)) (.cast ⟨64, false⟩ proj1MulZ)))) .normal s3 :=
    ExS.set h13e
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · unfold proj1AccD
    exact ExS.seq hstep1 (ExS.seq hstep2 hstep3)
  · simp only [newellStep]
    simp [s3, s2, s1, v11, hj, Locals.upd_ne]
  · simp only [newellStep]
    simp [s3, s2, s1, v12, hj, Locals.upd_ne]
  · simp only [newellStep]
    simp [s3, v13, hj, Locals.upd_ne]
  · intro t ht11 ht12 ht13
    show s3.locals t = s.locals t
    rw [show s3.locals t = s2.locals t from by
      simp only [s3]; rw [Locals.upd_ne (h := ht13)]]
    rw [show s2.locals t = s1.locals t from by
      simp only [s2]; rw [Locals.upd_ne (h := ht12)]]
    rw [show s1.locals t = s.locals t from by
      simp only [s1]; rw [Locals.upd_ne (h := ht11)]]

/-- Composition of the whole loop-1 body (`proj1Body elem`). -/
theorem proj1_body_exs (s : State) (pb : Nat) (pblk : Block) (elem n k j : Nat)
    (g : Nat → Nat) (nx ny nz : Nat)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l11 : s.locals 11 = some (.f64 nx)) (l12 : s.locals 12 = some (.f64 ny))
    (l13 : s.locals 13 = some (.f64 nz))
    (l14 : s.locals 14 = some (.int ⟨32, false⟩ k))
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb elem pblk g)
    (hro : s.ro = false) (hn : n ≠ 0) (hj : j = (k + 1) % n)
    (hk1 : k + 1 < 4294967296)
    (hkk : 3 * k < 4294967296) (hkk1 : 3 * k + 1 < 4294967296)
    (hkk2 : 3 * k + 2 < 4294967296)
    (hjj : 3 * j < 4294967296) (hjj1 : 3 * j + 1 < 4294967296)
    (hjj2 : 3 * j + 2 < 4294967296)
    (hb0 : (3 * k) * elem + elem ≤ pblk.length) (hb1 : (3 * k + 1) * elem + elem ≤ pblk.length)
    (hb2 : (3 * k + 2) * elem + elem ≤ pblk.length)
    (hb3 : (3 * j) * elem + elem ≤ pblk.length) (hb4 : (3 * j + 1) * elem + elem ≤ pblk.length)
    (hb5 : (3 * j + 2) * elem + elem ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj1Body elem) .normal s' ∧
      s'.locals 11 = some (.f64 (newellStep g n k (nx, ny, nz)).1) ∧
      s'.locals 12 = some (.f64 (newellStep g n k (nx, ny, nz)).2.1) ∧
      s'.locals 13 = some (.f64 (newellStep g n k (nx, ny, nz)).2.2) ∧
      s'.locals 0 = some (.ptr pb 0) ∧
      s'.locals 1 = some (.int ⟨32, false⟩ n) ∧
      s'.locals 14 = some (.int ⟨32, false⟩ k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ t, t < 11 ∨ 21 < t → s'.locals t = s.locals t) := by
  -- set 15: j
  have hjv : EvE Gen.prog s (.bin .mod (some ⟨32, false⟩)
      (.bin .add (some ⟨32, false⟩) (.var 14) (.const (.int ⟨32, false⟩ 1)))
      (.var 1)) (.int ⟨32, false⟩ j) := by
    have h := proj1_j_eval s n k hn hk1 l14 l1
    rwa [← hj] at h
  let s1 : State := { s with locals := s.locals.upd 15 (.int ⟨32, false⟩ j) }
  have hsetJ : ExS Gen.prog s proj1SetJ .normal s1 := ExS.set hjv
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by simpa [s1, Locals.upd_ne] using l0
  have l14s1 : s1.locals 14 = some (.int ⟨32, false⟩ k) := by simpa [s1, Locals.upd_ne] using l14
  have l15s1 : s1.locals 15 = some (.int ⟨32, false⟩ j) := by simpa [s1, Locals.upd_same]
  have l11s1 : s1.locals 11 = some (.f64 nx) := by simpa [s1, Locals.upd_ne] using l11
  have l12s1 : s1.locals 12 = some (.f64 ny) := by simpa [s1, Locals.upd_ne] using l12
  have l13s1 : s1.locals 13 = some (.f64 nz) := by simpa [s1, Locals.upd_ne] using l13
  -- loads of a
  obtain ⟨s2, hexs2, a16, a17, a18, hunt2, hm2, hro2⟩ :=
    proj1_loadsK_exs s1 pb pblk elem k g l0s1 l14s1 hm hload hkk hkk1 hkk2 hb0 hb1 hb2
  have hms2 : s2.mem pb = some pblk := by rw [hm2]; exact hm
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by rw [hunt2 0 (by omega) (by omega) (by omega)]; exact l0s1
  have l15s2 : s2.locals 15 = some (.int ⟨32, false⟩ j) := by
    rw [hunt2 15 (by omega) (by omega) (by omega)]; exact l15s1
  have l11s2 : s2.locals 11 = some (.f64 nx) := by
    rw [hunt2 11 (by omega) (by omega) (by omega)]; exact l11s1
  have l12s2 : s2.locals 12 = some (.f64 ny) := by
    rw [hunt2 12 (by omega) (by omega) (by omega)]; exact l12s1
  have l13s2 : s2.locals 13 = some (.f64 nz) := by
    rw [hunt2 13 (by omega) (by omega) (by omega)]; exact l13s1
  have hload2 : PtsLoad s2.mem pb elem pblk g := by rw [hm2]; exact hload
  -- loads of b
  obtain ⟨s3, hexs3, b19, b20, b21, hunt3, hm3, hro3⟩ :=
    proj1_loadsJ_exs s2 pb pblk elem j g l0s2 l15s2 hms2 hload2 hjj hjj1 hjj2 hb3 hb4 hb5
  · -- acc
    have l11s3 : s3.locals 11 = some (.f64 nx) := by
      rw [hunt3 11 (by omega) (by omega) (by omega)]; exact l11s2
    have l12s3 : s3.locals 12 = some (.f64 ny) := by
      rw [hunt3 12 (by omega) (by omega) (by omega)]; exact l12s2
    have l13s3 : s3.locals 13 = some (.f64 nz) := by
      rw [hunt3 13 (by omega) (by omega) (by omega)]; exact l13s2
    have a16' : s3.locals 16 = some (.f64 (g (3 * k))) := by
      rw [hunt3 16 (by omega) (by omega) (by omega)]; exact a16
    have a17' : s3.locals 17 = some (.f64 (g (3 * k + 1))) := by
      rw [hunt3 17 (by omega) (by omega) (by omega)]; exact a17
    have a18' : s3.locals 18 = some (.f64 (g (3 * k + 2))) := by
      rw [hunt3 18 (by omega) (by omega) (by omega)]; exact a18
    obtain ⟨s4, hexs4, c11, c12, c13, hunt4, hm4, hro4⟩ :=
      proj1_accD_exs s3 g n k j nx ny nz hj l11s3 l12s3 l13s3 a16' a17' a18' b19 b20 b21
    refine ⟨s4, ?_, c11, c12, c13, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold proj1Body
      exact ExS.seq hsetJ (ExS.seq hexs2 (ExS.seq hexs3 hexs4))
    · rw [hunt4 0 (by omega) (by omega) (by omega)]
      rw [hunt3 0 (by omega) (by omega) (by omega)]
      rw [hunt2 0 (by omega) (by omega) (by omega)]
      exact l0s1
    · rw [hunt4 1 (by omega) (by omega) (by omega)]
      rw [hunt3 1 (by omega) (by omega) (by omega)]
      rw [hunt2 1 (by omega) (by omega) (by omega)]
      simpa [s1, Locals.upd_ne] using l1
    · rw [hunt4 14 (by omega) (by omega) (by omega)]
      rw [hunt3 14 (by omega) (by omega) (by omega)]
      rw [hunt2 14 (by omega) (by omega) (by omega)]
      exact l14s1
    · rw [hm4, hm3, hm2]
    · rw [hro4, hro3, hro2]
    · intro t ht
      rw [hunt4 t (by omega) (by omega) (by omega)]
      rw [hunt3 t (by omega) (by omega) (by omega)]
      rw [hunt2 t (by omega) (by omega) (by omega)]
      show (s.locals.upd 15 (.int ⟨32, false⟩ j)) t = s.locals t
      rw [Locals.upd_ne (l := s.locals) (i := 15) (j := t) (v := .int ⟨32, false⟩ j)
        (h := by omega)]

/-! ### `tobj_tess_project_{d,f}` loop 1: the loop -/

/-- Loop-1 increment `k = (u32)((u32)k + 1)`. -/
def proj1Step : Stmt :=
  .set 14 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 1))))

theorem proj1Step_exs (s : State) (i : Nat) (hi : i + 1 < 4294967296)
    (l14 : s.locals 14 = some (.int ⟨32, false⟩ i)) :
    ∃ s2, ExS Gen.prog s proj1Step .normal s2 ∧
      s2.locals 14 = some (.int ⟨32, false⟩ (i + 1)) ∧
      (∀ k, k ≠ 14 → s2.locals k = s.locals k) ∧ s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 14)) (.int ⟨32, false⟩ i) :=
    EvE.cast (EvE.var l14) (cast_u32 i (by omega))
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.bin hc (EvE.const _) (add_u32 i 1 hi)
  have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 14)) (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.cast hadd (cast_u32 (i + 1) hi)
  refine ⟨{ s with locals := s.locals.upd 14 (.int ⟨32, false⟩ (i + 1)) },
    ExS.set hcast, ?_, ?_, rfl, rfl⟩
  · show (if (14 : Nat) = 14 then some (Val.int (IntTy.mk 32 false) (i + 1))
      else s.locals 14) = some (Val.int (IntTy.mk 32 false) (i + 1))
    rw [if_pos rfl]
  · intro k hk
    show (if k = 14 then some (Val.int (IntTy.mk 32 false) (i + 1)) else s.locals k)
      = s.locals k
    rw [if_neg hk]

theorem proj1_guard_eval (s : State) (n i : Nat)
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l14 : s.locals 14 = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
      (boolVal (decide (i < n))) :=
  EvE.bin (EvE.var l14) (EvE.var l1) (lt_u32 i n)

/-- Loop-1 invariant: `m` iterations remain out of `n`. -/
def Proj1Inv (mem : Mem) (pb : Nat) (elem n : Nat) (g : Nat → Nat) (s0 : State) (m : Nat)
    (s : State) : Prop :=
  m ≤ n ∧ s.locals 0 = some (.ptr pb 0) ∧
  s.locals 1 = some (.int ⟨32, false⟩ n) ∧
  s.locals 14 = some (.int ⟨32, false⟩ (n - m)) ∧
  s.locals 11 = some (.f64 (newellFold g n (0, 0, 0) (n - m)).1) ∧
  s.locals 12 = some (.f64 (newellFold g n (0, 0, 0) (n - m)).2.1) ∧
  s.locals 13 = some (.f64 (newellFold g n (0, 0, 0) (n - m)).2.2) ∧
  s.mem = mem ∧ s.ro = false ∧
  (∀ t, t < 11 ∨ 21 < t → s.locals t = s0.locals t)

/-- **`tobj_tess_project_{d,f}` loop 1 refines `newellFold`.** -/
theorem proj1_loop (elem : Nat) (g : Nat → Nat) (mem : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : mem pb = some pblk)
    (hload : PtsLoad mem pb elem pblk g)
    (hbnd : ∀ t, t ≤ 3 * n → t * elem ≤ pblk.length)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h14 : s.locals 14 = some (.int ⟨32, false⟩ 0))
    (h11 : s.locals 11 = some (.f64 0)) (h12 : s.locals 12 = some (.f64 0))
    (h13 : s.locals 13 = some (.f64 0))
    (hmem : s.mem = mem) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (proj1Body elem) .brk) proj1Step) .normal sf ∧
      sf.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      sf.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      sf.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧
      sf.mem = mem ∧ sf.ro = false ∧
      (∀ t, t < 11 ∨ 21 < t → sf.locals t = s.locals t) := by
  let P : Nat → State → Prop := fun m st => Proj1Inv mem pb elem n g s m st
  have hfold0 : newellFold g n (0, 0, 0) (n - n) = (0, 0, 0) := by
    rw [show n - n = 0 from by omega, newellFold_zero]
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, h0, h1, ?_, ?_, ?_, ?_, hmem, hro, ?_⟩
    · rw [show n - n = 0 from by omega]; exact h14
    · rw [hfold0]; exact h11
    · rw [hfold0]; exact h12
    · rw [hfold0]; exact h13
    · intro t _; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (proj1Body elem) .brk) .normal sA ∧
      ExS Gen.prog sA proj1Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, l0s, l1s, l14s, l11s, l12s, l13s, hms, hros, frs⟩ := hs
    have hlt : n - (m + 1) < n := by omega
    have hk1 : n - (m + 1) + 1 < 4294967296 := by omega
    have hk3 : 3 * (n - (m + 1)) < 4294967296 := by omega
    have hk31 : 3 * (n - (m + 1)) + 1 < 4294967296 := by omega
    have hk32 : 3 * (n - (m + 1)) + 2 < 4294967296 := by omega
    have hjn : (n - (m + 1) + 1) % n < n := Nat.mod_lt _ (Nat.pos_of_ne_zero hn)
    have hj3 : 3 * ((n - (m + 1) + 1) % n) < 4294967296 := by omega
    have hj31 : 3 * ((n - (m + 1) + 1) % n) + 1 < 4294967296 := by omega
    have hj32 : 3 * ((n - (m + 1) + 1) % n) + 2 < 4294967296 := by omega
    have hb0 : (3 * (n - (m + 1))) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1))) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * (n - (m + 1)) + 1) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * (n - (m + 1)) + 2) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb3 : (3 * ((n - (m + 1) + 1) % n)) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * ((n - (m + 1) + 1) % n)) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb4 : (3 * ((n - (m + 1) + 1) % n) + 1) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * ((n - (m + 1) + 1) % n) + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb5 : (3 * ((n - (m + 1) + 1) % n) + 2) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * ((n - (m + 1) + 1) % n) + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (boolVal true) := by
      have h := proj1_guard_eval st n (n - (m + 1)) l1s l14s
      rw [decide_eq_true_eq.mpr hlt] at h
      exact h
    have hmemst : st.mem pb = some pblk := by rw [hms]; exact hm
    have hloadst : PtsLoad st.mem pb elem pblk g := by rw [hms]; exact hload
    obtain ⟨sA, hbodyA, a11, a12, a13, a0, a1, a14, hmA, hroA, frA⟩ :=
      proj1_body_exs st pb pblk elem n (n - (m + 1)) ((n - (m + 1) + 1) % n) g
        (newellFold g n (0, 0, 0) (n - (m + 1))).1
        (newellFold g n (0, 0, 0) (n - (m + 1))).2.1
        (newellFold g n (0, 0, 0) (n - (m + 1))).2.2
        l0s l1s l11s l12s l13s l14s hmemst hloadst hros hn rfl hk1
        hk3 hk31 hk32 hj3 hj31 hj32 hb0 hb1 hb2 hb3 hb4 hb5
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (proj1Body elem) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbodyA
    obtain ⟨sB, hinc, l14B, huntB, hmB, hroB⟩ :=
      proj1Step_exs sA (n - (m + 1)) hk1 a14
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfold : newellFold g n (0, 0, 0) (n - m)
        = newellStep g n (n - (m + 1)) (newellFold g n (0, 0, 0) (n - (m + 1))) := by
      rw [show n - m = n - (m + 1) + 1 from by omega, newellFold_succ]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; exact a0
    · rw [huntB 1 (by omega), a1]
    · rw [l14B]
      rw [show n - (m + 1) + 1 = n - m from by omega]
    · rw [huntB 11 (by omega), a11, hfold]
    · rw [huntB 12 (by omega), a12, hfold]
    · rw [huntB 13 (by omega), a13, hfold]
    · rw [hmB, hmA]; exact hms
    · rw [hroB, hroA]; exact hros
    · intro t ht
      rw [huntB t (by omega), frA t ht]
      exact frs t ht
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 14) (.var 1)) (proj1Body elem) .brk) .brk s1 ∧
      s1.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      s1.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      s1.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧
      s1.mem = mem ∧ s1.ro = false ∧
      (∀ t, t < 11 ∨ 21 < t → s1.locals t = s.locals t) := by
    intro st hs
    obtain ⟨hmle, l0s, l1s, l14s, l11s, l12s, l13s, hms, hros, frs⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 14) (.var 1))
        (boolVal false) := by
      have h := proj1_guard_eval st n (n - 0) l1s (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, by rw [hms], hros, frs⟩
    · rw [show n - 0 = n from by omega] at l11s; exact l11s
    · rw [show n - 0 = n from by omega] at l12s; exact l12s
    · rw [show n - 0 = n from by omega] at l13s; exact l13s
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 11 = some (.f64 (newellFold g n (0, 0, 0) n).1) ∧
      st.locals 12 = some (.f64 (newellFold g n (0, 0, 0) n).2.1) ∧
      st.locals 13 = some (.f64 (newellFold g n (0, 0, 0) n).2.2) ∧ st.mem = mem ∧
      st.ro = false ∧ (∀ t, t < 11 ∨ 21 < t → st.locals t = s.locals t))
    (n := n) (s := s) hinv0 hstep hexit

/-! ### `f64Min`, `pts[3k+0]`, and the bbox (loop 3) step -/

theorem evalBin_f64_lt_t (a b : Nat) :
    evalBin .lt none (.f64 a) (.f64 b) =
      .ok (boolVal (!f64IsNaN a && !f64IsNaN b && decide (f64Key a < f64Key b))) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

/-- Bit-level `min` for doubles, as implemented by the loop's `<` guards. -/
def f64Min (m x : Nat) : Nat :=
  if (!f64IsNaN x && !f64IsNaN m && decide (f64Key x < f64Key m)) then x else m

theorem f64Min_finite (m x : Nat) (hm : f64IsNaN m = false) (hx : f64IsNaN x = false) :
    f64IsNaN (f64Min m x) = false := by
  unfold f64Min
  split
  · exact hx
  · exact hm

theorem f64Min_guard (mx m : Nat) (hmx : f64IsNaN mx = false) (hm : f64IsNaN m = false) :
    f64Min m mx =
      (if (!f64IsNaN mx && !f64IsNaN m && decide (f64Key mx < f64Key m)) then mx else m) := by
  unfold f64Min
  rfl

/-- One `if (x < m) m = x;` statement on arbitrary locals. -/
theorem minStep_untouched (s : State) (vmin vx : Nat) (mx m : Nat)
    (hmx : f64IsNaN mx = false) (hm : f64IsNaN m = false)
    (lm : s.locals vmin = some (.f64 m)) (lx : s.locals vx = some (.f64 mx)) :
    ∃ s1, ExS Gen.prog s
      (.ite (.bin .lt none (.var vx) (.var vmin)) (.set vmin (.var vx)) .skip) .normal s1 ∧
      s1.locals vmin = some (.f64 (f64Min m mx)) ∧
      (∀ j, j ≠ vmin → s1.locals j = s.locals j) ∧ s1.mem = s.mem ∧ s1.ro = s.ro := by
  by_cases h : (!f64IsNaN mx && !f64IsNaN m && decide (f64Key mx < f64Key m)) = true
  · have hg : EvE Gen.prog s (.bin .lt none (.var vx) (.var vmin)) (boolVal true) := by
      have := EvE.bin (p := Gen.prog) (EvE.var lx) (EvE.var lm) (evalBin_f64_lt_t mx m)
      rwa [h] at this
    refine ⟨{ s with locals := s.locals.upd vmin (.f64 mx) },
      ExS.ite (p := Gen.prog) hg (bc := true) (truthy_boolVal true)
        (ExS.set (p := Gen.prog) (EvE.var lx)), ?_, ?_, rfl, rfl⟩
    · rw [show f64Min m mx = mx from by rw [f64Min_guard mx m hmx hm, h]; rfl]
      simp [Locals.upd]
    · intro j hj
      show (if j = vmin then some (Val.f64 mx) else s.locals j) = s.locals j
      rw [if_neg hj]
  · have hf : (!f64IsNaN mx && !f64IsNaN m && decide (f64Key mx < f64Key m)) = false := by
      simpa using h
    have hg : EvE Gen.prog s (.bin .lt none (.var vx) (.var vmin)) (boolVal false) := by
      have := EvE.bin (p := Gen.prog) (EvE.var lx) (EvE.var lm) (evalBin_f64_lt_t mx m)
      rwa [hf] at this
    refine ⟨s, ExS.ite (p := Gen.prog) hg (bc := false) (truthy_boolVal false)
      (ExS.skip (p := Gen.prog)), ?_, fun _ _ => rfl, rfl, rfl⟩
    rw [show f64Min m mx = m from by rw [f64Min_guard mx m hmx hm, hf]; rfl]
    exact lm

/-- Index expression `3*k + 0` (add form, as the bbox loop emits it). -/
theorem pts_idx_add0 (s : State) (pb : Nat) (pblk : Block) (elem kvar k : Nat)
    (hb : EvE Gen.prog s (.var 0) (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (lk : EvE Gen.prog s (.var kvar) (.int ⟨32, false⟩ k))
    (hk : 3 * k < 4294967296) (hbound : (3 * k + 0) * elem ≤ pblk.length) :
    EvE Gen.prog s
      (.index (.var 0) (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))
          (.var kvar))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) elem)
      (.ptr pb ((3 * k + 0) * elem)) :=
  EvE.index hb
    (EvE.bin (EvE.bin (EvE.cast (EvE.const _) cast_u32_three) lk (mul_u32 3 k hk))
      (EvE.cast (EvE.const _) cast_u32_zero) (add_u32 (3 * k) 0 (by omega)))
    (by
      have hs : (⟨32, false⟩ : IntTy).signed = false := rfl
      rw [hs, if_neg (by decide)]
      rw [ptrAddN_ok s pb pblk ((3 * k + 0) * elem) hm (by omega)])

/-! ### `tobj_tess_project_{d,f}` loop 3 (bbox min/max) -/

/-- `v = pts[3k + lit]` at element size `elem` (add form, as the bbox loop emits). -/
def proj3SetV (elem lit vloc : Nat) : Stmt :=
  .set vloc (.load .f64 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
    (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 50))
    (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ lit)))) elem))

def proj3IteMin (vloc mloc : Nat) : Stmt :=
  .ite (.bin .lt none (.var vloc) (.var mloc)) (.set mloc (.var vloc)) .skip

def proj3IteMax (vloc xloc : Nat) : Stmt :=
  .ite (.bin .gt none (.var vloc) (.var xloc)) (.set xloc (.var vloc)) .skip

def proj3Body (elem : Nat) : Stmt :=
  .seq (proj3SetV elem 0 51) (.seq (proj3IteMin 51 44) (.seq (proj3IteMax 51 45)
  (.seq (proj3SetV elem 1 52) (.seq (proj3IteMin 52 46) (.seq (proj3IteMax 52 47)
  (.seq (proj3SetV elem 2 53) (.seq (proj3IteMin 53 48) (proj3IteMax 53 49))))))))

/-- `_f` variant of `proj3SetV`: 4-byte `float` load. -/
def proj3SetVF (elem lit vloc : Nat) : Stmt :=
  .set vloc (.load .f32 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
    (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 50))
    (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ lit)))) elem))

/-- `_f` loop-3 body. -/
def proj3BodyF (elem : Nat) : Stmt :=
  .seq (proj3SetVF elem 0 51) (.seq (proj3IteMin 51 44) (.seq (proj3IteMax 51 45)
  (.seq (proj3SetVF elem 1 52) (.seq (proj3IteMin 52 46) (.seq (proj3IteMax 52 47)
  (.seq (proj3SetVF elem 2 53) (.seq (proj3IteMin 53 48) (proj3IteMax 53 49))))))))

theorem proj3BodyD_ast : Gen.tobj_tess_project_d_loop3 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1)) (proj3Body 8) .brk)
      (.set 50 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 50)) (.const (.int ⟨32, false⟩ 1))))) := rfl

theorem proj3BodyF_ast : Gen.tobj_tess_project_f_loop3 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1)) (proj3BodyF 4) .brk)
      (.set 50 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 50)) (.const (.int ⟨32, false⟩ 1))))) := rfl

/-- Load step `vloc := pts[3k+0..2]` from an already-evaluated address. -/
theorem proj3_set_exs (s : State) (vloc : Nat) (e : Expr) (v : Nat)
    (he : EvE Gen.prog s e (.f64 v)) :
    ExS Gen.prog s (.set vloc e) .normal { s with locals := s.locals.upd vloc (.f64 v) } :=
  ExS.set he

/-- `if (v < mn) mn = v; if (v > mx) mx = v;` folded into two locals. -/
theorem proj3_minmax_exs (s : State) (vloc mloc xloc : Nat) (v m x : Nat)
    (hmv : f64IsNaN v = false) (hm : f64IsNaN m = false) (hx : f64IsNaN x = false)
    (lvs : s.locals vloc = some (.f64 v))
    (lm : s.locals mloc = some (.f64 m)) (lx : s.locals xloc = some (.f64 x))
    (hvm : vloc ≠ mloc) (hvx : vloc ≠ xloc) (hxm : xloc ≠ mloc) :
    ∃ s', ExS Gen.prog s (.seq (proj3IteMin vloc mloc) (proj3IteMax vloc xloc)) .normal s' ∧
      s'.locals mloc = some (.f64 (f64Min m v)) ∧
      s'.locals xloc = some (.f64 (f64Max x v)) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s2, hmin, l2m, hunt2, hm2, hr2⟩ :=
    minStep_untouched s mloc vloc v m hmv hm lm lvs
  have lxs2 : s2.locals xloc = some (.f64 x) := by
    rw [hunt2 xloc hxm]; exact lx
  have lvs2 : s2.locals vloc = some (.f64 v) := by
    rw [hunt2 vloc hvm]; exact lvs
  obtain ⟨s3, hmax, l3x, hunt3, hm3, hr3⟩ :=
    maxStep_untouched s2 xloc vloc v x hmv hx lxs2 lvs2
  ·
    refine ⟨s3, ?_, ?_, l3x, by rw [hm3, hm2], by rw [hr3, hr2]⟩
    · unfold proj3IteMin proj3IteMax
      exact ExS.seq hmin hmax
    · rw [hunt3 mloc (Ne.symm hxm)]; exact l2m

/-! ### Loop 3 body and bbox fold -/

/-- Pure bbox update: fold `pts[3k..3k+2]` into `(mn0,mx0,mn1,mx1,mn2,mx2)`. -/
def bboxStep (g : Nat → Nat) (k : Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  let v0 := g (3 * k); let v1 := g (3 * k + 1); let v2 := g (3 * k + 2)
  (f64Min b.1 v0, f64Max b.2.1 v0, f64Min b.2.2.1 v1, f64Max b.2.2.2.1 v1,
   f64Min b.2.2.2.2.1 v2, f64Max b.2.2.2.2.2 v2)

def bboxFold (g : Nat → Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat) (m : Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat :=
  (List.range m).foldl (fun a k => bboxStep g k a) b

theorem bboxFold_zero (g : Nat → Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat) :
    bboxFold g b 0 = b := rfl

theorem bboxFold_succ (g : Nat → Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat) (m : Nat) :
    bboxFold g b (m + 1) = bboxStep g m (bboxFold g b m) := by
  simp [bboxFold, List.range_succ, List.foldl_append]

/-- Helper: a `set` step that only touches `vloc`, preserving everything else. -/
theorem set_exs_untouched (s : State) (vloc : Nat) (e : Expr) (v : Val)
    (he : EvE Gen.prog s e v) :
    ∃ s1, ExS Gen.prog s (.set vloc e) .normal s1 ∧ s1.locals vloc = some v ∧
      (∀ t, t ≠ vloc → s1.locals t = s.locals t) ∧ s1.mem = s.mem ∧ s1.ro = s.ro := by
  refine ⟨{ s with locals := s.locals.upd vloc v }, ExS.set he, ?_, ?_, rfl, rfl⟩
  · show (s.locals.upd vloc v) vloc = _
    rw [Locals.upd_same]
  · intro t ht
    show (s.locals.upd vloc v) t = s.locals t
    rw [Locals.upd_ne (h := ht)]

/-- The whole loop-3 body: three loads, each folded into its min/max pair. -/
theorem proj3_body_exs (s : State) (pb : Nat) (pblk : Block) (elem k : Nat) (g : Nat → Nat)
    (m0 x0 m1 x1 m2 x2 : Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (lk : s.locals 50 = some (.int ⟨32, false⟩ k))
    (hmem : s.mem pb = some pblk) (hload : PtsLoad s.mem pb elem pblk g)
    (l44 : s.locals 44 = some (.f64 m0)) (l45 : s.locals 45 = some (.f64 x0))
    (l46 : s.locals 46 = some (.f64 m1)) (l47 : s.locals 47 = some (.f64 x1))
    (l48 : s.locals 48 = some (.f64 m2)) (l49 : s.locals 49 = some (.f64 x2))
    (h0 : f64IsNaN m0 = false) (h0' : f64IsNaN x0 = false)
    (h1 : f64IsNaN m1 = false) (h1' : f64IsNaN x1 = false)
    (h2 : f64IsNaN m2 = false) (h2' : f64IsNaN x2 = false)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hro : s.ro = false) (hk : 3 * k < 4294967296)
    (hk1 : 3 * k + 1 < 4294967296) (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k + 0) * elem + elem ≤ pblk.length) (hb1' : (3 * k + 1) * elem + elem ≤ pblk.length)
    (hb2' : (3 * k + 2) * elem + elem ≤ pblk.length) :
    ∃ s', ExS Gen.prog s (proj3Body elem) .normal s' ∧
      s'.locals 44 = some (.f64 (f64Min m0 (g (3 * k)))) ∧
      s'.locals 45 = some (.f64 (f64Max x0 (g (3 * k)))) ∧
      s'.locals 46 = some (.f64 (f64Min m1 (g (3 * k + 1)))) ∧
      s'.locals 47 = some (.f64 (f64Max x1 (g (3 * k + 1)))) ∧
      s'.locals 48 = some (.f64 (f64Min m2 (g (3 * k + 2)))) ∧
      s'.locals 49 = some (.f64 (f64Max x2 (g (3 * k + 2)))) ∧
      s'.locals 0 = some (.ptr pb 0) ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 50 = some (.int ⟨32, false⟩ k) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      (∀ t, t < 44 ∨ 53 < t → s'.locals t = s.locals t) := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hk50 : EvE Gen.prog s (.var 50) (.int ⟨32, false⟩ k) := EvE.var lk
  have hidx0 := pts_idx_add0 s pb pblk elem 50 k hv0 hmem hk50 hk hb0
  obtain ⟨s1, hset1, l51, u1, hm1, hr1⟩ :=
    set_exs_untouched s 51 _ (.f64 (g (3 * k + 0))) (EvE.load hidx0 (hload _ hb0'))
  have l44s1 : s1.locals 44 = some (.f64 m0) := by rw [u1 44 (by omega)]; exact l44
  obtain ⟨s2, hmin44, l44', u2, hm2, hr2⟩ :=
    minStep_untouched s1 44 51 (g (3 * k + 0)) m0 (hfin _) h0 l44s1 l51
  have l45s2 : s2.locals 45 = some (.f64 x0) := by
    rw [u2 45 (by omega), u1 45 (by omega)]; exact l45
  have l51s2 : s2.locals 51 = some (.f64 (g (3 * k + 0))) := by
    rw [u2 51 (by omega)]; exact l51
  obtain ⟨s3, hmax45, l45', u3, hm3, hr3⟩ :=
    maxStep_untouched s2 45 51 (g (3 * k + 0)) x0 (hfin _) h0' l45s2 l51s2
  have l0s3 : s3.locals 0 = some (.ptr pb 0) := by
    rw [u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]; exact l0
  have lks3 : s3.locals 50 = some (.int ⟨32, false⟩ k) := by
    rw [u3 50 (by omega), u2 50 (by omega), u1 50 (by omega)]; exact lk
  have hmem3 : s3.mem pb = some pblk := by rw [hm3, hm2, hm1]; exact hmem
  have hload3 : PtsLoad s3.mem pb elem pblk g := by rw [hm3, hm2, hm1]; exact hload
  have hidx1 := pts_idx_add1 s3 pb pblk elem 50 k (EvE.var l0s3) hmem3 (EvE.var lks3) hk hk1 hb1
  obtain ⟨s4, hset4, l52, u4, hm4, hr4⟩ :=
    set_exs_untouched s3 52 _ (.f64 (g (3 * k + 1))) (EvE.load hidx1 (hload3 _ hb1'))
  have l46s4 : s4.locals 46 = some (.f64 m1) := by
    rw [u4 46 (by omega), u3 46 (by omega), u2 46 (by omega), u1 46 (by omega)]; exact l46
  obtain ⟨s5, hmin46, l46', u5, hm5, hr5⟩ :=
    minStep_untouched s4 46 52 (g (3 * k + 1)) m1 (hfin _) h1 l46s4 l52
  have l47s5 : s5.locals 47 = some (.f64 x1) := by
    rw [u5 47 (by omega), u4 47 (by omega), u3 47 (by omega), u2 47 (by omega), u1 47 (by omega)]
    exact l47
  have l52s5 : s5.locals 52 = some (.f64 (g (3 * k + 1))) := by rw [u5 52 (by omega)]; exact l52
  obtain ⟨s6, hmax47, l47', u6, hm6, hr6⟩ :=
    maxStep_untouched s5 47 52 (g (3 * k + 1)) x1 (hfin _) h1' l47s5 l52s5
  have l0s6 : s6.locals 0 = some (.ptr pb 0) := by
    rw [u6 0 (by omega), u5 0 (by omega), u4 0 (by omega), u3 0 (by omega), u2 0 (by omega),
      u1 0 (by omega)]
    exact l0
  have lks6 : s6.locals 50 = some (.int ⟨32, false⟩ k) := by
    rw [u6 50 (by omega), u5 50 (by omega), u4 50 (by omega), u3 50 (by omega), u2 50 (by omega),
      u1 50 (by omega)]
    exact lk
  have hmem6 : s6.mem pb = some pblk := by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hmem
  have hload6 : PtsLoad s6.mem pb elem pblk g := by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hload
  have hidx2 := pts_idx_add2 s6 pb pblk elem 50 k (EvE.var l0s6) hmem6 (EvE.var lks6) hk hk2 hb2
  obtain ⟨s7, hset7, l53, u7, hm7, hr7⟩ :=
    set_exs_untouched s6 53 _ (.f64 (g (3 * k + 2))) (EvE.load hidx2 (hload6 _ hb2'))
  have l48s7 : s7.locals 48 = some (.f64 m2) := by
    rw [u7 48 (by omega), u6 48 (by omega), u5 48 (by omega), u4 48 (by omega), u3 48 (by omega),
      u2 48 (by omega), u1 48 (by omega)]
    exact l48
  obtain ⟨s8, hmin48, l48', u8, hm8, hr8⟩ :=
    minStep_untouched s7 48 53 (g (3 * k + 2)) m2 (hfin _) h2 l48s7 l53
  have l49s8 : s8.locals 49 = some (.f64 x2) := by
    rw [u8 49 (by omega), u7 49 (by omega), u6 49 (by omega), u5 49 (by omega), u4 49 (by omega),
      u3 49 (by omega), u2 49 (by omega), u1 49 (by omega)]
    exact l49
  have l53s8 : s8.locals 53 = some (.f64 (g (3 * k + 2))) := by rw [u8 53 (by omega)]; exact l53
  obtain ⟨s9, hmax49, l49', u9, hm9, hr9⟩ :=
    maxStep_untouched s8 49 53 (g (3 * k + 2)) x2 (hfin _) h2' l49s8 l53s8
  refine ⟨s9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold proj3Body
    exact ExS.seq hset1 (ExS.seq hmin44 (ExS.seq hmax45 (ExS.seq hset4
      (ExS.seq hmin46 (ExS.seq hmax47 (ExS.seq hset7 (ExS.seq hmin48 hmax49)))))))
  · rw [u9 44 (by omega), u8 44 (by omega), u7 44 (by omega), u6 44 (by omega), u5 44 (by omega),
      u4 44 (by omega), u3 44 (by omega)]; exact l44'
  · rw [u9 45 (by omega), u8 45 (by omega), u7 45 (by omega), u6 45 (by omega), u5 45 (by omega),
      u4 45 (by omega)]; exact l45'
  · rw [u9 46 (by omega), u8 46 (by omega), u7 46 (by omega), u6 46 (by omega)]
    exact l46'
  · rw [u9 47 (by omega), u8 47 (by omega), u7 47 (by omega)]; exact l47'
  · rw [u9 48 (by omega)]; exact l48'
  · exact l49'
  · rw [u9 0 (by omega), u8 0 (by omega), u7 0 (by omega), u6 0 (by omega), u5 0 (by omega),
      u4 0 (by omega), u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]
    exact l0
  · rw [u9 1 (by omega), u8 1 (by omega), u7 1 (by omega), u6 1 (by omega), u5 1 (by omega),
      u4 1 (by omega), u3 1 (by omega), u2 1 (by omega), u1 1 (by omega)]
  · rw [u9 50 (by omega), u8 50 (by omega), u7 50 (by omega), u6 50 (by omega), u5 50 (by omega),
      u4 50 (by omega), u3 50 (by omega), u2 50 (by omega), u1 50 (by omega)]
    exact lk
  · rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · constructor
    · rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
    · intro t ht
      rw [u9 t (by omega), u8 t (by omega), u7 t (by omega), u6 t (by omega), u5 t (by omega),
        u4 t (by omega), u3 t (by omega), u2 t (by omega), u1 t (by omega)]

/-! ### Loop 3: the loop itself -/

/-- All six bbox components stay finite. -/
theorem bboxFold_finite (g : Nat → Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat) (m : Nat)
    (hgf : ∀ i, f64IsNaN (g i) = false)
    (h1 : f64IsNaN b.1 = false) (h2 : f64IsNaN b.2.1 = false)
    (h3 : f64IsNaN b.2.2.1 = false) (h4 : f64IsNaN b.2.2.2.1 = false)
    (h5 : f64IsNaN b.2.2.2.2.1 = false) (h6 : f64IsNaN b.2.2.2.2.2 = false) :
    f64IsNaN (bboxFold g b m).1 = false ∧ f64IsNaN (bboxFold g b m).2.1 = false ∧
    f64IsNaN (bboxFold g b m).2.2.1 = false ∧ f64IsNaN (bboxFold g b m).2.2.2.1 = false ∧
    f64IsNaN (bboxFold g b m).2.2.2.2.1 = false ∧ f64IsNaN (bboxFold g b m).2.2.2.2.2 = false := by
  induction m with
  | zero => simpa [bboxFold] using ⟨h1, h2, h3, h4, h5, h6⟩
  | succ n ih =>
    rw [bboxFold_succ]
    exact ⟨f64Min_finite _ _ ih.1 (hgf _), f64Max_finite _ _ ih.2.1 (hgf _),
      f64Min_finite _ _ ih.2.2.1 (hgf _), f64Max_finite _ _ ih.2.2.2.1 (hgf _),
      f64Min_finite _ _ ih.2.2.2.2.1 (hgf _), f64Max_finite _ _ ih.2.2.2.2.2 (hgf _)⟩

/-- Loop-3 increment `k = (u32)((u32)k + 1)` (local 50). -/
def proj3Step : Stmt :=
  .set 50 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 50)) (.const (.int ⟨32, false⟩ 1))))

theorem proj3Step_exs (s : State) (i : Nat) (hi : i + 1 < 4294967296)
    (l50 : s.locals 50 = some (.int ⟨32, false⟩ i)) :
    ∃ s2, ExS Gen.prog s proj3Step .normal s2 ∧
      s2.locals 50 = some (.int ⟨32, false⟩ (i + 1)) ∧
      (∀ k, k ≠ 50 → s2.locals k = s.locals k) ∧ s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 50)) (.int ⟨32, false⟩ i) :=
    EvE.cast (EvE.var l50) (cast_u32 i (by omega))
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 50)) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.bin hc (EvE.const _) (add_u32 i 1 hi)
  have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 50)) (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.cast hadd (cast_u32 (i + 1) hi)
  refine ⟨{ s with locals := s.locals.upd 50 (.int ⟨32, false⟩ (i + 1)) },
    ExS.set hcast, ?_, ?_, rfl, rfl⟩
  · show (if (50 : Nat) = 50 then some (Val.int (IntTy.mk 32 false) (i + 1))
      else s.locals 50) = some (Val.int (IntTy.mk 32 false) (i + 1))
    rw [if_pos rfl]
  · intro k hk
    show (if k = 50 then some (Val.int (IntTy.mk 32 false) (i + 1)) else s.locals k)
      = s.locals k
    rw [if_neg hk]

theorem proj3_guard_eval (s : State) (n i : Nat)
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l50 : s.locals 50 = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
      (boolVal (decide (i < n))) :=
  EvE.bin (EvE.var l50) (EvE.var l1) (lt_u32 i n)

/-- Loop-3 invariant: `m` iterations remain out of `n`; the six bbox locals hold
    `bboxFold g b (n - m)`. -/
def Proj3Inv (mem : Mem) (pb : Nat) (n : Nat) (g : Nat → Nat)
    (b : Nat × Nat × Nat × Nat × Nat × Nat) (s0 : State) (m : Nat) (s : State) : Prop :=
  m ≤ n ∧ s.locals 0 = some (.ptr pb 0) ∧
  s.locals 1 = some (.int ⟨32, false⟩ n) ∧
  s.locals 50 = some (.int ⟨32, false⟩ (n - m)) ∧
  s.locals 44 = some (.f64 (bboxFold g b (n - m)).1) ∧
  s.locals 45 = some (.f64 (bboxFold g b (n - m)).2.1) ∧
  s.locals 46 = some (.f64 (bboxFold g b (n - m)).2.2.1) ∧
  s.locals 47 = some (.f64 (bboxFold g b (n - m)).2.2.2.1) ∧
  s.locals 48 = some (.f64 (bboxFold g b (n - m)).2.2.2.2.1) ∧
  s.locals 49 = some (.f64 (bboxFold g b (n - m)).2.2.2.2.2) ∧
  s.mem = mem ∧ s.ro = false ∧
  (∀ t, t < 44 ∨ 53 < t → s.locals t = s0.locals t)

/-- **`tobj_tess_project_{d,f}` loop 3 refines `bboxFold`.** -/
theorem proj3_loop (elem : Nat) (g : Nat → Nat) (mem : Mem) (pb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : mem pb = some pblk)
    (hload : PtsLoad mem pb elem pblk g)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hbnd : ∀ t, t ≤ 3 * n → t * elem ≤ pblk.length)
    (b : Nat × Nat × Nat × Nat × Nat × Nat)
    (s : State) (h0 : s.locals 0 = some (.ptr pb 0))
    (h1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (h50 : s.locals 50 = some (.int ⟨32, false⟩ 0))
    (h44 : s.locals 44 = some (.f64 b.1)) (h45 : s.locals 45 = some (.f64 b.2.1))
    (h46 : s.locals 46 = some (.f64 b.2.2.1)) (h47 : s.locals 47 = some (.f64 b.2.2.2.1))
    (h48 : s.locals 48 = some (.f64 b.2.2.2.2.1)) (h49 : s.locals 49 = some (.f64 b.2.2.2.2.2))
    (b1 : f64IsNaN b.1 = false) (b2 : f64IsNaN b.2.1 = false)
    (b3 : f64IsNaN b.2.2.1 = false) (b4 : f64IsNaN b.2.2.2.1 = false)
    (b5 : f64IsNaN b.2.2.2.2.1 = false) (b6 : f64IsNaN b.2.2.2.2.2 = false)
    (hmem : s.mem = mem) (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (proj3Body elem) .brk) proj3Step) .normal sf ∧
      sf.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      sf.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      sf.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      sf.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      sf.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      sf.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧
      sf.mem = mem ∧ sf.ro = false ∧
      (∀ t, t < 44 ∨ 53 < t → sf.locals t = s.locals t) := by
  let P : Nat → State → Prop := fun m st => Proj3Inv mem pb n g b s m st
  have hfold0 : bboxFold g b (n - n) = b := by
    rw [show n - n = 0 from by omega, bboxFold_zero]
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, h0, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmem, hro, ?_⟩
    · rw [show n - n = 0 from by omega]; exact h50
    · rw [hfold0]; exact h44
    · rw [hfold0]; exact h45
    · rw [hfold0]; exact h46
    · rw [hfold0]; exact h47
    · rw [hfold0]; exact h48
    · rw [hfold0]; exact h49
    · intro t _; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (proj3Body elem) .brk) .normal sA ∧
      ExS Gen.prog sA proj3Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, l0s, l1s, l50s, l44s, l45s, l46s, l47s, l48s, l49s, hms, hros, frs⟩ := hs
    have hlt : n - (m + 1) < n := by omega
    have hk1 : n - (m + 1) + 1 < 4294967296 := by omega
    have hk3 : 3 * (n - (m + 1)) < 4294967296 := by omega
    have hk31 : 3 * (n - (m + 1)) + 1 < 4294967296 := by omega
    have hk32 : 3 * (n - (m + 1)) + 2 < 4294967296 := by omega
    have hb0 : (3 * (n - (m + 1)) + 0) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 0) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * (n - (m + 1)) + 1) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * (n - (m + 1)) + 2) * elem + elem ≤ pblk.length := by
      have := hbnd ((3 * (n - (m + 1)) + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (boolVal true) := by
      have h := proj3_guard_eval st n (n - (m + 1)) l1s l50s
      rw [decide_eq_true_eq.mpr hlt] at h
      exact h
    have hmemst : st.mem pb = some pblk := by rw [hms]; exact hm
    have hloadst : PtsLoad st.mem pb elem pblk g := by rw [hms]; exact hload
    -- finiteness of the current fold
    have hfinb := bboxFold_finite g b (n - (m + 1)) hfin b1 b2 b3 b4 b5 b6
    obtain ⟨sA, hbody, a44, a45, a46, a47, a48, a49, a0, a1, a50, hmA, hroA, frA⟩ :=
      proj3_body_exs st pb pblk elem (n - (m + 1)) g
        (bboxFold g b (n - (m + 1))).1 (bboxFold g b (n - (m + 1))).2.1
        (bboxFold g b (n - (m + 1))).2.2.1 (bboxFold g b (n - (m + 1))).2.2.2.1
        (bboxFold g b (n - (m + 1))).2.2.2.2.1 (bboxFold g b (n - (m + 1))).2.2.2.2.2
        l0s l50s hmemst hloadst l44s l45s l46s l47s l48s l49s
        hfinb.1 hfinb.2.1 hfinb.2.2.1 hfinb.2.2.2.1 hfinb.2.2.2.2.1 hfinb.2.2.2.2.2
        hfin hros hk3 hk31 hk32 hb0 hb1 hb2
    -- swap: proj3_body_exs takes (l0, lk) then m0..x2 then finiteness
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (proj3Body elem) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    obtain ⟨sB, hinc, l50B, huntB, hmB, hroB⟩ := proj3Step_exs sA (n - (m + 1)) hk1 a50
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfold : bboxFold g b (n - m)
        = bboxStep g (n - (m + 1)) (bboxFold g b (n - (m + 1))) := by
      rw [show n - m = n - (m + 1) + 1 from by omega, bboxFold_succ]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega)]; exact a0
    · rw [huntB 1 (by omega), a1]; exact l1s
    · rw [l50B]; rw [show n - (m + 1) + 1 = n - m from by omega]
    · rw [huntB 44 (by omega), a44, hfold]
      rfl
    · rw [huntB 45 (by omega), a45, hfold]
      rfl
    · rw [huntB 46 (by omega), a46, hfold]
      rfl
    · rw [huntB 47 (by omega), a47, hfold]
      rfl
    · rw [huntB 48 (by omega), a48, hfold]
      rfl
    · rw [huntB 49 (by omega), a49, hfold]
      rfl
    · constructor
      · rw [hmB, hmA]; exact hms
      · constructor
        · rw [hroB, hroA]; exact hros
        · intro t ht
          rw [huntB t (by omega), frA t ht]
          exact frs t ht
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 50) (.var 1)) (proj3Body elem) .brk) .brk s1 ∧
      s1.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      s1.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      s1.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      s1.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      s1.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      s1.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧
      s1.mem = mem ∧ s1.ro = false ∧
      (∀ t, t < 44 ∨ 53 < t → s1.locals t = s.locals t) := by
    intro st hs
    obtain ⟨hmle, l0s, l1s, l50s, l44s, l45s, l46s, l47s, l48s, l49s, hms, hros, frs⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 50) (.var 1))
        (boolVal false) := by
      have h := proj3_guard_eval st n (n - 0) l1s (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, ?_, ?_, ?_, ⟨by rw [hms], hros, frs⟩⟩
    · rw [show n - 0 = n from by omega] at l44s; exact l44s
    · rw [show n - 0 = n from by omega] at l45s; exact l45s
    · rw [show n - 0 = n from by omega] at l46s; exact l46s
    · rw [show n - 0 = n from by omega] at l47s; exact l47s
    · rw [show n - 0 = n from by omega] at l48s; exact l48s
    · rw [show n - 0 = n from by omega] at l49s; exact l49s
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      st.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      st.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      st.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      st.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      st.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧ st.mem = mem ∧
      st.ro = false ∧ (∀ t, t < 44 ∨ 53 < t → st.locals t = s.locals t))
    (n := n) (s := s) hinv0 hstep hexit

/-! ### Loop 4 (fallback store) scaffolding -/

/-- One `double` store to `p2d[off]`. -/
theorem p2d_store_at (s : State) (pb : Nat) (pblk : Block) (off : Nat) (v : Nat)
    (idx e : Expr)
    (hidx : EvE Gen.prog s (.index (.load .ptr (.field (.var 4) 0)) idx 8) (.ptr pb off))
    (hval : EvE Gen.prog s e (.f64 v)) (hro : s.ro = false)
    (hmpb : s.mem pb = some pblk) (hbound : off + 8 ≤ pblk.length) :
    ExS Gen.prog s (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) idx 8) e) .normal
      { s with mem := s.mem.upd pb (splice pblk off (encodeLE 8 v)) } :=
  ExS.store hidx hval hro (store_f64 s.mem pb off pblk hmpb v hbound)

/-- `p2d[2k]` offset index expression. -/
def p2dIdx0 (kvar : Nat) : Expr :=
  .bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var kvar)

/-- `p2d[2k+1]` offset index expression. -/
def p2dIdx1 (kvar : Nat) : Expr :=
  .bin .add (some ⟨32, false⟩)
    (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var kvar))
    (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))

/-- Condition `drop == 0`. -/
def dropIs0 : Expr := .bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0))

/-- Condition `drop == 2`. -/
def dropIs2 : Expr := .bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 2))

/-- Condition `drop == 1`. -/
def dropIs1 : Expr := .bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 1))

/-- Pure fallback projection of vertex `k`: returns `(x - cx', y - cy')`. -/
def fallbackStep (drop : Nat) (g : Nat → Nat) (k : Nat) (c : Nat × Nat × Nat) : Nat × Nat :=
  let p0 := g (3 * k); let p1 := g (3 * k + 1); let p2 := g (3 * k + 2)
  let x := if drop = 0 then p1 else p0
  let y := if drop = 2 then p1 else p2
  let nx := if drop = 0 then c.2.1 else c.1
  let ny := if drop = 2 then c.2.1 else c.2.2
  (F64.subBits x nx, F64.subBits y ny)

/-- The `drop`-selected `x` coordinate used by the fallback. -/
def fallbackX (drop : Nat) (g : Nat → Nat) (k : Nat) : Nat :=
  if drop = 0 then g (3 * k + 1) else g (3 * k)

/-- The `drop`-selected `y` coordinate used by the fallback. -/
def fallbackY (drop : Nat) (g : Nat → Nat) (k : Nat) : Nat :=
  if drop = 2 then g (3 * k + 1) else g (3 * k + 2)

/-- `true`/`false` of the integer conditions as `boolVal`. -/
theorem cond_boolVal_true (s : State) (a b : Expr) (v : Val)
    (h : EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0)))
      (boolVal true)) (hv : EvE Gen.prog s a v) :
    EvE Gen.prog s (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0))) a b) v :=
  EvE.cond h (truthy_boolVal true) hv

/-- `v = pts[3kvar + lit]` at element size `elem`. -/
def projSetV (elem kvar lit vloc : Nat) : Stmt :=
  .set vloc (.load .f64 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
    (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var kvar))
    (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ lit)))) elem))

/-- The loop-4 (fallback store) body at element size `elem`. -/
def proj4Body (elem : Nat) : Stmt :=
  .seq (projSetV elem 60 0 61)
  (.seq (projSetV elem 60 1 62)
  (.seq (projSetV elem 60 2 63)
  (.seq (.set 64 (.cond dropIs0 (.var 62) (.var 61)))
  (.seq (.set 65 (.cond dropIs2 (.var 62) (.var 63)))
  (.seq
    (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx0 60) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 64) (.cond dropIs0 (.var 6) (.var 5))))
    (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx1 60) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 65) (.cond dropIs2 (.var 6) (.var 7)))))))))

/-- `_f` variant of `projSetV`: 4-byte `float` load. -/
def projSetVF (elem kvar lit vloc : Nat) : Stmt :=
  .set vloc (.load .f32 (.index (.var 0) (.bin .add (some ⟨32, false⟩)
    (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var kvar))
    (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ lit)))) elem))

/-- `_f` loop-4 (fallback store) body. -/
def proj4BodyF (elem : Nat) : Stmt :=
  .seq (projSetVF elem 60 0 61)
  (.seq (projSetVF elem 60 1 62)
  (.seq (projSetVF elem 60 2 63)
  (.seq (.set 64 (.cond dropIs0 (.var 62) (.var 61)))
  (.seq (.set 65 (.cond dropIs2 (.var 62) (.var 63)))
  (.seq
    (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx0 60) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 64) (.cond dropIs0 (.var 6) (.var 5))))
    (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx1 60) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 65) (.cond dropIs2 (.var 6) (.var 7)))))))))

theorem proj4BodyD_ast : Gen.tobj_tess_project_d_loop4 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1)) (proj4Body 8) .brk)
      (.set 60 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 60)) (.const (.int ⟨32, false⟩ 1))))) := rfl

theorem proj4BodyF_ast : Gen.tobj_tess_project_f_loop4 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1)) (proj4BodyF 4) .brk)
      (.set 60 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 60)) (.const (.int ⟨32, false⟩ 1))))) := rfl

theorem i32_toInt_small (d : Nat) (h : d < 2147483648) :
    IntTy.toInt ⟨32, true⟩ d = (d : Int) := by
  unfold IntTy.toInt
  rw [show (⟨32, true⟩ : IntTy).signed = true from rfl,
    show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
    show 2 ^ ((⟨32, true⟩ : IntTy).width - 1) = 2147483648 from by decide]
  rw [if_neg (by omega)]

theorem binInt_eq_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    binInt .eq ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a = b))) := by
  have h1 := i32_toInt_small a ha
  have h2 := i32_toInt_small b hb
  simp [binInt, intOf, h1, h2, Int.ofNat_inj, decide_eq_decide]

theorem evalBin_eq_i32 (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) :
    evalBin .eq (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (a = b))) := by
  simp only [evalBin]
  rw [if_neg (by simp [isPtr])]
  simpa [Obj.C.evalBinInt] using binInt_eq_i32 a b ha hb

/-- `drop == lit` as an integer equality. -/
theorem drop_eq_eval (s : State) (d lit : Nat) (hd : d < 2147483648)
    (hl : lit < 2147483648) (l57 : s.locals 57 = some (.int ⟨32, true⟩ d)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ lit)))
      (boolVal (decide (d = lit))) :=
  EvE.bin (EvE.var l57) (EvE.const _) (evalBin_eq_i32 d lit hd hl)

/-- `fallbackStep` projections, definitionally. -/
theorem fallbackStep_fst (d : Nat) (g : Nat → Nat) (k : Nat) (cx cy cz : Nat) :
    (fallbackStep d g k (cx, cy, cz)).1
      = F64.subBits (if d = 0 then g (3 * k + 1) else g (3 * k)) (if d = 0 then cy else cx) := rfl

theorem fallbackStep_snd (d : Nat) (g : Nat → Nat) (k : Nat) (cx cy cz : Nat) :
    (fallbackStep d g k (cx, cy, cz)).2
      = F64.subBits (if d = 2 then g (3 * k + 1) else g (3 * k + 2)) (if d = 2 then cy else cz) := rfl

/-- `set 64 = drop==0 ? p1 : p0`. -/
theorem cond_sel0_exs (s : State) (d : Nat) (p0 p1 : Nat) (vloc : Nat)
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (la : s.locals 61 = some (.f64 p0)) (lb : s.locals 62 = some (.f64 p1))
    (hd : d < 2147483648) :
    ∃ s', ExS Gen.prog s (.set vloc (.cond dropIs0 (.var 62) (.var 61))) .normal s' ∧
      s'.locals vloc = some (.f64 (if d = 0 then p1 else p0)) ∧
      (∀ t, t ≠ vloc → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hg0 := drop_eq_eval s d 0 hd (by decide) l57
  by_cases h : d = 0
  · have hg : EvE Gen.prog s dropIs0 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs0 (.var 62) (.var 61)) (.f64 p1) :=
      EvE.cond hg (truthy_boolVal true) (EvE.var lb)
    refine ⟨{ s with locals := s.locals.upd vloc (.f64 p1) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd vloc (.f64 p1)) vloc = _
      rw [Locals.upd_same, if_pos h]
    · intro t ht
      show (s.locals.upd vloc (.f64 p1)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]
  · have hg : EvE Gen.prog s dropIs0 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs0 (.var 62) (.var 61)) (.f64 p0) :=
      EvE.cond hg (truthy_boolVal false) (EvE.var la)
    refine ⟨{ s with locals := s.locals.upd vloc (.f64 p0) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd vloc (.f64 p0)) vloc = _
      rw [Locals.upd_same, if_neg h]
    · intro t ht
      show (s.locals.upd vloc (.f64 p0)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]

/-- `set 65 = drop==2 ? p1 : p2`. -/
theorem cond_sel2_exs (s : State) (d : Nat) (p1 p2 : Nat) (vloc : Nat)
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (lb : s.locals 62 = some (.f64 p1)) (lc : s.locals 63 = some (.f64 p2))
    (hd : d < 2147483648) :
    ∃ s', ExS Gen.prog s (.set vloc (.cond dropIs2 (.var 62) (.var 63))) .normal s' ∧
      s'.locals vloc = some (.f64 (if d = 2 then p1 else p2)) ∧
      (∀ t, t ≠ vloc → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hg0 := drop_eq_eval s d 2 hd (by decide) l57
  by_cases h : d = 2
  · have hg : EvE Gen.prog s dropIs2 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs2 (.var 62) (.var 63)) (.f64 p1) :=
      EvE.cond hg (truthy_boolVal true) (EvE.var lb)
    refine ⟨{ s with locals := s.locals.upd vloc (.f64 p1) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd vloc (.f64 p1)) vloc = _
      rw [Locals.upd_same, if_pos h]
    · intro t ht
      show (s.locals.upd vloc (.f64 p1)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]
  · have hg : EvE Gen.prog s dropIs2 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs2 (.var 62) (.var 63)) (.f64 p2) :=
      EvE.cond hg (truthy_boolVal false) (EvE.var lc)
    refine ⟨{ s with locals := s.locals.upd vloc (.f64 p2) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd vloc (.f64 p2)) vloc = _
      rw [Locals.upd_same, if_neg h]
    · intro t ht
      show (s.locals.upd vloc (.f64 p2)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]

/-- The store-0 value `x - (drop==0 ? cy : cx)`. -/
theorem store0_val_eval (s : State) (d : Nat) (x cx cy : Nat)
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (l64 : s.locals 64 = some (.f64 x))
    (l5 : s.locals 5 = some (.f64 cx)) (l6 : s.locals 6 = some (.f64 cy))
    (hd : d < 2147483648) :
    EvE Gen.prog s (.bin .sub (some ⟨64, false⟩) (.var 64)
        (.cond dropIs0 (.var 6) (.var 5)))
      (.f64 (F64.subBits x (if d = 0 then cy else cx))) := by
  have hg0 := drop_eq_eval s d 0 hd (by decide) l57
  by_cases h : d = 0
  · have hg : EvE Gen.prog s dropIs0 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h] at hg0; exact hg0
    have hc : EvE Gen.prog s (.cond dropIs0 (.var 6) (.var 5)) (.f64 cy) :=
      EvE.cond hg (truthy_boolVal true) (EvE.var l6)
    have := EvE.bin (EvE.var l64) hc (evalBin_f64_sub x cy)
    simpa [h] using this
  · have hg : EvE Gen.prog s dropIs0 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h] at hg0; exact hg0
    have hc : EvE Gen.prog s (.cond dropIs0 (.var 6) (.var 5)) (.f64 cx) :=
      EvE.cond hg (truthy_boolVal false) (EvE.var l5)
    have := EvE.bin (EvE.var l64) hc (evalBin_f64_sub x cx)
    simpa [h] using this

/-- The store-1 value `y - (drop==2 ? cy : cz)`. -/
theorem store1_val_eval (s : State) (d : Nat) (y cy cz : Nat)
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (l65 : s.locals 65 = some (.f64 y))
    (l6 : s.locals 6 = some (.f64 cy)) (l7 : s.locals 7 = some (.f64 cz))
    (hd : d < 2147483648) :
    EvE Gen.prog s (.bin .sub (some ⟨64, false⟩) (.var 65)
        (.cond dropIs2 (.var 6) (.var 7)))
      (.f64 (F64.subBits y (if d = 2 then cy else cz))) := by
  have hg0 := drop_eq_eval s d 2 hd (by decide) l57
  by_cases h : d = 2
  · have hg : EvE Gen.prog s dropIs2 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h] at hg0; exact hg0
    have hc : EvE Gen.prog s (.cond dropIs2 (.var 6) (.var 7)) (.f64 cy) :=
      EvE.cond hg (truthy_boolVal true) (EvE.var l6)
    have := EvE.bin (EvE.var l65) hc (evalBin_f64_sub y cy)
    simpa [h] using this
  · have hg : EvE Gen.prog s dropIs2 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h] at hg0; exact hg0
    have hc : EvE Gen.prog s (.cond dropIs2 (.var 6) (.var 7)) (.f64 cz) :=
      EvE.cond hg (truthy_boolVal false) (EvE.var l7)
    have := EvE.bin (EvE.var l65) hc (evalBin_f64_sub y cz)
    simpa [h] using this

/-- The whole loop-4 body (fallback projection of one vertex). -/
theorem proj4_body_exs (s : State) (qb : Nat) (qblk : Block) (pb po wb : Nat)
    (pblk : Block) (elem k d : Nat)
    (g : Nat → Nat) (cx cy cz : Nat)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 cx)) (l6 : s.locals 6 = some (.f64 cy))
    (l7 : s.locals 7 = some (.f64 cz))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (l60 : s.locals 60 = some (.int ⟨32, false⟩ k))
    (hq : s.mem qb = some qblk)
    (hmpts : s.mem pb = some pblk)
    (hmw : WCell s.mem wb pb po)
    (hload : PtsLoad s.mem qb elem qblk g)
    (hne : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hd : d < 2147483648)
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k + 0) * elem + elem ≤ qblk.length) (hb1' : (3 * k + 1) * elem + elem ≤ qblk.length)
    (hb2' : (3 * k + 2) * elem + elem ≤ qblk.length)
    (hk2u : 2 * k < 4294967296) (hk21u : 2 * k + 1 < 4294967296)
    (hp2d : po + (16 * k + 16) ≤ pblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (proj4Body elem) .normal s' ∧
      s'.mem pb = some (splice (splice pblk (po + 16 * k) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).1))
        (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).2)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧ s'.locals 7 = s.locals 7 ∧
      s'.locals 57 = s.locals 57 ∧ s'.locals 60 = s.locals 60 ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr qb 0) := EvE.var l0
  have hk60 : EvE Gen.prog s (.var 60) (.int ⟨32, false⟩ k) := EvE.var l60
  -- loads
  obtain ⟨s1, h1, l61, u1, hm1, hr1⟩ :=
    set_exs_untouched s 61 _ (.f64 (g (3 * k + 0)))
      (EvE.load (pts_idx_add0 s qb qblk elem 60 k (EvE.var l0) hq hk60 hk hb0) (hload _ hb0'))
  have hload1 : PtsLoad s1.mem qb elem qblk g := by rw [hm1]; exact hload
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by omega)]; exact l0
  have lk60s1 : s1.locals 60 = some (.int ⟨32, false⟩ k) := by rw [u1 60 (by omega)]; exact l60
  obtain ⟨s2, h2, l62, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 62 _ (.f64 (g (3 * k + 1)))
      (EvE.load (pts_idx_add1 s1 qb qblk elem 60 k (EvE.var l0s1)
        (by rw [hm1]; exact hq) (EvE.var lk60s1) hk hk1 hb1)
        (hload1 _ hb1'))
  have hload2 : PtsLoad s2.mem qb elem qblk g := by rw [hm2]; exact hload1
  have l0s2 : s2.locals 0 = some (.ptr qb 0) := by rw [u2 0 (by omega), u1 0 (by omega)]; exact l0
  have lk60s2 : s2.locals 60 = some (.int ⟨32, false⟩ k) := by
    rw [u2 60 (by omega), u1 60 (by omega)]; exact l60
  obtain ⟨s3, h3, l63, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 63 _ (.f64 (g (3 * k + 2)))
      (EvE.load (pts_idx_add2 s2 qb qblk elem 60 k (EvE.var l0s2)
        (by rw [hm2]; exact (by rw [hm1]; exact hq)) (EvE.var lk60s2) hk hk2 hb2)
        (hload2 _ hb2'))
  have l57s3 : s3.locals 57 = some (.int ⟨32, true⟩ d) := by
    rw [u3 57 (by omega), u2 57 (by omega), u1 57 (by omega)]; exact l57
  have l61s3 : s3.locals 61 = some (.f64 (g (3 * k + 0))) := by
    rw [u3 61 (by omega), u2 61 (by omega)]; exact l61
  have l62s3 : s3.locals 62 = some (.f64 (g (3 * k + 1))) := by
    rw [u3 62 (by omega)]; exact l62
  -- set 64
  obtain ⟨s4, h4, l64, u4, hm4, hr4⟩ :=
    cond_sel0_exs s3 d (g (3 * k + 0)) (g (3 * k + 1)) 64 l57s3 l61s3 l62s3 hd
  have l57s4 : s4.locals 57 = some (.int ⟨32, true⟩ d) := by rw [u4 57 (by omega)]; exact l57s3
  have l63s4 : s4.locals 63 = some (.f64 (g (3 * k + 2))) := by rw [u4 63 (by omega)]; exact l63
  have l62s4 : s4.locals 62 = some (.f64 (g (3 * k + 1))) := by rw [u4 62 (by omega)]; exact l62s3
  -- set 65
  obtain ⟨s5, h5, l65, u5, hm5, hr5⟩ :=
    cond_sel2_exs s4 d (g (3 * k + 1)) (g (3 * k + 2)) 65 l57s4 l62s4 l63s4 hd
  have l57s5 : s5.locals 57 = some (.int ⟨32, true⟩ d) := by rw [u5 57 (by omega)]; exact l57s4
  have l64s5 : s5.locals 64 = some (.f64 (if d = 0 then g (3 * k + 1) else g (3 * k))) := by
    rw [u5 64 (by omega)]; exact l64
  have l65s5 : s5.locals 65 = some (.f64 (if d = 2 then g (3 * k + 1) else g (3 * k + 2))) := l65
  have l4s5 : s5.locals 4 = some (.ptr wb 0) := by
    rw [u5 4 (by omega), u4 4 (by omega), u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]; exact l4
  have l5s5 : s5.locals 5 = some (.f64 cx) := by
    rw [u5 5 (by omega), u4 5 (by omega), u3 5 (by omega), u2 5 (by omega), u1 5 (by omega)]; exact l5
  have l6s5 : s5.locals 6 = some (.f64 cy) := by
    rw [u5 6 (by omega), u4 6 (by omega), u3 6 (by omega), u2 6 (by omega), u1 6 (by omega)]; exact l6
  have l7s5 : s5.locals 7 = some (.f64 cz) := by
    rw [u5 7 (by omega), u4 7 (by omega), u3 7 (by omega), u2 7 (by omega), u1 7 (by omega)]; exact l7
  have l60s5 : s5.locals 60 = some (.int ⟨32, false⟩ k) := by
    rw [u5 60 (by omega), u4 60 (by omega), u3 60 (by omega), u2 60 (by omega), u1 60 (by omega)]
    exact l60
  have hm5' : s5.mem = s.mem := by rw [hm5, hm4, hm3, hm2, hm1]
  have hr5' : s5.ro = s.ro := by rw [hr5, hr4, hr3, hr2, hr1]
  -- store 0
  have hmw5W : WCell s5.mem wb pb po := by
    rw [hm5']; exact hmw
  obtain ⟨t5, hmw5⟩ := hmw5W
  have hmpts5 : s5.mem pb = some pblk := by rw [hm5']; exact hmpts
  have hidx0 := p2d_index0 s5 wb pb po t5 pblk k 60 l4s5 l60s5 hmw5 hmpts5 hpb hpo hk2u
    (by omega : po + (2 * k) * 8 ≤ pblk.length)
  have hval0 : EvE Gen.prog s5 (.bin .sub (some ⟨64, false⟩) (.var 64)
      (.cond dropIs0 (.var 6) (.var 5)))
      (.f64 (fallbackStep d g k (cx, cy, cz)).1) := by
    rw [fallbackStep_fst]
    exact store0_val_eval s5 d _ cx cy l57s5 l64s5 l5s5 l6s5 hd
  let b1 : Block := splice pblk (po + 16 * k) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).1)
  have hopen : po + 16 * k + 8 ≤ pblk.length := by omega
  let s6 : State := { s5 with mem := s5.mem.upd pb b1 }
  have h6 : ExS Gen.prog s5
      (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx0 60) 8)
        (.bin .sub (some ⟨64, false⟩) (.var 64) (.cond dropIs0 (.var 6) (.var 5))))
      .normal s6 := by
    unfold p2dIdx0
    exact p2d_store_at s5 pb pblk (po + 16 * k) _ _ _ hidx0 hval0
      (by rw [hr5']; exact hro) (by rw [hm5']; exact hmpts) hopen
  -- store 1 (from s6)
  have l4s6 : s6.locals 4 = some (.ptr wb 0) := l4s5
  have l60s6 : s6.locals 60 = some (.int ⟨32, false⟩ k) := l60s5
  have l57s6 : s6.locals 57 = some (.int ⟨32, true⟩ d) := l57s5
  have l65s6 : s6.locals 65 = some (.f64 (if d = 2 then g (3 * k + 1) else g (3 * k + 2))) := l65s5
  have l6s6 : s6.locals 6 = some (.f64 cy) := l6s5
  have l7s6 : s6.locals 7 = some (.f64 cz) := l7s5
  have hpb1 : s6.mem pb = some b1 := by
    show (s5.mem.upd pb b1) pb = _; exact Mem.upd_same s5.mem pb b1
  have hwb1W : WCell s6.mem wb pb po :=
    WCell_step (m := s5.mem) (Y := pblk) (X := b1) ⟨t5, hmw5⟩ hne
      (fun b hb => by show (s5.mem.upd pb b1) b = s5.mem b; rw [Mem.upd_ne _ _ hb])
      hmpts5 hpb1 (fun h8 => splice_prefix8 pblk _ (po + 16 * k) (by omega) (by omega))
  obtain ⟨t6, hwb1⟩ := hwb1W
  have hlen1 : b1.length = pblk.length :=
    splice_length pblk (po + 16 * k) _ (by rw [encodeLE_length]; omega)
  have hidx1 := p2d_index1 s6 wb pb po t6 b1 k 60 l4s6 l60s6 hwb1 hpb1 hpb hpo hk2u hk21u
    (by rw [hlen1]; omega)
  have hval1 : EvE Gen.prog s6 (.bin .sub (some ⟨64, false⟩) (.var 65)
      (.cond dropIs2 (.var 6) (.var 7)))
      (.f64 (fallbackStep d g k (cx, cy, cz)).2) := by
    rw [fallbackStep_snd]
    exact store1_val_eval s6 d _ cy cz l57s6 l65s6 l6s6 l7s6 hd
  let b2 : Block := splice b1 (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k (cx, cy, cz)).2)
  let s7 : State := { s6 with mem := s6.mem.upd pb b2 }
  have h7 : ExS Gen.prog s6
      (.store .f64 (.index (.load .ptr (.field (.var 4) 0)) (p2dIdx1 60) 8)
        (.bin .sub (some ⟨64, false⟩) (.var 65) (.cond dropIs2 (.var 6) (.var 7))))
      .normal s7 := by
    unfold p2dIdx1
    exact p2d_store_at s6 pb b1 (po + 16 * k + 8) _ _ _ hidx1 hval1
      (by show s5.ro = false; rw [hr5']; exact hro) hpb1 (by omega)
  refine ⟨s7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold proj4Body
    exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5 (ExS.seq h6 h7)))))
  · show (s6.mem.upd pb b2) pb = _
    rw [Mem.upd_same]
  · show s5.locals 0 = s.locals 0
    rw [u5 0 (by omega), u4 0 (by omega), u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]
  · show s5.locals 1 = s.locals 1
    rw [u5 1 (by omega), u4 1 (by omega), u3 1 (by omega), u2 1 (by omega), u1 1 (by omega)]
  · show s5.locals 4 = s.locals 4
    rw [u5 4 (by omega), u4 4 (by omega), u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]
  · show s5.locals 5 = s.locals 5
    rw [u5 5 (by omega), u4 5 (by omega), u3 5 (by omega), u2 5 (by omega), u1 5 (by omega)]
  · show s5.locals 6 = s.locals 6
    rw [u5 6 (by omega), u4 6 (by omega), u3 6 (by omega), u2 6 (by omega), u1 6 (by omega)]
  · show s5.locals 7 = s.locals 7
    rw [u5 7 (by omega), u4 7 (by omega), u3 7 (by omega), u2 7 (by omega), u1 7 (by omega)]
  · show s5.locals 57 = s.locals 57
    rw [u5 57 (by omega), u4 57 (by omega), u3 57 (by omega), u2 57 (by omega), u1 57 (by omega)]
  · show s5.locals 60 = s.locals 60
    rw [u5 60 (by omega), u4 60 (by omega), u3 60 (by omega), u2 60 (by omega), u1 60 (by omega)]
  · intro b hb
    show (s6.mem.upd pb b2) b = s.mem b
    rw [Mem.upd_ne s6.mem b2 hb]
    show (s5.mem.upd pb b1) b = s.mem b
    rw [Mem.upd_ne s5.mem b1 (by omega), hm5']
  · show s5.ro = s.ro
    rw [hr5']

/-! ### Loop 4: step and guard -/

def proj4Step : Stmt :=
  .set 60 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 60)) (.const (.int ⟨32, false⟩ 1))))

theorem proj4Step_exs (s : State) (i : Nat) (hi : i + 1 < 4294967296)
    (l60 : s.locals 60 = some (.int ⟨32, false⟩ i)) :
    ∃ s2, ExS Gen.prog s proj4Step .normal s2 ∧
      s2.locals 60 = some (.int ⟨32, false⟩ (i + 1)) ∧
      (∀ k, k ≠ 60 → s2.locals k = s.locals k) ∧ s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 60)) (.int ⟨32, false⟩ i) :=
    EvE.cast (EvE.var l60) (cast_u32 i (by omega))
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 60)) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.bin hc (EvE.const _) (add_u32 i 1 hi)
  have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 60)) (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.cast hadd (cast_u32 (i + 1) hi)
  refine ⟨{ s with locals := s.locals.upd 60 (.int ⟨32, false⟩ (i + 1)) },
    ExS.set hcast, ?_, ?_, rfl, rfl⟩
  · show (if (60 : Nat) = 60 then some (Val.int (IntTy.mk 32 false) (i + 1))
      else s.locals 60) = some (Val.int (IntTy.mk 32 false) (i + 1))
    rw [if_pos rfl]
  · intro k hk
    show (if k = 60 then some (Val.int (IntTy.mk 32 false) (i + 1)) else s.locals k)
      = s.locals k
    rw [if_neg hk]

theorem proj4_guard_eval (s : State) (n i : Nat)
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l60 : s.locals 60 = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
      (boolVal (decide (i < n))) :=
  EvE.bin (EvE.var l60) (EvE.var l1) (lt_u32 i n)

/-! ### Fallback store fold -/

/-- `p2d` block after `t` fallback-store iterations. -/
def fbBlock (oblk : Block) (po d : Nat) (g : Nat → Nat) (c : Nat × Nat × Nat) : Nat → Block
  | 0 => oblk
  | t + 1 =>
    let v := fallbackStep d g t c
    splice (splice (fbBlock oblk po d g c t) (po + 16 * t) (encodeLE 8 v.1))
      (po + 16 * t + 8) (encodeLE 8 v.2)

theorem fbBlock_zero (oblk : Block) (po d : Nat) (g : Nat → Nat) (c : Nat × Nat × Nat) :
    fbBlock oblk po d g c 0 = oblk := rfl

theorem splice2_length (blk : Block) (o1 o2 : Nat) (a b : Block)
    (h1 : o1 + a.length ≤ blk.length) (h2 : o2 + b.length ≤ blk.length) :
    (splice (splice blk o1 a) o2 b).length = blk.length := by
  have l1 : (splice blk o1 a).length = blk.length := splice_length blk o1 a h1
  rw [splice_length (splice blk o1 a) o2 b (by rw [l1]; exact h2), l1]

theorem fbBlock_length (oblk : Block) (po d : Nat) (g : Nat → Nat) (c : Nat × Nat × Nat)
    (n t : Nat) (h : po + 16 * n + 16 ≤ oblk.length) (ht : t ≤ n) :
    (fbBlock oblk po d g c t).length = oblk.length := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have ihk : (fbBlock oblk po d g c k).length = oblk.length := ih (by omega)
    show (splice (splice (fbBlock oblk po d g c k) (po + 16 * k)
        (encodeLE 8 (fallbackStep d g k c).1))
      (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k c).2)).length = oblk.length
    rw [splice2_length (fbBlock oblk po d g c k) (po + 16 * k) (po + 16 * k + 8) _ _
      (by rw [ihk, encodeLE_length]; omega)
      (by rw [ihk, encodeLE_length]; omega), ihk]


/-! ### Loop 4: the loop -/

def Proj4Inv (mem0 : Mem) (qb : Nat) (qblk : Block) (pb po wb : Nat) (pblk : Block)
    (n d : Nat) (g : Nat → Nat) (c : Nat × Nat × Nat) (m : Nat) (s : State) : Prop :=
  m ≤ n ∧
  s.locals 0 = some (.ptr qb 0) ∧
  s.locals 1 = some (.int ⟨32, false⟩ n) ∧
  s.locals 4 = some (.ptr wb 0) ∧
  s.locals 5 = some (.f64 c.1) ∧ s.locals 6 = some (.f64 c.2.1) ∧
  s.locals 7 = some (.f64 c.2.2) ∧
  s.locals 57 = some (.int ⟨32, true⟩ d) ∧
  s.locals 60 = some (.int ⟨32, false⟩ (n - m)) ∧
  s.mem qb = some qblk ∧
  s.mem pb = some (fbBlock pblk po d g c (n - m)) ∧
  WCell s.mem wb pb po ∧
  (∀ b, b ≠ pb → s.mem b = mem0 b) ∧
  s.ro = false

/-- Loop 4: fallback store loop writes `w->p2d[0..n)` as `fbBlock`. -/
theorem proj4_loop (elem : Nat) (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n d : Nat) (c : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (_hn2 : 2 * n + 1 < 4294967296)
    (hd : d < 2147483648)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoad mem qb elem qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * elem ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (l60 : s.locals 60 = some (.int ⟨32, false⟩ 0))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po)
    (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (proj4Body elem) .brk) proj4Step) .normal sf ∧
      sf.locals 60 = some (.int ⟨32, false⟩ n) ∧
      sf.mem qb = some qblk ∧
      sf.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell sf.mem wb pb po ∧
      (∀ b, b ≠ pb → sf.mem b = s.mem b) ∧
      sf.ro = false := by
  let P : Nat → State → Prop := Proj4Inv s.mem qb qblk pb po wb pblk n d g c
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, l0, l1, l4, l5, l6, l7, l57, ?_, mqb, ?_, mwb, ?_, hro⟩
    · rw [show n - n = 0 from by omega]; exact l60
    · rw [show n - n = 0 from by omega]; rw [fbBlock_zero]; exact mpb
    · intro b hb; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (proj4Body elem) .brk) .normal sA ∧
      ExS Gen.prog sA proj4Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s57, s60, smq, smp, smw, hunt0, sro⟩ := hs
    let k : Nat := n - (m + 1)
    have hkn : k < n := by omega
    have hk1 : k + 1 < 4294967296 := by omega
    have hk3 : 3 * k < 4294967296 := by omega
    have hk31 : 3 * k + 1 < 4294967296 := by omega
    have hk32 : 3 * k + 2 < 4294967296 := by omega
    have hk2u : 2 * k < 4294967296 := by omega
    have hk21u : 2 * k + 1 < 4294967296 := by omega
    have hb0 : (3 * k + 0) * elem + elem ≤ qblk.length := by
      have := hbq ((3 * k + 0) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * k + 1) * elem + elem ≤ qblk.length := by
      have := hbq ((3 * k + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * k + 2) * elem + elem ≤ qblk.length := by
      have := hbq ((3 * k + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hlenB : (fbBlock pblk po d g c k).length = pblk.length :=
      fbBlock_length pblk po d g c n k hpb_len (by omega)
    have hp2d : po + (16 * k + 16) ≤ (fbBlock pblk po d g c k).length := by
      rw [hlenB]; omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (boolVal true) := by
      have h := proj4_guard_eval st n k s1l (by simpa [k] using s60)
      rw [decide_eq_true_eq.mpr hkn] at h
      exact h
    have hloadst : PtsLoad st.mem qb elem qblk g := hload st.mem smq
    obtain ⟨sA, hbody, hmA_pb, a0, a1, a4, a5, a6, a7, a57, a60, huntA, hroA⟩ :=
      proj4_body_exs st qb qblk pb po wb (fbBlock pblk po d g c k)
        elem k d g c.1 c.2.1 c.2.2 s0 s4 s5 s6 s7 s57 (by simpa [k] using s60)
        smq smp smw hloadst hwbpb hpb hpo hd hk3 hk31 hk32 hb0 hb1 hb2 hk2u hk21u hp2d sro
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (proj4Body elem) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    obtain ⟨sB, hinc, l60B, huntB, hmB, hroB⟩ :=
      proj4Step_exs sA k hk1 (by rw [a60]; simpa [k] using s60)
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfb : (splice (splice (fbBlock pblk po d g c k) (po + 16 * k)
        (encodeLE 8 (fallbackStep d g k c).1))
        (po + 16 * k + 8) (encodeLE 8 (fallbackStep d g k c).2))
        = fbBlock pblk po d g c (k + 1) := rfl
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [huntB 0 (by omega), a0]; exact s0
    · rw [huntB 1 (by omega), a1]; exact s1l
    · rw [huntB 4 (by omega), a4]; exact s4
    · rw [huntB 5 (by omega), a5]; exact s5
    · rw [huntB 6 (by omega), a6]; exact s6
    · rw [huntB 7 (by omega), a7]; exact s7
    · rw [huntB 57 (by omega), a57]; exact s57
    · rw [l60B]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]; rw [huntA qb hqbpb]; exact smq
    · rw [hmB, hmA_pb, hfb]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]
      exact WCell_step smw hwbpb huntA smp hmA_pb (fun h8 => by
        rw [splice2_prefix8 _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [encodeLE_length]; omega)])
    · intro b hb; rw [hmB, huntA b hb]; exact hunt0 b hb
    · rw [hroB, hroA]; exact sro
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 60) (.var 1)) (proj4Body elem) .brk) .brk s1 ∧
      s1.locals 60 = some (.int ⟨32, false⟩ n) ∧
      s1.mem qb = some qblk ∧
      s1.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell s1.mem wb pb po ∧
      (∀ b, b ≠ pb → s1.mem b = s.mem b) ∧ s1.ro = false := by
    intro st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s57, s60, smq, smp, smw, hunt0, sro⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 60) (.var 1))
        (boolVal false) := by
      have h := proj4_guard_eval st n (n - 0) s1l (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, ?_, ?_, sro⟩
    · rw [show n - 0 = n from by omega] at s60; exact s60
    · exact smq
    · rw [show n - 0 = n from by omega] at smp; exact smp
    · exact smw
    · exact hunt0
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 60 = some (.int ⟨32, false⟩ n) ∧
      st.mem qb = some qblk ∧
      st.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell st.mem wb pb po ∧
      (∀ b, b ≠ pb → st.mem b = s.mem b) ∧ st.ro = false)
    (n := n) (s := s) hinv0 hstep hexit


/-! ### Loop 2 (in-plane projection stores) -/

/-- Body of `tobj_tess_project_{f,d}_loop2`: project vertex `k = local 40` onto
the `(u,v)` basis and store two doubles into `w->p2d`. -/
def proj2Body (elem : Nat) : Stmt :=
  .seq
    (.set 41 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 0)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        elem))
      (.var 5)))
  (.seq
    (.set 42 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        elem))
      (.var 6)))
  (.seq
    (.set 43 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
        elem))
      (.var 7)))
  (.seq
    (.store .f64
      (.index (.load .ptr (.field (.var 4) 0))
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
        8)
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 34))
          (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 35)))
        (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 36))))
    (.store .f64
      (.index (.load .ptr (.field (.var 4) 0))
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        8)
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 37))
          (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 38)))
        (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 39)))))))

/-- `_f` loop-2 body (4-byte `float` loads). -/
def proj2BodyF (elem : Nat) : Stmt :=
  .seq
    (.set 41 (.bin .sub (some ⟨64, false⟩)
      (.load .f32 (.index (.var 0)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        elem))
      (.var 5)))
  (.seq
    (.set 42 (.bin .sub (some ⟨64, false⟩)
      (.load .f32 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        elem))
      (.var 6)))
  (.seq
    (.set 43 (.bin .sub (some ⟨64, false⟩)
      (.load .f32 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
        elem))
      (.var 7)))
  (.seq
    (.store .f64
      (.index (.load .ptr (.field (.var 4) 0))
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
        8)
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 34))
          (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 35)))
        (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 36))))
    (.store .f64
      (.index (.load .ptr (.field (.var 4) 0))
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        8)
      (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 37))
          (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 38)))
        (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 39)))))))

theorem proj2BodyF_ast : Gen.tobj_tess_project_f_loop2 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1)) (proj2BodyF 4) .brk)
      (.set 40 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 40)) (.const (.int ⟨32, false⟩ 1))))) := rfl

theorem proj2BodyD_ast : Gen.tobj_tess_project_d_loop2 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1)) (proj2Body 8) .brk)
      (.set 40 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
        (.cast ⟨32, false⟩ (.var 40)) (.const (.int ⟨32, false⟩ 1))))) := rfl

/-- In-plane projection of vertex `k`: `(u·(p-c), v·(p-c))`. -/
def projXY (g : Nat → Nat) (k : Nat) (cx cy cz ux uy uz vx vy vz : Nat) : Nat × Nat :=
  let dx := F64.subBits (g (3 * k)) cx
  let dy := F64.subBits (g (3 * k + 1)) cy
  let dz := F64.subBits (g (3 * k + 2)) cz
  (F64.addBits (F64.addBits (F64.mulBits dx ux) (F64.mulBits dy uy)) (F64.mulBits dz uz),
   F64.addBits (F64.addBits (F64.mulBits dx vx) (F64.mulBits dy vy)) (F64.mulBits dz vz))

/-- `p2d` block after `t` in-plane projection iterations. -/
def ipBlock (oblk : Block) (po : Nat) (g : Nat → Nat)
    (c : Nat × Nat × Nat) (u : Nat × Nat × Nat) (v : Nat × Nat × Nat) : Nat → Block
  | 0 => oblk
  | t + 1 =>
    let p := projXY g t c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2
    splice (splice (ipBlock oblk po g c u v t) (po + 16 * t) (encodeLE 8 p.1))
      (po + 16 * t + 8) (encodeLE 8 p.2)

theorem ipBlock_zero (oblk : Block) (po : Nat) (g : Nat → Nat)
    (c u v : Nat × Nat × Nat) : ipBlock oblk po g c u v 0 = oblk := rfl

theorem ipBlock_length (oblk : Block) (po : Nat) (g : Nat → Nat)
    (c u v : Nat × Nat × Nat) (n t : Nat) (h : po + 16 * n + 16 ≤ oblk.length) (ht : t ≤ n) :
    (ipBlock oblk po g c u v t).length = oblk.length := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have ihk : (ipBlock oblk po g c u v k).length = oblk.length := ih (by omega)
    show (splice (splice (ipBlock oblk po g c u v k) (po + 16 * k)
        (encodeLE 8 (projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).1))
      (po + 16 * k + 8) (encodeLE 8 (projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).2)).length
      = oblk.length
    rw [splice2_length (ipBlock oblk po g c u v k) (po + 16 * k) (po + 16 * k + 8) _ _
      (by rw [ihk, encodeLE_length]; omega)
      (by rw [ihk, encodeLE_length]; omega), ihk]

def proj2Step : Stmt :=
  .set 40 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
    (.cast ⟨32, false⟩ (.var 40)) (.const (.int ⟨32, false⟩ 1))))

theorem proj2Step_exs (s : State) (i : Nat) (hi : i + 1 < 4294967296)
    (l40 : s.locals 40 = some (.int ⟨32, false⟩ i)) :
    ∃ s2, ExS Gen.prog s proj2Step .normal s2 ∧
      s2.locals 40 = some (.int ⟨32, false⟩ (i + 1)) ∧
      (∀ k, k ≠ 40 → s2.locals k = s.locals k) ∧ s2.mem = s.mem ∧ s2.ro = s.ro := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.var 40)) (.int ⟨32, false⟩ i) :=
    EvE.cast (EvE.var l40) (cast_u32 i (by omega))
  have hadd : EvE Gen.prog s (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 40)) (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.bin hc (EvE.const _) (add_u32 i 1 hi)
  have hcast : EvE Gen.prog s (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.var 40)) (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, false⟩ (i + 1)) :=
    EvE.cast hadd (cast_u32 (i + 1) hi)
  refine ⟨{ s with locals := s.locals.upd 40 (.int ⟨32, false⟩ (i + 1)) },
    ExS.set hcast, ?_, ?_, rfl, rfl⟩
  · show (if (40 : Nat) = 40 then some (Val.int (IntTy.mk 32 false) (i + 1))
      else s.locals 40) = some (Val.int (IntTy.mk 32 false) (i + 1))
    rw [if_pos rfl]
  · intro k hk
    show (if k = 40 then some (Val.int (IntTy.mk 32 false) (i + 1)) else s.locals k)
      = s.locals k
    rw [if_neg hk]

theorem proj2_guard_eval (s : State) (n i : Nat)
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l40 : s.locals 40 = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog s (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
      (boolVal (decide (i < n))) :=
  EvE.bin (EvE.var l40) (EvE.var l1) (lt_u32 i n)


/-- One body iteration of loop 2 (in-plane projection). -/
theorem proj2_body_exs (s : State) (qb : Nat) (qblk : Block) (pb po wb : Nat)
    (pblk : Block) (elem k n : Nat)
    (g : Nat → Nat) (cx cy cz ux uy uz vx vy vz : Nat)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 cx)) (l6 : s.locals 6 = some (.f64 cy))
    (l7 : s.locals 7 = some (.f64 cz))
    (l34 : s.locals 34 = some (.f64 ux)) (l35 : s.locals 35 = some (.f64 uy))
    (l36 : s.locals 36 = some (.f64 uz))
    (l37 : s.locals 37 = some (.f64 vx)) (l38 : s.locals 38 = some (.f64 vy))
    (l39 : s.locals 39 = some (.f64 vz))
    (l40 : s.locals 40 = some (.int ⟨32, false⟩ k))
    (hq : s.mem qb = some qblk)
    (hmpts : s.mem pb = some pblk)
    (hmw : WCell s.mem wb pb po)
    (hload : PtsLoad s.mem qb elem qblk g)
    (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hk : 3 * k < 4294967296) (hk1 : 3 * k + 1 < 4294967296)
    (hk2 : 3 * k + 2 < 4294967296)
    (hb0' : (3 * k + 0) * elem + elem ≤ qblk.length) (hb1' : (3 * k + 1) * elem + elem ≤ qblk.length)
    (hb2' : (3 * k + 2) * elem + elem ≤ qblk.length)
    (hk2u : 2 * k < 4294967296) (hk21u : 2 * k + 1 < 4294967296)
    (hp2d : po + (16 * k + 16) ≤ pblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (proj2Body elem) .normal s' ∧
      s'.mem pb = some (splice (splice pblk (po + 16 * k)
        (encodeLE 8 (projXY g k cx cy cz ux uy uz vx vy vz).1))
        (po + 16 * k + 8) (encodeLE 8 (projXY g k cx cy cz ux uy uz vx vy vz).2)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.locals 6 = s.locals 6 ∧ s'.locals 7 = s.locals 7 ∧
      s'.locals 34 = s.locals 34 ∧ s'.locals 35 = s.locals 35 ∧ s'.locals 36 = s.locals 36 ∧
      s'.locals 37 = s.locals 37 ∧ s'.locals 38 = s.locals 38 ∧ s'.locals 39 = s.locals 39 ∧
      s'.locals 40 = s.locals 40 ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv0 : EvE Gen.prog s (.var 0) (.ptr qb 0) := EvE.var l0
  have hk40 : EvE Gen.prog s (.var 40) (.int ⟨32, false⟩ k) := EvE.var l40
  have hld0 : EvE Gen.prog s (.load .f64 (.index (.var 0)
      (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
      elem)) (.f64 (g (3 * k))) :=
    EvE.load (pts_idx_mul s qb qblk elem 40 k hv0 hq hk40 hk hb0) (hload _ hb0')
  have hdx : EvE Gen.prog s (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 0)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        elem)) (.var 5)) (.f64 (F64.subBits (g (3 * k)) cx)) :=
    EvE.bin hld0 (EvE.var l5) (evalBin_f64_sub_t _ _)
  obtain ⟨s1, h1, l41, u1, hm1, hr1⟩ := set_exs_untouched s 41 _ _ hdx
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by omega)]; exact l0
  have l40s1 : s1.locals 40 = some (.int ⟨32, false⟩ k) := by rw [u1 40 (by omega)]; exact l40
  have hq1 : s1.mem qb = some qblk := by rw [hm1]; exact hq
  have hload1m : PtsLoad s1.mem qb elem qblk g := by rw [hm1]; exact hload
  have hld1 : EvE Gen.prog s1 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
      elem)) (.f64 (g (3 * k + 1))) :=
    EvE.load (pts_idx_add1 s1 qb qblk elem 40 k (EvE.var l0s1) hq1 (EvE.var l40s1) hk hk1 hb1)
      (hload1m _ hb1')
  have hdy : EvE Gen.prog s1 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
        elem)) (.var 6)) (.f64 (F64.subBits (g (3 * k + 1)) cy)) :=
    EvE.bin hld1 (EvE.var (by rw [u1 6 (by omega)]; exact l6)) (evalBin_f64_sub_t _ _)
  obtain ⟨s2, h2, l42, u2, hm2, hr2⟩ := set_exs_untouched s1 42 _ _ hdy
  have l0s2 : s2.locals 0 = some (.ptr qb 0) := by rw [u2 0 (by omega), u1 0 (by omega)]; exact l0
  have l40s2 : s2.locals 40 = some (.int ⟨32, false⟩ k) := by
    rw [u2 40 (by omega), u1 40 (by omega)]; exact l40
  have hq2 : s2.mem qb = some qblk := by rw [hm2, hm1]; exact hq
  have hload2m : PtsLoad s2.mem qb elem qblk g := by rw [hm2]; exact hload1m
  have hld2 : EvE Gen.prog s2 (.load .f64 (.index (.var 0)
      (.bin .add (some ⟨32, false⟩)
        (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
      elem)) (.f64 (g (3 * k + 2))) :=
    EvE.load (pts_idx_add2 s2 qb qblk elem 40 k (EvE.var l0s2) hq2 (EvE.var l40s2) hk hk2 hb2)
      (hload2m _ hb2')
  have hdz : EvE Gen.prog s2 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 0)
        (.bin .add (some ⟨32, false⟩)
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))) (.var 40))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
        elem)) (.var 7)) (.f64 (F64.subBits (g (3 * k + 2)) cz)) :=
    EvE.bin hld2 (EvE.var (by rw [u2 7 (by omega), u1 7 (by omega)]; exact l7))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s3, h3, l43, u3, hm3, hr3⟩ := set_exs_untouched s2 43 _ _ hdz
  have l41s3 : s3.locals 41 = some (.f64 (F64.subBits (g (3 * k)) cx)) := by
    rw [u3 41 (by omega), u2 41 (by omega)]; exact l41
  have l42s3 : s3.locals 42 = some (.f64 (F64.subBits (g (3 * k + 1)) cy)) := by
    rw [u3 42 (by omega)]; exact l42
  have l43s3 : s3.locals 43 = some (.f64 (F64.subBits (g (3 * k + 2)) cz)) := l43
  have l34s3 : s3.locals 34 = some (.f64 ux) := by
    rw [u3 34 (by omega), u2 34 (by omega), u1 34 (by omega)]; exact l34
  have l35s3 : s3.locals 35 = some (.f64 uy) := by
    rw [u3 35 (by omega), u2 35 (by omega), u1 35 (by omega)]; exact l35
  have l36s3 : s3.locals 36 = some (.f64 uz) := by
    rw [u3 36 (by omega), u2 36 (by omega), u1 36 (by omega)]; exact l36
  have l37s3 : s3.locals 37 = some (.f64 vx) := by
    rw [u3 37 (by omega), u2 37 (by omega), u1 37 (by omega)]; exact l37
  have l38s3 : s3.locals 38 = some (.f64 vy) := by
    rw [u3 38 (by omega), u2 38 (by omega), u1 38 (by omega)]; exact l38
  have l39s3 : s3.locals 39 = some (.f64 vz) := by
    rw [u3 39 (by omega), u2 39 (by omega), u1 39 (by omega)]; exact l39
  have l4s3 : s3.locals 4 = some (.ptr wb 0) := by
    rw [u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]; exact l4
  have l40s3 : s3.locals 40 = some (.int ⟨32, false⟩ k) := by
    rw [u3 40 (by omega), u2 40 (by omega), u1 40 (by omega)]; exact l40
  have hm3' : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  have hr3' : s3.ro = s.ro := by rw [hr3, hr2, hr1]
  have hval0 : EvE Gen.prog s3 (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 34))
        (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 35)))
      (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 36)))
      (.f64 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) ux)
        (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) uy))
        (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) uz))) :=
    EvE.bin (EvE.bin
      (EvE.bin (EvE.var l41s3) (EvE.var l34s3) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l42s3) (EvE.var l35s3) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _))
      (EvE.bin (EvE.var l43s3) (EvE.var l36s3) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _)
  have hmw3W : WCell s3.mem wb pb po := by rw [hm3']; exact hmw
  obtain ⟨t3, hmw3⟩ := hmw3W
  have hmpts3 : s3.mem pb = some pblk := by rw [hm3']; exact hmpts
  have hidx0 := p2d_index0 s3 wb pb po t3 pblk k 40 l4s3 l40s3 hmw3 hmpts3 hpb hpo hk2u
    (by omega : po + (2 * k) * 8 ≤ pblk.length)
  let b1 : Block := splice pblk (po + 16 * k)
    (encodeLE 8 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) ux)
      (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) uy))
      (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) uz)))
  let s4 : State := { s3 with mem := s3.mem.upd pb b1 }
  have hst0 : ExS Gen.prog s3
      (.store .f64
        (.index (.load .ptr (.field (.var 4) 0))
          (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
          8)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 34))
            (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 35)))
          (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 36))))
      .normal s4 :=
    p2d_store_at s3 pb pblk (po + 16 * k) _ _ _ hidx0 hval0
      (by rw [hr3']; exact hro) hmpts3 (by omega)
  have l4s4 : s4.locals 4 = some (.ptr wb 0) := l4s3
  have l40s4 : s4.locals 40 = some (.int ⟨32, false⟩ k) := l40s3
  have l41s4 : s4.locals 41 = some (.f64 (F64.subBits (g (3 * k)) cx)) := l41s3
  have l42s4 : s4.locals 42 = some (.f64 (F64.subBits (g (3 * k + 1)) cy)) := l42s3
  have l43s4 : s4.locals 43 = some (.f64 (F64.subBits (g (3 * k + 2)) cz)) := l43s3
  have l37s4 : s4.locals 37 = some (.f64 vx) := l37s3
  have l38s4 : s4.locals 38 = some (.f64 vy) := l38s3
  have l39s4 : s4.locals 39 = some (.f64 vz) := l39s3
  have hval1 : EvE Gen.prog s4 (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 37))
        (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 38)))
      (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 39)))
      (.f64 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) vx)
        (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) vy))
        (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) vz))) :=
    EvE.bin (EvE.bin
      (EvE.bin (EvE.var l41s4) (EvE.var l37s4) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l42s4) (EvE.var l38s4) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _))
      (EvE.bin (EvE.var l43s4) (EvE.var l39s4) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _)
  have hpb1 : s4.mem pb = some b1 := Mem.upd_same s3.mem pb b1
  have hwb1W : WCell s4.mem wb pb po :=
    WCell_step (m := s3.mem) (Y := pblk) (X := b1) ⟨t3, hmw3⟩ hwbpb
      (fun b hb => by show (s3.mem.upd pb b1) b = s3.mem b; rw [Mem.upd_ne _ _ hb])
      hmpts3 hpb1 (fun h8 => splice_prefix8 pblk _ (po + 16 * k) (by omega) (by omega))
  obtain ⟨t4, hwb1⟩ := hwb1W
  have hlen1 : b1.length = pblk.length := splice_length pblk (po + 16 * k) _ (by rw [encodeLE_length]; omega)
  have hidx1 := p2d_index1 s4 wb pb po t4 b1 k 40 l4s4 l40s4 hwb1 hpb1 hpb hpo hk2u hk21u
    (by rw [hlen1]; omega)
  let b2 : Block := splice b1 (po + 16 * k + 8)
    (encodeLE 8 (F64.addBits (F64.addBits (F64.mulBits (F64.subBits (g (3 * k)) cx) vx)
      (F64.mulBits (F64.subBits (g (3 * k + 1)) cy) vy))
      (F64.mulBits (F64.subBits (g (3 * k + 2)) cz) vz)))
  let s5f : State := { s4 with mem := s4.mem.upd pb b2 }
  have hst1 : ExS Gen.prog s4
      (.store .f64
        (.index (.load .ptr (.field (.var 4) 0))
          (.bin .add (some ⟨32, false⟩)
            (.bin .mul (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.var 40))
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
          8)
        (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 41) (.var 37))
            (.bin .mul (some ⟨64, false⟩) (.var 42) (.var 38)))
          (.bin .mul (some ⟨64, false⟩) (.var 43) (.var 39))))
      .normal s5f :=
    p2d_store_at s4 pb b1 (po + 16 * k + 8) _ _ _ hidx1 hval1
      (by show s3.ro = false; rw [hr3']; exact hro) hpb1 (by omega)
  refine ⟨s5f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold proj2Body
    exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq hst0 hst1)))
  · show (s4.mem.upd pb b2) pb = _
    rw [Mem.upd_same]
    rfl
  · show s3.locals 0 = s.locals 0; rw [u3 0 (by omega), u2 0 (by omega), u1 0 (by omega)]
  · show s3.locals 1 = s.locals 1; rw [u3 1 (by omega), u2 1 (by omega), u1 1 (by omega)]
  · show s3.locals 4 = s.locals 4; rw [u3 4 (by omega), u2 4 (by omega), u1 4 (by omega)]
  · show s3.locals 5 = s.locals 5; rw [u3 5 (by omega), u2 5 (by omega), u1 5 (by omega)]
  · show s3.locals 6 = s.locals 6; rw [u3 6 (by omega), u2 6 (by omega), u1 6 (by omega)]
  · show s3.locals 7 = s.locals 7; rw [u3 7 (by omega), u2 7 (by omega), u1 7 (by omega)]
  · show s3.locals 34 = s.locals 34; rw [u3 34 (by omega), u2 34 (by omega), u1 34 (by omega)]
  · show s3.locals 35 = s.locals 35; rw [u3 35 (by omega), u2 35 (by omega), u1 35 (by omega)]
  · show s3.locals 36 = s.locals 36; rw [u3 36 (by omega), u2 36 (by omega), u1 36 (by omega)]
  · show s3.locals 37 = s.locals 37; rw [u3 37 (by omega), u2 37 (by omega), u1 37 (by omega)]
  · show s3.locals 38 = s.locals 38; rw [u3 38 (by omega), u2 38 (by omega), u1 38 (by omega)]
  · show s3.locals 39 = s.locals 39; rw [u3 39 (by omega), u2 39 (by omega), u1 39 (by omega)]
  · show s3.locals 40 = s.locals 40; rw [u3 40 (by omega), u2 40 (by omega), u1 40 (by omega)]
  · intro b hb
    show (s4.mem.upd pb b2) b = s.mem b
    rw [Mem.upd_ne s4.mem b2 hb]
    show (s3.mem.upd pb b1) b = s.mem b
    rw [Mem.upd_ne s3.mem b1 hb, hm3']
  · show s3.ro = s.ro; rw [hr3']


def Proj2Inv (mem0 : Mem) (qb : Nat) (qblk : Block) (pb po wb : Nat) (pblk : Block)
    (n : Nat) (g : Nat → Nat) (c u v : Nat × Nat × Nat) (m : Nat) (s : State) : Prop :=
  m ≤ n ∧
  s.locals 0 = some (.ptr qb 0) ∧
  s.locals 1 = some (.int ⟨32, false⟩ n) ∧
  s.locals 4 = some (.ptr wb 0) ∧
  s.locals 5 = some (.f64 c.1) ∧ s.locals 6 = some (.f64 c.2.1) ∧
  s.locals 7 = some (.f64 c.2.2) ∧
  s.locals 34 = some (.f64 u.1) ∧ s.locals 35 = some (.f64 u.2.1) ∧
  s.locals 36 = some (.f64 u.2.2) ∧
  s.locals 37 = some (.f64 v.1) ∧ s.locals 38 = some (.f64 v.2.1) ∧
  s.locals 39 = some (.f64 v.2.2) ∧
  s.locals 40 = some (.int ⟨32, false⟩ (n - m)) ∧
  s.mem qb = some qblk ∧
  s.mem pb = some (ipBlock pblk po g c u v (n - m)) ∧
  WCell s.mem wb pb po ∧
  (∀ b, b ≠ pb → s.mem b = mem0 b) ∧ s.ro = false

/-- Loop 2: in-plane projection loop writes `w->p2d[0..n)` as `ipBlock`. -/
theorem proj2_loop (elem : Nat) (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat) (c u v : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoad mem qb elem qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * elem ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State)
    (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l34 : s.locals 34 = some (.f64 u.1)) (l35 : s.locals 35 = some (.f64 u.2.1))
    (l36 : s.locals 36 = some (.f64 u.2.2))
    (l37 : s.locals 37 = some (.f64 v.1)) (l38 : s.locals 38 = some (.f64 v.2.1))
    (l39 : s.locals 39 = some (.f64 v.2.2))
    (l40 : s.locals 40 = some (.int ⟨32, false⟩ 0))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po)
    (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s (.loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (proj2Body elem) .brk) proj2Step) .normal sf ∧
      sf.locals 40 = some (.int ⟨32, false⟩ n) ∧
      sf.mem qb = some qblk ∧
      sf.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell sf.mem wb pb po ∧
      (∀ b, b ≠ pb → sf.mem b = s.mem b) ∧
      sf.ro = false := by
  let P : Nat → State → Prop := Proj2Inv s.mem qb qblk pb po wb pblk n g c u v
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl _, l0, l1, l4, l5, l6, l7, l34, l35, l36, l37, l38, l39, ?_, mqb, ?_, mwb, ?_, hro⟩
    · rw [show n - n = 0 from by omega]; exact l40
    · rw [show n - n = 0 from by omega]; rw [ipBlock_zero]; exact mpb
    · intro b hb; rfl
  have hstep : ∀ m st, P (m + 1) st → ∃ sA sB,
      ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (proj2Body elem) .brk) .normal sA ∧
      ExS Gen.prog sA proj2Step .normal sB ∧ P m sB := by
    intro m st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s34, s35, s36, s37, s38, s39, s40, smq, smp, smw, hunt0, sro⟩ := hs
    let k : Nat := n - (m + 1)
    have hkn : k < n := by omega
    have hk1 : k + 1 < 4294967296 := by omega
    have hk3 : 3 * k < 4294967296 := by omega
    have hk31 : 3 * k + 1 < 4294967296 := by omega
    have hk32 : 3 * k + 2 < 4294967296 := by omega
    have hk2u : 2 * k < 4294967296 := by omega
    have hk21u : 2 * k + 1 < 4294967296 := by omega
    have hb0 : (3 * k + 0) * elem + elem ≤ qblk.length := by
      have := hbq ((3 * k + 0) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb1 : (3 * k + 1) * elem + elem ≤ qblk.length := by
      have := hbq ((3 * k + 1) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hb2 : (3 * k + 2) * elem + elem ≤ qblk.length := by
      have := hbq ((3 * k + 2) + 1) (by omega); rw [Nat.succ_mul] at this; exact this
    have hlenB : (ipBlock pblk po g c u v k).length = pblk.length :=
      ipBlock_length pblk po g c u v n k hpb_len (by omega)
    have hp2d : po + (16 * k + 16) ≤ (ipBlock pblk po g c u v k).length := by
      rw [hlenB]; omega
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (boolVal true) := by
      have h := proj2_guard_eval st n k s1l (by simpa [k] using s40)
      rw [decide_eq_true_eq.mpr hkn] at h
      exact h
    have hloadst : PtsLoad st.mem qb elem qblk g := hload st.mem smq
    obtain ⟨sA, hbody, hmA_pb, a0, a1, a4, a5, a6, a7, a34, a35, a36, a37, a38, a39, a40,
        huntA, hroA⟩ :=
      proj2_body_exs st qb qblk pb po wb (ipBlock pblk po g c u v k)
        elem k n g c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2
        s0 s1l s4 s5 s6 s7 s34 s35 s36 s37 s38 s39 (by simpa [k] using s40)
        smq smp smw hloadst hwbpb hpb hpo hk3 hk31 hk32 hb0 hb1 hb2 hk2u hk21u hp2d sro
    have hif : ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (proj2Body elem) .brk) .normal sA :=
      ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody
    obtain ⟨sB, hinc, l40B, huntB, hmB, hroB⟩ :=
      proj2Step_exs sA k hk1 (by rw [a40]; simpa [k] using s40)
    refine ⟨sA, sB, hif, hinc, ?_⟩
    have hfb : (splice (splice (ipBlock pblk po g c u v k) (po + 16 * k)
        (encodeLE 8 (projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).1))
        (po + 16 * k + 8) (encodeLE 8 (projXY g k c.1 c.2.1 c.2.2 u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2).2))
        = ipBlock pblk po g c u v (k + 1) := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · rw [huntB 0 (by omega), a0]; exact s0
    · rw [huntB 1 (by omega), a1]; exact s1l
    · rw [huntB 4 (by omega), a4]; exact s4
    · rw [huntB 5 (by omega), a5]; exact s5
    · rw [huntB 6 (by omega), a6]; exact s6
    · rw [huntB 7 (by omega), a7]; exact s7
    · rw [huntB 34 (by omega), a34]; exact s34
    · rw [huntB 35 (by omega), a35]; exact s35
    · rw [huntB 36 (by omega), a36]; exact s36
    · rw [huntB 37 (by omega), a37]; exact s37
    · rw [huntB 38 (by omega), a38]; exact s38
    · rw [huntB 39 (by omega), a39]; exact s39
    · rw [l40B]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]; rw [huntA qb hqbpb]; exact smq
    · rw [hmB, hmA_pb]; rw [hfb]; rw [show k + 1 = n - m from by omega]
    · rw [hmB]
      exact WCell_step smw hwbpb huntA smp hmA_pb (fun h8 => by
        rw [splice2_prefix8 _ _ _ _ _ (by omega) (by omega) (by omega) (by rw [encodeLE_length]; omega)])
    · intro b hb; rw [hmB, huntA b hb]; exact hunt0 b hb
    · rw [hroB, hroA]; exact sro
  have hexit : ∀ st, P 0 st → ∃ s1, ExS Gen.prog st (.ite (.bin .lt (some ⟨32, false⟩)
        (.var 40) (.var 1)) (proj2Body elem) .brk) .brk s1 ∧
      s1.locals 40 = some (.int ⟨32, false⟩ n) ∧
      s1.mem qb = some qblk ∧
      s1.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell s1.mem wb pb po ∧
      (∀ b, b ≠ pb → s1.mem b = s.mem b) ∧ s1.ro = false := by
    intro st hs
    obtain ⟨hmle, s0, s1l, s4, s5, s6, s7, s34, s35, s36, s37, s38, s39, s40, smq, smp, smw, hunt0, sro⟩ := hs
    have hguard : EvE Gen.prog st (.bin .lt (some ⟨32, false⟩) (.var 40) (.var 1))
        (boolVal false) := by
      have h := proj2_guard_eval st n (n - 0) s1l (by rwa [show n - 0 = n from by omega])
      rw [decide_eq_false_iff_not.mpr (by omega)] at h
      exact h
    refine ⟨st, ExS.ite (p := Gen.prog) hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), ?_, ?_, ?_, ?_, ?_, sro⟩
    · rw [show n - 0 = n from by omega] at s40; exact s40
    · exact smq
    · rw [show n - 0 = n from by omega] at smp; exact smp
    · exact smw
    · exact hunt0
  exact ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 40 = some (.int ⟨32, false⟩ n) ∧
      st.mem qb = some qblk ∧
      st.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell st.mem wb pb po ∧
      (∀ b, b ≠ pb → st.mem b = s.mem b) ∧ st.ro = false)
    (n := n) (s := s) hinv0 hstep hexit


/-! ### Basis selection (straight-line block, locals 22-39) -/

/-- `cross a b` over `f64` bit patterns. -/
def crossF64 (a b : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (F64.subBits (F64.mulBits a.2.1 b.2.2) (F64.mulBits a.2.2 b.2.1),
   F64.subBits (F64.mulBits a.2.2 b.1) (F64.mulBits a.1 b.2.2),
   F64.subBits (F64.mulBits a.1 b.2.1) (F64.mulBits a.2.1 b.1))

theorem evalBin_f64_le_none (a b : Nat) :
    evalBin .le none (.f64 a) (.f64 b) =
      .ok (boolVal (!(f64IsNaN a || f64IsNaN b) && decide (f64Key a ≤ f64Key b))) := by
  simp [evalBin, isPtr, evalBinInt, binF64]

/-- Axis chosen by the dominant-component test (`set 31..33`): the unit basis
    vector along the smallest-magnitude coordinate of the normal. The
    comparisons are on the `f64Key` order, matching the C `<=` on `|n_i|`. -/
def basisE (a1 a2 a3 : Nat) : Nat × Nat × Nat :=
  if decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3) then (oneF64, 0, 0)
  else if decide (f64Key a2 ≤ f64Key a3) then (0, oneF64, 0)
  else (0, 0, oneF64)

/-- In-plane basis `(u, v) = (n × e, n × (n × e))` from the Newell normal. -/
def basisUV (n : Nat × Nat × Nat) (a1 a2 a3 : Nat) : (Nat × Nat × Nat) × (Nat × Nat × Nat) :=
  let e := basisE a1 a2 a3
  let u := crossF64 n e
  (u, crossF64 n u)

/-- Guard `is_finite(len2) && len2 > eps && len2 > 0` (`set 22..24` + test). -/
def basisGood (n1 n2 n3 : Nat) (maxv : Nat) : Bool :=
  let len2 := F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
    (F64.mulBits n3 n3)
  let cm2 := F64.mulBits maxv maxv
  let thresh := F64.mulBits (F64.mulBits cm2 cm2) relNBits
  isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) && decide (f64Key len2 > f64Key 0)


/-- `set 22..24`: squared Newell-normal length, its square, and the tolerance. -/
theorem basis_len_exs (s : State) (n1 n2 n3 mx : Nat)
    (l8 : s.locals 8 = some (.f64 mx))
    (l11 : s.locals 11 = some (.f64 n1))
    (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.seq
        (.set 22 (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 11) (.var 11))
            (.bin .mul (some ⟨64, false⟩) (.var 12) (.var 12)))
          (.bin .mul (some ⟨64, false⟩) (.var 13) (.var 13))))
        (.seq
          (.set 23 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 8)))
          (.set 24 (.bin .mul (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 23) (.var 23))
            (.const (.f64 relNBits)))))) .normal s' ∧
      s'.locals 22 = some (.f64 (F64.addBits
        (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2)) (F64.mulBits n3 n3))) ∧
      s'.locals 23 = some (.f64 (F64.mulBits mx mx)) ∧
      s'.locals 24 = some (.f64 (F64.mulBits (F64.mulBits
        (F64.mulBits mx mx) (F64.mulBits mx mx)) relNBits)) ∧
      (∀ t, t ≠ 22 → t ≠ 23 → t ≠ 24 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have h22 : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 11) (.var 11))
        (.bin .mul (some ⟨64, false⟩) (.var 12) (.var 12)))
      (.bin .mul (some ⟨64, false⟩) (.var 13) (.var 13)))
      (.f64 (F64.addBits
        (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2)) (F64.mulBits n3 n3))) :=
    EvE.bin
      (EvE.bin (EvE.bin (EvE.var l11) (EvE.var l11) (evalBin_f64_mul_t _ _))
        (EvE.bin (EvE.var l12) (EvE.var l12) (evalBin_f64_mul_t _ _))
        (evalBin_f64_add_t _ _))
      (EvE.bin (EvE.var l13) (EvE.var l13) (evalBin_f64_mul_t _ _))
      (evalBin_f64_add_t _ _)
  obtain ⟨s1, h1, l22, u1, hm1, hr1⟩ := set_exs_untouched s 22 _ _ h22
  have l8s1 : s1.locals 8 = some (.f64 mx) := by rw [u1 8 (by omega)]; exact l8
  have h23 : EvE Gen.prog s1 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 8))
      (.f64 (F64.mulBits mx mx)) :=
    EvE.bin (EvE.var l8s1) (EvE.var l8s1) (evalBin_f64_mul_t _ _)
  obtain ⟨s2, h2, l23, u2, hm2, hr2⟩ := set_exs_untouched s1 23 _ _ h23
  have h24 : EvE Gen.prog s2 (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 23) (.var 23))
      (.const (.f64 relNBits)))
      (.f64 (F64.mulBits (F64.mulBits (F64.mulBits mx mx) (F64.mulBits mx mx)) relNBits)) :=
    EvE.bin
      (EvE.bin (EvE.var l23) (EvE.var l23)
        (evalBin_f64_mul_t (F64.mulBits mx mx) (F64.mulBits mx mx)))
      (EvE.const _)
      (evalBin_f64_mul_t (F64.mulBits (F64.mulBits mx mx) (F64.mulBits mx mx)) relNBits)
  obtain ⟨s3, h3, l24, u3, hm3, hr3⟩ := set_exs_untouched s2 24 _ _ h24
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 22 (by omega), u2 22 (by omega)]; exact l22
  · rw [u3 23 (by omega)]; exact l23
  · exact l24
  · intro t ht1 ht2 ht3
    rw [u3 t (by omega), u2 t (by omega), u1 t (by omega)]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]


/-- `set 34..39`: `u = n x e`, `v = n x u`. -/
theorem basis_uv_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l26 : s.locals 26 = some (.f64 n2))
    (l27 : s.locals 27 = some (.f64 n3))
    (l31 : s.locals 31 = some (.f64 e1)) (l32 : s.locals 32 = some (.f64 e2))
    (l33 : s.locals 33 = some (.f64 e3)) :
    ∃ s', ExS Gen.prog s
      (.seq
        (.set 34 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 33))
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 32))))
        (.seq
          (.set 35 (.bin .sub (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 31))
            (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 33))))
          (.seq
            (.set 36 (.bin .sub (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 32))
              (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 31))))
            (.seq
              (.set 37 (.bin .sub (some ⟨64, false⟩)
                (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 36))
                (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 35))))
              (.seq
                (.set 38 (.bin .sub (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 34))
                  (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 36))))
                (.set 39 (.bin .sub (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 35))
                  (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 34))))))))) .normal s' ∧
      s'.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).1) ∧
      s'.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.1) ∧
      s'.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.2) ∧
      s'.locals 37 = some (.f64 (crossF64 (n1, n2, n3)
        (crossF64 (n1, n2, n3) (e1, e2, e3))).1) ∧
      s'.locals 38 = some (.f64 (crossF64 (n1, n2, n3)
        (crossF64 (n1, n2, n3) (e1, e2, e3))).2.1) ∧
      s'.locals 39 = some (.f64 (crossF64 (n1, n2, n3)
        (crossF64 (n1, n2, n3) (e1, e2, e3))).2.2) ∧
      (∀ t, t ≠ 34 → t ≠ 35 → t ≠ 36 → t ≠ 37 → t ≠ 38 → t ≠ 39 →
        s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have h34 : EvE Gen.prog s (.bin .sub (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 33))
      (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 32)))
      (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).1) :=
    EvE.bin (EvE.bin (EvE.var l26) (EvE.var l33) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l27) (EvE.var l32) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s1, h1, l34, u1, hm1, hr1⟩ := set_exs_untouched s 34 _ _ h34
  have h35 : EvE Gen.prog s1 (.bin .sub (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 31))
      (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 33)))
      (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.1) :=
    EvE.bin
      (EvE.bin (EvE.var (by rw [u1 27 (by decide)]; exact l27))
        (EvE.var (by rw [u1 31 (by decide)]; exact l31)) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var (by rw [u1 25 (by decide)]; exact l25))
        (EvE.var (by rw [u1 33 (by decide)]; exact l33)) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s2, h2, l35, u2, hm2, hr2⟩ := set_exs_untouched s1 35 _ _ h35
  have h36 : EvE Gen.prog s2 (.bin .sub (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 32))
      (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 31)))
      (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.2) :=
    EvE.bin
      (EvE.bin (EvE.var (by rw [u2 25 (by decide), u1 25 (by decide)]; exact l25))
        (EvE.var (by rw [u2 32 (by decide), u1 32 (by decide)]; exact l32))
        (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var (by rw [u2 26 (by decide), u1 26 (by decide)]; exact l26))
        (EvE.var (by rw [u2 31 (by decide), u1 31 (by decide)]; exact l31))
        (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s3, h3, l36, u3, hm3, hr3⟩ := set_exs_untouched s2 36 _ _ h36
  have h37 : EvE Gen.prog s3 (.bin .sub (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 36))
      (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 35)))
      (.f64 (crossF64 (n1, n2, n3)
        (crossF64 (n1, n2, n3) (e1, e2, e3))).1) :=
    EvE.bin
      (EvE.bin
        (EvE.var (by rw [u3 26 (by decide), u2 26 (by decide), u1 26 (by decide)]; exact l26))
        (EvE.var l36)
        (evalBin_f64_mul_t _ _))
      (EvE.bin
        (EvE.var (by rw [u3 27 (by decide), u2 27 (by decide), u1 27 (by decide)]; exact l27))
        (EvE.var (by rw [u3 35 (by decide)]; exact l35))
        (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s4, h4, l37, u4, hm4, hr4⟩ := set_exs_untouched s3 37 _ _ h37
  have h38 : EvE Gen.prog s4 (.bin .sub (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 34))
      (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 36)))
      (.f64 (crossF64 (n1, n2, n3)
        (crossF64 (n1, n2, n3) (e1, e2, e3))).2.1) :=
    EvE.bin
      (EvE.bin
        (EvE.var (by rw [u4 27 (by decide), u3 27 (by decide), u2 27 (by decide), u1 27 (by decide)]; exact l27))
        (EvE.var (by rw [u4 34 (by decide), u3 34 (by decide), u2 34 (by decide)]; exact l34))
        (evalBin_f64_mul_t _ _))
      (EvE.bin
        (EvE.var (by rw [u4 25 (by decide), u3 25 (by decide), u2 25 (by decide), u1 25 (by decide)]; exact l25))
        (EvE.var (by rw [u4 36 (by decide)]; exact l36))
        (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s5, h5, l38, u5, hm5, hr5⟩ := set_exs_untouched s4 38 _ _ h38
  have h39 : EvE Gen.prog s5 (.bin .sub (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 35))
      (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 34)))
      (.f64 (crossF64 (n1, n2, n3)
        (crossF64 (n1, n2, n3) (e1, e2, e3))).2.2) :=
    EvE.bin
      (EvE.bin
        (EvE.var (by rw [u5 25 (by decide), u4 25 (by decide), u3 25 (by decide), u2 25 (by decide), u1 25 (by decide)]; exact l25))
        (EvE.var (by rw [u5 35 (by decide), u4 35 (by decide), u3 35 (by decide)]; exact l35))
        (evalBin_f64_mul_t _ _))
      (EvE.bin
        (EvE.var (by rw [u5 26 (by decide), u4 26 (by decide), u3 26 (by decide), u2 26 (by decide), u1 26 (by decide)]; exact l26))
        (EvE.var (by rw [u5 34 (by decide), u4 34 (by decide), u3 34 (by decide), u2 34 (by decide)]; exact l34))
        (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _)
  obtain ⟨s6, h6, l39, u6, hm6, hr6⟩ := set_exs_untouched s5 39 _ _ h39
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5 h6))))
  · rw [u6 34 (by decide), u5 34 (by decide), u4 34 (by decide), u3 34 (by decide),
        u2 34 (by decide)]
    exact l34
  · rw [u6 35 (by decide), u5 35 (by decide), u4 35 (by decide), u3 35 (by decide)]
    exact l35
  · rw [u6 36 (by decide), u5 36 (by decide), u4 36 (by decide)]
    exact l36
  · rw [u6 37 (by decide), u5 37 (by decide)]
    exact l37
  · rw [u6 38 (by decide)]
    exact l38
  · exact l39
  · intro t ht1 ht2 ht3 ht4 ht5 ht6
    rw [u6 t ht6, u5 t ht5, u4 t ht4, u3 t ht3, u2 t ht2, u1 t ht1]
  · rw [hm6, hm5, hm4, hm3, hm2, hm1]
  · rw [hr6, hr5, hr4, hr3, hr2, hr1]


/-- `set 25..30`: copy the normal into `w` and take the absolute values. -/
theorem basis_abs_exs (s : State) (n1 n2 n3 : Nat)
    (l11 : s.locals 11 = some (.f64 n1))
    (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 25 (.var 11))
        (.seq (.set 26 (.var 12))
          (.seq (.set 27 (.var 13))
            (.seq (.set 28 (.call Gen.fid_tobj_dabs [(.var 25)]))
              (.seq (.set 29 (.call Gen.fid_tobj_dabs [(.var 26)]))
                (.set 30 (.call Gen.fid_tobj_dabs [(.var 27)]))))))) .normal s' ∧
      s'.locals 25 = some (.f64 n1) ∧ s'.locals 26 = some (.f64 n2) ∧
      s'.locals 27 = some (.f64 n3) ∧
      s'.locals 28 = some (.f64 (dabsBits n1)) ∧
      s'.locals 29 = some (.f64 (dabsBits n2)) ∧
      s'.locals 30 = some (.f64 (dabsBits n3)) ∧
      (∀ t, t ≠ 25 → t ≠ 26 → t ≠ 27 → t ≠ 28 → t ≠ 29 → t ≠ 30 →
        s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l25, u1, hm1, hr1⟩ := set_exs_untouched s 25 _ _ (EvE.var l11)
  obtain ⟨s2, h2, l26, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 26 _ _ (EvE.var (by rw [u1 12 (by decide)]; exact l12))
  obtain ⟨s3, h3, l27, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 27 _ _ (EvE.var (by rw [u2 13 (by decide), u1 13 (by decide)]; exact l13))
  obtain ⟨s4, h4, l28, u4, hm4, hr4⟩ :=
    set_exs_untouched s3 28 _ _
      (dabs_call_f64 s3 _ _ (EvE.var (by rw [u3 25 (by decide), u2 25 (by decide)]; exact l25)))
  obtain ⟨s5, h5, l29, u5, hm5, hr5⟩ :=
    set_exs_untouched s4 29 _ _
      (dabs_call_f64 s4 _ _ (EvE.var (by rw [u4 26 (by decide), u3 26 (by decide)]; exact l26)))
  obtain ⟨s6, h6, l30, u6, hm6, hr6⟩ :=
    set_exs_untouched s5 30 _ _
      (dabs_call_f64 s5 _ _ (EvE.var (by rw [u5 27 (by decide), u4 27 (by decide)]; exact l27)))
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5 h6))))
  · rw [u6 25 (by decide), u5 25 (by decide), u4 25 (by decide), u3 25 (by decide),
        u2 25 (by decide)]
    exact l25
  · rw [u6 26 (by decide), u5 26 (by decide), u4 26 (by decide), u3 26 (by decide)]
    exact l26
  · rw [u6 27 (by decide), u5 27 (by decide), u4 27 (by decide)]
    exact l27
  · rw [u6 28 (by decide), u5 28 (by decide)]
    exact l28
  · rw [u6 29 (by decide)]
    exact l29
  · exact l30
  · intro t ht1 ht2 ht3 ht4 ht5 ht6
    rw [u6 t ht6, u5 t ht5, u4 t ht4, u3 t ht3, u2 t ht2, u1 t ht1]
  · rw [hm6, hm5, hm4, hm3, hm2, hm1]
  · rw [hr6, hr5, hr4, hr3, hr2, hr1]


theorem basisE_fst (a1 a2 a3 : Nat)
    (h : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3)) = true) :
    basisE a1 a2 a3 = (oneF64, 0, 0) := by
  unfold basisE; rw [h]; rfl

theorem basisE_snd (a1 a2 a3 : Nat)
    (h1 : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3)) = false)
    (h2 : decide (f64Key a2 ≤ f64Key a3) = true) :
    basisE a1 a2 a3 = (0, oneF64, 0) := by
  unfold basisE; rw [h1, h2]; rfl

theorem basisE_trd (a1 a2 a3 : Nat)
    (h1 : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3)) = false)
    (h2 : decide (f64Key a2 ≤ f64Key a3) = false) :
    basisE a1 a2 a3 = (0, 0, oneF64) := by
  unfold basisE; rw [h1, h2]; rfl

/-- `set 31..33`: choose the unit axis `e` along the smallest `|n_i|`. -/
theorem basis_axis_exs (s : State) (a1 a2 a3 : Nat)
    (l28 : s.locals 28 = some (.f64 a1))
    (l29 : s.locals 29 = some (.f64 a2))
    (l30 : s.locals 30 = some (.f64 a3))
    (hna1 : f64IsNaN a1 = false) (hna2 : f64IsNaN a2 = false)
    (hna3 : f64IsNaN a3 = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 31 (.const (.f64 0)))
        (.seq (.set 32 (.const (.f64 0)))
          (.seq (.set 33 (.const (.f64 0)))
            (.ite
              (.land (.bin .le none (.var 28) (.var 29))
                (.bin .le none (.var 28) (.var 30)))
              (.set 31 (.const (.f64 oneF64)))
              (.ite (.bin .le none (.var 29) (.var 30))
                (.set 32 (.const (.f64 oneF64)))
                (.set 33 (.const (.f64 oneF64)))))))) .normal s' ∧
      s'.locals 31 = some (.f64 (basisE a1 a2 a3).1) ∧
      s'.locals 32 = some (.f64 (basisE a1 a2 a3).2.1) ∧
      s'.locals 33 = some (.f64 (basisE a1 a2 a3).2.2) ∧
      (∀ t, t ≠ 31 → t ≠ 32 → t ≠ 33 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l31, u1, hm1, hr1⟩ := set_exs_untouched s 31 _ _ (EvE.const _)
  obtain ⟨s2, h2, l32, u2, hm2, hr2⟩ := set_exs_untouched s1 32 _ _ (EvE.const _)
  obtain ⟨s3, h3, l33, u3, hm3, hr3⟩ := set_exs_untouched s2 33 _ _ (EvE.const _)
  have l28s3 : s3.locals 28 = some (.f64 a1) := by
    rw [u3 28 (by decide), u2 28 (by decide), u1 28 (by decide)]; exact l28
  have l29s3 : s3.locals 29 = some (.f64 a2) := by
    rw [u3 29 (by decide), u2 29 (by decide), u1 29 (by decide)]; exact l29
  have l30s3 : s3.locals 30 = some (.f64 a3) := by
    rw [u3 30 (by decide), u2 30 (by decide), u1 30 (by decide)]; exact l30
  have hle1 : EvE Gen.prog s3 (.bin .le none (.var 28) (.var 29))
      (boolVal (decide (f64Key a1 ≤ f64Key a2))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l28s3) (EvE.var l29s3)
      (evalBin_f64_le_none a1 a2)
    simpa [hna1, hna2] using h
  have hle2 : EvE Gen.prog s3 (.bin .le none (.var 28) (.var 30))
      (boolVal (decide (f64Key a1 ≤ f64Key a3))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l28s3) (EvE.var l30s3)
      (evalBin_f64_le_none a1 a3)
    simpa [hna1, hna3] using h
  have hle3 : EvE Gen.prog s3 (.bin .le none (.var 29) (.var 30))
      (boolVal (decide (f64Key a2 ≤ f64Key a3))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l29s3) (EvE.var l30s3)
      (evalBin_f64_le_none a2 a3)
    simpa [hna2, hna3] using h
  have hone : EvE Gen.prog s3 (.const (.f64 oneF64)) (.f64 oneF64) := EvE.const _
  by_cases hbx : decide (f64Key a1 ≤ f64Key a2) = true
  · by_cases hby : decide (f64Key a1 ≤ f64Key a3) = true
    · -- guard true
      have hgt : EvE Gen.prog s3
          (.land (.bin .le none (.var 28) (.var 29))
            (.bin .le none (.var 28) (.var 30))) (boolVal true) := by
        have hl := EvE.land_true (p := Gen.prog) hle1
          (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2))) hle2
          (by simpa [hby] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a3)))
        simpa [hbx, hby] using hl
      obtain ⟨s4, h4, l31o, u4, hm4, hr4⟩ := set_exs_untouched s3 31 _ _ hone
      have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
          = true := by simp [hbx, hby]
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3
          (ExS.ite (p := Gen.prog) hgt (truthy_boolVal true) h4)))
      · rw [l31o, basisE_fst a1 a2 a3 hbf]
      · rw [u4 32 (by decide), u3 32 (by decide), basisE_fst a1 a2 a3 hbf]; exact l32
      · rw [u4 33 (by decide), basisE_fst a1 a2 a3 hbf]; exact l33
      · intro t ht1 ht2 ht3
        rw [u4 t ht1, u3 t ht3, u2 t ht2, u1 t ht1]
      · rw [hm4, hm3, hm2, hm1]
      · rw [hr4, hr3, hr2, hr1]
    · -- guard false (second comparison false)
      have hgf : EvE Gen.prog s3
          (.land (.bin .le none (.var 28) (.var 29))
            (.bin .le none (.var 28) (.var 30))) (boolVal false) := by
        have hl := EvE.land_true (p := Gen.prog) hle1
          (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2))) hle2
          (by simpa [hby] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a3)))
        simpa [hbx, hby] using hl
      have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
          = false := by simp [hbx, hby]
      by_cases hb2 : decide (f64Key a2 ≤ f64Key a3) = true
      · have hg2t : EvE Gen.prog s3 (.bin .le none (.var 29) (.var 30)) (boolVal true) := by
          simpa [hb2] using hle3
        obtain ⟨s4, h4, l32o, u4, hm4, hr4⟩ := set_exs_untouched s3 32 _ _ hone
        refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3
            (ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
              (ExS.ite (p := Gen.prog) hg2t (truthy_boolVal true) h4))))
        · rw [u4 31 (by decide), u3 31 (by decide), u2 31 (by decide),
              basisE_snd a1 a2 a3 hbf hb2]; exact l31
        · rw [l32o, basisE_snd a1 a2 a3 hbf hb2]
        · rw [u4 33 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l33
        · intro t ht1 ht2 ht3
          rw [u4 t ht2, u3 t ht3, u2 t ht2, u1 t ht1]
        · rw [hm4, hm3, hm2, hm1]
        · rw [hr4, hr3, hr2, hr1]
      · have hb2f : decide (f64Key a2 ≤ f64Key a3) = false := by simpa using hb2
        have hg2f : EvE Gen.prog s3 (.bin .le none (.var 29) (.var 30))
            (boolVal false) := by simpa [hb2f] using hle3
        obtain ⟨s4, h4, l33o, u4, hm4, hr4⟩ := set_exs_untouched s3 33 _ _ hone
        refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3
            (ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
              (ExS.ite (p := Gen.prog) hg2f (truthy_boolVal false) h4))))
        · rw [u4 31 (by decide), u3 31 (by decide), u2 31 (by decide),
              basisE_trd a1 a2 a3 hbf hb2f]; exact l31
        · rw [u4 32 (by decide), u3 32 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l32
        · rw [l33o, basisE_trd a1 a2 a3 hbf hb2f]
        · intro t ht1 ht2 ht3
          rw [u4 t ht3, u3 t ht3, u2 t ht2, u1 t ht1]
        · rw [hm4, hm3, hm2, hm1]
        · rw [hr4, hr3, hr2, hr1]
  · -- guard false (first comparison false)
    have hgf : EvE Gen.prog s3
        (.land (.bin .le none (.var 28) (.var 29))
          (.bin .le none (.var 28) (.var 30))) (boolVal false) := by
      have hl := EvE.land_false (p := Gen.prog) (b := (.bin .le none (.var 28) (.var 30)))
        hle1 (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2)))
      simpa [hbx] using hl
    have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
        = false := by simp [hbx]
    by_cases hb2 : decide (f64Key a2 ≤ f64Key a3) = true
    · have hg2t : EvE Gen.prog s3 (.bin .le none (.var 29) (.var 30)) (boolVal true) := by
        simpa [hb2] using hle3
      obtain ⟨s4, h4, l32o, u4, hm4, hr4⟩ := set_exs_untouched s3 32 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3
          (ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
            (ExS.ite (p := Gen.prog) hg2t (truthy_boolVal true) h4))))
      · rw [u4 31 (by decide), u3 31 (by decide), u2 31 (by decide),
            basisE_snd a1 a2 a3 hbf hb2]; exact l31
      · rw [l32o, basisE_snd a1 a2 a3 hbf hb2]
      · rw [u4 33 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l33
      · intro t ht1 ht2 ht3
        rw [u4 t ht2, u3 t ht3, u2 t ht2, u1 t ht1]
      · rw [hm4, hm3, hm2, hm1]
      · rw [hr4, hr3, hr2, hr1]
    · have hb2f : decide (f64Key a2 ≤ f64Key a3) = false := by simpa using hb2
      have hg2f : EvE Gen.prog s3 (.bin .le none (.var 29) (.var 30))
          (boolVal false) := by simpa [hb2f] using hle3
      obtain ⟨s4, h4, l33o, u4, hm4, hr4⟩ := set_exs_untouched s3 33 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3
          (ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
            (ExS.ite (p := Gen.prog) hg2f (truthy_boolVal false) h4))))
      · rw [u4 31 (by decide), u3 31 (by decide), u2 31 (by decide),
            basisE_trd a1 a2 a3 hbf hb2f]; exact l31
      · rw [u4 32 (by decide), u3 32 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l32
      · rw [l33o, basisE_trd a1 a2 a3 hbf hb2f]
      · intro t ht1 ht2 ht3
        rw [u4 t ht3, u3 t ht3, u2 t ht2, u1 t ht1]
      · rw [hm4, hm3, hm2, hm1]
      · rw [hr4, hr3, hr2, hr1]


/-- `tobj_is_finite(x)` as an expression call. -/
theorem is_finite_call (s : State) (e : Expr) (v : Nat)
    (he : EvE Gen.prog s e (.f64 v)) :
    EvE Gen.prog s (.call Gen.fid_tobj_is_finite [e])
      (.int ⟨32, true⟩ (if isFiniteBits v then 1 else 0)) :=
  EvE.call (EvArgs.cons he EvArgs.nil) rfl rfl (tobj_is_finite_refines s.mem v true)

theorem truthy_isFinite (b : Bool) :
    truthy (.int ⟨32, true⟩ (if b then 1 else 0)) = .ok b := by
  cases b <;> rfl

/-- Guard `is_finite(len2) && len2 > thresh && len2 > 0`. -/
theorem basis_guard_eval (s : State) (len2 thresh : Nat)
    (l22 : s.locals 22 = some (.f64 len2))
    (l24 : s.locals 24 = some (.f64 thresh))
    (hna : f64IsNaN len2 = false) (hnb : f64IsNaN thresh = false) :
    EvE Gen.prog s
      (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
          (.bin .gt none (.var 22) (.var 24)))
        (.bin .gt none (.var 22) (.const (.f64 0))))
      (boolVal (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh)
        && decide (f64Key len2 > f64Key 0))) := by
  have hfin : EvE Gen.prog s (.call Gen.fid_tobj_is_finite [(.var 22)])
      (.int ⟨32, true⟩ (if isFiniteBits len2 then 1 else 0)) :=
    is_finite_call s _ len2 (EvE.var l22)
  have hgt1 : EvE Gen.prog s (.bin .gt none (.var 22) (.var 24))
      (boolVal (decide (f64Key len2 > f64Key thresh))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l22) (EvE.var l24)
      (evalBin_f64_gt_none len2 thresh)
    simpa [hna, hnb] using h
  have hz : f64IsNaN 0 = false := by decide
  have hgt2 : EvE Gen.prog s (.bin .gt none (.var 22) (.const (.f64 0)))
      (boolVal (decide (f64Key len2 > f64Key 0))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l22) (EvE.const _)
      (evalBin_f64_gt_none len2 0)
    simpa [hna, hz] using h
  cases hb : isFiniteBits len2
  · have ht : truthy (.int ⟨32, true⟩ (if false then 1 else 0)) = .ok false := by
      simpa [hb, truthy_isFinite] using truthy_isFinite false
    have hl1 : EvE Gen.prog s
        (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
          (.bin .gt none (.var 22) (.var 24))) (boolVal false) :=
      EvE.land_false (p := Gen.prog) (b := (.bin .gt none (.var 22) (.var 24)))
        (by simpa [hb] using hfin) ht
    have hl2 : EvE Gen.prog s
        (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
            (.bin .gt none (.var 22) (.var 24)))
          (.bin .gt none (.var 22) (.const (.f64 0)))) (boolVal false) :=
      EvE.land_false (p := Gen.prog) (b := (.bin .gt none (.var 22) (.const (.f64 0))))
        hl1 (truthy_boolVal false)
    simpa [hb] using hl2
  · have ht : truthy (.int ⟨32, true⟩ (if true then 1 else 0)) = .ok true := by
      simpa [hb, truthy_isFinite] using truthy_isFinite true
    have hl1 : EvE Gen.prog s
        (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
          (.bin .gt none (.var 22) (.var 24)))
        (boolVal (decide (f64Key len2 > f64Key thresh))) :=
      EvE.land_true (p := Gen.prog) (by simpa [hb] using hfin) ht hgt1
        (truthy_boolVal _)
    by_cases hd1 : decide (f64Key len2 > f64Key thresh) = true
    · have hl2 : EvE Gen.prog s
          (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
              (.bin .gt none (.var 22) (.var 24)))
            (.bin .gt none (.var 22) (.const (.f64 0))))
          (boolVal (decide (f64Key len2 > f64Key 0))) :=
        EvE.land_true (p := Gen.prog) hl1 (by simpa [hd1] using truthy_boolVal true) hgt2
          (truthy_boolVal _)
      simpa [hb, hd1] using hl2
    · have hl2 : EvE Gen.prog s
          (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
              (.bin .gt none (.var 22) (.var 24)))
            (.bin .gt none (.var 22) (.const (.f64 0)))) (boolVal false) :=
        EvE.land_false (p := Gen.prog) (b := (.bin .gt none (.var 22) (.const (.f64 0))))
          hl1 (by simpa [hd1] using truthy_boolVal (false : Bool))
      simpa [hb, hd1] using hl2


/-- `set 54..56`: axis spans `mx_i - mn_i` from the bbox. -/
theorem proj_spans_exs (s : State) (mn0 mx0 mn1 mx1 mn2 mx2 : Nat)
    (l44 : s.locals 44 = some (.f64 mn0)) (l45 : s.locals 45 = some (.f64 mx0))
    (l46 : s.locals 46 = some (.f64 mn1)) (l47 : s.locals 47 = some (.f64 mx1))
    (l48 : s.locals 48 = some (.f64 mn2)) (l49 : s.locals 49 = some (.f64 mx2)) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 54 (.bin .sub (some ⟨64, false⟩) (.var 45) (.var 44)))
        (.seq (.set 55 (.bin .sub (some ⟨64, false⟩) (.var 47) (.var 46)))
          (.set 56 (.bin .sub (some ⟨64, false⟩) (.var 49) (.var 48))))) .normal s' ∧
      s'.locals 54 = some (.f64 (F64.subBits mx0 mn0)) ∧
      s'.locals 55 = some (.f64 (F64.subBits mx1 mn1)) ∧
      s'.locals 56 = some (.f64 (F64.subBits mx2 mn2)) ∧
      (∀ t, t ≠ 54 → t ≠ 55 → t ≠ 56 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l54, u1, hm1, hr1⟩ :=
    set_exs_untouched s 54 _ _ (EvE.bin (EvE.var l45) (EvE.var l44) (evalBin_f64_sub_t _ _))
  obtain ⟨s2, h2, l55, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 55 _ _
      (EvE.bin (EvE.var (by rw [u1 47 (by decide)]; exact l47))
        (EvE.var (by rw [u1 46 (by decide)]; exact l46)) (evalBin_f64_sub_t _ _))
  obtain ⟨s3, h3, l56, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 56 _ _
      (EvE.bin (EvE.var (by rw [u2 49 (by decide), u1 49 (by decide)]; exact l49))
        (EvE.var (by rw [u2 48 (by decide), u1 48 (by decide)]; exact l48))
        (evalBin_f64_sub_t _ _))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 54 (by decide), u2 54 (by decide)]; exact l54
  · rw [u3 55 (by decide)]; exact l55
  · exact l56
  · intro t ht1 ht2 ht3
    rw [u3 t ht3, u2 t ht2, u1 t ht1]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]


/-- First drop step: `drop = (span1 < span0) ? 1 : 0`. -/
def drop1 (s0 s1 : Nat) : Nat := if decide (f64Key s1 < f64Key s0) then 1 else 0

theorem drop1_lt (s0 s1 : Nat) : drop1 s0 s1 < 2147483648 := by
  unfold drop1
  split <;> omega

theorem drop1_small : drop1 0 0 < 2147483648 := by decide

/-- `if (span1 < span0) drop = 1`. -/
theorem drop1_if_exs (s : State) (s0 s1 d : Nat)
    (l54 : s.locals 54 = some (.f64 s0)) (l55 : s.locals 55 = some (.f64 s1))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (hn0 : f64IsNaN s0 = false) (hn1 : f64IsNaN s1 = false)
    (hd : d < 2147483648) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .lt none (.var 55) (.var 54)) (.set 57 (.const (.int ⟨32, true⟩ 1))) .skip)
        .normal s' ∧
      s'.locals 57 = some (.int ⟨32, true⟩ (if decide (f64Key s1 < f64Key s0) then 1 else d)) ∧
      (∀ t, t ≠ 57 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hlt : EvE Gen.prog s (.bin .lt none (.var 55) (.var 54))
      (boolVal (decide (f64Key s1 < f64Key s0))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l55) (EvE.var l54) (evalBin_f64_lt_t s1 s0)
    simpa [hn0, hn1] using h
  by_cases hb : decide (f64Key s1 < f64Key s0) = true
  · have hlt' : EvE Gen.prog s (.bin .lt none (.var 55) (.var 54)) (boolVal true) := by
      simpa [hb] using hlt
    obtain ⟨s2, h2, l57b, u2, hm2, hr2⟩ := set_exs_untouched s 57 _ _ (EvE.const _)
    refine ⟨s2, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hlt' (truthy_boolVal true) h2
    · rw [l57b, if_pos hb]
    · intro t ht; rw [u2 t ht]
    · rw [hm2]
    · rw [hr2]
  · have hlt' : EvE Gen.prog s (.bin .lt none (.var 55) (.var 54)) (boolVal false) := by
      simpa [hb] using hlt
    refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hlt' (truthy_boolVal false) (ExS.skip (p := Gen.prog))
    · rw [l57, if_neg hb]
    · intro t ht; rfl
    · rfl
    · rfl

/-- `set 57 = 0` then `if (span1 < span0) drop = 1`. -/
theorem proj_drop1_exs (s : State) (s0 s1 : Nat)
    (l54 : s.locals 54 = some (.f64 s0))
    (l55 : s.locals 55 = some (.f64 s1))
    (hn0 : f64IsNaN s0 = false) (hn1 : f64IsNaN s1 = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 57 (.const (.int ⟨32, true⟩ 0)))
        (.ite (.bin .lt none (.var 55) (.var 54))
          (.set 57 (.const (.int ⟨32, true⟩ 1))) .skip)) .normal s' ∧
      s'.locals 57 = some (.int ⟨32, true⟩ (drop1 s0 s1)) ∧
      (∀ t, t ≠ 57 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1', h1, l57a, u1, hm1, hr1⟩ :=
    set_exs_untouched s 57 _ _ (EvE.const _)
  have l54s1' : s1'.locals 54 = some (.f64 s0) := by
    rw [u1 54 (by decide)]; exact l54
  have l55s1' : s1'.locals 55 = some (.f64 s1) := by
    rw [u1 55 (by decide)]; exact l55
  obtain ⟨s2', h2, l57b, u2, hm2, hr2⟩ :=
    drop1_if_exs s1' s0 s1 0 l54s1' l55s1' l57a hn0 hn1 (by decide)
  refine ⟨s2', ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [l57b]; simp [drop1]
  · intro t ht; rw [u2 t ht, u1 t ht]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- The nested condition `drop == 0 ? span0 : (drop == 1 ? span1 : span2)` evaluates to the chosen span. -/
theorem drop2_cond_eval (s : State) (d1 s0 s1 s2 : Nat)
    (l54 : s.locals 54 = some (.f64 s0)) (l55 : s.locals 55 = some (.f64 s1))
    (l56 : s.locals 56 = some (.f64 s2)) (l57 : s.locals 57 = some (.int ⟨32, true⟩ d1))
    (hd : d1 < 2147483648) :
    EvE Gen.prog s (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56)))
      (.f64 (if d1 = 0 then s0 else (if d1 = 1 then s1 else s2))) := by
  have hg0 := drop_eq_eval s d1 0 hd (by decide) l57
  have hg1 := drop_eq_eval s d1 1 hd (by decide) l57
  by_cases h0 : d1 = 0
  · have hg : EvE Gen.prog s dropIs0 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h0] at hg0; exact hg0
    refine EvE.cond hg (truthy_boolVal true) ?_
    rw [if_pos h0]
    exact EvE.var l54
  · have hg0' : EvE Gen.prog s dropIs0 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h0] at hg0; exact hg0
    by_cases h1 : d1 = 1
    · have hg : EvE Gen.prog s dropIs1 (boolVal true) := by
        rw [decide_eq_true_eq.mpr h1] at hg1; exact hg1
      have hc : EvE Gen.prog s (.cond dropIs1 (.var 55) (.var 56)) (.f64 s1) :=
        EvE.cond hg (truthy_boolVal true) (EvE.var l55)
      rw [if_neg h0, if_pos h1]
      exact EvE.cond hg0' (truthy_boolVal false) hc
    · have hg : EvE Gen.prog s dropIs1 (boolVal false) := by
        rw [decide_eq_false_iff_not.mpr h1] at hg1; exact hg1
      have hc : EvE Gen.prog s (.cond dropIs1 (.var 55) (.var 56)) (.f64 s2) :=
        EvE.cond hg (truthy_boolVal false) (EvE.var l56)
      rw [if_neg h0, if_neg h1]
      exact EvE.cond hg0' (truthy_boolVal false) hc

/-- Pure second drop step: `span2 < (drop == 0 ? span0 : (drop == 1 ? span1 : span2)) ? 2 : drop`. -/
def drop2 (s2 s0 s1 d1 : Nat) : Nat :=
  if decide (f64Key s2 < f64Key (if d1 = 0 then s0 else (if d1 = 1 then s1 else s2))) then 2 else d1

/-- `drop1_lt`-style bound for `drop2`. -/
theorem drop2_lt (s2 s0 s1 d1 : Nat) (h : d1 < 2147483648) : drop2 s2 s0 s1 d1 < 2147483648 := by
  unfold drop2
  by_cases hc : decide (f64Key s2 < f64Key (if d1 = 0 then s0 else (if d1 = 1 then s1 else s2))) = true
  · rw [if_pos hc]; omega
  · rw [if_neg hc]
    exact h

/-- `if (span2 < (drop == 0 ? span0 : (drop == 1 ? span1 : span2))) drop = 2`. -/
theorem proj_drop2_exs (s : State) (s0 s1 s2 d1 : Nat)
    (l54 : s.locals 54 = some (.f64 s0)) (l55 : s.locals 55 = some (.f64 s1))
    (l56 : s.locals 56 = some (.f64 s2)) (l57 : s.locals 57 = some (.int ⟨32, true⟩ d1))
    (hd : d1 < 2147483648)
    (hn0 : f64IsNaN s0 = false) (hn1 : f64IsNaN s1 = false) (hn2 : f64IsNaN s2 = false) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .lt none (.var 56) (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
        (.set 57 (.const (.int ⟨32, true⟩ 2))) .skip) .normal s' ∧
      s'.locals 57 = some (.int ⟨32, true⟩ (drop2 s2 s0 s1 d1)) ∧
      (∀ t, t ≠ 57 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hcond := drop2_cond_eval s d1 s0 s1 s2 l54 l55 l56 l57 hd
  have hfin : f64IsNaN (if d1 = 0 then s0 else (if d1 = 1 then s1 else s2)) = false := by
    by_cases h0 : d1 = 0
    · rw [if_pos h0]; exact hn0
    · by_cases h1 : d1 = 1
      · rw [if_neg h0, if_pos h1]; exact hn1
      · rw [if_neg h0, if_neg h1]; exact hn2
  have hlt : EvE Gen.prog s
      (.bin .lt none (.var 56) (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
      (boolVal (decide (f64Key s2 < f64Key (if d1 = 0 then s0 else (if d1 = 1 then s1 else s2))))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l56) hcond (evalBin_f64_lt_t s2 _)
    simpa [hn2, hfin] using h
  by_cases hb : decide (f64Key s2 < f64Key (if d1 = 0 then s0 else (if d1 = 1 then s1 else s2))) = true
  · have hlt' : EvE Gen.prog s
        (.bin .lt none (.var 56) (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
        (boolVal true) := by
      simpa [hb] using hlt
    obtain ⟨s2', h2, l57b, u2, hm2, hr2⟩ :=
      set_exs_untouched s 57 _ _ (EvE.const _)
    refine ⟨s2', ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hlt' (truthy_boolVal true) h2
    · rw [l57b]; simp [drop2, hb]
    · intro t ht; rw [u2 t ht]
    · rw [hm2]
    · rw [hr2]
  · have hlt' : EvE Gen.prog s
        (.bin .lt none (.var 56) (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
        (boolVal false) := by
      simpa [hb] using hlt
    refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hlt' (truthy_boolVal false) (ExS.skip (p := Gen.prog))
    · rw [l57]; simp [drop2, hb]
    · intro t ht; rfl
    · rfl
    · rfl

/-- Pure `a0` selection: `(drop == 0) ? 1 : 0`. -/
def axisA0 (d : Nat) : Nat := if d = 0 then 1 else 0

/-- Pure `a1` selection: `(drop == 2) ? 1 : 2`. -/
def axisA1 (d : Nat) : Nat := if d = 2 then 1 else 2

/-- `set 58 = drop==0 ? 1 : 0`. -/
theorem axis0_exs (s : State) (d : Nat) (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (hd : d < 2147483648) :
    ∃ s', ExS Gen.prog s
      (.set 58 (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) .normal s' ∧
      s'.locals 58 = some (.int ⟨32, true⟩ (axisA0 d)) ∧
      (∀ t, t ≠ 58 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hg0 := drop_eq_eval s d 0 hd (by decide) l57
  by_cases h : d = 0
  · have hg : EvE Gen.prog s dropIs0 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))
        (.int ⟨32, true⟩ 1) :=
      EvE.cond hg (truthy_boolVal true) (EvE.const _)
    refine ⟨{ s with locals := s.locals.upd 58 (.int ⟨32, true⟩ 1) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd 58 (.int ⟨32, true⟩ 1)) 58 = _
      rw [Locals.upd_same, axisA0, if_pos h]
    · intro t ht
      show (s.locals.upd 58 (.int ⟨32, true⟩ 1)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]
  · have hg : EvE Gen.prog s dropIs0 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))
        (.int ⟨32, true⟩ 0) :=
      EvE.cond hg (truthy_boolVal false) (EvE.const _)
    refine ⟨{ s with locals := s.locals.upd 58 (.int ⟨32, true⟩ 0) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd 58 (.int ⟨32, true⟩ 0)) 58 = _
      rw [Locals.upd_same, axisA0, if_neg h]
    · intro t ht
      show (s.locals.upd 58 (.int ⟨32, true⟩ 0)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]

/-- `set 59 = drop==2 ? 1 : 2`. -/
theorem axis1_exs (s : State) (d : Nat) (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (hd : d < 2147483648) :
    ∃ s', ExS Gen.prog s
      (.set 59 (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))) .normal s' ∧
      s'.locals 59 = some (.int ⟨32, true⟩ (axisA1 d)) ∧
      (∀ t, t ≠ 59 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hg0 := drop_eq_eval s d 2 hd (by decide) l57
  by_cases h : d = 2
  · have hg : EvE Gen.prog s dropIs2 (boolVal true) := by
      rw [decide_eq_true_eq.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))
        (.int ⟨32, true⟩ 1) :=
      EvE.cond hg (truthy_boolVal true) (EvE.const _)
    refine ⟨{ s with locals := s.locals.upd 59 (.int ⟨32, true⟩ 1) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd 59 (.int ⟨32, true⟩ 1)) 59 = _
      rw [Locals.upd_same, axisA1, if_pos h]
    · intro t ht
      show (s.locals.upd 59 (.int ⟨32, true⟩ 1)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]
  · have hg : EvE Gen.prog s dropIs2 (boolVal false) := by
      rw [decide_eq_false_iff_not.mpr h] at hg0; exact hg0
    have hev : EvE Gen.prog s (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))
        (.int ⟨32, true⟩ 2) :=
      EvE.cond hg (truthy_boolVal false) (EvE.const _)
    refine ⟨{ s with locals := s.locals.upd 59 (.int ⟨32, true⟩ 2) }, ExS.set hev, ?_, ?_, rfl, rfl⟩
    · show (s.locals.upd 59 (.int ⟨32, true⟩ 2)) 59 = _
      rw [Locals.upd_same, axisA1, if_neg h]
    · intro t ht
      show (s.locals.upd 59 (.int ⟨32, true⟩ 2)) t = s.locals t
      rw [Locals.upd_ne (h := ht)]

/-- The `a0`/`a1` pair, in order. -/
theorem proj_axis_exs (s : State) (d : Nat)
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d)) (hd : d < 2147483648) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 58 (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
        (.set 59 (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2))))) .normal s' ∧
      s'.locals 58 = some (.int ⟨32, true⟩ (axisA0 d)) ∧
      s'.locals 59 = some (.int ⟨32, true⟩ (axisA1 d)) ∧
      (∀ t, t ≠ 58 → t ≠ 59 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l58, u1, hm1, hr1⟩ := axis0_exs s d l57 hd
  have l57s1 : s1.locals 57 = some (.int ⟨32, true⟩ d) := by
    rw [u1 57 (by decide)]; exact l57
  obtain ⟨s2, h2, l59, u2, hm2, hr2⟩ := axis1_exs s1 d l57s1 hd
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 h2
  · rw [u2 58 (by decide)]; exact l58
  · exact l59
  · intro t ht58 ht59
    rw [u2 t ht59, u1 t ht58]
  · rw [hm2]; exact hm1
  · rw [hr2]; exact hr1

/-- The whole fallback drop/axis selection: set 57 = 0, the two `if` steps, and the two axis locals. -/
def dropSelect : Stmt :=
  .seq (.set 57 (.const (.int ⟨32, true⟩ 0)))
    (.seq (.ite (.bin .lt none (.var 55) (.var 54))
      (.set 57 (.const (.int ⟨32, true⟩ 1))) .skip)
      (.seq (.ite (.bin .lt none (.var 56)
        (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
        (.set 57 (.const (.int ⟨32, true⟩ 2))) .skip)
        (.seq (.set 58 (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
          (.set 59 (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))))))

theorem dropSelect_exs (s : State) (s0 s1 s2 : Nat)
    (l54 : s.locals 54 = some (.f64 s0)) (l55 : s.locals 55 = some (.f64 s1))
    (l56 : s.locals 56 = some (.f64 s2))
    (hn0 : f64IsNaN s0 = false) (hn1 : f64IsNaN s1 = false) (hn2 : f64IsNaN s2 = false) :
    ∃ s', ExS Gen.prog s dropSelect .normal s' ∧
      s'.locals 57 = some (.int ⟨32, true⟩ (drop2 s2 s0 s1 (drop1 s0 s1))) ∧
      s'.locals 58 = some (.int ⟨32, true⟩ (axisA0 (drop2 s2 s0 s1 (drop1 s0 s1)))) ∧
      s'.locals 59 = some (.int ⟨32, true⟩ (axisA1 (drop2 s2 s0 s1 (drop1 s0 s1)))) ∧
      (∀ t, t ≠ 57 → t ≠ 58 → t ≠ 59 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  -- step 1: set 57 := 0
  obtain ⟨s1', h1, l57a, u1, hm1, hr1⟩ := set_exs_untouched s 57
    (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) (EvE.const _)
  have l54s1' : s1'.locals 54 = some (.f64 s0) := by rw [u1 54 (by decide)]; exact l54
  have l55s1' : s1'.locals 55 = some (.f64 s1) := by rw [u1 55 (by decide)]; exact l55
  have l56s1' : s1'.locals 56 = some (.f64 s2) := by rw [u1 56 (by decide)]; exact l56
  -- step 2: if (s1 < s0) drop := 1
  obtain ⟨s2', h2, l57b, u2, hm2, hr2⟩ :=
    drop1_if_exs s1' s0 s1 0 l54s1' l55s1' l57a hn0 hn1 (by decide)
  have l57s2' : s2'.locals 57 = some (.int ⟨32, true⟩ (drop1 s0 s1)) := by
    rw [l57b]; simp [drop1]
  have l54s2' : s2'.locals 54 = some (.f64 s0) := by rw [u2 54 (by decide), u1 54 (by decide)]; exact l54
  have l55s2' : s2'.locals 55 = some (.f64 s1) := by rw [u2 55 (by decide), u1 55 (by decide)]; exact l55
  have l56s2' : s2'.locals 56 = some (.f64 s2) := by rw [u2 56 (by decide), u1 56 (by decide)]; exact l56
  -- step 3: if (s2 < chosen) drop := 2
  have hd1 : drop1 s0 s1 < 2147483648 := drop1_lt s0 s1
  obtain ⟨s3', h3, l57c, u3, hm3, hr3⟩ :=
    proj_drop2_exs s2' s0 s1 s2 (drop1 s0 s1) l54s2' l55s2' l56s2' l57s2' hd1 hn0 hn1 hn2
  have l57s3' : s3'.locals 57 = some (.int ⟨32, true⟩ (drop2 s2 s0 s1 (drop1 s0 s1))) := l57c
  -- step 4: set 58 := drop==0 ? 1 : 0
  have hd2 : drop2 s2 s0 s1 (drop1 s0 s1) < 2147483648 := drop2_lt _ _ _ _ hd1
  obtain ⟨s4', h4, l58, u4, hm4, hr4⟩ := axis0_exs s3' (drop2 s2 s0 s1 (drop1 s0 s1)) l57s3' hd2
  have l57s4' : s4'.locals 57 = some (.int ⟨32, true⟩ (drop2 s2 s0 s1 (drop1 s0 s1))) := by
    rw [u4 57 (by decide)]; exact l57s3'
  -- step 5: set 59 := drop==2 ? 1 : 2
  obtain ⟨s5', h5, l59, u5, hm5, hr5⟩ := axis1_exs s4' (drop2 s2 s0 s1 (drop1 s0 s1)) l57s4' hd2
  refine ⟨s5', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dropSelect
    -- h1: set 57 := 0 (s -> s1'); h2: ite1 (s1' -> s2'); h3: ite2 (s2' -> s3'); h4: set 58; h5: set 59
    -- dropSelect = .seq (.set 0) (.seq ite1 (.seq ite2 (.seq set58 set59)))
    have h456 : ExS Gen.prog s3'
        (.seq (.set 58 (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
          (.set 59 (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))))
        .normal s5' :=
      ExS.seq (p := Gen.prog) h4 h5
    have h345 : ExS Gen.prog s2'
        (.seq (.ite (.bin .lt none (.var 56)
            (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
            (.set 57 (.const (.int ⟨32, true⟩ 2))) .skip)
          (.seq (.set 58 (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
            (.set 59 (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2))))))
        .normal s5' :=
      ExS.seq (p := Gen.prog) h3 h456
    have h234 : ExS Gen.prog s1'
        (.seq (.ite (.bin .lt none (.var 55) (.var 54))
            (.set 57 (.const (.int ⟨32, true⟩ 1))) .skip)
          (.seq (.ite (.bin .lt none (.var 56)
              (.cond dropIs0 (.var 54) (.cond dropIs1 (.var 55) (.var 56))))
              (.set 57 (.const (.int ⟨32, true⟩ 2))) .skip)
            (.seq (.set 58 (.cond dropIs0 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
              (.set 59 (.cond dropIs2 (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))))))
        .normal s5' :=
      ExS.seq (p := Gen.prog) h2 h345
    exact ExS.seq (p := Gen.prog) h1 h234
  · rw [u5 57 (by decide), u4 57 (by decide)]; exact l57c
  · rw [u5 58 (by decide)]; exact l58
  · exact l59
  · intro t h57 h58 h59
    rw [u5 t h59, u4 t h58, u3 t h57, u2 t h57, u1 t h57]
  · rw [hm5, hm4, hm3, hm2, hm1]
  · rw [hr5, hr4, hr3, hr2, hr1]

/-- `base[c]` at element size `elem`, as the address `b + off + c*elem`. -/
theorem index_const_at (s : State) (b : Nat) (blk : Block) (v off : Nat) (c elem : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b off)) (hm : s.mem b = some blk)
    (hc : c < 2147483648) (hbnd : off + c * elem ≤ blk.length) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ c)) elem)
      (.ptr b (off + c * elem)) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ c = (c : Int) := by
    unfold IntTy.toInt
    rw [show (⟨32, true⟩ : IntTy).signed = true from rfl,
      show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      show 2 ^ ((⟨32, true⟩ : IntTy).width - 1) = 2147483648 from by decide]
    rw [if_neg (by omega)]
  simp only [ptrAdd, hm, h1]
  rw [if_pos (show 0 ≤ (off : Int) + (c : Int) * (elem : Int) ∧
      (off : Int) + (c : Int) * (elem : Int) ≤ (blk.length : Int) by constructor <;> omega)]
  congr 1

/-- The projection's centroid loads: `cx = pts[0]`, `cy = pts[1]`, `cz = pts[2]`. -/
theorem proj_centroid_exs (s : State) (pb elem : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoad s.mem pb elem pblk g)
    (hb1' : elem + elem ≤ pblk.length) (hb2' : 2 * elem + elem ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 5 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) elem)))
        (.seq (.set 6 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) elem)))
          (.set 7 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) elem))))) .normal s' ∧
      s'.locals 5 = some (.f64 (g 0)) ∧ s'.locals 6 = some (.f64 (g 1)) ∧
      s'.locals 7 = some (.f64 (g 2)) ∧
      (∀ t, t ≠ 5 → t ≠ 6 → t ≠ 7 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  have hv : EvE Gen.prog s (.var 0) (.ptr pb 0) := EvE.var l0
  have hidx0 : EvE Gen.prog s (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) elem)
      (.ptr pb (0 * elem)) := by
    simpa using index_const_at s pb pblk 0 0 0 elem hv hm (by decide) (by omega)
  obtain ⟨s1, h1, l5, u1, hm1, hr1⟩ :=
    set_exs_untouched s 5 _ (.f64 (g 0)) (EvE.load hidx0 (hload 0 (by omega)))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have hload1 : PtsLoad s1.mem pb elem pblk g := by rw [hm1]; exact hload
  have hidx1 : EvE Gen.prog s1 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) elem)
      (.ptr pb (1 * elem)) := by
    simpa using index_const_at s1 pb pblk 0 0 1 elem (EvE.var l0s1)
      (by rw [hm1]; exact hm) (by decide) (by omega)
  obtain ⟨s2, h2, l6, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 6 _ (.f64 (g 1))
      (EvE.load hidx1 (by simpa using hload1 1 (by simpa using hb1')))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by rw [u2 0 (by decide), u1 0 (by decide)]; exact l0
  have hload2 : PtsLoad s2.mem pb elem pblk g := by rw [hm2]; exact hload1
  have hidx2 : EvE Gen.prog s2 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) elem)
      (.ptr pb (2 * elem)) := by
    simpa using index_const_at s2 pb pblk 0 0 2 elem (EvE.var l0s2)
      (by rw [hm2, hm1]; exact hm) (by decide) (by simpa using hb2)
  obtain ⟨s3, h3, l7, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 7 _ (.f64 (g 2))
      (EvE.load hidx2 (by simpa using hload2 2 hb2'))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 5 (by decide), u2 5 (by decide)]; exact l5
  · rw [u3 6 (by decide)]; exact l6
  · exact l7
  · intro t h5 h6 h7
    rw [u3 t h7, u2 t h6, u1 t h5]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `uint32_t & uint32_t` (bitwise and), as the flag tests use it. -/
theorem evalBin_band_u32 (a b : Nat) :
    evalBin .band (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (.int ⟨32, false⟩ (a &&& b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf]

/-- The translated `flags & (uint32_t)TOBJ_TESS_FLAG_NORMAL_GIVEN` guard. -/
theorem flags_guard_eval (s : State) (f : Nat)
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ f)) :
    EvE Gen.prog s
      (.bin .band (some ⟨32, false⟩) (.var 3)
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
      (.int ⟨32, false⟩ (f &&& 4)) := by
  have hcast : evalCast ⟨32, false⟩ (.int ⟨32, true⟩ 4) = .ok (.int ⟨32, false⟩ 4) :=
    evalCast_i32_to_u32 4 (by decide)
  have h := EvE.bin (p := Gen.prog) (EvE.var l3)
    (EvE.cast (p := Gen.prog) (EvE.const _) hcast) (evalBin_band_u32 f 4)
  simpa using h

theorem truthy_flags (f : Nat) : truthy (.int ⟨32, false⟩ (f &&& 4)) = .ok ((f &&& 4) != 0) := rfl

/-- Projection prefix (`_d`): `coordmax = 0.0`, `i = 0`, loop 0, then `nx = ny = nz = 0.0`. -/
theorem proj_prefix_d_exs (g : Nat → Nat) (s : State) (pb : Nat) (pblk : Block) (n : Nat)
    (hn3 : 3 * n < 4294967296) (hlen : 24 * n ≤ pblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb 8 pblk g)
    (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 8 (.const (.f64 0)))
        (.seq (.seq (.set 9 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.tobj_tess_project_d_loop0)
          (.seq (.set 11 (.const (.f64 0)))
            (.seq (.set 12 (.const (.f64 0))) (.set 13 (.const (.f64 0))))))) .normal s' ∧
      s'.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      s'.locals 11 = some (.f64 0) ∧ s'.locals 12 = some (.f64 0) ∧
      s'.locals 13 = some (.f64 0) ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → t ≠ 11 → t ≠ 12 → t ≠ 13 →
        s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l8, u1, hm1, hr1⟩ :=
    set_exs_untouched s 8 _ (.f64 0) (EvE.const _)
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l5s1 : s1.locals 5 = some (.f64 (g 0)) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 (g 1)) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 (g 2)) := by rw [u1 7 (by decide)]; exact l7
  have hm1' : s1.mem = s.mem := hm1
  obtain ⟨s2, h2, l9, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 9 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by rw [u2 0 (by decide), u1 0 (by decide)]; exact l0
  have l1s2 : s2.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u2 1 (by decide), u1 1 (by decide)]; exact l1
  have l5s2 : s2.locals 5 = some (.f64 (g 0)) := by
    rw [u2 5 (by decide), u1 5 (by decide)]; exact l5
  have l6s2 : s2.locals 6 = some (.f64 (g 1)) := by
    rw [u2 6 (by decide), u1 6 (by decide)]; exact l6
  have l7s2 : s2.locals 7 = some (.f64 (g 2)) := by
    rw [u2 7 (by decide), u1 7 (by decide)]; exact l7
  have hm2' : s2.mem = s.mem := by rw [hm2, hm1]
  have hro2 : s2.ro = false := by rw [hr2, hr1]; exact hro
  have l8s2 : s2.locals 8 = some (.f64 0) := by rw [u2 8 (by decide)]; exact l8
  have hload' : ∀ i, i < 3 * n → load s.mem .f64 (.ptr pb (i * 8)) = .ok (.f64 (g i)) :=
    fun i hi => hload i (by omega)
  obtain ⟨sf, hloop, l8f, l5f, l6f, l7f, hmf, frf, sfro⟩ :=
    proj0_loopD g s.mem pb pblk n (g 0) (g 1) (g 2) hn3 hm hlen hload' hg
      s2 l0s2 l1s2 l5s2 l6s2 l7s2 l9 l8s2 hm2' hro2
  obtain ⟨sg, h11, l11, u11, hm11, hr11⟩ :=
    set_exs_untouched sf 11 _ (.f64 0) (EvE.const _)
  obtain ⟨sh, h12, l12, u12, hm12, hr12⟩ :=
    set_exs_untouched sg 12 _ (.f64 0) (EvE.const _)
  obtain ⟨s4, h13, l13, u13, hm13, hr13⟩ :=
    set_exs_untouched sh 13 _ (.f64 0) (EvE.const _)
  refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq (ExS.seq h2 hloop)
      (ExS.seq h11 (ExS.seq h12 h13)))
  · rw [u13 8 (by decide), u12 8 (by decide), u11 8 (by decide)]; exact l8f
  · rw [u13 11 (by decide), u12 11 (by decide)]; exact l11
  · rw [u13 12 (by decide)]; exact l12
  · exact l13
  · intro t h8 h9 h10 h11' h12' h13'
    rw [u13 t h13', u12 t h12', u11 t h11']
    rw [frf t h8 h9 h10]
    rw [u2 t h9, u1 t h8]
  · rw [hm13, hm12, hm11, hmf]
  · rw [hr13, hr12, hr11, sfro, hro]

/-- The normal source: `flags & TOBJ_TESS_FLAG_NORMAL_GIVEN` selects the given
    normal (`gn`) or the Newell loop (`newellFold`). -/
theorem proj_normal_d_exs (g gn : Nat → Nat) (s : State) (pb gb : Nat)
    (pblk gblk : Block) (n f : Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb 8 pblk g)
    (hbnd : ∀ t, t ≤ 3 * n → t * 8 ≤ pblk.length)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)))
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l2 : s.locals 2 = some (.ptr gb 0))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ f))
    (l11 : s.locals 11 = some (.f64 0)) (l12 : s.locals 12 = some (.f64 0))
    (l13 : s.locals 13 = some (.f64 0))
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .band (some ⟨32, false⟩) (.var 3)
            (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4))))
        (.seq (.set 11 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8)))
          (.seq (.set 12 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8)))
            (.set 13 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 8)))))
        (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          Gen.tobj_tess_project_d_loop1)) .normal s' ∧
      s'.locals 11 = some (.f64 (if (f &&& 4) != 0 then gn 0 else (newellFold g n (0, 0, 0) n).1)) ∧
      s'.locals 12 = some (.f64 (if (f &&& 4) != 0 then gn 1 else (newellFold g n (0, 0, 0) n).2.1)) ∧
      s'.locals 13 = some (.f64 (if (f &&& 4) != 0 then gn 2 else (newellFold g n (0, 0, 0) n).2.2)) ∧
      (∀ t, t < 11 ∨ 21 < t → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hg := flags_guard_eval s f l3
  by_cases hb : ((f &&& 4) != 0) = true
  · -- given normal: three loads from `given_normal`
    have hidx0 : EvE Gen.prog s (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8)
        (.ptr gb (0 * 8)) := by
      simpa using index_const_at s gb gblk 2 0 0 8 (EvE.var l2) hmg (by decide) (by omega)
    obtain ⟨sA1, hA1, l11a, uA1, hmA1, hrA1⟩ :=
      set_exs_untouched s 11 _ (.f64 (gn 0)) (EvE.load hidx0 (by simpa using hgload 0 (by decide)))
    have l2A1 : sA1.locals 2 = some (.ptr gb 0) := by rw [uA1 2 (by decide)]; exact l2
    have hgload1 : load sA1.mem .f64 (.ptr gb (1 * 8)) = .ok (.f64 (gn 1)) := by
      rw [hmA1]; exact hgload 1 (by decide)
    have hidx1 : EvE Gen.prog sA1 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8)
        (.ptr gb (1 * 8)) := by
      simpa using index_const_at sA1 gb gblk 2 0 1 8 (EvE.var l2A1)
        (by rw [hmA1]; exact hmg) (by decide) (by omega)
    obtain ⟨sA2, hA2, l12a, uA2, hmA2, hrA2⟩ :=
      set_exs_untouched sA1 12 _ (.f64 (gn 1)) (EvE.load hidx1 (by simpa using hgload1))
    have l2A2 : sA2.locals 2 = some (.ptr gb 0) := by
      rw [uA2 2 (by decide), uA1 2 (by decide)]; exact l2
    have hgload2 : load sA2.mem .f64 (.ptr gb (2 * 8)) = .ok (.f64 (gn 2)) := by
      rw [hmA2, hmA1]; exact hgload 2 (by decide)
    have hidx2 : EvE Gen.prog sA2 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 8)
        (.ptr gb (2 * 8)) := by
      simpa using index_const_at sA2 gb gblk 2 0 2 8 (EvE.var l2A2)
        (by rw [hmA2, hmA1]; exact hmg) (by decide) (by omega)
    obtain ⟨sA3, hA3, l13a, uA3, hmA3, hrA3⟩ :=
      set_exs_untouched sA2 13 _ (.f64 (gn 2)) (EvE.load hidx2 (by simpa using hgload2))
    have hbranch : ExS Gen.prog s
        (if (f &&& 4) != 0 then
          (.seq (.set 11 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8)))
            (.seq (.set 12 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8)))
              (.set 13 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 8)))))
        else
          (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.tobj_tess_project_d_loop1)) .normal sA3 := by
      rw [hb]
      exact ExS.seq hA1 (ExS.seq hA2 hA3)
    refine ⟨sA3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hg (truthy_flags f) hbranch
    · rw [uA3 11 (by decide), uA2 11 (by decide)]; simp [hb]; exact l11a
    · rw [uA3 12 (by decide)]; simp [hb]; exact l12a
    · simp [hb]; exact l13a
    · intro t ht
      rw [uA3 t (by omega), uA2 t (by omega), uA1 t (by omega)]
    · rw [hmA3, hmA2, hmA1]
    · rw [hrA3, hrA2, hrA1]
  · -- Newell loop
    have hbf : ((f &&& 4) != 0) = false := Bool.eq_false_iff.mpr hb
    obtain ⟨sB0, hB0, l14, uB0, hmB0, hrB0⟩ :=
      set_exs_untouched s 14 _ (.int ⟨32, false⟩ 0)
        (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
    have l0B : sB0.locals 0 = some (.ptr pb 0) := by rw [uB0 0 (by decide)]; exact l0
    have l1B : sB0.locals 1 = some (.int ⟨32, false⟩ n) := by rw [uB0 1 (by decide)]; exact l1
    have l11B : sB0.locals 11 = some (.f64 0) := by rw [uB0 11 (by decide)]; exact l11
    have l12B : sB0.locals 12 = some (.f64 0) := by rw [uB0 12 (by decide)]; exact l12
    have l13B : sB0.locals 13 = some (.f64 0) := by rw [uB0 13 (by decide)]; exact l13
    have hrB0' : sB0.ro = false := by rw [hrB0, hro]
    obtain ⟨sf, hloop, l11f, l12f, l13f, hmf, hrof, frf⟩ :=
      proj1_loop 8 g s.mem pb pblk n hn hn32 hm hload hbnd
        sB0 l0B l1B l14 l11B l12B l13B hmB0 hrB0'
    have hbranch : ExS Gen.prog s
        (if (f &&& 4) != 0 then
          (.seq (.set 11 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8)))
            (.seq (.set 12 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8)))
              (.set 13 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 8)))))
        else
          (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
            Gen.tobj_tess_project_d_loop1)) .normal sf := by
      rw [hbf]
      exact ExS.seq hB0 hloop
    refine ⟨sf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ExS.ite (p := Gen.prog) hg (truthy_flags f) hbranch
    · rw [l11f]; simp [hbf]
    · rw [l12f]; simp [hbf]
    · rw [l13f]; simp [hbf]
    · intro t ht
      rw [frf t ht, uB0 t (by omega)]
    · exact hmf
    · rw [hrof, hro]

/-- Fallback bbox initialisation: `mn_i = mx_i = pts[i]` for i = 0,1,2 (locals 44..49). -/
theorem proj_bbox_init_d_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoad s.mem pb 8 pblk g)
    (hb1' : 8 + 8 ≤ pblk.length) (hb2' : 16 + 8 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq
        (.seq (.set 44 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
          (.set 45 (.var 44)))
        (.seq
          (.seq (.set 46 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
            (.set 47 (.var 46)))
          (.seq (.set 48 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 8)))
            (.set 49 (.var 48))))) .normal s' ∧
      s'.locals 44 = some (.f64 (g 0)) ∧ s'.locals 45 = some (.f64 (g 0)) ∧
      s'.locals 46 = some (.f64 (g 1)) ∧ s'.locals 47 = some (.f64 (g 1)) ∧
      s'.locals 48 = some (.f64 (g 2)) ∧ s'.locals 49 = some (.f64 (g 2)) ∧
      (∀ t, t < 44 ∨ 49 < t → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb1 := Nat.le_of_add_right_le hb1'
  have hb2 := Nat.le_of_add_right_le hb2'
  obtain ⟨s1, h1, l44, u1, hm1, hr1⟩ :=
    set_exs_untouched s 44 _ (.f64 (g 0))
      (EvE.load (by
        simpa using index_const_at s pb pblk 0 0 0 8 (EvE.var l0) hm (by decide) (by omega))
        (by simpa using hload 0 (by omega)))
  obtain ⟨s2, h2, l45, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 45 _ (.f64 (g 0))
      (EvE.var l44)
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    rw [u2 0 (by decide), u1 0 (by decide)]; exact l0
  have hm2' : s2.mem pb = some pblk := by rw [hm2, hm1]; exact hm
  have hload2' : PtsLoad s2.mem pb 8 pblk g := by rw [hm2, hm1]; exact hload
  obtain ⟨s3, h3, l46, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 46 _ (.f64 (g 1))
      (EvE.load (by
        simpa using index_const_at s2 pb pblk 0 0 1 8 (EvE.var l0s2) hm2' (by decide) (by omega))
        (by simpa using hload2' 1 hb1'))
  obtain ⟨s4, h4, l47, u4, hm4, hr4⟩ :=
    set_exs_untouched s3 47 _ (.f64 (g 1))
      (EvE.var l46)
  have l0s4 : s4.locals 0 = some (.ptr pb 0) := by
    rw [u4 0 (by decide), u3 0 (by decide), u2 0 (by decide), u1 0 (by decide)]; exact l0
  have hm4' : s4.mem pb = some pblk := by rw [hm4, hm3, hm2, hm1]; exact hm
  have hload4' : PtsLoad s4.mem pb 8 pblk g := by rw [hm4, hm3, hm2, hm1]; exact hload
  obtain ⟨s5, h5, l48, u5, hm5, hr5⟩ :=
    set_exs_untouched s4 48 _ (.f64 (g 2))
      (EvE.load (by
        simpa using index_const_at s4 pb pblk 0 0 2 8 (EvE.var l0s4) hm4' (by decide) (by omega))
        (by simpa using hload4' 2 hb2'))
  obtain ⟨s6, h6, l49, u6, hm6, hr6⟩ :=
    set_exs_untouched s5 49 _ (.f64 (g 2))
      (EvE.var l48)
  refine ⟨s6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (ExS.seq h1 h2) (ExS.seq (ExS.seq h3 h4) (ExS.seq h5 h6))
  · rw [u6 44 (by decide), u5 44 (by decide), u4 44 (by decide), u3 44 (by decide),
      u2 44 (by decide)]; exact l44
  · rw [u6 45 (by decide), u5 45 (by decide), u4 45 (by decide), u3 45 (by decide)]; exact l45
  · rw [u6 46 (by decide), u5 46 (by decide), u4 46 (by decide)]; exact l46
  · rw [u6 47 (by decide), u5 47 (by decide)]; exact l47
  · rw [u6 48 (by decide)]; exact l48
  · exact l49
  · intro t ht
    rw [u6 t (by omega), u5 t (by omega), u4 t (by omega), u3 t (by omega), u2 t (by omega),
      u1 t (by omega)]
  · rw [hm6, hm5, hm4, hm3, hm2, hm1]
  · rw [hr6, hr5, hr4, hr3, hr2, hr1]

/-! ### Fine-grained project steps (single statements / pairs, matching the AST) -/

/-- `set 22 = nx² + ny² + nz²`. -/
theorem proj_len2_d_exs (s : State) (n1 n2 n3 : Nat)
    (l11 : s.locals 11 = some (.f64 n1)) (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.set 22 (.bin .add (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 11) (.var 11))
          (.bin .mul (some ⟨64, false⟩) (.var 12) (.var 12)))
        (.bin .mul (some ⟨64, false⟩) (.var 13) (.var 13)))) .normal s' ∧
      s'.locals 22 = some (.f64 (F64.addBits
        (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2)) (F64.mulBits n3 n3))) ∧
      (∀ t, t ≠ 22 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have h11 := EvE.bin (p := Gen.prog) (EvE.var l11) (EvE.var l11) (evalBin_f64_mul_t n1 n1)
  have h12 := EvE.bin (p := Gen.prog) (EvE.var l12) (EvE.var l12) (evalBin_f64_mul_t n2 n2)
  have h13 := EvE.bin (p := Gen.prog) (EvE.var l13) (EvE.var l13) (evalBin_f64_mul_t n3 n3)
  have hin := EvE.bin h11 h12 (evalBin_f64_add_t _ _)
  have hall := EvE.bin hin h13 (evalBin_f64_add_t _ _)
  exact set_exs_untouched s 22 _ _ hall

/-- `set 23 = coordmax²`. -/
theorem proj_cm2_d_exs (s : State) (mx : Nat) (l8 : s.locals 8 = some (.f64 mx)) :
    ∃ s', ExS Gen.prog s (.set 23 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 8))) .normal s' ∧
      s'.locals 23 = some (.f64 (F64.mulBits mx mx)) ∧
      (∀ t, t ≠ 23 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 23 _ _ (EvE.bin (p := Gen.prog) (EvE.var l8) (EvE.var l8)
    (evalBin_f64_mul_t mx mx))

/-- `set 24 = cm2² * REL_N`. -/
theorem proj_thresh_d_exs (s : State) (cm2 : Nat) (l23 : s.locals 23 = some (.f64 cm2)) :
    ∃ s', ExS Gen.prog s
      (.set 24 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 23) (.var 23))
        (.const (.f64 relNBits)))) .normal s' ∧
      s'.locals 24 = some (.f64 (F64.mulBits (F64.mulBits cm2 cm2) relNBits)) ∧
      (∀ t, t ≠ 24 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hs := EvE.bin (p := Gen.prog) (EvE.var l23) (EvE.var l23) (evalBin_f64_mul_t cm2 cm2)
  have h := EvE.bin hs (EvE.const _) (evalBin_f64_mul_t _ relNBits)
  exact set_exs_untouched s 24 _ _ h

/-- `set 54 = mx0 - mn0`. -/
theorem proj_span0_d_exs (s : State) (mn0 mx0 : Nat)
    (l44 : s.locals 44 = some (.f64 mn0)) (l45 : s.locals 45 = some (.f64 mx0)) :
    ∃ s', ExS Gen.prog s (.set 54 (.bin .sub (some ⟨64, false⟩) (.var 45) (.var 44))) .normal s' ∧
      s'.locals 54 = some (.f64 (F64.subBits mx0 mn0)) ∧
      (∀ t, t ≠ 54 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 54 _ _ (EvE.bin (p := Gen.prog) (EvE.var l45) (EvE.var l44)
    (evalBin_f64_sub_t mx0 mn0))

/-- `set 55 = mx1 - mn1`. -/
theorem proj_span1_d_exs (s : State) (mn1 mx1 : Nat)
    (l46 : s.locals 46 = some (.f64 mn1)) (l47 : s.locals 47 = some (.f64 mx1)) :
    ∃ s', ExS Gen.prog s (.set 55 (.bin .sub (some ⟨64, false⟩) (.var 47) (.var 46))) .normal s' ∧
      s'.locals 55 = some (.f64 (F64.subBits mx1 mn1)) ∧
      (∀ t, t ≠ 55 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 55 _ _ (EvE.bin (p := Gen.prog) (EvE.var l47) (EvE.var l46)
    (evalBin_f64_sub_t mx1 mn1))

/-- `set 56 = mx2 - mn2`. -/
theorem proj_span2_d_exs (s : State) (mn2 mx2 : Nat)
    (l48 : s.locals 48 = some (.f64 mn2)) (l49 : s.locals 49 = some (.f64 mx2)) :
    ∃ s', ExS Gen.prog s (.set 56 (.bin .sub (some ⟨64, false⟩) (.var 49) (.var 48))) .normal s' ∧
      s'.locals 56 = some (.f64 (F64.subBits mx2 mn2)) ∧
      (∀ t, t ≠ 56 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 56 _ _ (EvE.bin (p := Gen.prog) (EvE.var l49) (EvE.var l48)
    (evalBin_f64_sub_t mx2 mn2))

/-- `set 44 = pts[0]; set 45 = (var 44)`. -/
theorem proj_bbox_pair0_d_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoad s.mem pb 8 pblk g) (hb0' : 0 * 8 + 8 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 44 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
        (.set 45 (.var 44))) .normal s' ∧
      s'.locals 44 = some (.f64 (g 0)) ∧ s'.locals 45 = some (.f64 (g 0)) ∧
      (∀ t, t ≠ 44 → t ≠ 45 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb0 := Nat.le_of_add_right_le hb0'
  obtain ⟨s1, h1, l44, u1, hm1, hr1⟩ :=
    set_exs_untouched s 44 _ (.f64 (g 0))
      (EvE.load (by simpa using index_const_at s pb pblk 0 0 0 8 (EvE.var l0) hm (by decide) hb0)
        (by simpa using hload 0 hb0'))
  obtain ⟨s2, h2, l45, u2, hm2, hr2⟩ := set_exs_untouched s1 45 _ (.f64 (g 0)) (EvE.var l44)
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [u2 44 (by decide)]; exact l44
  · exact l45
  · intro t h44 h45; rw [u2 t h45, u1 t h44]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- `set 46 = pts[1]; set 47 = (var 46)`. -/
theorem proj_bbox_pair1_d_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoad s.mem pb 8 pblk g) (hb1' : 1 * 8 + 8 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 46 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
        (.set 47 (.var 46))) .normal s' ∧
      s'.locals 46 = some (.f64 (g 1)) ∧ s'.locals 47 = some (.f64 (g 1)) ∧
      (∀ t, t ≠ 46 → t ≠ 47 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb1 := Nat.le_of_add_right_le hb1'
  obtain ⟨s1, h1, l46, u1, hm1, hr1⟩ :=
    set_exs_untouched s 46 _ (.f64 (g 1))
      (EvE.load (by simpa using index_const_at s pb pblk 0 0 1 8 (EvE.var l0) hm (by decide) hb1)
        (by simpa using hload 1 hb1'))
  obtain ⟨s2, h2, l47, u2, hm2, hr2⟩ := set_exs_untouched s1 47 _ (.f64 (g 1)) (EvE.var l46)
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [u2 46 (by decide)]; exact l46
  · exact l47
  · intro t h46 h47; rw [u2 t h47, u1 t h46]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- `set 48 = pts[2]; set 49 = (var 48)`. -/
theorem proj_bbox_pair2_d_exs (s : State) (pb : Nat) (pblk : Block) (g : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr pb 0)) (hm : s.mem pb = some pblk)
    (hload : PtsLoad s.mem pb 8 pblk g) (hb2' : 2 * 8 + 8 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 48 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 8)))
        (.set 49 (.var 48))) .normal s' ∧
      s'.locals 48 = some (.f64 (g 2)) ∧ s'.locals 49 = some (.f64 (g 2)) ∧
      (∀ t, t ≠ 48 → t ≠ 49 → s'.locals t = s.locals t) ∧ s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hb2 := Nat.le_of_add_right_le hb2'
  obtain ⟨s1, h1, l48, u1, hm1, hr1⟩ :=
    set_exs_untouched s 48 _ (.f64 (g 2))
      (EvE.load (by simpa using index_const_at s pb pblk 0 0 2 8 (EvE.var l0) hm (by decide) hb2)
        (by simpa using hload 2 hb2'))
  obtain ⟨s2, h2, l49, u2, hm2, hr2⟩ := set_exs_untouched s1 49 _ (.f64 (g 2)) (EvE.var l48)
  refine ⟨s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 h2
  · rw [u2 48 (by decide)]; exact l48
  · exact l49
  · intro t h48 h49; rw [u2 t h49, u1 t h48]
  · rw [hm2, hm1]
  · rw [hr2, hr1]

/-- `set 9 = 0; loop 0` — the `coordmax` scan. -/
theorem proj_init_d_exs (g : Nat → Nat) (s : State) (pb : Nat) (pblk : Block) (n : Nat)
    (hn3 : 3 * n < 4294967296) (hlen : 24 * n ≤ pblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb 8 pblk g)
    (hg : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (l8 : s.locals 8 = some (.f64 0)) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 9 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_d_loop0) .normal s' ∧
      s'.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) ∧
      s'.locals 5 = some (.f64 (g 0)) ∧ s'.locals 6 = some (.f64 (g 1)) ∧
      s'.locals 7 = some (.f64 (g 2)) ∧
      (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l9, u1, hm1, hr1⟩ :=
    set_exs_untouched s 9 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l5s1 : s1.locals 5 = some (.f64 (g 0)) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 (g 1)) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 (g 2)) := by rw [u1 7 (by decide)]; exact l7
  have l8s1 : s1.locals 8 = some (.f64 0) := by rw [u1 8 (by decide)]; exact l8
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  have hload' : ∀ i, i < 3 * n → load s.mem .f64 (.ptr pb (i * 8)) = .ok (.f64 (g i)) :=
    fun i hi => hload i (by omega)
  obtain ⟨sf, hloop, l8f, l5f, l6f, l7f, hmf, frf, srof⟩ :=
    proj0_loopD g s.mem pb pblk n (g 0) (g 1) (g 2) hn3 hm hlen hload' hg
      s1 l0s1 l1s1 l5s1 l6s1 l7s1 l9 l8s1 hm1 hro1
  refine ⟨sf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · exact l8f
  · exact l5f
  · exact l6f
  · exact l7f
  · intro t h8 h9 h10; rw [frf t h8 h9 h10, u1 t h9]
  · constructor
    · rw [hmf]
    · rw [srof, hro]

/-- The `is_finite(len2) && len2 > thresh && len2 > 0` guard, taken branch. -/
theorem proj_guard_true_d_exs (s : State) (len2 thresh : Nat) (good : Stmt)
    (o : Outcome) (s' : State)
    (l22 : s.locals 22 = some (.f64 len2)) (l24 : s.locals 24 = some (.f64 thresh))
    (hna : f64IsNaN len2 = false) (hnb : f64IsNaN thresh = false)
    (hb : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)) = true)
    (hgood : ExS Gen.prog s good o s') :
    ExS Gen.prog s
      (.ite (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
            (.bin .gt none (.var 22) (.var 24)))
          (.bin .gt none (.var 22) (.const (.f64 0)))) good .skip) o s' :=
  ExS.ite (p := Gen.prog) (basis_guard_eval s len2 thresh l22 l24 hna hnb) (truthy_boolVal _)
    (by rw [hb]; exact hgood)

/-- The guard, untaken branch (state unchanged). -/
theorem proj_guard_false_d_exs (s : State) (len2 thresh : Nat) (good : Stmt)
    (l22 : s.locals 22 = some (.f64 len2)) (l24 : s.locals 24 = some (.f64 thresh))
    (hna : f64IsNaN len2 = false) (hnb : f64IsNaN thresh = false)
    (hb : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)) = false) :
    ExS Gen.prog s
      (.ite (.land (.land (.call Gen.fid_tobj_is_finite [(.var 22)])
            (.bin .gt none (.var 22) (.var 24)))
          (.bin .gt none (.var 22) (.const (.f64 0)))) good .skip) .normal s :=
  ExS.ite (p := Gen.prog) (basis_guard_eval s len2 thresh l22 l24 hna hnb) (truthy_boolVal _)
    (by rw [hb]; exact ExS.skip (p := Gen.prog))

/-- `set 11 = 0; set 12 = 0; set 13 = 0` (normal accumulator init). -/
theorem proj_g_d_exs (s : State) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 11 (.const (.f64 0)))
        (.seq (.set 12 (.const (.f64 0))) (.set 13 (.const (.f64 0))))) .normal s' ∧
      s'.locals 11 = some (.f64 0) ∧ s'.locals 12 = some (.f64 0) ∧
      s'.locals 13 = some (.f64 0) ∧
      (∀ t, t ≠ 11 → t ≠ 12 → t ≠ 13 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l11, u1, hm1, hr1⟩ := set_exs_untouched s 11 _ (.f64 0) (EvE.const _)
  obtain ⟨s2, h2, l12, u2, hm2, hr2⟩ := set_exs_untouched s1 12 _ (.f64 0) (EvE.const _)
  obtain ⟨s3, h3, l13, u3, hm3, hr3⟩ := set_exs_untouched s2 13 _ (.f64 0) (EvE.const _)
  refine ⟨s3, ?_, ?_, ?_, l13, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 11 (by decide), u2 11 (by decide)]; exact l11
  · rw [u3 12 (by decide)]; exact l12
  · intro t h11 h12 h13; rw [u3 t h13, u2 t h12, u1 t h11]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `set 25 = n1; set 26 = n2; set 27 = n3` (normal copy). -/
theorem proj_w_copy_d_exs (s : State) (n1 n2 n3 : Nat)
    (l11 : s.locals 11 = some (.f64 n1)) (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 25 (.var 11))
        (.seq (.set 26 (.var 12)) (.set 27 (.var 13)))) .normal s' ∧
      s'.locals 25 = some (.f64 n1) ∧ s'.locals 26 = some (.f64 n2) ∧
      s'.locals 27 = some (.f64 n3) ∧
      (∀ t, t ≠ 25 → t ≠ 26 → t ≠ 27 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l25, u1, hm1, hr1⟩ := set_exs_untouched s 25 _ _ (EvE.var l11)
  obtain ⟨s2, h2, l26, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 26 _ _ (EvE.var (by rw [u1 12 (by decide)]; exact l12))
  obtain ⟨s3, h3, l27, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 27 _ _
      (EvE.var (by rw [u2 13 (by decide), u1 13 (by decide)]; exact l13))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 25 (by decide), u2 25 (by decide)]; exact l25
  · rw [u3 26 (by decide)]; exact l26
  · exact l27
  · intro t h25 h26 h27; rw [u3 t h27, u2 t h26, u1 t h25]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `set 28 = dabs 25; set 29 = dabs 26; set 30 = dabs 27`. -/
theorem proj_abs_d_exs (s : State) (n1 n2 n3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l26 : s.locals 26 = some (.f64 n2))
    (l27 : s.locals 27 = some (.f64 n3)) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 28 (.call Gen.fid_tobj_dabs [(.var 25)]))
        (.seq (.set 29 (.call Gen.fid_tobj_dabs [(.var 26)]))
          (.set 30 (.call Gen.fid_tobj_dabs [(.var 27)])))) .normal s' ∧
      s'.locals 28 = some (.f64 (dabsBits n1)) ∧
      s'.locals 29 = some (.f64 (dabsBits n2)) ∧
      s'.locals 30 = some (.f64 (dabsBits n3)) ∧
      (∀ t, t ≠ 28 → t ≠ 29 → t ≠ 30 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l28, u1, hm1, hr1⟩ :=
    set_exs_untouched s 28 _ _ (dabs_call_f64 s (.var 25) n1 (EvE.var l25))
  obtain ⟨s2, h2, l29, u2, hm2, hr2⟩ :=
    set_exs_untouched s1 29 _ _
      (dabs_call_f64 s1 (.var 26) n2 (EvE.var (by rw [u1 26 (by decide)]; exact l26)))
  obtain ⟨s3, h3, l30, u3, hm3, hr3⟩ :=
    set_exs_untouched s2 30 _ _
      (dabs_call_f64 s2 (.var 27) n3
        (EvE.var (by rw [u2 27 (by decide), u1 27 (by decide)]; exact l27)))
  refine ⟨s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 28 (by decide), u2 28 (by decide)]; exact l28
  · rw [u3 29 (by decide)]; exact l29
  · exact l30
  · intro t h28 h29 h30; rw [u3 t h30, u2 t h29, u1 t h28]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- `set 31 = 0; set 32 = 0; set 33 = 0` (unit-vector init). -/
theorem proj_unit_zero_d_exs (s : State) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 31 (.const (.f64 0)))
        (.seq (.set 32 (.const (.f64 0))) (.set 33 (.const (.f64 0))))) .normal s' ∧
      s'.locals 31 = some (.f64 0) ∧ s'.locals 32 = some (.f64 0) ∧
      s'.locals 33 = some (.f64 0) ∧
      (∀ t, t ≠ 31 → t ≠ 32 → t ≠ 33 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  obtain ⟨s1, h1, l31, u1, hm1, hr1⟩ := set_exs_untouched s 31 _ (.f64 0) (EvE.const _)
  obtain ⟨s2, h2, l32, u2, hm2, hr2⟩ := set_exs_untouched s1 32 _ (.f64 0) (EvE.const _)
  obtain ⟨s3, h3, l33, u3, hm3, hr3⟩ := set_exs_untouched s2 33 _ (.f64 0) (EvE.const _)
  refine ⟨s3, ?_, ?_, ?_, l33, ?_, ?_, ?_⟩
  · exact ExS.seq h1 (ExS.seq h2 h3)
  · rw [u3 31 (by decide), u2 31 (by decide)]; exact l31
  · rw [u3 32 (by decide)]; exact l32
  · intro t h31 h32 h33; rw [u3 t h33, u2 t h32, u1 t h31]
  · rw [hm3, hm2, hm1]
  · rw [hr3, hr2, hr1]

/-- The axis-selection `ite` alone (locals 31..33 already zeroed). -/
theorem proj_axis_ite_d_exs (s : State) (a1 a2 a3 : Nat)
    (l28 : s.locals 28 = some (.f64 a1)) (l29 : s.locals 29 = some (.f64 a2))
    (l30 : s.locals 30 = some (.f64 a3))
    (l31 : s.locals 31 = some (.f64 0)) (l32 : s.locals 32 = some (.f64 0))
    (l33 : s.locals 33 = some (.f64 0))
    (hna1 : f64IsNaN a1 = false) (hna2 : f64IsNaN a2 = false) (hna3 : f64IsNaN a3 = false) :
    ∃ s', ExS Gen.prog s
      (.ite (.land (.bin .le none (.var 28) (.var 29))
            (.bin .le none (.var 28) (.var 30)))
        (.set 31 (.const (.f64 oneF64)))
        (.ite (.bin .le none (.var 29) (.var 30))
          (.set 32 (.const (.f64 oneF64))) (.set 33 (.const (.f64 oneF64))))) .normal s' ∧
      s'.locals 31 = some (.f64 (basisE a1 a2 a3).1) ∧
      s'.locals 32 = some (.f64 (basisE a1 a2 a3).2.1) ∧
      s'.locals 33 = some (.f64 (basisE a1 a2 a3).2.2) ∧
      (∀ t, t ≠ 31 → t ≠ 32 → t ≠ 33 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro := by
  have hle1 : EvE Gen.prog s (.bin .le none (.var 28) (.var 29))
      (boolVal (decide (f64Key a1 ≤ f64Key a2))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l28) (EvE.var l29) (evalBin_f64_le_none a1 a2)
    simpa [hna1, hna2] using h
  have hle2 : EvE Gen.prog s (.bin .le none (.var 28) (.var 30))
      (boolVal (decide (f64Key a1 ≤ f64Key a3))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l28) (EvE.var l30) (evalBin_f64_le_none a1 a3)
    simpa [hna1, hna3] using h
  have hle3 : EvE Gen.prog s (.bin .le none (.var 29) (.var 30))
      (boolVal (decide (f64Key a2 ≤ f64Key a3))) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var l29) (EvE.var l30) (evalBin_f64_le_none a2 a3)
    simpa [hna2, hna3] using h
  have hone : EvE Gen.prog s (.const (.f64 oneF64)) (.f64 oneF64) := EvE.const _
  by_cases hbx : decide (f64Key a1 ≤ f64Key a2) = true
  · by_cases hby : decide (f64Key a1 ≤ f64Key a3) = true
    · have hgt : EvE Gen.prog s
          (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30)))
          (boolVal true) := by
        have hl := EvE.land_true (p := Gen.prog) hle1
          (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2))) hle2
          (by simpa [hby] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a3)))
        simpa [hbx, hby] using hl
      have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
          = true := by simp [hbx, hby]
      obtain ⟨s4, h4, l31o, u4, hm4, hr4⟩ := set_exs_untouched s 31 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.ite (p := Gen.prog) hgt (truthy_boolVal true) h4
      · rw [l31o, basisE_fst a1 a2 a3 hbf]
      · rw [u4 32 (by decide), basisE_fst a1 a2 a3 hbf]; exact l32
      · rw [u4 33 (by decide), basisE_fst a1 a2 a3 hbf]; exact l33
      · intro t ht1 _ _; rw [u4 t ht1]
      · exact hm4
      · exact hr4
    · have hgf : EvE Gen.prog s
          (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30)))
          (boolVal false) := by
        have hl := EvE.land_true (p := Gen.prog) hle1
          (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2))) hle2
          (by simpa [hby] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a3)))
        simpa [hbx, hby] using hl
      have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
          = false := by simp [hbx, hby]
      by_cases hb2 : decide (f64Key a2 ≤ f64Key a3) = true
      · have hg2t : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal true) := by
          simpa [hb2] using hle3
        obtain ⟨s4, h4, l32o, u4, hm4, hr4⟩ := set_exs_untouched s 32 _ _ hone
        refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
            (ExS.ite (p := Gen.prog) hg2t (truthy_boolVal true) h4)
        · rw [u4 31 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l31
        · rw [l32o, basisE_snd a1 a2 a3 hbf hb2]
        · rw [u4 33 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l33
        · intro t _ ht2 _; rw [u4 t ht2]
        · exact hm4
        · exact hr4
      · have hb2f : decide (f64Key a2 ≤ f64Key a3) = false := by simpa using hb2
        have hg2f : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal false) := by
          simpa [hb2f] using hle3
        obtain ⟨s4, h4, l33o, u4, hm4, hr4⟩ := set_exs_untouched s 33 _ _ hone
        refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
            (ExS.ite (p := Gen.prog) hg2f (truthy_boolVal false) h4)
        · rw [u4 31 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l31
        · rw [u4 32 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l32
        · rw [l33o, basisE_trd a1 a2 a3 hbf hb2f]
        · intro t _ _ ht3; rw [u4 t ht3]
        · exact hm4
        · exact hr4
  · have hgf : EvE Gen.prog s
        (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30)))
        (boolVal false) := by
      have hl := EvE.land_false (p := Gen.prog) (b := (.bin .le none (.var 28) (.var 30)))
        hle1 (by simpa [hbx] using truthy_boolVal (decide (f64Key a1 ≤ f64Key a2)))
      simpa [hbx] using hl
    have hbf : (decide (f64Key a1 ≤ f64Key a2) && decide (f64Key a1 ≤ f64Key a3))
        = false := by simp [hbx]
    by_cases hb2 : decide (f64Key a2 ≤ f64Key a3) = true
    · have hg2t : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal true) := by
        simpa [hb2] using hle3
      obtain ⟨s4, h4, l32o, u4, hm4, hr4⟩ := set_exs_untouched s 32 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
          (ExS.ite (p := Gen.prog) hg2t (truthy_boolVal true) h4)
      · rw [u4 31 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l31
      · rw [l32o, basisE_snd a1 a2 a3 hbf hb2]
      · rw [u4 33 (by decide), basisE_snd a1 a2 a3 hbf hb2]; exact l33
      · intro t _ ht2 _; rw [u4 t ht2]
      · exact hm4
      · exact hr4
    · have hb2f : decide (f64Key a2 ≤ f64Key a3) = false := by simpa using hb2
      have hg2f : EvE Gen.prog s (.bin .le none (.var 29) (.var 30)) (boolVal false) := by
        simpa [hb2f] using hle3
      obtain ⟨s4, h4, l33o, u4, hm4, hr4⟩ := set_exs_untouched s 33 _ _ hone
      refine ⟨s4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ExS.ite (p := Gen.prog) hgf (truthy_boolVal false)
          (ExS.ite (p := Gen.prog) hg2f (truthy_boolVal false) h4)
      · rw [u4 31 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l31
      · rw [u4 32 (by decide), basisE_trd a1 a2 a3 hbf hb2f]; exact l32
      · rw [l33o, basisE_trd a1 a2 a3 hbf hb2f]
      · intro t _ _ ht3; rw [u4 t ht3]
      · exact hm4
      · exact hr4


/-- `set 34 = ...` (projection `u`/`v` component). -/
theorem proj_uv34_d_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l26 : s.locals 26 = some (.f64 n2)) (l27 : s.locals 27 = some (.f64 n3)) (l32 : s.locals 32 = some (.f64 e2)) (l33 : s.locals 33 = some (.f64 e3)) :
    ∃ s', ExS Gen.prog s
      (.set 34 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 33))
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 32)))) .normal s' ∧
      s'.locals 34 = some (.f64 ((crossF64 (n1, n2, n3) (e1, e2, e3)).1)) ∧
      (∀ t, t ≠ 34 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 34 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l26) (EvE.var l33) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l27) (EvE.var l32) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 35 = ...` (projection `u`/`v` component). -/
theorem proj_uv35_d_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l27 : s.locals 27 = some (.f64 n3)) (l31 : s.locals 31 = some (.f64 e1)) (l25 : s.locals 25 = some (.f64 n1)) (l33 : s.locals 33 = some (.f64 e3)) :
    ∃ s', ExS Gen.prog s
      (.set 35 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 31))
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 33)))) .normal s' ∧
      s'.locals 35 = some (.f64 ((crossF64 (n1, n2, n3) (e1, e2, e3)).2.1)) ∧
      (∀ t, t ≠ 35 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 35 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l27) (EvE.var l31) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l25) (EvE.var l33) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 36 = ...` (projection `u`/`v` component). -/
theorem proj_uv36_d_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l32 : s.locals 32 = some (.f64 e2)) (l26 : s.locals 26 = some (.f64 n2)) (l31 : s.locals 31 = some (.f64 e1)) :
    ∃ s', ExS Gen.prog s
      (.set 36 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 32))
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 31)))) .normal s' ∧
      s'.locals 36 = some (.f64 ((crossF64 (n1, n2, n3) (e1, e2, e3)).2.2)) ∧
      (∀ t, t ≠ 36 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 36 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l25) (EvE.var l32) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l26) (EvE.var l31) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 37 = ...` (projection `u`/`v` component). -/
theorem proj_uv37_d_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l26 : s.locals 26 = some (.f64 n2)) (l27 : s.locals 27 = some (.f64 n3))
    (l36 : s.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.2)) (l35 : s.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.1)) :
    ∃ s', ExS Gen.prog s
      (.set 37 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 36))
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 35)))) .normal s' ∧
      s'.locals 37 = some (.f64 ((crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (e1, e2, e3))).1)) ∧
      (∀ t, t ≠ 37 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 37 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l26) (EvE.var l36) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l27) (EvE.var l35) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 38 = ...` (projection `u`/`v` component). -/
theorem proj_uv38_d_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l27 : s.locals 27 = some (.f64 n3)) (l34 : s.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).1))
    (l25 : s.locals 25 = some (.f64 n1)) (l36 : s.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.2)) :
    ∃ s', ExS Gen.prog s
      (.set 38 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 34))
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 36)))) .normal s' ∧
      s'.locals 38 = some (.f64 ((crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (e1, e2, e3))).2.1)) ∧
      (∀ t, t ≠ 38 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 38 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l27) (EvE.var l34) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l25) (EvE.var l36) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 39 = ...` (projection `u`/`v` component). -/
theorem proj_uv39_d_exs (s : State) (n1 n2 n3 e1 e2 e3 : Nat)
    (l25 : s.locals 25 = some (.f64 n1)) (l35 : s.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).2.1)) (l26 : s.locals 26 = some (.f64 n2)) (l34 : s.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (e1, e2, e3)).1)) :
    ∃ s', ExS Gen.prog s
      (.set 39 (.bin .sub (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 35))
          (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 34)))) .normal s' ∧
      s'.locals 39 = some (.f64 ((crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (e1, e2, e3))).2.2)) ∧
      (∀ t, t ≠ 39 → s'.locals t = s.locals t) ∧
      s'.mem = s.mem ∧ s'.ro = s.ro :=
  set_exs_untouched s 39 _ _ (EvE.bin (p := Gen.prog)
      (EvE.bin (EvE.var l25) (EvE.var l35) (evalBin_f64_mul_t _ _))
      (EvE.bin (EvE.var l26) (EvE.var l34) (evalBin_f64_mul_t _ _))
      (evalBin_f64_sub_t _ _))


/-- `set 40 = 0; loop 2` (in-plane projection). -/
theorem proj_set40_loop2_d_exs (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat) (c u v : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoad mem qb 8 qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 8 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State) (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n)) (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l34 : s.locals 34 = some (.f64 u.1)) (l35 : s.locals 35 = some (.f64 u.2.1))
    (l36 : s.locals 36 = some (.f64 u.2.2))
    (l37 : s.locals 37 = some (.f64 v.1)) (l38 : s.locals 38 = some (.f64 v.2.1))
    (l39 : s.locals 39 = some (.f64 v.2.2))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 40 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_d_loop2) .normal s' ∧
      s'.locals 40 = some (.int ⟨32, false⟩ n) ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (ipBlock pblk po g c u v n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l40, u1, hm1, hr1⟩ :=
    set_exs_untouched s 40 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l4s1 : s1.locals 4 = some (.ptr wb 0) := by rw [u1 4 (by decide)]; exact l4
  have l5s1 : s1.locals 5 = some (.f64 c.1) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 c.2.1) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 c.2.2) := by rw [u1 7 (by decide)]; exact l7
  have l34s1 : s1.locals 34 = some (.f64 u.1) := by rw [u1 34 (by decide)]; exact l34
  have l35s1 : s1.locals 35 = some (.f64 u.2.1) := by rw [u1 35 (by decide)]; exact l35
  have l36s1 : s1.locals 36 = some (.f64 u.2.2) := by rw [u1 36 (by decide)]; exact l36
  have l37s1 : s1.locals 37 = some (.f64 v.1) := by rw [u1 37 (by decide)]; exact l37
  have l38s1 : s1.locals 38 = some (.f64 v.2.1) := by rw [u1 38 (by decide)]; exact l38
  have l39s1 : s1.locals 39 = some (.f64 v.2.2) := by rw [u1 39 (by decide)]; exact l39
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  obtain ⟨sf, hloop, l40f, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj2_loop 8 g qb qblk pb po wb pblk n c u v hn32 hn2 hload hbq hpb_len
      hqbpb hwbpb hpb hpo s1 l0s1 l1s1 l4s1 l5s1 l6s1 l7s1 l34s1 l35s1 l36s1 l37s1 l38s1 l39s1
      l40 (by rw [hm1]; exact mqb) (by rw [hm1]; exact mpb) (by rw [hm1]; exact mwb) hro1
  refine ⟨sf, ?_, l40f, mqbf, mpbf, mwbf, ?_, srof⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · intro b hb; rw [frb b hb, hm1]

/-- `set 50 = 0; loop 3` (bbox). -/
theorem proj_set50_loop3_d_exs (g : Nat → Nat) (s : State) (pb : Nat)
    (pblk : Block) (n : Nat) (b : Nat × Nat × Nat × Nat × Nat × Nat)
    (hn : n ≠ 0) (hn32 : 3 * n + 2 < 4294967296)
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb 8 pblk g)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hbnd : ∀ t, t ≤ 3 * n → t * 8 ≤ pblk.length)
    (l0 : s.locals 0 = some (.ptr pb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l44 : s.locals 44 = some (.f64 b.1)) (l45 : s.locals 45 = some (.f64 b.2.1))
    (l46 : s.locals 46 = some (.f64 b.2.2.1)) (l47 : s.locals 47 = some (.f64 b.2.2.2.1))
    (l48 : s.locals 48 = some (.f64 b.2.2.2.2.1)) (l49 : s.locals 49 = some (.f64 b.2.2.2.2.2))
    (b1 : f64IsNaN b.1 = false) (b2 : f64IsNaN b.2.1 = false)
    (b3 : f64IsNaN b.2.2.1 = false) (b4 : f64IsNaN b.2.2.2.1 = false)
    (b5 : f64IsNaN b.2.2.2.2.1 = false) (b6 : f64IsNaN b.2.2.2.2.2 = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 50 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_d_loop3) .normal s' ∧
      s'.locals 44 = some (.f64 (bboxFold g b n).1) ∧
      s'.locals 45 = some (.f64 (bboxFold g b n).2.1) ∧
      s'.locals 46 = some (.f64 (bboxFold g b n).2.2.1) ∧
      s'.locals 47 = some (.f64 (bboxFold g b n).2.2.2.1) ∧
      s'.locals 48 = some (.f64 (bboxFold g b n).2.2.2.2.1) ∧
      s'.locals 49 = some (.f64 (bboxFold g b n).2.2.2.2.2) ∧
      s'.mem = s.mem ∧ s'.ro = false ∧
      (∀ t, t < 44 ∨ 53 < t → s'.locals t = s.locals t) := by
  obtain ⟨s1, h1, l50, u1, hm1, hr1⟩ :=
    set_exs_untouched s 50 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr pb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l44s1 : s1.locals 44 = some (.f64 b.1) := by rw [u1 44 (by decide)]; exact l44
  have l45s1 : s1.locals 45 = some (.f64 b.2.1) := by rw [u1 45 (by decide)]; exact l45
  have l46s1 : s1.locals 46 = some (.f64 b.2.2.1) := by rw [u1 46 (by decide)]; exact l46
  have l47s1 : s1.locals 47 = some (.f64 b.2.2.2.1) := by rw [u1 47 (by decide)]; exact l47
  have l48s1 : s1.locals 48 = some (.f64 b.2.2.2.2.1) := by rw [u1 48 (by decide)]; exact l48
  have l49s1 : s1.locals 49 = some (.f64 b.2.2.2.2.2) := by rw [u1 49 (by decide)]; exact l49
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  obtain ⟨sf, hloop, q44, q45, q46, q47, q48, q49, hmf, srof, frf⟩ :=
    proj3_loop 8 g s.mem pb pblk n hn hn32 hm hload hfin hbnd b
      s1 l0s1 l1s1 l50 l44s1 l45s1 l46s1 l47s1 l48s1 l49s1 b1 b2 b3 b4 b5 b6 hm1 hro1
  refine ⟨sf, ?_, q44, q45, q46, q47, q48, q49, hmf, srof, ?_⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · intro t ht; rw [frf t ht, u1 t (by omega)]

/-- `set 60 = 0; loop 4` (fallback store). -/
theorem proj_set60_loop4_d_exs (g : Nat → Nat) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n d : Nat) (c : Nat × Nat × Nat)
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hd : d < 2147483648)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoad mem qb 8 qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 8 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (s : State) (l0 : s.locals 0 = some (.ptr qb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n)) (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 c.1)) (l6 : s.locals 6 = some (.f64 c.2.1))
    (l7 : s.locals 7 = some (.f64 c.2.2))
    (l57 : s.locals 57 = some (.int ⟨32, true⟩ d))
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
      (.seq (.set 60 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
        Gen.tobj_tess_project_d_loop4) .normal s' ∧
      s'.locals 60 = some (.int ⟨32, false⟩ n) ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (fbBlock pblk po d g c n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l60, u1, hm1, hr1⟩ :=
    set_exs_untouched s 60 _ (.int ⟨32, false⟩ 0)
      (EvE.cast (p := Gen.prog) (EvE.const _) (evalCast_i32_to_u32 0 (by decide)))
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by rw [u1 0 (by decide)]; exact l0
  have l1s1 : s1.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u1 1 (by decide)]; exact l1
  have l4s1 : s1.locals 4 = some (.ptr wb 0) := by rw [u1 4 (by decide)]; exact l4
  have l5s1 : s1.locals 5 = some (.f64 c.1) := by rw [u1 5 (by decide)]; exact l5
  have l6s1 : s1.locals 6 = some (.f64 c.2.1) := by rw [u1 6 (by decide)]; exact l6
  have l7s1 : s1.locals 7 = some (.f64 c.2.2) := by rw [u1 7 (by decide)]; exact l7
  have l57s1 : s1.locals 57 = some (.int ⟨32, true⟩ d) := by rw [u1 57 (by decide)]; exact l57
  have hro1 : s1.ro = false := by rw [hr1]; exact hro
  obtain ⟨sf, hloop, l60f, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj4_loop 8 g qb qblk pb po wb pblk n d c hn32 hn2 hd hload hbq hpb_len
      hqbpb hwbpb hpb hpo s1 l0s1 l1s1 l4s1 l5s1 l6s1 l7s1 l57s1 l60
      (by rw [hm1]; exact mqb) (by rw [hm1]; exact mpb) (by rw [hm1]; exact mwb) hro1
  refine ⟨sf, ?_, l60f, mqbf, mpbf, mwbf, ?_, srof⟩
  · exact ExS.seq (p := Gen.prog) h1 hloop
  · intro b hb; rw [frb b hb, hm1]


/-- The good-normal branch of `tobj_tess_project_d`, verbatim from `Gen.lean`. -/
def projGoodD : Stmt := (.seq (.seq (.set 25 (.var 11)) (.seq (.set 26 (.var 12)) (.set 27 (.var 13)))) (.seq (.seq (.set 28 (.call 41 [(.var 25)])) (.seq (.set 29 (.call 41 [(.var 26)])) (.set 30 (.call 41 [(.var 27)])))) (.seq (.seq (.set 31 (.const (.f64 0))) (.seq (.set 32 (.const (.f64 0))) (.set 33 (.const (.f64 0))))) (.seq (.ite (.land (.bin .le none (.var 28) (.var 29)) (.bin .le none (.var 28) (.var 30))) (.set 31 (.const (.f64 4607182418800017408))) (.ite (.bin .le none (.var 29) (.var 30)) (.set 32 (.const (.f64 4607182418800017408))) (.set 33 (.const (.f64 4607182418800017408))))) (.seq (.set 34 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 33)) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 32)))) (.seq (.set 35 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 31)) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 33)))) (.seq (.set 36 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 32)) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 31)))) (.seq (.set 37 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 36)) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 35)))) (.seq (.set 38 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 27) (.var 34)) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 36)))) (.seq (.set 39 (.bin .sub (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 25) (.var 35)) (.bin .mul (some ⟨64, false⟩) (.var 26) (.var 34)))) (.seq (.seq (.set 40 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_d_loop2) (.ret (some (.const (.int ⟨32, true⟩ 1)))))))))))))))

/-- The fallback (bbox) branch of `tobj_tess_project_d`, verbatim from `Gen.lean`. -/
def projFallbackD : Stmt := (.seq (.seq (.set 44 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))) (.set 45 (.var 44))) (.seq (.seq (.set 46 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))) (.set 47 (.var 46))) (.seq (.seq (.set 48 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 8))) (.set 49 (.var 48))) (.seq (.seq (.set 50 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_d_loop3) (.seq (.set 54 (.bin .sub (some ⟨64, false⟩) (.var 45) (.var 44))) (.seq (.set 55 (.bin .sub (some ⟨64, false⟩) (.var 47) (.var 46))) (.seq (.set 56 (.bin .sub (some ⟨64, false⟩) (.var 49) (.var 48))) (.seq (.set 57 (.const (.int ⟨32, true⟩ 0))) (.seq (.ite (.bin .lt none (.var 55) (.var 54)) (.set 57 (.const (.int ⟨32, true⟩ 1))) .skip) (.seq (.ite (.bin .lt none (.var 56) (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0))) (.var 54) (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 1))) (.var 55) (.var 56)))) (.set 57 (.const (.int ⟨32, true⟩ 2))) .skip) (.seq (.set 58 (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 0))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 59 (.cond (.bin .eq (some ⟨32, true⟩) (.var 57) (.const (.int ⟨32, true⟩ 2))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 2)))) (.seq (.seq (.set 60 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_d_loop4) (.ret (some (.const (.int ⟨32, true⟩ 0)))))))))))))))))


/-! ### NaN propagation through the modelled double operations -/

/-- The semantics' NaN test is `F64.isNaN`. -/
theorem f64IsNaN_eq_F64_isNaN (b : Nat) : f64IsNaN b = F64.isNaN b := by
  simp only [f64IsNaN, F64.isNaN, F64.expField, F64.mantissa, F64.p2, bne]
  rfl

theorem f64IsNaN_qnanBits : f64IsNaN F64.qnanBits = true := by decide

theorem f64IsNaN_addBits_left (a b : Nat) (h : f64IsNaN (F64.addBits a b) = false) :
    f64IsNaN a = false := by
  cases ha : f64IsNaN a with
  | false => rfl
  | true =>
    have ha' : F64.isNaN a = true := by rw [← f64IsNaN_eq_F64_isNaN]; exact ha
    have hm : F64.addBits a b = F64.qnanBits := by
      unfold F64.addBits
      rw [if_pos (by simp [ha'])]
    rw [hm, f64IsNaN_qnanBits] at h
    exact h

theorem f64IsNaN_addBits_right (a b : Nat) (h : f64IsNaN (F64.addBits a b) = false) :
    f64IsNaN b = false := by
  cases ha : f64IsNaN b with
  | false => rfl
  | true =>
    have ha' : F64.isNaN b = true := by rw [← f64IsNaN_eq_F64_isNaN]; exact ha
    have hm : F64.addBits a b = F64.qnanBits := by
      unfold F64.addBits
      rw [if_pos (by simp [ha'])]
    rw [hm, f64IsNaN_qnanBits] at h
    exact h

theorem f64IsNaN_mulBits_left (a b : Nat) (h : f64IsNaN (F64.mulBits a b) = false) :
    f64IsNaN a = false := by
  cases ha : f64IsNaN a with
  | false => rfl
  | true =>
    have ha' : F64.isNaN a = true := by rw [← f64IsNaN_eq_F64_isNaN]; exact ha
    have hm : F64.mulBits a b = F64.qnanBits := by
      unfold F64.mulBits
      rw [if_pos (by simp [ha'])]
    rw [hm, f64IsNaN_qnanBits] at h
    exact h

theorem f64IsNaN_mulBits_right (a b : Nat) (h : f64IsNaN (F64.mulBits a b) = false) :
    f64IsNaN b = false := by
  cases ha : f64IsNaN b with
  | false => rfl
  | true =>
    have ha' : F64.isNaN b = true := by rw [← f64IsNaN_eq_F64_isNaN]; exact ha
    have hm : F64.mulBits a b = F64.qnanBits := by
      unfold F64.mulBits
      rw [if_pos (by simp [ha'])]
    rw [hm, f64IsNaN_qnanBits] at h
    exact h


/-- The good-normal branch of `tobj_tess_project_d`, verified through to `ret 1`. -/
theorem proj_good_d_exs (g : Nat → Nat) (s : State) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat) (n1 n2 n3 : Nat)
    (l0 : s.locals 0 = some (.ptr qb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (l11 : s.locals 11 = some (.f64 n1)) (l12 : s.locals 12 = some (.f64 n2))
    (l13 : s.locals 13 = some (.f64 n3))
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoad mem qb 8 qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 8 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false)
    (hna1 : f64IsNaN (dabsBits n1) = false) (hna2 : f64IsNaN (dabsBits n2) = false)
    (hna3 : f64IsNaN (dabsBits n3) = false) :
    ∃ s', ExS Gen.prog s projGoodD (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (ipBlock pblk po g (g 0, g 1, g 2)
        (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
        (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))) n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l25, l26, l27, u1, hm1, hr1⟩ := proj_w_copy_d_exs s n1 n2 n3 l11 l12 l13
  obtain ⟨s2, h2, l28, l29, l30, u2, hm2, hr2⟩ := proj_abs_d_exs s1 n1 n2 n3 l25 l26 l27
  obtain ⟨s3, h3, l31z, l32z, l33z, u3, hm3, hr3⟩ := proj_unit_zero_d_exs s2
  have l28s3 : s3.locals 28 = some (.f64 (dabsBits n1)) := by
    rw [u3 28 (by decide) (by decide) (by decide)]; exact l28
  have l29s3 : s3.locals 29 = some (.f64 (dabsBits n2)) := by
    rw [u3 29 (by decide) (by decide) (by decide)]; exact l29
  have l30s3 : s3.locals 30 = some (.f64 (dabsBits n3)) := by
    rw [u3 30 (by decide) (by decide) (by decide)]; exact l30
  obtain ⟨s4, h4, l31e, l32e, l33e, u4, hm4, hr4⟩ :=
    proj_axis_ite_d_exs s3 (dabsBits n1) (dabsBits n2) (dabsBits n3)
      l28s3 l29s3 l30s3 l31z l32z l33z hna1 hna2 hna3
  have l26s4 : s4.locals 26 = some (.f64 n2) := by
    rw [u4 26 (by decide) (by decide) (by decide), u3 26 (by decide) (by decide) (by decide),
      u2 26 (by decide) (by decide) (by decide)]; exact l26
  have l27s4 : s4.locals 27 = some (.f64 n3) := by
    rw [u4 27 (by decide) (by decide) (by decide), u3 27 (by decide) (by decide) (by decide),
      u2 27 (by decide) (by decide) (by decide)]; exact l27
  obtain ⟨s5, h5, l34, u5, hm5, hr5⟩ :=
    proj_uv34_d_exs s4 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l26s4 l27s4 l32e l33e
  have l27s5 : s5.locals 27 = some (.f64 n3) := by rw [u5 27 (by decide)]; exact l27s4
  have l31s5 : s5.locals 31 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1) := by
    rw [u5 31 (by decide)]; exact l31e
  have l25s5 : s5.locals 25 = some (.f64 n1) := by
    rw [u5 25 (by decide), u4 25 (by decide) (by decide) (by decide),
      u3 25 (by decide) (by decide) (by decide), u2 25 (by decide) (by decide) (by decide)]
    exact l25
  have l33s5 : s5.locals 33 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2) := by
    rw [u5 33 (by decide)]; exact l33e
  obtain ⟨s6, h6, l35, u6, hm6, hr6⟩ :=
    proj_uv35_d_exs s5 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l27s5 l31s5 l25s5 l33s5
  have l25s6 : s6.locals 25 = some (.f64 n1) := by rw [u6 25 (by decide)]; exact l25s5
  have l32s6 : s6.locals 32 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1) := by
    rw [u6 32 (by decide), u5 32 (by decide)]; exact l32e
  have l26s6 : s6.locals 26 = some (.f64 n2) := by
    rw [u6 26 (by decide), u5 26 (by decide)]; exact l26s4
  have l31s6 : s6.locals 31 = some (.f64 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1) := by
    rw [u6 31 (by decide)]; exact l31s5
  obtain ⟨s7, h7, l36, u7, hm7, hr7⟩ :=
    proj_uv36_d_exs s6 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l25s6 l32s6 l26s6 l31s6
  have l26s7 : s7.locals 26 = some (.f64 n2) := by rw [u7 26 (by decide)]; exact l26s6
  have l27s7 : s7.locals 27 = some (.f64 n3) := by
    rw [u7 27 (by decide), u6 27 (by decide)]; exact l27s5
  have l36s7 : s7.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.2) := l36
  have l35s7 : s7.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.1) := by
    rw [u7 35 (by decide)]; exact l35
  obtain ⟨s8, h8, l37, u8, hm8, hr8⟩ :=
    proj_uv37_d_exs s7 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l26s7 l27s7 l36s7 l35s7
  have l27s8 : s8.locals 27 = some (.f64 n3) := by rw [u8 27 (by decide)]; exact l27s7
  have l34s8 : s8.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).1) := by
    rw [u8 34 (by decide), u7 34 (by decide), u6 34 (by decide)]; exact l34
  have l25s8 : s8.locals 25 = some (.f64 n1) := by
    rw [u8 25 (by decide), u7 25 (by decide)]; exact l25s6
  have l36s8 : s8.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.2) := by
    rw [u8 36 (by decide)]; exact l36s7
  obtain ⟨s9, h9, l38, u9, hm9, hr9⟩ :=
    proj_uv38_d_exs s8 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l27s8 l34s8 l25s8 l36s8
  have l25s9 : s9.locals 25 = some (.f64 n1) := by rw [u9 25 (by decide)]; exact l25s8
  have l35s9 : s9.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.1) := by
    rw [u9 35 (by decide), u8 35 (by decide)]; exact l35s7
  have l26s9 : s9.locals 26 = some (.f64 n2) := by
    rw [u9 26 (by decide), u8 26 (by decide)]; exact l26s7
  have l34s9 : s9.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).1) := by
    rw [u9 34 (by decide)]; exact l34s8
  obtain ⟨s10, h10, l39, u10, hm10, hr10⟩ :=
    proj_uv39_d_exs s9 n1 n2 n3 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.1 (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)).2.2 l25s9 l35s9 l26s9 l34s9
  have l37s9 : s9.locals 37 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).1) := by
    rw [u9 37 (by decide)]; exact l37
  have l34s10 : s10.locals 34 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).1) := by
    rw [u10 34 (by decide)]; exact l34s9
  have l35s10 : s10.locals 35 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.1) := by
    rw [u10 35 (by decide)]; exact l35s9
  have l36s10 : s10.locals 36 = some (.f64 (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))).2.2) := by
    rw [u10 36 (by decide), u9 36 (by decide), u8 36 (by decide)]; exact l36s7
  have l37s10 : s10.locals 37 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).1) := by
    rw [u10 37 (by decide)]; exact l37s9
  have l38s10 : s10.locals 38 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).2.1) := by
    rw [u10 38 (by decide)]; exact l38
  have l39s10 : s10.locals 39 =
      some (.f64 (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))).2.2) := l39
  have l0s10 : s10.locals 0 = some (.ptr qb 0) := by
    rw [u10 0 (by decide), u9 0 (by decide), u8 0 (by decide), u7 0 (by decide),
      u6 0 (by decide), u5 0 (by decide), u4 0 (by decide) (by decide) (by decide),
      u3 0 (by decide) (by decide) (by decide), u2 0 (by decide) (by decide) (by decide),
      u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s10 : s10.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u10 1 (by decide), u9 1 (by decide), u8 1 (by decide), u7 1 (by decide),
      u6 1 (by decide), u5 1 (by decide), u4 1 (by decide) (by decide) (by decide),
      u3 1 (by decide) (by decide) (by decide), u2 1 (by decide) (by decide) (by decide),
      u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l4s10 : s10.locals 4 = some (.ptr wb 0) := by
    rw [u10 4 (by decide), u9 4 (by decide), u8 4 (by decide), u7 4 (by decide),
      u6 4 (by decide), u5 4 (by decide), u4 4 (by decide) (by decide) (by decide),
      u3 4 (by decide) (by decide) (by decide), u2 4 (by decide) (by decide) (by decide),
      u1 4 (by decide) (by decide) (by decide)]; exact l4
  have l5s10 : s10.locals 5 = some (.f64 (g 0)) := by
    rw [u10 5 (by decide), u9 5 (by decide), u8 5 (by decide), u7 5 (by decide),
      u6 5 (by decide), u5 5 (by decide), u4 5 (by decide) (by decide) (by decide),
      u3 5 (by decide) (by decide) (by decide), u2 5 (by decide) (by decide) (by decide),
      u1 5 (by decide) (by decide) (by decide)]; exact l5
  have l6s10 : s10.locals 6 = some (.f64 (g 1)) := by
    rw [u10 6 (by decide), u9 6 (by decide), u8 6 (by decide), u7 6 (by decide),
      u6 6 (by decide), u5 6 (by decide), u4 6 (by decide) (by decide) (by decide),
      u3 6 (by decide) (by decide) (by decide), u2 6 (by decide) (by decide) (by decide),
      u1 6 (by decide) (by decide) (by decide)]; exact l6
  have l7s10 : s10.locals 7 = some (.f64 (g 2)) := by
    rw [u10 7 (by decide), u9 7 (by decide), u8 7 (by decide), u7 7 (by decide),
      u6 7 (by decide), u5 7 (by decide), u4 7 (by decide) (by decide) (by decide),
      u3 7 (by decide) (by decide) (by decide), u2 7 (by decide) (by decide) (by decide),
      u1 7 (by decide) (by decide) (by decide)]; exact l7
  have hmem10 : s10.mem = s.mem := by rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hro10 : s10.ro = false := by
    rw [hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hro
  obtain ⟨sf, hsf, l40f, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj_set40_loop2_d_exs g qb qblk pb po wb pblk n (g 0, g 1, g 2)
      (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
      (crossF64 (n1, n2, n3) (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3))))
      hn32 hn2 hload hbq hpb_len hqbpb hwbpb hpb hpo
      s10 l0s10 l1s10 l4s10 l5s10 l6s10 l7s10 l34s10 l35s10 l36s10 l37s10 l38s10 l39s10
      (by rw [hmem10]; exact mqb) (by rw [hmem10]; exact mpb) (by rw [hmem10]; exact mwb) hro10
  have hbody : ExS Gen.prog s projGoodD (.ret (some (.int ⟨32, true⟩ 1))) sf := by
    unfold projGoodD
    exact ExS.seq (p := Gen.prog) h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4
      (ExS.seq h5 (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 (ExS.seq h9 (ExS.seq h10
        (ExS.seq hsf (ExS.ret (p := Gen.prog) (EvE.const _))))))))))))
  refine ⟨sf, hbody, mqbf, mpbf, mwbf, ?_, srof⟩
  · intro b hb; rw [frb b hb, hmem10]

/-- The fallback (bbox) branch of `tobj_tess_project_d`, verified through to `ret 0`. -/
theorem proj_fallback_d_exs (g : Nat → Nat) (s : State) (qb : Nat) (qblk : Block)
    (pb po wb : Nat) (pblk : Block) (n : Nat)
    (hn : n ≠ 0)
    (l0 : s.locals 0 = some (.ptr qb 0)) (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (l5 : s.locals 5 = some (.f64 (g 0))) (l6 : s.locals 6 = some (.f64 (g 1)))
    (l7 : s.locals 7 = some (.f64 (g 2)))
    (hn32 : 3 * n + 2 < 4294967296) (hn2 : 2 * n + 1 < 4294967296)
    (hload : ∀ (mem : Mem), mem qb = some qblk → PtsLoad mem qb 8 qblk g)
    (hbq : ∀ i, i ≤ 3 * n → i * 8 ≤ qblk.length)
    (hpb_len : po + 16 * n + 16 ≤ pblk.length)
    (hqbpb : qb ≠ pb) (hwbpb : wb ≠ pb ∨ (wb = pb ∧ 8 ≤ po)) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (mqb : s.mem qb = some qblk) (mpb : s.mem pb = some pblk)
    (mwb : WCell s.mem wb pb po) (hro : s.ro = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) = false) (hsp1 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) = false) :
    ∃ s', ExS Gen.prog s projFallbackD (.ret (some (.int ⟨32, true⟩ 0))) s' ∧
      s'.mem qb = some qblk ∧
      s'.mem pb = some (fbBlock pblk po (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) g (g 0, g 1, g 2) n) ∧
      WCell s'.mem wb pb po ∧
      (∀ b, b ≠ pb → s'.mem b = s.mem b) ∧ s'.ro = false := by
  obtain ⟨s1, h1, l44, l45, u1, hm1, hr1⟩ :=
    proj_bbox_pair0_d_exs s qb qblk g l0 mqb (hload s.mem mqb) (by have := hbq 1 (by omega); omega)
  have l0s1 : s1.locals 0 = some (.ptr qb 0) := by
    rw [u1 0 (by decide) (by decide)]; exact l0
  have hm1' : s1.mem qb = some qblk := by rw [hm1]; exact mqb
  have hload1 : PtsLoad s1.mem qb 8 qblk g := by rw [hm1]; exact (hload s.mem mqb)
  obtain ⟨s2, h2, l46, l47, u2, hm2, hr2⟩ :=
    proj_bbox_pair1_d_exs s1 qb qblk g l0s1 hm1' hload1
      (by have := hbq 2 (by omega); omega)
  have l0s2 : s2.locals 0 = some (.ptr qb 0) := by
    rw [u2 0 (by decide) (by decide), u1 0 (by decide) (by decide)]; exact l0
  have hm2' : s2.mem qb = some qblk := by rw [hm2, hm1]; exact mqb
  have hload2 : PtsLoad s2.mem qb 8 qblk g := by rw [hm2, hm1]; exact (hload s.mem mqb)
  obtain ⟨s3, h3, l48, l49, u3, hm3, hr3⟩ :=
    proj_bbox_pair2_d_exs s2 qb qblk g l0s2 hm2' hload2
      (by have := hbq 3 (by omega); omega)
  have l0s3 : s3.locals 0 = some (.ptr qb 0) := by
    rw [u3 0 (by decide) (by decide), u2 0 (by decide) (by decide),
      u1 0 (by decide) (by decide)]; exact l0
  have l1s3 : s3.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u3 1 (by decide) (by decide), u2 1 (by decide) (by decide),
      u1 1 (by decide) (by decide)]; exact l1
  have l44s3 : s3.locals 44 = some (.f64 (g 0)) := by
    rw [u3 44 (by decide) (by decide), u2 44 (by decide) (by decide)]; exact l44
  have l45s3 : s3.locals 45 = some (.f64 (g 0)) := by
    rw [u3 45 (by decide) (by decide), u2 45 (by decide) (by decide)]; exact l45
  have l46s3 : s3.locals 46 = some (.f64 (g 1)) := by
    rw [u3 46 (by decide) (by decide)]; exact l46
  have l47s3 : s3.locals 47 = some (.f64 (g 1)) := by
    rw [u3 47 (by decide) (by decide)]; exact l47
  have hm3' : s3.mem qb = some qblk := by rw [hm3, hm2, hm1]; exact mqb
  have hload3 : PtsLoad s3.mem qb 8 qblk g := by rw [hm3, hm2, hm1]; exact (hload s.mem mqb)
  have hro3 : s3.ro = false := by rw [hr3, hr2, hr1]; exact hro
  have hbnd : ∀ t, t ≤ 3 * n → t * 8 ≤ qblk.length := fun t ht => hbq t (by omega)
  obtain ⟨s4, h4, q44, q45, q46, q47, q48, q49, hm4, sro4, fr4⟩ :=
    proj_set50_loop3_d_exs g s3 qb qblk n (g 0, g 0, g 1, g 1, g 2, g 2)
      hn hn32 hm3' hload3 hfin hbnd l0s3 l1s3 l44s3 l45s3 l46s3 l47s3 l48 l49
      (hfin 0) (hfin 0) (hfin 1) (hfin 1) (hfin 2) (hfin 2) hro3
  obtain ⟨s5, h5, l54, u5, hm5, hr5⟩ :=
    proj_span0_d_exs s4 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1) q44 q45
  have l46s5 : s5.locals 46 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by rw [u5 46 (by decide)]; exact q46
  have l47s5 : s5.locals 47 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1)) := by rw [u5 47 (by decide)]; exact q47
  obtain ⟨s6, h6, l55, u6, hm6, hr6⟩ :=
    proj_span1_d_exs s5 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1) l46s5 l47s5
  have l48s6 : s6.locals 48 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := by
    rw [u6 48 (by decide), u5 48 (by decide)]; exact q48
  have l49s6 : s6.locals 49 = some (.f64 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2)) := by
    rw [u6 49 (by decide), u5 49 (by decide)]; exact q49
  obtain ⟨s7, h7, l56, u7, hm7, hr7⟩ :=
    proj_span2_d_exs s6 ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) ((bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2) l48s6 l49s6
  have l54s7 : s7.locals 54 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)) := by
    rw [u7 54 (by decide), u6 54 (by decide)]; exact l54
  have l55s7 : s7.locals 55 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by
    rw [u7 55 (by decide)]; exact l55
  have l56s7 : s7.locals 56 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := l56
  -- set 57 = 0
  obtain ⟨sA, hA, l57a, uA, hmA, hrA⟩ :=
    set_exs_untouched s7 57 _ (.int ⟨32, true⟩ 0) (EvE.const _)
  have l54sA : sA.locals 54 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)) := by rw [uA 54 (by decide)]; exact l54s7
  have l55sA : sA.locals 55 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by rw [uA 55 (by decide)]; exact l55s7
  have l56sA : sA.locals 56 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := by rw [uA 56 (by decide)]; exact l56s7
  -- if (span1 < span0) drop = 1
  obtain ⟨sB, hB, l57b, uB, hmB, hrB⟩ :=
    drop1_if_exs sA (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) 0 l54sA l55sA l57a hsp0 hsp1 (by decide)
  have l57sB : sB.locals 57 = some (.int ⟨32, true⟩ (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) := by
    simpa [drop1] using l57b
  have l54sB : sB.locals 54 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)) := by rw [uB 54 (by decide)]; exact l54sA
  have l55sB : sB.locals 55 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)) := by rw [uB 55 (by decide)]; exact l55sA
  have l56sB : sB.locals 56 = some (.f64 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)) := by rw [uB 56 (by decide)]; exact l56sA
  -- if (span2 < chosen) drop = 2
  obtain ⟨sC, hC, l57c, uC, hmC, hrC⟩ :=
    proj_drop2_exs sB (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))
      l54sB l55sB l56sB l57sB (drop1_lt _ _) hsp0 hsp1 hsp2
  -- a0 / a1
  obtain ⟨sD, hD, l58, uD, hmD, hrD⟩ :=
    axis0_exs sC (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) l57c (drop2_lt _ _ _ _ (drop1_lt _ _))
  have l57sD : sD.locals 57 = some (.int ⟨32, true⟩ (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)))) := by rw [uD 57 (by decide)]; exact l57c
  obtain ⟨sE, hE, l59, uE, hmE, hrE⟩ :=
    axis1_exs sD (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) l57sD (drop2_lt _ _ _ _ (drop1_lt _ _))
  have l57sE : sE.locals 57 = some (.int ⟨32, true⟩ (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)))) := by rw [uE 57 (by decide)]; exact l57sD
  have hmE' : sE.mem = s.mem := by
    rw [hmE, hmD, hmC, hmB, hmA, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hroE : sE.ro = false := by
    rw [hrE, hrD, hrC, hrB, hrA, hr7, hr6, hr5, sro4]
  have l0sE : sE.locals 0 = some (.ptr qb 0) := by
    rw [uE 0 (by decide), uD 0 (by decide), uC 0 (by decide), uB 0 (by decide),
      uA 0 (by decide), u7 0 (by decide), u6 0 (by decide), u5 0 (by decide),
      fr4 0 (by omega), u3 0 (by decide) (by decide), u2 0 (by decide) (by decide),
      u1 0 (by decide) (by decide)]; exact l0
  have l1sE : sE.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [uE 1 (by decide), uD 1 (by decide), uC 1 (by decide), uB 1 (by decide),
      uA 1 (by decide), u7 1 (by decide), u6 1 (by decide), u5 1 (by decide),
      fr4 1 (by omega), u3 1 (by decide) (by decide), u2 1 (by decide) (by decide),
      u1 1 (by decide) (by decide)]; exact l1
  have l4sE : sE.locals 4 = some (.ptr wb 0) := by
    rw [uE 4 (by decide), uD 4 (by decide), uC 4 (by decide), uB 4 (by decide),
      uA 4 (by decide), u7 4 (by decide), u6 4 (by decide), u5 4 (by decide),
      fr4 4 (by omega), u3 4 (by decide) (by decide), u2 4 (by decide) (by decide),
      u1 4 (by decide) (by decide)]; exact l4
  have l5sE : sE.locals 5 = some (.f64 (g 0)) := by
    rw [uE 5 (by decide), uD 5 (by decide), uC 5 (by decide), uB 5 (by decide),
      uA 5 (by decide), u7 5 (by decide), u6 5 (by decide), u5 5 (by decide),
      fr4 5 (by omega), u3 5 (by decide) (by decide), u2 5 (by decide) (by decide),
      u1 5 (by decide) (by decide)]; exact l5
  have l6sE : sE.locals 6 = some (.f64 (g 1)) := by
    rw [uE 6 (by decide), uD 6 (by decide), uC 6 (by decide), uB 6 (by decide),
      uA 6 (by decide), u7 6 (by decide), u6 6 (by decide), u5 6 (by decide),
      fr4 6 (by omega), u3 6 (by decide) (by decide), u2 6 (by decide) (by decide),
      u1 6 (by decide) (by decide)]; exact l6
  have l7sE : sE.locals 7 = some (.f64 (g 2)) := by
    rw [uE 7 (by decide), uD 7 (by decide), uC 7 (by decide), uB 7 (by decide),
      uA 7 (by decide), u7 7 (by decide), u6 7 (by decide), u5 7 (by decide),
      fr4 7 (by omega), u3 7 (by decide) (by decide), u2 7 (by decide) (by decide),
      u1 7 (by decide) (by decide)]; exact l7
  obtain ⟨sf, hsf, l60, mqbf, mpbf, mwbf, frb, srof⟩ :=
    proj_set60_loop4_d_exs g qb qblk pb po wb pblk n (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) (g 0, g 1, g 2)
      hn32 hn2 (drop2_lt _ _ _ _ (drop1_lt _ _)) hload hbq hpb_len hqbpb hwbpb hpb hpo
      sE l0sE l1sE l4sE l5sE l6sE l7sE l57sE
      (by rw [hmE']; exact mqb) (by rw [hmE']; exact mpb) (by rw [hmE']; exact mwb) hroE
  have hbody : ExS Gen.prog s projFallbackD (.ret (some (.int ⟨32, true⟩ 0))) sf := by
    unfold projFallbackD
    exact ExS.seq (p := Gen.prog) h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4
      (ExS.seq h5 (ExS.seq h6 (ExS.seq h7 (ExS.seq hA (ExS.seq hB (ExS.seq hC
        (ExS.seq hD (ExS.seq hE (ExS.seq hsf
          (ExS.ret (p := Gen.prog) (EvE.const _))))))))))))))
  refine ⟨sf, hbody, mqbf, mpbf, mwbf, ?_, srof⟩
  · intro b hb; rw [frb b hb, hmE']


/-- Exact `tobj_tess_project_d` sub-statements from `Gen.lean`. -/
def projCentroidD : Stmt := (.seq (.set 5 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))) (.seq (.set 6 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))) (.set 7 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 2)) 8)))))

def projInitD : Stmt := (.seq (.set 9 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_d_loop0)

def projGD : Stmt := (.seq (.set 11 (.const (.f64 0))) (.seq (.set 12 (.const (.f64 0))) (.set 13 (.const (.f64 0)))))

def projNormalD : Stmt := (.ite (.bin .band (some ⟨32, false⟩) (.var 3) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4)))) (.seq (.set 11 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))) (.seq (.set 12 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))) (.set 13 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 2)) 8))))) (.seq (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) Gen.tobj_tess_project_d_loop1))

def projLen2D : Stmt := (.set 22 (.bin .add (some ⟨64, false⟩) (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 11) (.var 11)) (.bin .mul (some ⟨64, false⟩) (.var 12) (.var 12))) (.bin .mul (some ⟨64, false⟩) (.var 13) (.var 13))))

def projCm2D : Stmt := (.set 23 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 8)))

def projThreshD : Stmt := (.set 24 (.bin .mul (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 23) (.var 23)) (.const (.f64 4337655138388951980))))

def projGuardD : Stmt := .ite (.land (.land (.call 42 [(.var 22)]) (.bin .gt none (.var 22) (.var 24))) (.bin .gt none (.var 22) (.const (.f64 0)))) projGoodD .skip

theorem tobj_tess_project_d_body_eq :
    Gen.tobj_tess_project_d.body =
      .seq projCentroidD (.seq (.set 8 (.const (.f64 0)))
        (.seq projInitD (.seq projGD (.seq projNormalD
          (.seq projLen2D (.seq projCm2D (.seq projThreshD
            (.seq projGuardD projFallbackD)))))))) := by
  unfold projCentroidD projInitD projGD projNormalD projLen2D projCm2D
    projThreshD projGuardD projFallbackD
  rfl


/-- `PtsLoad` only depends on the block the pointer maps to. -/
theorem PtsLoad_same_block (m m' : Mem) (pb : Nat) (pblk : Block) (g : Nat → Nat) (elem : Nat)
    (hm : m pb = some pblk) (hm' : m' pb = some pblk) (h : PtsLoad m pb elem pblk g) :
    PtsLoad m' pb elem pblk g := by
  intro t ht
  have h1 := h t ht
  simpa [load, readBytes, hm, hm'] using h1

/-- **`tobj_tess_project_d` refines the pure projection.** -/
theorem tobj_tess_project_d_refines
    (g gn : Nat → Nat) (s : State) (pb gb wb pw po : Nat)
    (pblk gblk p2dblk : Block) (n f : Nat) (n1 n2 n3 len2 thresh : Nat) (B : Bool)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold g n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold g n (0, 0, 0) n).2.1)
    (hn3 : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold g n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hn : n ≠ 0) (hn3b : 3 * n < 4294967296) (hn32 : 3 * n + 2 < 4294967296)
    (hn2b : 2 * n + 1 < 4294967296)
    (hlen : 24 * n ≤ pblk.length) (hlenp : po + 16 * n + 16 ≤ p2dblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb 8 pblk g)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)))
    (mb : WCell s.mem wb pw po)
    (hp : s.mem pw = some p2dblk)
    (hbnd : ∀ t, t ≤ 3 * n → t * 8 ≤ pblk.length)
    (hbq : ∀ i, i ≤ 3 * n → i * 8 ≤ pblk.length)
    (hne1 : pb ≠ pw) (hne2 : wb ≠ pw ∨ (wb = pw ∧ 8 ≤ po)) (hne3 : gb ≠ pw)
    (hpin : pw < 4294967295) (hpo : po < 4294967296)
    (l0 : s.locals 0 = some (.ptr pb 0))
    (l1 : s.locals 1 = some (.int ⟨32, false⟩ n))
    (l2 : s.locals 2 = some (.ptr gb 0))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ f))
    (l4 : s.locals 4 = some (.ptr wb 0))
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hfinD : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) = false) (hsp1 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_project_d.body
        (.ret (some (.int ⟨32, true⟩ (if B then 1 else 0)))) s' ∧
      s'.mem pb = some pblk ∧ s'.mem gb = some gblk ∧
      WCell s'.mem wb pw po ∧
      s'.mem pw = some (if B then
          ipBlock p2dblk po g (g 0, g 1, g 2)
            (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
            (crossF64 (n1, n2, n3)
              (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))) n
        else fbBlock p2dblk po (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1 (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1))) g (g 0, g 1, g 2) n) ∧
      (∀ b', b' ≠ pw → s'.mem b' = s.mem b') ∧ s'.ro = false := by
  obtain ⟨s1, h1, l5, l6, l7, u1, hm1, hr1⟩ :=
    proj_centroid_exs s pb 8 pblk g l0 hm hload (by omega) (by omega)
  obtain ⟨s2, h2, l8, u2, hm2, hr2⟩ := set_exs_untouched s1 8 _ (.f64 0) (EvE.const _)
  have l0s2 : s2.locals 0 = some (.ptr pb 0) := by
    rw [u2 0 (by decide), u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s2 : s2.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u2 1 (by decide), u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l5s2 : s2.locals 5 = some (.f64 (g 0)) := by rw [u2 5 (by decide)]; exact l5
  have l6s2 : s2.locals 6 = some (.f64 (g 1)) := by rw [u2 6 (by decide)]; exact l6
  have l7s2 : s2.locals 7 = some (.f64 (g 2)) := by rw [u2 7 (by decide)]; exact l7
  have hm2' : s2.mem pb = some pblk := by rw [hm2, hm1]; exact hm
  have hload2 : PtsLoad s2.mem pb 8 pblk g := by rw [hm2, hm1]; exact hload
  have hro2 : s2.ro = false := by rw [hr2, hr1]; exact hro
  obtain ⟨s3, h3, l8f, l5i, l6i, l7i, fr3, hm3, hr3⟩ :=
    proj_init_d_exs g s2 pb pblk n hn3b hlen hm2' hload2 hfinD l0s2 l1s2 l5s2 l6s2 l7s2
      l8 hro2
  obtain ⟨s4, h4, l11z, l12z, l13z, u4, hm4, hr4⟩ := proj_g_d_exs s3
  have l0s4 : s4.locals 0 = some (.ptr pb 0) := by
    rw [u4 0 (by decide) (by decide) (by decide), fr3 0 (by omega) (by omega) (by omega),
      u2 0 (by decide), u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s4 : s4.locals 1 = some (.int ⟨32, false⟩ n) := by
    rw [u4 1 (by decide) (by decide) (by decide), fr3 1 (by omega) (by omega) (by omega),
      u2 1 (by decide), u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l2s4 : s4.locals 2 = some (.ptr gb 0) := by
    rw [u4 2 (by decide) (by decide) (by decide), fr3 2 (by omega) (by omega) (by omega),
      u2 2 (by decide), u1 2 (by decide) (by decide) (by decide)]; exact l2
  have l3s4 : s4.locals 3 = some (.int ⟨32, false⟩ f) := by
    rw [u4 3 (by decide) (by decide) (by decide), fr3 3 (by omega) (by omega) (by omega),
      u2 3 (by decide), u1 3 (by decide) (by decide) (by decide)]; exact l3
  have hm4' : s4.mem pb = some pblk := by rw [hm4, hm3, hm2, hm1]; exact hm
  have hload4 : PtsLoad s4.mem pb 8 pblk g := by rw [hm4, hm3, hm2, hm1]; exact hload
  have hmg4 : s4.mem gb = some gblk := by rw [hm4, hm3, hm2, hm1]; exact hmg
  have hro4 : s4.ro = false := by rw [hr4, hr3, hr2, hr1]; exact hro
  have hgload4 : ∀ t, t < 3 → load s4.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)) := by
    intro t ht; rw [hm4, hm3, hm2, hm1]; exact hgload t ht
  obtain ⟨s5, h5, l11n, l12n, l13n, fr5, hm5, hr5⟩ :=
    proj_normal_d_exs g gn s4 pb gb pblk gblk n f hn hn32 hm4' hload4 hbnd hmg4 hglen
      hgload4 l0s4 l1s4 l2s4 l3s4 l11z l12z l13z hro4
  have l11s5 : s5.locals 11 = some (.f64 n1) := by rw [l11n, ← hn1]
  have l12s5 : s5.locals 12 = some (.f64 n2) := by rw [l12n, ← hn2]
  have l13s5 : s5.locals 13 = some (.f64 n3) := by rw [l13n, ← hn3]
  obtain ⟨s6, h6, l22, u6, hm6, hr6⟩ := proj_len2_d_exs s5 n1 n2 n3 l11s5 l12s5 l13s5
  have l8s6 : s6.locals 8 = some (.f64 (coordMaxFold g 0 (3 * n))) := by
    rw [u6 8 (by decide), fr5 8 (by omega),
      u4 8 (by decide) (by decide) (by decide)]; exact l8f
  obtain ⟨s7, h7, l23, u7, hm7, hr7⟩ := proj_cm2_d_exs s6 _ l8s6
  obtain ⟨s8, h8, l24, u8, hm8, hr8⟩ := proj_thresh_d_exs s7 _ l23
  have hmem8 : s8.mem = s.mem := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hro8 : s8.ro = false := by rw [hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hro
  have hload8 : PtsLoad s8.mem pb 8 pblk g := by rw [hmem8]; exact hload
  have hmq8 : s8.mem pb = some pblk := by rw [hmem8]; exact hm
  have hmg8 : s8.mem gb = some gblk := by rw [hmem8]; exact hmg
  have hmp8 : s8.mem pw = some p2dblk := by rw [hmem8]; exact hp
  have hmw8 : WCell s8.mem wb pw po := by
    rw [hmem8]; exact mb
  have l0s8 : s8.locals 0 = some (.ptr pb 0) := by rw [u8 0 (by decide), u7 0 (by decide), u6 0 (by decide), fr5 0 (by omega), u4 0 (by decide) (by decide) (by decide), fr3 0 (by omega) (by omega) (by omega), u2 0 (by decide), u1 0 (by decide) (by decide) (by decide)]; exact l0
  have l1s8 : s8.locals 1 = some (.int ⟨32, false⟩ n) := by rw [u8 1 (by decide), u7 1 (by decide), u6 1 (by decide), fr5 1 (by omega), u4 1 (by decide) (by decide) (by decide), fr3 1 (by omega) (by omega) (by omega), u2 1 (by decide), u1 1 (by decide) (by decide) (by decide)]; exact l1
  have l4s8 : s8.locals 4 = some (.ptr wb 0) := by rw [u8 4 (by decide), u7 4 (by decide), u6 4 (by decide), fr5 4 (by omega), u4 4 (by decide) (by decide) (by decide), fr3 4 (by omega) (by omega) (by omega), u2 4 (by decide), u1 4 (by decide) (by decide) (by decide)]; exact l4
  have l5s8 : s8.locals 5 = some (.f64 (g 0)) := by rw [u8 5 (by decide), u7 5 (by decide), u6 5 (by decide), fr5 5 (by omega), u4 5 (by decide) (by decide) (by decide), fr3 5 (by omega) (by omega) (by omega), u2 5 (by decide)]; exact l5
  have l6s8 : s8.locals 6 = some (.f64 (g 1)) := by rw [u8 6 (by decide), u7 6 (by decide), u6 6 (by decide), fr5 6 (by omega), u4 6 (by decide) (by decide) (by decide), fr3 6 (by omega) (by omega) (by omega), u2 6 (by decide)]; exact l6
  have l7s8 : s8.locals 7 = some (.f64 (g 2)) := by rw [u8 7 (by decide), u7 7 (by decide), u6 7 (by decide), fr5 7 (by omega), u4 7 (by decide) (by decide) (by decide), fr3 7 (by omega) (by omega) (by omega), u2 7 (by decide)]; exact l7
  have l11s8 : s8.locals 11 = some (.f64 n1) := by
    rw [u8 11 (by decide), u7 11 (by decide), u6 11 (by decide)]; exact l11s5
  have l12s8 : s8.locals 12 = some (.f64 n2) := by
    rw [u8 12 (by decide), u7 12 (by decide), u6 12 (by decide)]; exact l12s5
  have l13s8 : s8.locals 13 = some (.f64 n3) := by
    rw [u8 13 (by decide), u7 13 (by decide), u6 13 (by decide)]; exact l13s5
  have l22s8 : s8.locals 22 = some (.f64 len2) := by
    rw [u8 22 (by decide), u7 22 (by decide), l22, ← hlen2]
  have l24s8 : s8.locals 24 = some (.f64 thresh) := by rw [l24, ← hthr]
  by_cases hBv : B = true
  · have hg : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
        decide (f64Key len2 > f64Key 0)) = true := by rw [← hB]; exact hBv
    have hnL2 : f64IsNaN len2 = false := by
      have h := hg; simp only [Bool.and_eq_true] at h
      have h2 := h.1.1; simp [isFiniteBits, Bool.and_eq_true] at h2; exact h2.1
    have hnL2' : f64IsNaN (F64.addBits (F64.addBits (F64.mulBits n1 n1)
        (F64.mulBits n2 n2)) (F64.mulBits n3 n3)) = false := by
      rw [← hlen2]; exact hnL2
    have hAa := f64IsNaN_addBits_left _ _ hnL2'
    have hM3 : f64IsNaN (F64.mulBits n3 n3) = false := f64IsNaN_addBits_right _ _ hnL2'
    have hM1 : f64IsNaN (F64.mulBits n1 n1) = false := f64IsNaN_addBits_left _ _ hAa
    have hM2 : f64IsNaN (F64.mulBits n2 n2) = false := f64IsNaN_addBits_right _ _ hAa
    have hna1 : f64IsNaN (dabsBits n1) = false :=
      dabsBits_finite n1 (f64IsNaN_mulBits_left _ _ hM1)
    have hna2 : f64IsNaN (dabsBits n2) = false :=
      dabsBits_finite n2 (f64IsNaN_mulBits_left _ _ hM2)
    have hna3 : f64IsNaN (dabsBits n3) = false :=
      dabsBits_finite n3 (f64IsNaN_mulBits_left _ _ hM3)
    obtain ⟨sf, hsf, mq, mp, mw, frb, srof⟩ :=
      proj_good_d_exs g s8 pb pblk pw po wb p2dblk n n1 n2 n3
        l0s8 l1s8 l4s8 l5s8 l6s8 l7s8 l11s8 l12s8 l13s8 hn32 hn2b
        (fun mem hmem => PtsLoad_same_block s.mem mem pb pblk g 8 hm hmem hload) hbq hlenp
        hne1 hne2 hpin hpo hmq8 hmp8 hmw8 hro8 hna1 hna2 hna3
    have hguard : ExS Gen.prog s8 projGuardD (.ret (some (.int ⟨32, true⟩ 1))) sf :=
      proj_guard_true_d_exs s8 len2 thresh projGoodD _ sf l22s8 l24s8 hnL hnT hg hsf
    have ht : ExS Gen.prog s8 (.seq projGuardD projFallbackD)
        (.ret (some (.int ⟨32, true⟩ 1))) sf := ExS.seq_ret hguard
    have hbody : ExS Gen.prog s Gen.tobj_tess_project_d.body
        (.ret (some (.int ⟨32, true⟩ 1))) sf := by
      rw [tobj_tess_project_d_body_eq]
      exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5
        (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 ht)))))))
    refine ⟨sf, ?_, mq, ?_, mw, ?_, ?_, srof⟩
    · simpa [hBv] using hbody
    · rw [frb gb hne3, hmem8]; exact hmg
    · simpa [hBv] using mp
    · intro b hb; rw [frb b hb, hmem8]
  · have hg : (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
        decide (f64Key len2 > f64Key 0)) = false := by
      rw [← hB]; exact Bool.eq_false_iff.mpr hBv
    obtain ⟨sf, hsf, mq, mp, mw, frb, srof⟩ :=
      proj_fallback_d_exs g s8 pb pblk pw po wb p2dblk n hn
        l0s8 l1s8 l4s8 l5s8 l6s8 l7s8 hn32 hn2b
        (fun mem hmem => PtsLoad_same_block s.mem mem pb pblk g 8 hm hmem hload) hbq hlenp
        hne1 hne2 hpin hpo hfin hmq8 hmp8 hmw8 hro8
        hsp0 hsp1 hsp2
    have hguard : ExS Gen.prog s8 projGuardD .normal s8 :=
      proj_guard_false_d_exs s8 len2 thresh projGoodD l22s8 l24s8 hnL hnT hg
    have ht : ExS Gen.prog s8 (.seq projGuardD projFallbackD)
        (.ret (some (.int ⟨32, true⟩ 0))) sf := ExS.seq hguard hsf
    have hbody : ExS Gen.prog s Gen.tobj_tess_project_d.body
        (.ret (some (.int ⟨32, true⟩ 0))) sf := by
      rw [tobj_tess_project_d_body_eq]
      exact ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4 (ExS.seq h5
        (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 ht)))))))
    refine ⟨sf, ?_, mq, ?_, mw, ?_, ?_, srof⟩
    · simpa [Bool.eq_false_iff.mpr hBv] using hbody
    · rw [frb gb hne3, hmem8]; exact hmg
    · simpa [Bool.eq_false_iff.mpr hBv] using mp
    · intro b hb; rw [frb b hb, hmem8]


/-! ### The project call in `tobj_tess_polygon_core` -/

/-- A pointer stored at an arbitrary offset reloads as itself. -/
theorem load_ptr_at_drop (m : Mem) (b o : Nat) (blk : Block) (pb po : Nat)
    (hm : m b = some blk) (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hb : o + 8 ≤ blk.length)
    (hbytes : (blk.drop o).take 8 = encodeLE 8 (ptrPack (.ptr pb po))) :
    load m .ptr (.ptr b o) = .ok (.ptr pb po) := by
  have hlen : (encodeLE 8 (ptrPack (.ptr pb po))).length = 8 := encodeLE_length 8 _
  have hrb : readBytes m b o 8 = .ok (encodeLE 8 (ptrPack (.ptr pb po))) := by
    simp only [readBytes, hm]
    rw [if_pos hb, hbytes]
  have hsz : Ty.size .ptr = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  rw [decodeLE_encodeLE, Nat.mod_eq_of_lt (ptrPack_lt pb po hpb hpo), ptrUnpack_pack pb po hpo]
  rfl

/-- The `proj_ok = tobj_tess_project(...)` call in `tobj_tess_polygon_core_d`:
    `desc->points`, `n`, `desc->normal`, `desc->flags`, `w`. -/
theorem proj_call_d_exs
    (g gn : Nat → Nat) (s : State) (db pb gb wb pw po : Nat)
    (dblk pblk gblk p2dblk : Block) (n f : Nat) (n1 n2 n3 len2 thresh : Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hmd : s.mem db = some dblk) (hdlen : 28 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hpb : pb < 4294967295) (hgb : gb < 4294967295) (hwb : wb < 4294967295)
    (hpo : po < 4294967296) (hflt : f < 4294967296)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold g n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold g n (0, 0, 0) n).2.1)
    (hn3 : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold g n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))
        (F64.mulBits (coordMaxFold g 0 (3 * n)) (coordMaxFold g 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hn : n ≠ 0) (hn3b : 3 * n < 4294967296) (hn32 : 3 * n + 2 < 4294967296)
    (hn2b : 2 * n + 1 < 4294967296)
    (hlen : 24 * n ≤ pblk.length) (hlenp : po + 16 * n + 16 ≤ p2dblk.length)
    (hm : s.mem pb = some pblk) (hload : PtsLoad s.mem pb 8 pblk g)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)))
    (mb : WCell s.mem wb pw po)
    (hp : s.mem pw = some p2dblk)
    (hbnd : ∀ t, t ≤ 3 * n → t * 8 ≤ pblk.length)
    (hbq : ∀ i, i ≤ 3 * n → i * 8 ≤ pblk.length)
    (hne1 : pb ≠ pw) (hne2 : wb ≠ pw ∨ (wb = pw ∧ 8 ≤ po)) (hne3 : gb ≠ pw)
    (hpin : pw < 4294967295) (hpo2 : po < 4294967296)
    (hfin : ∀ i, f64IsNaN (g i) = false)
    (hfinD : ∀ i, f64IsNaN (dabsBits (g i)) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2
        (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call (some 11) Gen.fid_tobj_tess_project_d
          [(.load .ptr (.field (.var 0) 0)), (.var 2),
           (.load .ptr (.field (.var 0) 16)),
           (.load (.int ⟨32, false⟩) (.field (.var 0) 24)), (.var 9)]) .normal s' ∧
      s'.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧
      s'.mem pb = some pblk ∧ s'.mem gb = some gblk ∧
      WCell s'.mem wb pw po ∧
      s'.mem pw = some (if B then
          ipBlock p2dblk po g (g 0, g 1, g 2)
            (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))
            (crossF64 (n1, n2, n3)
              (crossF64 (n1, n2, n3) (basisE (dabsBits n1) (dabsBits n2) (dabsBits n3)))) n
        else fbBlock p2dblk po
          (drop2 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.2
              (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.2.1)
            (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
              (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)
            (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
              (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)
            (drop1 (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.1
                (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).1)
              (F64.subBits (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.2.1
                (bboxFold g (g 0, g 0, g 1, g 1, g 2, g 2) n).2.2.1)))
          g (g 0, g 1, g 2) n) ∧
      (∀ b', b' ≠ pw → s'.mem b' = s.mem b') ∧ s'.ro = false := by
  -- argument evaluation
  have hf0 : EvE Gen.prog s (.field (.var 0) 0) (.ptr db 0) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 0 hmd (by omega))
  have hf16 : EvE Gen.prog s (.field (.var 0) 16) (.ptr db 16) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 16 hmd (by omega))
  have hf24 : EvE Gen.prog s (.field (.var 0) 24) (.ptr db 24) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 24 hmd (by omega))
  have ha1 : EvE Gen.prog s (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
    EvE.load hf0 (load_ptr_at_drop s.mem db 0 dblk pb 0 hmd hpb (by omega) (by omega) hpts)
  have ha3 : EvE Gen.prog s (.load .ptr (.field (.var 0) 16)) (.ptr gb 0) :=
    EvE.load hf16 (load_ptr_at_drop s.mem db 16 dblk gb 0 hmd hgb (by omega) (by omega) hnorm)
  have ha4 : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.field (.var 0) 24)) (.int ⟨32, false⟩ f) :=
    EvE.load hf24 (load_u32_at s.mem db 24 dblk f hmd (by omega) hflags hflt)
  have hargs : EvArgs Gen.prog s
      [(.load .ptr (.field (.var 0) 0)), (.var 2), (.load .ptr (.field (.var 0) 16)),
       (.load (.int ⟨32, false⟩) (.field (.var 0) 24)), (.var 9)]
      [.ptr pb 0, .int ⟨32, false⟩ n, .ptr gb 0, .int ⟨32, false⟩ f, .ptr wb 0] :=
    EvArgs.cons ha1 (EvArgs.cons (EvE.var l2) (EvArgs.cons ha3 (EvArgs.cons ha4
      (EvArgs.cons (EvE.var l9) EvArgs.nil))))
  -- the callee frame
  let fs : State := ⟨frameLocals Gen.tobj_tess_project_d.params
    [.ptr pb 0, .int ⟨32, false⟩ n, .ptr gb 0, .int ⟨32, false⟩ f, .ptr wb 0], s.mem, s.ro⟩
  have l0f : fs.locals 0 = some (.ptr pb 0) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1f : fs.locals 1 = some (.int ⟨32, false⟩ n) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2f : fs.locals 2 = some (.ptr gb 0) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3f : fs.locals 3 = some (.int ⟨32, false⟩ f) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l4f : fs.locals 4 = some (.ptr wb 0) := by
    simp [fs, frameLocals, Gen.tobj_tess_project_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hmemf : fs.mem = s.mem := rfl
  have hrof : fs.ro = s.ro := rfl
  have hrof' : fs.ro = false := by rw [hrof]; exact hro
  obtain ⟨sf, hsf, mpb', mgb', mwb', mpw', frb', srof'⟩ :=
    tobj_tess_project_d_refines g gn fs pb gb wb pw po pblk gblk p2dblk n f
      n1 n2 n3 len2 thresh B hn1 hn2 hn3 hlen2 hthr hB
      hn hn3b hn32 hn2b hlen hlenp
      (by rw [hmemf]; exact hm) (by rw [hmemf]; exact hload)
      (by rw [hmemf]; exact hmg) hglen
      (fun t ht => by rw [hmemf]; exact hgload t ht)
      (by rw [hmemf]; exact mb) (by rw [hmemf]; exact hp)
      hbnd hbq hne1 hne2 hne3 hpin hpo2
      l0f l1f l2f l3f l4f hfin hfinD hnL hnT hsp0 hsp1 hsp2 hrof'
  -- assemble the call
  let out : State :=
    { locals := s.locals.upd 11 (.int ⟨32, true⟩ (if B then 1 else 0)), mem := sf.mem,
      ro := s.ro }
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.call_dst (p := Gen.prog) hargs rfl rfl hsf
  · show (s.locals.upd 11 (.int ⟨32, true⟩ (if B then 1 else 0))) 11 = _
    rw [Locals.upd_same]
  · show sf.mem pb = some pblk; exact mpb'
  · show sf.mem gb = some gblk; exact mgb'
  · exact mwb'
  · show sf.mem pw = _; exact mpw'
  · intro b' hb'
    show sf.mem b' = s.mem b'
    exact frb' b' hb'
  · show s.ro = false; exact hro


/-! ### The n=3 emit call in `tobj_tess_polygon_core` -/

/-- `tobj_tess_emit(out, &k, 0, 1, 2)` — slot `k` with corners 0,1,2.
    `&k` is the synthetic block 1013. -/
theorem emit_call012_exs (s : State) (ob : Nat) (oblk : Block) (k : Nat)
    (l6 : s.locals 6 = some (.ptr ob 0))
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit
          [(.var 6), (.const (.ptr 1013 0)),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]) .normal s' ∧
      s'.mem = ((s.mem.upd ob (splice (splice (splice oblk (12 * k) (encodeLE 4 0))
          (12 * k + 4) (encodeLE 4 1)) (12 * k + 8) (encodeLE 4 2))).upd 1013
          (encodeLE 4 (k + 1))) ∧
      (∀ t, s'.locals t = s.locals t) ∧ s'.ro = s.ro := by
  have hargs : EvArgs Gen.prog s
      [(.var 6), (.const (.ptr 1013 0)),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))]
      [.ptr ob 0, .ptr 1013 0, .int ⟨32, false⟩ 0, .int ⟨32, false⟩ 1,
       .int ⟨32, false⟩ 2] :=
    EvArgs.cons (EvE.var l6) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 0 (by decide)))
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 1 (by decide)))
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 2 (by decide))) EvArgs.nil))))
  obtain ⟨se, hse, hmem⟩ :=
    emit_exs s.mem ob 1013 oblk k 0 1 2 hne hob hkb hk hlen (by decide) (by decide)
      (by decide)
  have hse' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_emit.params
        [.ptr ob 0, .ptr 1013 0, .int ⟨32, false⟩ 0, .int ⟨32, false⟩ 1,
         .int ⟨32, false⟩ 2], s.mem, s.ro⟩ Gen.tobj_tess_emit.body .normal se := by
    rw [hro]; exact hse
  refine ⟨_, ExS.call (p := Gen.prog) hargs rfl rfl hse' (Or.inl rfl), ?_, ?_, ?_⟩
  · exact hmem
  · intro t; rfl
  · rfl


/-- `ptrAdd` at a non-negative offset returns the expected pointer. -/
theorem ptrAdd_ok_at (s : State) (b o : Nat) (blk : Block) (k : Nat)
    (hm : s.mem b = some blk) (hk : o + k ≤ blk.length) (ho : o ≤ blk.length) :
    ptrAdd s.mem (.ptr b o) (k : Int) = .ok (.ptr b (o + k)) := by
  simp only [ptrAdd, hm]
  rw [if_pos (show (0 : Int) ≤ (o : Int) + (k : Int) ∧
      (o : Int) + (k : Int) ≤ (blk.length : Int) by constructor <;> omega)]
  exact congrArg (fun x => Res.ok (Val.ptr b x)) (by omega)

/-- `w->p2d[c]` for a constant index `c` (byte offset `po + c*8`), with `w`
    held in an arbitrary local `v`. -/
theorem p2d_const_idx_at (s : State) (v wb pb po : Nat) (tail : Block) (pblk : Block)
    (c : Nat) (hc : c < 2147483648)
    (hv : EvE Gen.prog s (.var v) (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hbound : po + c * 8 ≤ pblk.length) :
    EvE Gen.prog s (.index (.load .ptr (.field (.var v) 0)) (.const (.int ⟨32, true⟩ c)) 8)
      (.ptr pb (po + c * 8)) := by
  have hbase := p2d_base_at s v wb pb po tail hv hm hb ho
  have h1 : IntTy.toInt ⟨32, true⟩ c = (c : Int) := by
    unfold IntTy.toInt
    rw [show (⟨32, true⟩ : IntTy).signed = true from rfl,
      show (⟨32, true⟩ : IntTy).modulus = 4294967296 from rfl,
      show 2 ^ ((⟨32, true⟩ : IntTy).width - 1) = 2147483648 from by decide]
    rw [if_neg (by omega)]
  apply EvE.index hbase (EvE.const _)
  have hs : (⟨32, true⟩ : IntTy).signed = true := rfl
  rw [hs, if_pos (by decide)]
  simp only [h1]
  have hdelta : ((c : Int) * (8 : Int)) = ((c * 8 : Nat) : Int) := by omega
  refine Eq.trans (congrArg (fun d => ptrAdd s.mem (.ptr pb po) d) hdelta) ?_
  rw [ptrAdd_ok_at s pb po pblk (c * 8) hmpb (by omega) (by omega)]

/-- `w->p2d[c]` for a constant index `c` (byte offset `po + c*8`). -/
theorem p2d_const_idx (s : State) (wb pb po : Nat) (tail : Block) (pblk : Block)
    (c : Nat) (hc : c < 2147483648)
    (l4 : s.locals 4 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hbound : po + c * 8 ≤ pblk.length) :
    EvE Gen.prog s (.index (.load .ptr (.field (.var 4) 0)) (.const (.int ⟨32, true⟩ c)) 8)
      (.ptr pb (po + c * 8)) :=
  p2d_const_idx_at s 4 wb pb po tail pblk c hc (EvE.var l4) hm hmpb hb ho hbound


/-! ### The n=3 branch of `tobj_tess_polygon_core_d` -/

/-- u32 equality of two `unsigned` values. -/
theorem eq_u32 (a b : Nat) :
    evalBin .eq (some ⟨32, false⟩) (.int ⟨32, false⟩ a) (.int ⟨32, false⟩ b)
      = .ok (boolVal (decide (a = b))) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, Res.bind]

/-- The n=3 `ar` statement: `ar = tobj_dabs(tobj_orient2d(&p2d[0], &p2d[2],
    &p2d[4]))`, with `w` in local 9 and `ar` in local 14.  The statement-level
    call runs the two pure callees in read-only frames; memory is untouched. -/
theorem n3_set14_ar_exs (s : State) (wb pb po : Nat) (tail pblk : Block)
    (p0x p0y p1x p1y p2x p2y : Nat)
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hx0 : (pblk.drop po).take 8 = encodeLE 8 p0x)
    (hy0 : (pblk.drop (po + 8)).take 8 = encodeLE 8 p0y)
    (hx1 : (pblk.drop (po + 16)).take 8 = encodeLE 8 p1x)
    (hy1 : (pblk.drop (po + 24)).take 8 = encodeLE 8 p1y)
    (hx2 : (pblk.drop (po + 32)).take 8 = encodeLE 8 p2x)
    (hy2 : (pblk.drop (po + 40)).take 8 = encodeLE 8 p2y)
    (hbits : p0x < 2 ^ 64 ∧ p0y < 2 ^ 64 ∧ p1x < 2 ^ 64 ∧ p1y < 2 ^ 64 ∧
      p2x < 2 ^ 64 ∧ p2y < 2 ^ 64) :
    ∃ s', ExS Gen.prog s
        (.call (some 14) Gen.fid_tobj_dabs
          [.call Gen.fid_tobj_orient2d
            [(.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8),
             (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8),
             (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8)]])
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 14 = some (.f64 (dabsBits (orient2dGen p0x p0y p1x p1y p2x p2y))) ∧
      (∀ t, t ≠ 14 → s'.locals t = s.locals t) := by
  have hlen8 : (encodeLE 8 p2y).length = 8 := encodeLE_length 8 p2y
  have hbound48 : po + 48 ≤ pblk.length := by
    have h2 : (pblk.drop (po + 40)).length = pblk.length - (po + 40) := List.length_drop
    have h4 : 8 ≤ (pblk.drop (po + 40)).length := by
      have h5 : (List.take 8 (pblk.drop (po + 40))).length = 8 := by rw [hy2, hlen8]
      have h6 : (List.take 8 (pblk.drop (po + 40))).length ≤ (pblk.drop (po + 40)).length :=
        List.length_take_le' 8 (pblk.drop (po + 40))
      omega
    omega
  have he0 := p2d_const_idx_at s 9 wb pb po tail pblk 0 (by decide) (EvE.var l9) hm hmpb hb ho
    (by omega)
  have he2 := p2d_const_idx_at s 9 wb pb po tail pblk 2 (by decide) (EvE.var l9) hm hmpb hb ho
    (by omega)
  have he4 := p2d_const_idx_at s 9 wb pb po tail pblk 4 (by decide) (EvE.var l9) hm hmpb hb ho
    (by omega)
  have hor : EvE Gen.prog s
      (.call Gen.fid_tobj_orient2d
        [(.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8),
         (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8),
         (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8)])
      (.f64 (orient2dGen p0x p0y p1x p1y p2x p2y)) :=
    orient2d_call_at s pb pb pb po (po + 16) (po + 32) p0x p0y p1x p1y p2x p2y
      pblk pblk pblk _ _ _ he0 he2 he4 hmpb hmpb hmpb hx0 hy0 hx1 hy1 hx2 hy2 hbits
  have hargs : EvArgs Gen.prog s
      [.call Gen.fid_tobj_orient2d
        [(.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8),
         (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8),
         (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8)]]
      [.f64 (orient2dGen p0x p0y p1x p1y p2x p2y)] :=
    EvArgs.cons hor EvArgs.nil
  have hdabs := tobj_dabs_refines s.mem (orient2dGen p0x p0y p1x p1y p2x p2y) s.ro
  refine ⟨(⟨s.locals.upd 14 (.f64 (dabsBits (orient2dGen p0x p0y p1x p1y p2x p2y))),
      s.mem, s.ro⟩ : State),
    ExS.call_dst (p := Gen.prog) (d := 14)
      (s' := ⟨frameLocals Gen.tobj_dabs.params
        [.f64 (orient2dGen p0x p0y p1x p1y p2x p2y)], s.mem, s.ro⟩)
      hargs rfl rfl hdabs, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

/-- The n=3/4 `scale` statement: `scale = tobj_tess_scale2d(w->p2d, n)`, with
    `w` in local 9 and the result stored in local `dst` (15 for n=3, 16 for
    n=4).  Memory is untouched. -/
theorem scale_call_exs (dst : Nat) (s : State) (wb pb po : Nat) (tail pblk : Block)
    (g : Nat → Nat × Nat) (n : Nat) (hn : n < 2147483648)
    (l9 : s.locals 9 = some (.ptr wb 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlen : po + 16 * n ≤ pblk.length)
    (hloadx : ∀ i, i < n → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < n → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call (some dst) Gen.fid_tobj_tess_scale2d
          [(.load .ptr (.field (.var 9) 0)), (.var 2)]) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals dst = some (.f64 (scaleFold g 0 n)) ∧
      (∀ t, t ≠ dst → s'.locals t = s.locals t) := by
  have hbase := p2d_base_at s 9 wb pb po tail (EvE.var l9) hm hb ho
  have hargs : EvArgs Gen.prog s [(.load .ptr (.field (.var 9) 0)), (.var 2)]
      [.ptr pb po, .int ⟨32, false⟩ n] :=
    EvArgs.cons hbase (EvArgs.cons (EvE.var l2) EvArgs.nil)
  obtain ⟨sf, hbody, hmem⟩ := tobj_tess_scale2d_refines_off s.mem pb po pblk g n hn s.ro
    hmpb hlen hloadx hloady (by intro i hi; exact hbits i)
    (by intro i hi; exact hx i) (by intro i hi; exact hy i) rfl
  refine ⟨{ locals := s.locals.upd dst (.f64 (scaleFold g 0 n)), mem := sf.mem, ro := s.ro },
    ExS.call_dst (p := Gen.prog) (d := dst) hargs rfl rfl hbody, ?_, ?_, ?_, ?_⟩
  · show sf.mem = s.mem; exact hmem
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

/-- The n=3 `scale` statement (result in local 15). -/
theorem n3_set15_scale_exs (s : State) (wb pb po : Nat) (tail pblk : Block)
    (g : Nat → Nat × Nat) (n : Nat) (hn : n < 2147483648)
    (l9 : s.locals 9 = some (.ptr wb 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlen : po + 16 * n ≤ pblk.length)
    (hloadx : ∀ i, i < n → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < n → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call (some 15) Gen.fid_tobj_tess_scale2d
          [(.load .ptr (.field (.var 9) 0)), (.var 2)]) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 15 = some (.f64 (scaleFold g 0 n)) ∧
      (∀ t, t ≠ 15 → s'.locals t = s.locals t) :=
  scale_call_exs 15 s wb pb po tail pblk g n hn l9 l2 hm hmpb hb ho hlen hloadx hloady
    hbits hx hy hro

/-- The n=3 then-branch of `tobj_tess_polygon_core_d` (after the `n == 3`
    guard): emit `(0,1,2)`, then `ar = |orient2d(p0,p1,p2)|`,
    `scale = tobj_tess_scale2d(w->p2d, n)`, and the degeneracy status
    assignment.  `k` is the corner counter (synthetic block 1013); the p2d
    array must be disjoint from the output block and from 1013. -/
theorem n3_then_exs (s : State) (ob pb wb po : Nat) (oblk pblk tail : Block)
    (g : Nat → Nat × Nat) (n k : Nat) (hn : n < 2147483648) (h3 : 3 ≤ n)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hpo : pb ≠ ob) (hpk : pb ≠ 1013) (hwo : wb ≠ ob) (hwk : wb ≠ 1013)
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (hlenp : po + 16 * n ≤ pblk.length)
    (hloadx : ∀ i, i < n → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < n → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.seq (.call none Gen.fid_tobj_tess_emit
            [(.var 6), (.const (.ptr 1013 0)),
             (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
             (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
             (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
          (.seq (.call (some 14) Gen.fid_tobj_dabs
              [.call Gen.fid_tobj_orient2d
                [(.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8),
                 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8),
                 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8)]])
            (.seq (.call (some 15) Gen.fid_tobj_tess_scale2d
                [(.load .ptr (.field (.var 9) 0)), (.var 2)])
              (.set 12 (.cast ⟨32, false⟩ (.cond (.bin .le none (.var 14)
                (.bin .mul (some ⟨64, false⟩)
                  (.bin .mul (some ⟨64, false⟩) (.var 15) (.var 15))
                  (.const (.f64 4472406533629990549))))
                (.const (.int ⟨32, true⟩ 1))
                (.const (.int ⟨32, true⟩ 0)))))))) .normal s' ∧
      s'.mem = ((s.mem.upd ob (splice (splice (splice oblk (12 * k) (encodeLE 4 0))
          (12 * k + 4) (encodeLE 4 1)) (12 * k + 8) (encodeLE 4 2))).upd 1013
          (encodeLE 4 (k + 1))) ∧
      s'.ro = s.ro ∧
      s'.locals 12 = some (.int ⟨32, false⟩
        (if triDegenerate
          (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2))
          (scaleFold g 0 n) then 1 else 0)) ∧
      s'.locals 14 = some (.f64
        (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2))) ∧
      s'.locals 15 = some (.f64 (scaleFold g 0 n)) ∧
      (∀ t, t ≠ 12 → t ≠ 14 → t ≠ 15 → s'.locals t = s.locals t) := by
  obtain ⟨s1, h1, hm1, hl1, hr1⟩ :=
    emit_call012_exs s ob oblk k l6 hne hob hkb hk hlen hro
  have hmpb1 : s1.mem pb = some pblk := by
    rw [hm1]
    simp only [Mem.upd, if_neg hpk, if_neg hpo]
    exact hmpb
  have hm1' : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm1]
    simp only [Mem.upd, if_neg hwk, if_neg hwo]
    exact hm
  have l9' : s1.locals 9 = some (.ptr wb 0) := by rw [hl1 9]; exact l9
  have l2' : s1.locals 2 = some (.int ⟨32, false⟩ n) := by rw [hl1 2]; exact l2
  have hx0 : (pblk.drop po).take 8 = encodeLE 8 (g 0).1 := by
    have hw := hloadx 0 (by omega); simpa using hw
  have hy0 : (pblk.drop (po + 8)).take 8 = encodeLE 8 (g 0).2 := by
    have hw := hloady 0 (by omega); simpa using hw
  have hx1 : (pblk.drop (po + 16)).take 8 = encodeLE 8 (g 1).1 := by
    have hw := hloadx 1 (by omega); simpa using hw
  have hy1 : (pblk.drop (po + 24)).take 8 = encodeLE 8 (g 1).2 := by
    have hw := hloady 1 (by omega); simpa using hw
  have hx2 : (pblk.drop (po + 32)).take 8 = encodeLE 8 (g 2).1 := by
    have hw := hloadx 2 (by omega); simpa using hw
  have hy2 : (pblk.drop (po + 40)).take 8 = encodeLE 8 (g 2).2 := by
    have hw := hloady 2 (by omega); simpa using hw
  have hb03 : (g 0).1 < 2 ^ 64 ∧ (g 0).2 < 2 ^ 64 ∧ (g 1).1 < 2 ^ 64 ∧ (g 1).2 < 2 ^ 64 ∧
      (g 2).1 < 2 ^ 64 ∧ (g 2).2 < 2 ^ 64 :=
    ⟨(hbits 0).1, (hbits 0).2, (hbits 1).1, (hbits 1).2, (hbits 2).1, (hbits 2).2⟩
  obtain ⟨s2, h2, hm2, hr2, hl14, hl14o⟩ :=
    n3_set14_ar_exs s1 wb pb po tail pblk (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2
      l9' hm1' hmpb1 hb ho hx0 hy0 hx1 hy1 hx2 hy2 hb03
  have hmpb2 : s2.mem pb = some pblk := by rw [hm2]; exact hmpb1
  have hm2' : s2.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm2]; exact hm1'
  have l9'' : s2.locals 9 = some (.ptr wb 0) := by rw [hl14o 9 (by omega)]; exact l9'
  have l2'' : s2.locals 2 = some (.int ⟨32, false⟩ n) := by rw [hl14o 2 (by omega)]; exact l2'
  have hro2 : s2.ro = false := hr2.trans (hr1.trans hro)
  obtain ⟨s3, h3s, hm3, hr3, hl15, hl15o⟩ :=
    n3_set15_scale_exs s2 wb pb po tail pblk g n hn l9'' l2'' hm2' hmpb2 hb ho hlenp
      hloadx hloady hbits hx hy hro2
  have l14' : s3.locals 14 = some (.f64
      (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2))) := by
    rw [hl15o 14 (by omega)]; exact hl14
  have l15' : s3.locals 15 = some (.f64 (scaleFold g 0 n)) := hl15
  refine ⟨(⟨s3.locals.upd 12 (.int ⟨32, false⟩ (if triDegenerate
      (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2))
      (scaleFold g 0 n) then 1 else 0)), s3.mem, s3.ro⟩ : State),
    ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2
      (ExS.seq (p := Gen.prog) h3s
        (n3_degeneracy_status_exs s3 _ _ l14' l15'))),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s3.mem = _
    rw [hm3, hm2]; exact hm1
  · show s3.ro = _
    exact hr3.trans (hr2.trans hr1)
  · simp [Locals.upd]
  · simp [Locals.upd, l14']
  · simp [Locals.upd, hl15]
  · intro t ht12 ht14 ht15
    simp [Locals.upd, ht12, hl15o t ht15, hl14o t ht14, hl1 t]

/-- The `n == 3` guard of `tobj_tess_polygon_core_d`, evaluated. -/
theorem n3_guard_eval (s : State) (n : Nat)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))) (boolVal (decide (n = 3))) := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))
      (.int ⟨32, false⟩ 3) := EvE.cast (EvE.const _) (evalCast_i32_to_u32 3 (by decide))
  exact EvE.bin (EvE.var l2) hc (eq_u32 n 3)

/-- The `n == 3` ite: taken branch (outcome-polymorphic). -/
theorem n3_guard_true_exs (s : State) (n : Nat) (thn els : Stmt) (o : Outcome) (s' : State)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n)) (hn : n = 3)
    (hthen : ExS Gen.prog s thn o s') :
    ExS Gen.prog s (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))) thn els) o s' := by
  have hd : decide (n = 3) = true := by simp [hn]
  have hg := n3_guard_eval s n l2
  rw [hd] at hg
  refine ExS.ite (p := Gen.prog) hg (truthy_boolVal true) ?_
  exact hthen

/-- The `n == 3` ite: untaken branch. -/
theorem n3_guard_false_exs (s : State) (n : Nat) (thn els : Stmt) (o : Outcome) (s' : State)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n)) (hn : ¬(n = 3))
    (hels : ExS Gen.prog s els o s') :
    ExS Gen.prog s (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))) thn els) o s' := by
  have hd : decide (n = 3) = false := by simp [hn]
  have hg := n3_guard_eval s n l2
  rw [hd] at hg
  refine ExS.ite (p := Gen.prog) hg (truthy_boolVal false) ?_
  exact hels


/-! ### The n=4 branch of `tobj_tess_polygon_core_d` -/

/-- `&&` of two boolean expressions. -/
theorem land_bool_eval (s : State) (a b : Bool) (ea eb : Expr)
    (ha : EvE Gen.prog s ea (boolVal a)) (hb : EvE Gen.prog s eb (boolVal b)) :
    EvE Gen.prog s (.land ea eb) (boolVal (a && b)) := by
  cases a
  · exact EvE.land_false (p := Gen.prog) ha (truthy_boolVal false)
  · cases b
    · exact EvE.land_true (p := Gen.prog) ha (truthy_boolVal true) hb (truthy_boolVal false)
    · exact EvE.land_true (p := Gen.prog) ha (truthy_boolVal true) hb (truthy_boolVal true)

/-- `!` of a boolean expression. -/
theorem lnot_bool_eval (s : State) (a : Bool) (ea : Expr)
    (ha : EvE Gen.prog s ea (boolVal a)) :
    EvE Gen.prog s (.un .lnot ⟨32, true⟩ ea) (boolVal (!a)) :=
  EvE.un ha (by simp [evalUn, truthy, boolVal])

/-- `==` of two boolean expressions. -/
theorem eq_bool_eval (s : State) (b1 b2 : Bool) (e1 e2 : Expr)
    (h1 : EvE Gen.prog s e1 (boolVal b1)) (h2 : EvE Gen.prog s e2 (boolVal b2)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, true⟩) e1 e2) (boolVal (decide (b1 = b2))) := by
  have e1' : EvE Gen.prog s e1 (.int ⟨32, true⟩ (if b1 then 1 else 0)) := h1
  have e2' : EvE Gen.prog s e2 (.int ⟨32, true⟩ (if b2 then 1 else 0)) := h2
  have hb1 : (if b1 then 1 else 0) < 2147483648 := by cases b1 <;> decide
  have hb2 : (if b2 then 1 else 0) < 2147483648 := by cases b2 <;> decide
  have heq : decide ((if b1 then 1 else 0) = (if b2 then 1 else 0))
      = decide (b1 = b2) := by cases b1 <;> cases b2 <;> rfl
  have h := evalBin_eq_i32 (if b1 then 1 else 0) (if b2 then 1 else 0) hb1 hb2
  rw [heq] at h
  exact EvE.bin e1' e2' h

/-- `|o| > eps` (as the C writes it). -/
def f64GtEps (a eps : Nat) : Bool :=
  !f64IsNaN (dabsBits a) && !f64IsNaN eps &&
    decide (f64Key (dabsBits a) > f64Key eps)

/-- `o > 0` (as the C writes it; `+0.0` is not NaN). -/
def f64GtZ (a : Nat) : Bool := !f64IsNaN a && decide (f64Key a > f64Key 0)

/-- The n=4 diagonal test `d = |oa| > eps && |ob| > eps && (oa > 0) == (ob > 0)`. -/
def quadD (oa ob eps : Nat) : Bool :=
  (f64GtEps oa eps && f64GtEps ob eps) && decide (f64GtZ oa = f64GtZ ob)

/-- The diagonal-test expression on locals `va`/`vb` against `eps` (local 17). -/
theorem quadD_eval (s : State) (va vb : Nat) (oa ob eps : Nat)
    (la : s.locals va = some (.f64 oa)) (lb : s.locals vb = some (.f64 ob))
    (le : s.locals 17 = some (.f64 eps))
    (hna : f64IsNaN (dabsBits oa) = false) (hnb : f64IsNaN (dabsBits ob) = false)
    (hne : f64IsNaN eps = false) :
    EvE Gen.prog s
      (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var va)]) (.var 17))
          (.bin .gt none (.call Gen.fid_tobj_dabs [(.var vb)]) (.var 17)))
        (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var va) (.const (.f64 0)))
          (.bin .gt none (.var vb) (.const (.f64 0)))))
      (boolVal (quadD oa ob eps)) := by
  have g1 : EvE Gen.prog s (.bin .gt none (.call Gen.fid_tobj_dabs [(.var va)]) (.var 17))
      (boolVal (f64GtEps oa eps)) := by
    have h := EvE.bin (p := Gen.prog) (dabs_call_f64 s (.var va) oa (EvE.var la))
      (EvE.var le) (evalBin_f64_gt_none _ _)
    simpa [f64GtEps, hna, hne] using h
  have g2 : EvE Gen.prog s (.bin .gt none (.call Gen.fid_tobj_dabs [(.var vb)]) (.var 17))
      (boolVal (f64GtEps ob eps)) := by
    have h := EvE.bin (p := Gen.prog) (dabs_call_f64 s (.var vb) ob (EvE.var lb))
      (EvE.var le) (evalBin_f64_gt_none _ _)
    simpa [f64GtEps, hnb, hne] using h
  have hz0 : f64IsNaN 0 = false := by decide
  have z1 : EvE Gen.prog s (.bin .gt none (.var va) (.const (.f64 0)))
      (boolVal (f64GtZ oa)) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var la) (EvE.const _)
      (evalBin_f64_gt_none oa 0)
    simpa [f64GtZ, hz0] using h
  have z2 : EvE Gen.prog s (.bin .gt none (.var vb) (.const (.f64 0)))
      (boolVal (f64GtZ ob)) := by
    have h := EvE.bin (p := Gen.prog) (EvE.var lb) (EvE.const _)
      (evalBin_f64_gt_none ob 0)
    simpa [f64GtZ, hz0] using h
  have heq := eq_bool_eval s (f64GtZ oa) (f64GtZ ob) _ _ z1 z2
  exact land_bool_eval s _ _ _ _ (land_bool_eval s _ _ _ _ g1 g2) heq

/-- The n=4 `eps` statement: `eps = scale*scale*TOBJ_TESS_REL` (local 17). -/
theorem n4_set17_eps_exs (s : State) (scale : Nat)
    (l16 : s.locals 16 = some (.f64 scale)) :
    ∃ s', ExS Gen.prog s
        (.set 17 (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
          (.const (.f64 4472406533629990549)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 17 = some (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)) ∧
      (∀ t, t ≠ 17 → s'.locals t = s.locals t) := by
  have hsq : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
      (.f64 (F64.mulBits scale scale)) :=
    EvE.bin (EvE.var l16) (EvE.var l16) (evalBin_f64_mul_t scale scale)
  have heps : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
      (.const (.f64 4472406533629990549)))
      (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)) :=
    EvE.bin hsq (EvE.const _) (evalBin_f64_mul_t _ _)
  refine ⟨{ locals := s.locals.upd 17 (.f64 (F64.mulBits (F64.mulBits scale scale) relBits)), mem := s.mem, ro := s.ro },
    ExS.set (p := Gen.prog) heps, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

/-- One point-pointer statement: `pd = &p2d[c]` into local `dst`. -/
theorem n4_pt1_exs (dst c : Nat) (hc : c < 2147483648)
    (s : State) (wb pb po : Nat) (tail pblk : Block)
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hbnd : po + c * 8 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
        (.set dst (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ c)) 8))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals dst = some (.ptr pb (po + c * 8)) ∧
      (∀ t, t ≠ dst → s'.locals t = s.locals t) := by
  have he := p2d_const_idx_at s 9 wb pb po tail pblk c hc (EvE.var l9) hm hmpb hb ho hbnd
  refine ⟨{ locals := s.locals.upd dst (.ptr pb (po + c * 8)), mem := s.mem, ro := s.ro },
    ExS.set (p := Gen.prog) he, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

/-- The n=4 point pointers: `p0 = &p2d[0], p1 = &p2d[2], p2 = &p2d[4],
    p3 = &p2d[6]` (locals 18-21). -/
theorem n4_pts4_exs (s : State) (wb pb po : Nat) (tail pblk : Block)
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hbnd : po + 48 ≤ pblk.length) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 18 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8))
          (.seq (.set 19 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8))
            (.seq (.set 20 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8))
              (.set 21 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 6)) 8)))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 18 = some (.ptr pb po) ∧
      s'.locals 19 = some (.ptr pb (po + 16)) ∧
      s'.locals 20 = some (.ptr pb (po + 32)) ∧
      s'.locals 21 = some (.ptr pb (po + 48)) ∧
      (∀ t, t ≠ 18 → t ≠ 19 → t ≠ 20 → t ≠ 21 → s'.locals t = s.locals t) := by
  obtain ⟨s1, h1, hm1, hr1, l18, kp1⟩ := n4_pt1_exs 18 0 (by decide) s wb pb po tail pblk
    l9 hm hmpb hb ho (by omega)
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := (kp1 9 (by omega)).trans l9
  have hm_1 : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm1]; exact hm
  have hmpb_1 : s1.mem pb = some pblk := by rw [hm1]; exact hmpb
  obtain ⟨s2, h2, hm2, hr2, l19, kp2⟩ := n4_pt1_exs 19 2 (by decide) s1 wb pb po tail pblk
    l9_1 hm_1 hmpb_1 hb ho (by omega)
  have l9_2 : s2.locals 9 = some (.ptr wb 0) := (kp2 9 (by omega)).trans l9_1
  have hm_2 : s2.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm2]; exact hm_1
  have hmpb_2 : s2.mem pb = some pblk := by rw [hm2]; exact hmpb_1
  obtain ⟨s3, h3, hm3, hr3, l20, kp3⟩ := n4_pt1_exs 20 4 (by decide) s2 wb pb po tail pblk
    l9_2 hm_2 hmpb_2 hb ho (by omega)
  have l9_3 : s3.locals 9 = some (.ptr wb 0) := (kp3 9 (by omega)).trans l9_2
  have hm_3 : s3.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm3]; exact hm_2
  have hmpb_3 : s3.mem pb = some pblk := by rw [hm3]; exact hmpb_2
  obtain ⟨s4, h4, hm4, hr4, l21, kp4⟩ := n4_pt1_exs 21 6 (by decide) s3 wb pb po tail pblk
    l9_3 hm_3 hmpb_3 hb ho (by omega)
  have l18' : s4.locals 18 = some (.ptr pb po) :=
    (kp4 18 (by omega)).trans ((kp3 18 (by omega)).trans ((kp2 18 (by omega)).trans l18))
  have l19' : s4.locals 19 = some (.ptr pb (po + 16)) :=
    (kp4 19 (by omega)).trans ((kp3 19 (by omega)).trans l19)
  have l20' : s4.locals 20 = some (.ptr pb (po + 32)) := (kp4 20 (by omega)).trans l20
  refine ⟨s4, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2
    (ExS.seq (p := Gen.prog) h3 h4)), ?_, ?_, l18', l19', l20', l21, ?_⟩
  · show s4.mem = s.mem
    rw [hm4, hm3, hm2]; exact hm1
  · show s4.ro = s.ro
    exact hr4.trans (hr3.trans (hr2.trans hr1))
  · intro t ht18 ht19 ht20 ht21
    rw [kp4 t ht21, kp3 t ht20, kp2 t ht19, kp1 t ht18]

/-- One assignment statement `dst := e` with `e` already evaluated to `v`. -/
theorem set1_exs (dst : Nat) (e : Expr) (v : Val) (s : State)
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

set_option maxHeartbeats 1000000 in
/-- The n=4 `orient2d` statements: `o012 = orient2d(p0,p1,p2)`,
    `o023 = orient2d(p0,p2,p3)`, `o123 = orient2d(p1,p2,p3)`,
    `o130 = orient2d(p1,p3,p0)` (locals 22-25). -/
theorem n4_orient4_exs (s : State) (pb po : Nat) (pblk : Block)
    (g : Nat → Nat × Nat)
    (l18 : s.locals 18 = some (.ptr pb po))
    (l19 : s.locals 19 = some (.ptr pb (po + 16)))
    (l20 : s.locals 20 = some (.ptr pb (po + 32)))
    (l21 : s.locals 21 = some (.ptr pb (po + 48)))
    (hmpb : s.mem pb = some pblk)
    (h0x : (pblk.drop po).take 8 = encodeLE 8 (g 0).1)
    (h0y : (pblk.drop (po + 8)).take 8 = encodeLE 8 (g 0).2)
    (h1x : (pblk.drop (po + 16)).take 8 = encodeLE 8 (g 1).1)
    (h1y : (pblk.drop (po + 24)).take 8 = encodeLE 8 (g 1).2)
    (h2x : (pblk.drop (po + 32)).take 8 = encodeLE 8 (g 2).1)
    (h2y : (pblk.drop (po + 40)).take 8 = encodeLE 8 (g 2).2)
    (h3x : (pblk.drop (po + 48)).take 8 = encodeLE 8 (g 3).1)
    (h3y : (pblk.drop (po + 56)).take 8 = encodeLE 8 (g 3).2)
    (hbits : (g 0).1 < 2 ^ 64 ∧ (g 0).2 < 2 ^ 64 ∧ (g 1).1 < 2 ^ 64 ∧ (g 1).2 < 2 ^ 64 ∧
      (g 2).1 < 2 ^ 64 ∧ (g 2).2 < 2 ^ 64 ∧ (g 3).1 < 2 ^ 64 ∧ (g 3).2 < 2 ^ 64) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 22 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 19), (.var 20)]))
          (.seq (.set 23 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 20), (.var 21)]))
            (.seq (.set 24 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 20), (.var 21)]))
              (.set 25 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 21), (.var 18)])))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 22 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) ∧
      s'.locals 23 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) ∧
      s'.locals 24 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) ∧
      s'.locals 25 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) ∧
      (∀ t, t ≠ 22 → t ≠ 23 → t ≠ 24 → t ≠ 25 → s'.locals t = s.locals t) := by
  have hor0 : EvE Gen.prog s (.call Gen.fid_tobj_orient2d [(.var 18), (.var 19), (.var 20)])
      (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) :=
    orient2d_call_at s pb pb pb po (po + 16) (po + 32) (g 0).1 (g 0).2 (g 1).1 (g 1).2
      (g 2).1 (g 2).2 pblk pblk pblk _ _ _ (EvE.var l18) (EvE.var l19) (EvE.var l20)
      hmpb hmpb hmpb h0x h0y h1x h1y h2x h2y
      ⟨hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1, hbits.2.2.2.2.2.1⟩
  obtain ⟨s1, h1, hm1, hr1, l22, kp1⟩ := set1_exs 22 _ _ s hor0
  have l18' : s1.locals 18 = some (.ptr pb po) := (kp1 18 (by omega)).trans l18
  have l19' : s1.locals 19 = some (.ptr pb (po + 16)) := (kp1 19 (by omega)).trans l19
  have l20' : s1.locals 20 = some (.ptr pb (po + 32)) := (kp1 20 (by omega)).trans l20
  have l21' : s1.locals 21 = some (.ptr pb (po + 48)) := (kp1 21 (by omega)).trans l21
  have hmpb1 : s1.mem pb = some pblk := by rw [hm1]; exact hmpb
  have hor1 : EvE Gen.prog s1 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 20), (.var 21)])
      (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    orient2d_call_at s1 pb pb pb po (po + 32) (po + 48) (g 0).1 (g 0).2 (g 2).1 (g 2).2
      (g 3).1 (g 3).2 pblk pblk pblk _ _ _ (EvE.var l18') (EvE.var l20') (EvE.var l21')
      hmpb1 hmpb1 hmpb1 h0x h0y h2x h2y h3x h3y
      ⟨hbits.1, hbits.2.1, hbits.2.2.2.2.1, hbits.2.2.2.2.2.1, hbits.2.2.2.2.2.2.1,
        hbits.2.2.2.2.2.2.2⟩
  obtain ⟨s2, h2, hm2, hr2, l23, kp2⟩ := set1_exs 23 _ _ s1 hor1
  have l19'' : s2.locals 19 = some (.ptr pb (po + 16)) := (kp2 19 (by omega)).trans l19'
  have l20'' : s2.locals 20 = some (.ptr pb (po + 32)) := (kp2 20 (by omega)).trans l20'
  have l21'' : s2.locals 21 = some (.ptr pb (po + 48)) := (kp2 21 (by omega)).trans l21'
  have hmpb2 : s2.mem pb = some pblk := by rw [hm2]; exact hmpb1
  have hor2 : EvE Gen.prog s2 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 20), (.var 21)])
      (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    orient2d_call_at s2 pb pb pb (po + 16) (po + 32) (po + 48) (g 1).1 (g 1).2 (g 2).1 (g 2).2
      (g 3).1 (g 3).2 pblk pblk pblk _ _ _ (EvE.var l19'') (EvE.var l20'') (EvE.var l21'')
      hmpb2 hmpb2 hmpb2 h1x h1y h2x h2y h3x h3y
      ⟨hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1, hbits.2.2.2.2.2.1, hbits.2.2.2.2.2.2.1,
        hbits.2.2.2.2.2.2.2⟩
  obtain ⟨s3, h3, hm3, hr3, l24, kp3⟩ := set1_exs 24 _ _ s2 hor2
  have l18''' : s3.locals 18 = some (.ptr pb po) :=
    (kp3 18 (by omega)).trans ((kp2 18 (by omega)).trans l18')
  have l19''' : s3.locals 19 = some (.ptr pb (po + 16)) :=
    (kp3 19 (by omega)).trans ((kp2 19 (by omega)).trans l19')
  have l21''' : s3.locals 21 = some (.ptr pb (po + 48)) :=
    (kp3 21 (by omega)).trans ((kp2 21 (by omega)).trans l21')
  have hmpb3 : s3.mem pb = some pblk := by rw [hm3]; exact hmpb2
  have hor3 : EvE Gen.prog s3 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 21), (.var 18)])
      (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) :=
    orient2d_call_at s3 pb pb pb (po + 16) (po + 48) po (g 1).1 (g 1).2 (g 3).1 (g 3).2
      (g 0).1 (g 0).2 pblk pblk pblk _ _ _ (EvE.var l19''') (EvE.var l21''') (EvE.var l18''')
      hmpb3 hmpb3 hmpb3 h1x h1y h3x h3y h0x h0y
      ⟨hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.2.2.1, hbits.2.2.2.2.2.2.2, hbits.1,
        hbits.2.1⟩
  obtain ⟨s4, h4, hm4, hr4, l25, kp4⟩ := set1_exs 25 _ _ s3 hor3
  have l22' : s4.locals 22 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) :=
    (kp4 22 (by omega)).trans ((kp3 22 (by omega)).trans ((kp2 22 (by omega)).trans l22))
  have l23' : s4.locals 23 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (kp4 23 (by omega)).trans ((kp3 23 (by omega)).trans l23)
  have l24' : s4.locals 24 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (kp4 24 (by omega)).trans l24
  refine ⟨s4, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2
    (ExS.seq (p := Gen.prog) h3 h4)), ?_, ?_, l22', l23', l24', l25, ?_⟩
  · show s4.mem = s.mem
    rw [hm4, hm3, hm2, hm1]
  · show s4.ro = s.ro
    exact hr4.trans (hr3.trans (hr2.trans hr1))
  · intro t ht22 ht23 ht24 ht25
    rw [kp4 t ht25, kp3 t ht24, kp2 t ht23, kp1 t ht22]

/-- The n=4 diagonal tests: `d02` (local 26) and `d13` (local 27). -/
theorem n4_d02_d13_exs (s : State) (o012 o023 o123 o130 eps : Nat)
    (l22 : s.locals 22 = some (.f64 o012)) (l23 : s.locals 23 = some (.f64 o023))
    (l24 : s.locals 24 = some (.f64 o123)) (l25 : s.locals 25 = some (.f64 o130))
    (l17 : s.locals 17 = some (.f64 eps))
    (ha : f64IsNaN (dabsBits o012) = false) (hb : f64IsNaN (dabsBits o023) = false)
    (hc : f64IsNaN (dabsBits o123) = false) (hd : f64IsNaN (dabsBits o130) = false)
    (he : f64IsNaN eps = false) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 26
            (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 22)]) (.var 17))
                (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 23)]) (.var 17)))
              (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var 22) (.const (.f64 0)))
                (.bin .gt none (.var 23) (.const (.f64 0))))))
          (.set 27
            (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 24)]) (.var 17))
                (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 25)]) (.var 17)))
              (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var 24) (.const (.f64 0)))
                (.bin .gt none (.var 25) (.const (.f64 0)))))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 26 = some (boolVal (quadD o012 o023 eps)) ∧
      s'.locals 27 = some (boolVal (quadD o123 o130 eps)) ∧
      (∀ t, t ≠ 26 → t ≠ 27 → s'.locals t = s.locals t) := by
  have gd02 := quadD_eval s 22 23 o012 o023 eps l22 l23 l17 ha hb he
  obtain ⟨s1, h1, hm1, hr1, l26, kp1⟩ := set1_exs 26 _ _ s gd02
  have l24' : s1.locals 24 = some (.f64 o123) := (kp1 24 (by omega)).trans l24
  have l25' : s1.locals 25 = some (.f64 o130) := (kp1 25 (by omega)).trans l25
  have l17' : s1.locals 17 = some (.f64 eps) := (kp1 17 (by omega)).trans l17
  have gd13 := quadD_eval s1 24 25 o123 o130 eps l24' l25' l17' hc hd he
  obtain ⟨s2, h2, hm2, hr2, l27, kp2⟩ := set1_exs 27 _ _ s1 gd13
  have l26' : s2.locals 26 = some (boolVal (quadD o012 o023 eps)) := (kp2 26 (by omega)).trans l26
  refine ⟨s2, ExS.seq (p := Gen.prog) h1 h2, ?_, ?_, l26', l27, ?_⟩
  · show s2.mem = s.mem
    rw [hm2, hm1]
  · show s2.ro = s.ro
    exact hr2.trans hr1
  · intro t ht26 ht27
    rw [kp2 t ht27, kp1 t ht26]

/-- Generalized `tobj_tess_emit(out, &k, a, b, c)` statement (arbitrary corner
    constants). -/
theorem emit_call_abc_exs (s : State) (ob : Nat) (oblk : Block) (k a b c : Nat)
    (l6 : s.locals 6 = some (.ptr ob 0))
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit
          [(.var 6), (.const (.ptr 1013 0)),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ a))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ b))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ c)))]) .normal s' ∧
      s'.mem = ((s.mem.upd ob (splice (splice (splice oblk (12 * k) (encodeLE 4 a))
          (12 * k + 4) (encodeLE 4 b)) (12 * k + 8) (encodeLE 4 c))).upd 1013
          (encodeLE 4 (k + 1))) ∧
      (∀ t, s'.locals t = s.locals t) ∧ s'.ro = s.ro := by
  have hargs : EvArgs Gen.prog s
      [(.var 6), (.const (.ptr 1013 0)),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ a))),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ b))),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ c)))]
      [.ptr ob 0, .ptr 1013 0, .int ⟨32, false⟩ a, .int ⟨32, false⟩ b,
       .int ⟨32, false⟩ c] :=
    EvArgs.cons (EvE.var l6) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 a (by omega)))
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 b (by omega)))
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 c (by omega))) EvArgs.nil))))
  obtain ⟨se, hse, hmem⟩ := emit_exs s.mem ob 1013 oblk k a b c hne hob hkb hk hlen
    ha hb hc
  have hse' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_emit.params
        [.ptr ob 0, .ptr 1013 0, .int ⟨32, false⟩ a, .int ⟨32, false⟩ b,
         .int ⟨32, false⟩ c], s.mem, s.ro⟩ Gen.tobj_tess_emit.body .normal se := by
    rw [hro]; exact hse
  refine ⟨_, ExS.call (p := Gen.prog) hargs rfl rfl hse' (Or.inl rfl), ?_, ?_, ?_⟩
  · exact hmem
  · intro t; rfl
  · rfl

/-- The n=4 `status = 0` statement (local 12). -/
theorem n4_status0_exs (s : State) :
    ∃ s', ExS Gen.prog s
        (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 12 = some (.int ⟨32, false⟩ 0) ∧
      (∀ t, t ≠ 12 → s'.locals t = s.locals t) := by
  have h : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) := EvE.cast (EvE.const _) (evalCast_i32_to_u32 0 (by decide))
  refine ⟨{ locals := s.locals.upd 12 (.int ⟨32, false⟩ 0), mem := s.mem, ro := s.ro },
    ExS.set (p := Gen.prog) h, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [Locals.upd]
  · intro t ht
    simp [Locals.upd, ht]

/-- The `n == 4` guard of `tobj_tess_polygon_core_d`, evaluated. -/
theorem n4_guard_eval (s : State) (n : Nat)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n)) :
    EvE Gen.prog s (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4)))) (boolVal (decide (n = 4))) := by
  have hc : EvE Gen.prog s (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4)))
      (.int ⟨32, false⟩ 4) := EvE.cast (EvE.const _) (evalCast_i32_to_u32 4 (by decide))
  exact EvE.bin (EvE.var l2) hc (eq_u32 n 4)

/-- The `n == 4` ite: taken branch (outcome-polymorphic). -/
theorem n4_guard_true_exs (s : State) (n : Nat) (thn els : Stmt) (o : Outcome) (s' : State)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n)) (hn : n = 4)
    (hthen : ExS Gen.prog s thn o s') :
    ExS Gen.prog s (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4)))) thn els) o s' := by
  have hd : decide (n = 4) = true := by simp [hn]
  have hg := n4_guard_eval s n l2
  rw [hd] at hg
  refine ExS.ite (p := Gen.prog) hg (truthy_boolVal true) ?_
  exact hthen

/-- The `n == 4` ite: untaken branch. -/
theorem n4_guard_false_exs (s : State) (n : Nat) (thn els : Stmt) (o : Outcome) (s' : State)
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ n)) (hn : ¬(n = 4))
    (hels : ExS Gen.prog s els o s') :
    ExS Gen.prog s (.ite (.bin .eq (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 4)))) thn els) o s' := by
  have hd : decide (n = 4) = false := by simp [hn]
  have hg := n4_guard_eval s n l2
  rw [hd] at hg
  refine ExS.ite (p := Gen.prog) hg (truthy_boolVal false) ?_
  exact hels


/-! ### The n=4 branch rear half: split02 selection, fallback block, emits -/

/-- `s02 <= s13` as the C writes it (the fallback split test). -/
def quadLE (a b : Nat) : Bool :=
  !(f64IsNaN a || f64IsNaN b) && decide (f64Key a ≤ f64Key b)

/-- The n=4 `pts = desc->points` statement (local 29). -/
theorem n4_set29_pts_exs (s : State) (db qb : Nat) (dblk : Block)
    (l0 : s.locals 0 = some (.ptr db 0))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295)
    (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0))) :
    ∃ s', ExS Gen.prog s (.set 29 (.load .ptr (.field (.var 0) 0))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 29 = some (.ptr qb 0) ∧
      (∀ t, t ≠ 29 → s'.locals t = s.locals t) := by
  have hf : EvE Gen.prog s (.field (.var 0) 0) (.ptr db 0) :=
    EvE.field (EvE.var l0) (ptrAddN_ok s db dblk 0 hmd (by omega))
  have hl : load s.mem .ptr (.ptr db 0) = .ok (.ptr qb 0) :=
    load_ptr_at_drop s.mem db 0 dblk qb 0 hmd hqb (by omega) hd8 hcell
  exact set1_exs 29 _ _ s (EvE.load hf hl)

/-- One n=4 edge-component statement: `dst = pts[i] - pts[j]`. -/
theorem n4_edge1_exs (dst i j : Nat) (hi : i < 2147483648) (hj : j < 2147483648)
    (s : State) (qb : Nat) (qblk : Block) (h : Nat → Nat)
    (l29 : s.locals 29 = some (.ptr qb 0))
    (hmq : s.mem qb = some qblk)
    (hbi' : i * 8 + 8 ≤ qblk.length) (hbj' : j * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk h) :
    ∃ s', ExS Gen.prog s
        (.set dst (.bin .sub (some ⟨64, false⟩)
          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ i)) 8))
          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ j)) 8)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals dst = some (.f64 (F64.subBits (h i) (h j))) ∧
      (∀ t, t ≠ dst → s'.locals t = s.locals t) := by
  have hbi := Nat.le_of_add_right_le hbi'
  have hbj := Nat.le_of_add_right_le hbj'
  have hv : EvE Gen.prog s (.var 29) (.ptr qb 0) := EvE.var l29
  have hidxi := index_const_at s qb qblk 29 0 i 8 hv hmq hi (by omega)
  rw [Nat.zero_add] at hidxi
  have hidxj := index_const_at s qb qblk 29 0 j 8 hv hmq hj (by omega)
  rw [Nat.zero_add] at hidxj
  have hsub : EvE Gen.prog s
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ i)) 8))
        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ j)) 8)))
      (.f64 (F64.subBits (h i) (h j))) :=
    EvE.bin (EvE.load hidxi (hload i hbi')) (EvE.load hidxj (hload j hbj'))
      (evalBin_f64_sub_t _ _)
  exact set1_exs dst _ _ s hsub

/-- The n=4 fallback prefix: `pts = desc->points` and the six edge components
    `e02x..e13z` (locals 29-35). -/
theorem n4_edges_exs (s : State) (db qb : Nat) (dblk qblk : Block) (h : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295)
    (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk h) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
          (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 8))
              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 8))))
            (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 8))
                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 8))))
              (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 8))
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 8))))
                (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 8))
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 8))))
                  (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 8))))
                    (.set 35 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 8))))))))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) ∧
      s'.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) ∧
      s'.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) ∧
      s'.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) ∧
      s'.locals 34 = some (.f64 (F64.subBits (h 10) (h 4))) ∧
      s'.locals 35 = some (.f64 (F64.subBits (h 11) (h 5))) ∧
      (∀ t, t ≠ 29 → t ≠ 30 → t ≠ 31 → t ≠ 32 → t ≠ 33 → t ≠ 34 → t ≠ 35 →
        s'.locals t = s.locals t) := by
  obtain ⟨s1, h29, hm1, hr1, l29, kp1⟩ := n4_set29_pts_exs s db qb dblk l0 hmd hqb hd8 hcell
  have hmq1 : s1.mem qb = some qblk := by rw [hm1]; exact hmq
  have hload1 : PtsLoad s1.mem qb 8 qblk h := fun t ht => by rw [hm1]; exact hload t ht
  obtain ⟨s2, h30, hm2, hr2, l30, kp2⟩ := n4_edge1_exs 30 6 0 (by decide) (by decide) s1 qb
    qblk h l29 hmq1 (by omega) (by omega) hload1
  have hmq2 : s2.mem qb = some qblk := by rw [hm2]; exact hmq1
  have l29'' : s2.locals 29 = some (.ptr qb 0) := (kp2 29 (by omega)).trans l29
  have hload2 : PtsLoad s2.mem qb 8 qblk h := fun t ht => by rw [hm2]; exact hload1 t ht
  obtain ⟨s3, h31, hm3, hr3, l31, kp3⟩ := n4_edge1_exs 31 7 1 (by decide) (by decide) s2 qb
    qblk h l29'' hmq2 (by omega) (by omega) hload2
  have hmq3 : s3.mem qb = some qblk := by rw [hm3]; exact hmq2
  have l29''' : s3.locals 29 = some (.ptr qb 0) := (kp3 29 (by omega)).trans l29''
  have hload3 : PtsLoad s3.mem qb 8 qblk h := fun t ht => by rw [hm3]; exact hload2 t ht
  obtain ⟨s4, h32, hm4, hr4, l32, kp4⟩ := n4_edge1_exs 32 8 2 (by decide) (by decide) s3 qb
    qblk h l29''' hmq3 (by omega) (by omega) hload3
  have hmq4 : s4.mem qb = some qblk := by rw [hm4]; exact hmq3
  have l29'''' : s4.locals 29 = some (.ptr qb 0) := (kp4 29 (by omega)).trans l29'''
  have hload4 : PtsLoad s4.mem qb 8 qblk h := fun t ht => by rw [hm4]; exact hload3 t ht
  obtain ⟨s5, h33, hm5, hr5, l33, kp5⟩ := n4_edge1_exs 33 9 3 (by decide) (by decide) s4 qb
    qblk h l29'''' hmq4 (by omega) (by omega) hload4
  have hmq5 : s5.mem qb = some qblk := by rw [hm5]; exact hmq4
  have l29five : s5.locals 29 = some (.ptr qb 0) := (kp5 29 (by omega)).trans l29''''
  have hload5 : PtsLoad s5.mem qb 8 qblk h := fun t ht => by rw [hm5]; exact hload4 t ht
  obtain ⟨s6, h34, hm6, hr6, l34, kp6⟩ := n4_edge1_exs 34 10 4 (by decide) (by decide) s5 qb
    qblk h l29five hmq5 (by omega) (by omega) hload5
  have hmq6 : s6.mem qb = some qblk := by rw [hm6]; exact hmq5
  have l29six : s6.locals 29 = some (.ptr qb 0) := (kp6 29 (by omega)).trans l29five
  have hload6 : PtsLoad s6.mem qb 8 qblk h := fun t ht => by rw [hm6]; exact hload5 t ht
  obtain ⟨s7, h35, hm7, hr7, l35, kp7⟩ := n4_edge1_exs 35 11 5 (by decide) (by decide) s6 qb
    qblk h l29six hmq6 (by omega) (by omega) hload6
  have l30' : s7.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) :=
    (kp7 30 (by omega)).trans ((kp6 30 (by omega)).trans ((kp5 30 (by omega)).trans
      ((kp4 30 (by omega)).trans ((kp3 30 (by omega)).trans l30))))
  have l31' : s7.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) :=
    (kp7 31 (by omega)).trans ((kp6 31 (by omega)).trans ((kp5 31 (by omega)).trans
      ((kp4 31 (by omega)).trans l31)))
  have l32' : s7.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) :=
    (kp7 32 (by omega)).trans ((kp6 32 (by omega)).trans ((kp5 32 (by omega)).trans l32))
  have l33' : s7.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) :=
    (kp7 33 (by omega)).trans ((kp6 33 (by omega)).trans l33)
  have l34' : s7.locals 34 = some (.f64 (F64.subBits (h 10) (h 4))) :=
    (kp7 34 (by omega)).trans l34
  refine ⟨s7, ExS.seq (p := Gen.prog) h29 (ExS.seq (p := Gen.prog) h30
    (ExS.seq (p := Gen.prog) h31 (ExS.seq (p := Gen.prog) h32
      (ExS.seq (p := Gen.prog) h33 (ExS.seq (p := Gen.prog) h34 h35))))),
    ?_, ?_, l30', l31', l32', l33', l34', l35, ?_⟩
  · show s7.mem = s.mem
    rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · show s7.ro = s.ro
    exact hr7.trans (hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))))
  · intro t ht29 ht30 ht31 ht32 ht33 ht34 ht35
    rw [kp7 t ht35, kp6 t ht34, kp5 t ht33, kp4 t ht32, kp3 t ht31, kp2 t ht30, kp1 t ht29]

/-- The n=4 `s02` statement (local 36). -/
theorem n4_s02_exs (s : State) (ex ey ez : Nat)
    (l30 : s.locals 30 = some (.f64 ex)) (l31 : s.locals 31 = some (.f64 ey))
    (l32 : s.locals 32 = some (.f64 ez)) :
    ∃ s', ExS Gen.prog s
        (.set 36 (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
            (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
          (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 36 = some (.f64 (F64.addBits (F64.addBits (F64.mulBits ex ex)
        (F64.mulBits ey ey)) (F64.mulBits ez ez))) ∧
      (∀ t, t ≠ 36 → s'.locals t = s.locals t) := by
  have hx : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
      (.f64 (F64.mulBits ex ex)) :=
    EvE.bin (EvE.var l30) (EvE.var l30) (evalBin_f64_mul_t ex ex)
  have hy : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31))
      (.f64 (F64.mulBits ey ey)) :=
    EvE.bin (EvE.var l31) (EvE.var l31) (evalBin_f64_mul_t ey ey)
  have hz : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))
      (.f64 (F64.mulBits ez ez)) :=
    EvE.bin (EvE.var l32) (EvE.var l32) (evalBin_f64_mul_t ez ez)
  have hxy : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
      (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
      (.f64 (F64.addBits (F64.mulBits ex ex) (F64.mulBits ey ey))) :=
    EvE.bin hx hy (evalBin_f64_add_t _ _)
  have hsum : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
        (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
      (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32)))
      (.f64 (F64.addBits (F64.addBits (F64.mulBits ex ex) (F64.mulBits ey ey))
        (F64.mulBits ez ez))) :=
    EvE.bin hxy hz (evalBin_f64_add_t _ _)
  exact set1_exs 36 _ _ s hsum

/-- The n=4 `s13` statement (local 37). -/
theorem n4_s13_exs (s : State) (ex ey ez : Nat)
    (l33 : s.locals 33 = some (.f64 ex)) (l34 : s.locals 34 = some (.f64 ey))
    (l35 : s.locals 35 = some (.f64 ez)) :
    ∃ s', ExS Gen.prog s
        (.set 37 (.bin .add (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
            (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
          (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35)))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 37 = some (.f64 (F64.addBits (F64.addBits (F64.mulBits ex ex)
        (F64.mulBits ey ey)) (F64.mulBits ez ez))) ∧
      (∀ t, t ≠ 37 → s'.locals t = s.locals t) := by
  have hx : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
      (.f64 (F64.mulBits ex ex)) :=
    EvE.bin (EvE.var l33) (EvE.var l33) (evalBin_f64_mul_t ex ex)
  have hy : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34))
      (.f64 (F64.mulBits ey ey)) :=
    EvE.bin (EvE.var l34) (EvE.var l34) (evalBin_f64_mul_t ey ey)
  have hz : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))
      (.f64 (F64.mulBits ez ez)) :=
    EvE.bin (EvE.var l35) (EvE.var l35) (evalBin_f64_mul_t ez ez)
  have hxy : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
      (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
      (.f64 (F64.addBits (F64.mulBits ex ex) (F64.mulBits ey ey))) :=
    EvE.bin hx hy (evalBin_f64_add_t _ _)
  have hsum : EvE Gen.prog s (.bin .add (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
        (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
      (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35)))
      (.f64 (F64.addBits (F64.addBits (F64.mulBits ex ex) (F64.mulBits ey ey))
        (F64.mulBits ez ez))) :=
    EvE.bin hxy hz (evalBin_f64_add_t _ _)
  exact set1_exs 37 _ _ s hsum

/-- The n=4 fallback split statement: `split02 = s02 <= s13` (local 28). -/
theorem n4_split_le_exs (s : State) (s02 s13 : Nat)
    (l36 : s.locals 36 = some (.f64 s02)) (l37 : s.locals 37 = some (.f64 s13)) :
    ∃ s', ExS Gen.prog s (.set 28 (.bin .le none (.var 36) (.var 37))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (boolVal (quadLE s02 s13)) ∧
      (∀ t, t ≠ 28 → s'.locals t = s.locals t) := by
  have hle : EvE Gen.prog s (.bin .le none (.var 36) (.var 37))
      (boolVal (quadLE s02 s13)) :=
    EvE.bin (EvE.var l36) (EvE.var l37) (evalBin_f64_le_none s02 s13)
  exact set1_exs 28 _ _ s hle

/-- The trailing n=4 fallback statement: `if (!d02 && !d13) status = 1`. -/
theorem n4_status1_ite_exs (s : State) (d02 d13 : Bool) (v0 : Nat)
    (l26 : s.locals 26 = some (boolVal d02)) (l27 : s.locals 27 = some (boolVal d13))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ v0)) :
    ∃ s', ExS Gen.prog s
        (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26)) (.un .lnot ⟨32, true⟩ (.var 27)))
          (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .skip) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if (!d02 && !d13) then 1 else v0)) ∧
      (∀ t, t ≠ 12 → s'.locals t = s.locals t) := by
  have hv26 : EvE Gen.prog s (.var 26) (boolVal d02) := EvE.var l26
  have hv27 : EvE Gen.prog s (.var 27) (boolVal d13) := EvE.var l27
  have hguard := land_bool_eval s (!d02) (!d13) _ _
    (lnot_bool_eval s d02 (.var 26) hv26) (lnot_bool_eval s d13 (.var 27) hv27)
  by_cases hb : (!d02 && !d13) = true
  · rw [hb] at hguard
    refine ⟨{ s with locals := s.locals.upd 12 (.int ⟨32, false⟩ 1) },
      ExS.ite (p := Gen.prog) hguard (truthy_boolVal true)
      (ExS.set (p := Gen.prog) (EvE.cast (EvE.const _) (evalCast_i32_to_u32 1 (by decide)))),
      rfl, rfl, ?_, ?_⟩
    · show ({ s with locals := s.locals.upd 12 (.int ⟨32, false⟩ 1) }).locals 12 = _
      simp [Locals.upd, hb]
    · intro t ht
      show ({ s with locals := s.locals.upd 12 (.int ⟨32, false⟩ 1) }).locals t = s.locals t
      simp [Locals.upd, ht]
  · have hb' : (!d02 && !d13) = false := by simpa using hb
    rw [hb'] at hguard
    refine ⟨s, ExS.ite (p := Gen.prog) hguard (truthy_boolVal false)
      (ExS.skip (p := Gen.prog)), rfl, rfl, ?_, fun t ht => rfl⟩
    · show s.locals 12 = some (.int ⟨32, false⟩ (if (!d02 && !d13) then 1 else v0))
      rw [hb']
      exact l12

/-- The n=4 fallback edge-length sums, from the points description `h`. -/
def quadS02 (h : Nat → Nat) : Nat :=
  F64.addBits (F64.addBits
    (F64.mulBits (F64.subBits (h 6) (h 0)) (F64.subBits (h 6) (h 0)))
    (F64.mulBits (F64.subBits (h 7) (h 1)) (F64.subBits (h 7) (h 1))))
    (F64.mulBits (F64.subBits (h 8) (h 2)) (F64.subBits (h 8) (h 2)))

def quadS13 (h : Nat → Nat) : Nat :=
  F64.addBits (F64.addBits
    (F64.mulBits (F64.subBits (h 9) (h 3)) (F64.subBits (h 9) (h 3)))
    (F64.mulBits (F64.subBits (h 10) (h 4)) (F64.subBits (h 10) (h 4))))
    (F64.mulBits (F64.subBits (h 11) (h 5)) (F64.subBits (h 11) (h 5)))

/-- The fallback split decision: `quadS02 h <= quadS13 h`. -/
def quadSplit (h : Nat → Nat) : Bool := quadLE (quadS02 h) (quadS13 h)

/-- The fallback else-body of the n=4 split selection (entered when neither
    diagonal alone is selected): compute edge components, `s02`/`s13`,
    `split02 = s02 <= s13`, and `if (!d02 && !d13) status = 1`. -/
theorem n4_fallback_exs (s : State) (db qb : Nat) (dblk qblk : Block) (h : Nat → Nat)
    (d02 d13 : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ 0))
    (l26 : s.locals 26 = some (boolVal d02))
    (l27 : s.locals 27 = some (boolVal d13))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk h) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
          (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 8))
              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 8))))
            (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 8))
                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 8))))
              (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 8))
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 8))))
                (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 8))
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 8))))
                  (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 8))))
                    (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 8))
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 8))))
                      (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                          (.bin .add (some ⟨64, false⟩)
                            (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                            (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                          (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                        (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                            (.bin .add (some ⟨64, false⟩)
                              (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                              (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                            (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                          (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                            (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                (.un .lnot ⟨32, true⟩ (.var 27)))
                              (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                              .skip)))))))))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (boolVal (quadSplit h)) ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if (!d02 && !d13) then 1 else 0)) ∧
      (∀ t, t ≠ 12 → t ≠ 28 → t ≠ 29 → t ≠ 30 → t ≠ 31 → t ≠ 32 → t ≠ 33 → t ≠ 34 →
        t ≠ 35 → t ≠ 36 → t ≠ 37 → s'.locals t = s.locals t) := by
  obtain ⟨s1, h29, hm1, hr1, l29, kp1⟩ := n4_set29_pts_exs s db qb dblk l0 hmd hqb hd8 hcell
  have hmq1 : s1.mem qb = some qblk := by rw [hm1]; exact hmq
  have hload1 : PtsLoad s1.mem qb 8 qblk h := fun t ht => by rw [hm1]; exact hload t ht
  have l12_1 : s1.locals 12 = some (.int ⟨32, false⟩ 0) := (kp1 12 (by omega)).trans l12
  have l26_1 : s1.locals 26 = some (boolVal d02) := (kp1 26 (by omega)).trans l26
  have l27_1 : s1.locals 27 = some (boolVal d13) := (kp1 27 (by omega)).trans l27
  obtain ⟨s2, h30, hm2, hr2, l30, kp2⟩ := n4_edge1_exs 30 6 0 (by decide) (by decide) s1 qb
    qblk h l29 hmq1 (by omega) (by omega) hload1
  have hmq2 : s2.mem qb = some qblk := by rw [hm2]; exact hmq1
  have l29_2 : s2.locals 29 = some (.ptr qb 0) := (kp2 29 (by omega)).trans l29
  have hload2 : PtsLoad s2.mem qb 8 qblk h := fun t ht => by rw [hm2]; exact hload1 t ht
  have l12_2 : s2.locals 12 = some (.int ⟨32, false⟩ 0) := (kp2 12 (by omega)).trans l12_1
  have l26_2 : s2.locals 26 = some (boolVal d02) := (kp2 26 (by omega)).trans l26_1
  have l27_2 : s2.locals 27 = some (boolVal d13) := (kp2 27 (by omega)).trans l27_1
  obtain ⟨s3, h31, hm3, hr3, l31, kp3⟩ := n4_edge1_exs 31 7 1 (by decide) (by decide) s2 qb
    qblk h l29_2 hmq2 (by omega) (by omega) hload2
  have hmq3 : s3.mem qb = some qblk := by rw [hm3]; exact hmq2
  have l29_3 : s3.locals 29 = some (.ptr qb 0) := (kp3 29 (by omega)).trans l29_2
  have hload3 : PtsLoad s3.mem qb 8 qblk h := fun t ht => by rw [hm3]; exact hload2 t ht
  have l12_3 : s3.locals 12 = some (.int ⟨32, false⟩ 0) := (kp3 12 (by omega)).trans l12_2
  have l26_3 : s3.locals 26 = some (boolVal d02) := (kp3 26 (by omega)).trans l26_2
  have l27_3 : s3.locals 27 = some (boolVal d13) := (kp3 27 (by omega)).trans l27_2
  have l30_3 : s3.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp3 30 (by omega)).trans l30
  obtain ⟨s4, h32, hm4, hr4, l32, kp4⟩ := n4_edge1_exs 32 8 2 (by decide) (by decide) s3 qb
    qblk h l29_3 hmq3 (by omega) (by omega) hload3
  have hmq4 : s4.mem qb = some qblk := by rw [hm4]; exact hmq3
  have l29_4 : s4.locals 29 = some (.ptr qb 0) := (kp4 29 (by omega)).trans l29_3
  have hload4 : PtsLoad s4.mem qb 8 qblk h := fun t ht => by rw [hm4]; exact hload3 t ht
  have l12_4 : s4.locals 12 = some (.int ⟨32, false⟩ 0) := (kp4 12 (by omega)).trans l12_3
  have l26_4 : s4.locals 26 = some (boolVal d02) := (kp4 26 (by omega)).trans l26_3
  have l27_4 : s4.locals 27 = some (boolVal d13) := (kp4 27 (by omega)).trans l27_3
  have l30_4 : s4.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp4 30 (by omega)).trans l30_3
  have l31_4 : s4.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp4 31 (by omega)).trans l31
  obtain ⟨s5, h33, hm5, hr5, l33, kp5⟩ := n4_edge1_exs 33 9 3 (by decide) (by decide) s4 qb
    qblk h l29_4 hmq4 (by omega) (by omega) hload4
  have hmq5 : s5.mem qb = some qblk := by rw [hm5]; exact hmq4
  have l29_5 : s5.locals 29 = some (.ptr qb 0) := (kp5 29 (by omega)).trans l29_4
  have hload5 : PtsLoad s5.mem qb 8 qblk h := fun t ht => by rw [hm5]; exact hload4 t ht
  have l12_5 : s5.locals 12 = some (.int ⟨32, false⟩ 0) := (kp5 12 (by omega)).trans l12_4
  have l26_5 : s5.locals 26 = some (boolVal d02) := (kp5 26 (by omega)).trans l26_4
  have l27_5 : s5.locals 27 = some (boolVal d13) := (kp5 27 (by omega)).trans l27_4
  have l30_5 : s5.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp5 30 (by omega)).trans l30_4
  have l31_5 : s5.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp5 31 (by omega)).trans l31_4
  have l32_5 : s5.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) := (kp5 32 (by omega)).trans l32
  obtain ⟨s6, h34, hm6, hr6, l34, kp6⟩ := n4_edge1_exs 34 10 4 (by decide) (by decide) s5 qb
    qblk h l29_5 hmq5 (by omega) (by omega) hload5
  have hmq6 : s6.mem qb = some qblk := by rw [hm6]; exact hmq5
  have l29_6 : s6.locals 29 = some (.ptr qb 0) := (kp6 29 (by omega)).trans l29_5
  have hload6 : PtsLoad s6.mem qb 8 qblk h := fun t ht => by rw [hm6]; exact hload5 t ht
  have l12_6 : s6.locals 12 = some (.int ⟨32, false⟩ 0) := (kp6 12 (by omega)).trans l12_5
  have l26_6 : s6.locals 26 = some (boolVal d02) := (kp6 26 (by omega)).trans l26_5
  have l27_6 : s6.locals 27 = some (boolVal d13) := (kp6 27 (by omega)).trans l27_5
  have l30_6 : s6.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp6 30 (by omega)).trans l30_5
  have l31_6 : s6.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp6 31 (by omega)).trans l31_5
  have l32_6 : s6.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) := (kp6 32 (by omega)).trans l32_5
  have l33_6 : s6.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) := (kp6 33 (by omega)).trans l33
  obtain ⟨s7, h35, hm7, hr7, l35, kp7⟩ := n4_edge1_exs 35 11 5 (by decide) (by decide) s6 qb
    qblk h l29_6 hmq6 (by omega) (by omega) hload6
  have l12_7 : s7.locals 12 = some (.int ⟨32, false⟩ 0) := (kp7 12 (by omega)).trans l12_6
  have l26_7 : s7.locals 26 = some (boolVal d02) := (kp7 26 (by omega)).trans l26_6
  have l27_7 : s7.locals 27 = some (boolVal d13) := (kp7 27 (by omega)).trans l27_6
  have l30_7 : s7.locals 30 = some (.f64 (F64.subBits (h 6) (h 0))) := (kp7 30 (by omega)).trans l30_6
  have l31_7 : s7.locals 31 = some (.f64 (F64.subBits (h 7) (h 1))) := (kp7 31 (by omega)).trans l31_6
  have l32_7 : s7.locals 32 = some (.f64 (F64.subBits (h 8) (h 2))) := (kp7 32 (by omega)).trans l32_6
  have l33_7 : s7.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) := (kp7 33 (by omega)).trans l33_6
  have l34_7 : s7.locals 34 = some (.f64 (F64.subBits (h 10) (h 4))) := (kp7 34 (by omega)).trans l34
  obtain ⟨s8, h36, hm8, hr8, l36, kp8⟩ := n4_s02_exs s7 _ _ _ l30_7 l31_7 l32_7
  have l12_8 : s8.locals 12 = some (.int ⟨32, false⟩ 0) := (kp8 12 (by omega)).trans l12_7
  have l26_8 : s8.locals 26 = some (boolVal d02) := (kp8 26 (by omega)).trans l26_7
  have l27_8 : s8.locals 27 = some (boolVal d13) := (kp8 27 (by omega)).trans l27_7
  have l33_8 : s8.locals 33 = some (.f64 (F64.subBits (h 9) (h 3))) := (kp8 33 (by omega)).trans l33_7
  have l34_8 : s8.locals 34 = some (.f64 (F64.subBits (h 10) (h 4))) := (kp8 34 (by omega)).trans l34_7
  have l35_8 : s8.locals 35 = some (.f64 (F64.subBits (h 11) (h 5))) := (kp8 35 (by omega)).trans l35
  obtain ⟨s9, h37, hm9, hr9, l37, kp9⟩ := n4_s13_exs s8 _ _ _ l33_8 l34_8 l35_8
  have l12_9 : s9.locals 12 = some (.int ⟨32, false⟩ 0) := (kp9 12 (by omega)).trans l12_8
  have l26_9 : s9.locals 26 = some (boolVal d02) := (kp9 26 (by omega)).trans l26_8
  have l27_9 : s9.locals 27 = some (boolVal d13) := (kp9 27 (by omega)).trans l27_8
  have l36_9 : s9.locals 36 = some (.f64 (quadS02 h)) := (kp9 36 (by omega)).trans l36
  obtain ⟨s10, h28, hm10, hr10, l28, kp10⟩ := n4_split_le_exs s9 _ _ l36_9 l37
  have l12_10 : s10.locals 12 = some (.int ⟨32, false⟩ 0) := (kp10 12 (by omega)).trans l12_9
  have l26_10 : s10.locals 26 = some (boolVal d02) := (kp10 26 (by omega)).trans l26_9
  have l27_10 : s10.locals 27 = some (boolVal d13) := (kp10 27 (by omega)).trans l27_9
  obtain ⟨s11, hst, hm11, hr11, l12f, kp11⟩ := n4_status1_ite_exs s10 d02 d13 0 l26_10 l27_10 l12_10
  have l28_11 : s11.locals 28 = some (boolVal (quadSplit h)) := (kp11 28 (by omega)).trans l28
  have hseq : ExS Gen.prog s
      (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
        (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 8))
            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 8))))
          (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 8))
              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 8))))
            (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 8))
                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 8))))
              (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 8))
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 8))))
                (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 8))
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 8))))
                  (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 8))))
                    (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                        (.bin .add (some ⟨64, false⟩)
                          (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                          (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                        (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                      (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                          (.bin .add (some ⟨64, false⟩)
                            (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                            (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                          (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                        (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                          (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                              (.un .lnot ⟨32, true⟩ (.var 27)))
                            (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                            .skip)))))))))))
      .normal s11 :=
    ExS.seq (p := Gen.prog) h29 <| ExS.seq (p := Gen.prog) h30 <|
      ExS.seq (p := Gen.prog) h31 <| ExS.seq (p := Gen.prog) h32 <|
        ExS.seq (p := Gen.prog) h33 <| ExS.seq (p := Gen.prog) h34 <|
          ExS.seq (p := Gen.prog) h35 <| ExS.seq (p := Gen.prog) h36 <|
            ExS.seq (p := Gen.prog) h37 <| ExS.seq (p := Gen.prog) h28 hst
  refine ⟨s11, hseq, ?_, ?_, l28_11, l12f, ?_⟩
  · show s11.mem = s.mem
    rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  · show s11.ro = s.ro
    exact hr11.trans (hr10.trans (hr9.trans (hr8.trans (hr7.trans (hr6.trans
      (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1)))))))))
  · intro t ht12 ht28 ht29 ht30 ht31 ht32 ht33 ht34 ht35 ht36 ht37
    rw [kp11 t ht12, kp10 t ht28, kp9 t ht37, kp8 t ht36,
      kp7 t ht35, kp6 t ht34, kp5 t ht33,
      kp4 t ht32, kp3 t ht31, kp2 t ht30, kp1 t ht29]

/-- Direct split assignment: `split02 = 1` (local 28). -/
theorem n4_set28_one_exs (s : State) :
    ∃ s', ExS Gen.prog s (.set 28 (.const (.int ⟨32, true⟩ 1))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (.int ⟨32, true⟩ 1) ∧
      (∀ t, t ≠ 28 → s'.locals t = s.locals t) :=
  set1_exs 28 _ _ s (EvE.const _)

/-- Direct split assignment: `split02 = 0` (local 28). -/
theorem n4_set28_zero_exs (s : State) :
    ∃ s', ExS Gen.prog s (.set 28 (.const (.int ⟨32, true⟩ 0))) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (.int ⟨32, true⟩ 0) ∧
      (∀ t, t ≠ 28 → s'.locals t = s.locals t) :=
  set1_exs 28 _ _ s (EvE.const _)

/-- The n=4 split-selection ite chain:
    `if (d02 && !d13) split02=1 else if (d13 && !d02) split02=0 else <fallback>`.
    Assumes local 12 = 0, 26 = d02, 27 = d13 and the memory/layout needed for the
    fallback path. -/
theorem n4_split_select_exs (s : State) (db qb : Nat) (dblk qblk : Block) (h : Nat → Nat)
    (d02 d13 : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l12 : s.locals 12 = some (.int ⟨32, false⟩ 0))
    (l26 : s.locals 26 = some (boolVal d02))
    (l27 : s.locals 27 = some (boolVal d13))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk h) :
    ∃ s', ExS Gen.prog s
        (.ite (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
          (.set 28 (.const (.int ⟨32, true⟩ 1)))
          (.ite (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
            (.set 28 (.const (.int ⟨32, true⟩ 0)))
            (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
              (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 8))
                  (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 8))))
                (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 8))
                    (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 8))))
                  (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 8))))
                    (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 8))
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 8))))
                      (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 8))
                          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 8))))
                        (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 8))
                            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 8))))
                          (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                              (.bin .add (some ⟨64, false⟩)
                                (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                                (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                              (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                            (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                                (.bin .add (some ⟨64, false⟩)
                                  (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                                  (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                                (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                              (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                                (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                    (.un .lnot ⟨32, true⟩ (.var 27)))
                                  (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                                  .skip)))))))))))))
        .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 28 = some (boolVal (if d02 && !d13 then true else if d13 && !d02 then false else quadSplit h)) ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if !d02 && !d13 then 1 else 0)) ∧
      (∀ t, t ≠ 12 → t ≠ 28 → t ≠ 29 → t ≠ 30 → t ≠ 31 → t ≠ 32 → t ≠ 33 → t ≠ 34 →
        t ≠ 35 → t ≠ 36 → t ≠ 37 → s'.locals t = s.locals t) := by
  have hv26 : EvE Gen.prog s (.var 26) (boolVal d02) := EvE.var l26
  have hv27 : EvE Gen.prog s (.var 27) (boolVal d13) := EvE.var l27
  have hcond1 : EvE Gen.prog s (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
      (boolVal (d02 && !d13)) :=
    land_bool_eval s d02 (!d13) (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)) hv26
      (lnot_bool_eval s d13 (.var 27) hv27)
  have hcond2 : EvE Gen.prog s (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
      (boolVal (d13 && !d02)) :=
    land_bool_eval s d13 (!d02) (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)) hv27
      (lnot_bool_eval s d02 (.var 26) hv26)
  by_cases h1 : (d02 && !d13) = true
  · rw [h1] at hcond1
    obtain ⟨s1, hs1, hm1, hr1, l28, kp1⟩ := n4_set28_one_exs s
    refine ⟨s1, ExS.ite (p := Gen.prog) hcond1 (truthy_boolVal true) hs1, hm1, hr1, ?_, ?_, ?_⟩
    · simp [h1, l28, boolVal, IntTy.i32]
    · have hne : (!d02 && !d13) = false := by cases d02 <;> cases d13 <;> simp_all
      simp [hne, (kp1 12 (by omega)).trans l12]
    · intro t ht12 ht28 _ _ _ _ _ _ _ _ _
      exact kp1 t ht28
  · have h1f : (d02 && !d13) = false := by cases d02 <;> cases d13 <;> simp_all
    rw [h1f] at hcond1
    by_cases h2 : (d13 && !d02) = true
    · rw [h2] at hcond2
      obtain ⟨s1, hs1, hm1, hr1, l28, kp1⟩ := n4_set28_zero_exs s
      refine ⟨s1, ExS.ite (p := Gen.prog) hcond1 (truthy_boolVal false)
        (ExS.ite (p := Gen.prog) hcond2 (truthy_boolVal true) hs1), hm1, hr1, ?_, ?_, ?_⟩
      · simp [h1f, h2, l28, boolVal, IntTy.i32]
      · have hne : (!d02 && !d13) = false := by cases d02 <;> cases d13 <;> simp_all
        simp [hne, (kp1 12 (by omega)).trans l12]
      · intro t ht12 ht28 _ _ _ _ _ _ _ _ _
        exact kp1 t ht28
    · have h2f : (d13 && !d02) = false := by cases d02 <;> cases d13 <;> simp_all
      rw [h2f] at hcond2
      obtain ⟨s1, hs1, hm1, hr1, l28, l12f, kp1⟩ :=
        n4_fallback_exs s db qb dblk qblk h d02 d13 l0 l12 l26 l27 hmd hqb hd8 hcell hmq hb12 hload
      refine ⟨s1, ExS.ite (p := Gen.prog) hcond1 (truthy_boolVal false)
        (ExS.ite (p := Gen.prog) hcond2 (truthy_boolVal false) hs1), hm1, hr1, ?_, ?_, ?_⟩
      · simp [h1f, h2f, l28]
      · exact l12f
      · exact kp1

/-- The n=4 scale statement: `scale = tobj_tess_scale2d(w->p2d, n)` into
    local 16. Thin wrapper over `scale_call_exs` with dst=16. -/
theorem n4_set16_scale_exs (s : State) (wb pb po : Nat) (tail pblk : Block)
    (g : Nat → Nat × Nat) (n : Nat) (hn : n < 2147483648)
    (l9 : s.locals 9 = some (.ptr wb 0)) (l2 : s.locals 2 = some (.int ⟨32, false⟩ n))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlen : po + 16 * n ≤ pblk.length)
    (hloadx : ∀ i, i < n → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < n → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call (some 16) Gen.fid_tobj_tess_scale2d
          [(.load .ptr (.field (.var 9) 0)), (.var 2)]) .normal s' ∧
      s'.mem = s.mem ∧ s'.ro = s.ro ∧
      s'.locals 16 = some (.f64 (scaleFold g 0 n)) ∧
      (∀ t, t ≠ 16 → s'.locals t = s.locals t) :=
  scale_call_exs 16 s wb pb po tail pblk g n hn l9 l2 hm hmpb hb ho hlen hloadx hloady hbits
    hx hy hro

/-- Two n=4 emit calls: `(0,1,2),(0,2,3)` (split02 true) or `(0,1,3),(1,2,3)`
    (split02 false), dispatched by local 28. -/
theorem n4_emit_pair_exs (s : State) (ob : Nat) (oblk : Block) (k : Nat) (b28 : Bool)
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l28 : s.locals 28 = some (boolVal b28))
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 2) < 4294967296) (hlen : 12 * (k + 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.ite (.var 28)
          (.seq (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
            (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))]))
          (.seq (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])
            (.call none Gen.fid_tobj_tess_emit
              [(.var 6), (.const (.ptr 1013 0)),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
               (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])))
        .normal s' ∧
      s'.mem 1013 = some (encodeLE 4 (k + 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1013 → s'.mem b = s.mem b) ∧
      (∀ t, s'.locals t = s.locals t) ∧ s'.ro = s.ro ∧
      ∃ out, s'.mem ob = some out ∧
        OutCells out (12 * k) (if b28 then [(0, 1, 2), (0, 2, 3)] else [(0, 1, 3), (1, 2, 3)]) := by
  have hv28 : EvE Gen.prog s (.var 28) (boolVal b28) := EvE.var l28
  cases b28 with
  | false =>
    obtain ⟨s1, he1, hm1, kl1, hr1⟩ := emit_call_abc_exs s ob oblk k 0 1 3
      l6 hne hob hkb (by omega) (by omega) (by decide) (by decide) (by decide) hro
    let oblk1 := splice (splice (splice oblk (12 * k) (encodeLE 4 0))
        (12 * k + 4) (encodeLE 4 1)) (12 * k + 8) (encodeLE 4 3)
    have hob1 : s1.mem ob = some oblk1 := by
      rw [hm1, Mem.upd_ne _ _ (by exact hne), Mem.upd_same]
    have hkb1 : s1.mem 1013 = some (encodeLE 4 (k + 1)) := by
      rw [hm1, Mem.upd_same]
    have hoblk1_len : oblk1.length = oblk.length := by
      have h1 : 12 * k + 4 ≤ oblk.length := by omega
      have len0 : (splice oblk (12 * k) (encodeLE 4 0)).length = oblk.length :=
        splice_length _ _ _ (by simp [encodeLE_length]; exact h1)
      have h2 : 12 * k + 4 + 4 ≤ (splice oblk (12 * k) (encodeLE 4 0)).length := by
        rw [len0]; omega
      have len01 : (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4)
          (encodeLE 4 1)).length = oblk.length := by
        rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h2), len0]
      have h3 : 12 * k + 8 + 4 ≤
          (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4) (encodeLE 4 1)).length := by
        rw [len01]; omega
      simp only [oblk1]
      rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h3), len01]
    have hlen1' : 12 * (k + 1 + 1) ≤ oblk1.length := by rw [hoblk1_len]; omega
    have hro1 : s1.ro = false := hr1.trans hro
    obtain ⟨s2, he2, hm2, kl2, hr2⟩ := emit_call_abc_exs s1 ob oblk1 (k + 1) 1 2 3
      ((kl1 6).trans l6) hne hob1 hkb1 (by omega) hlen1' (by decide) (by decide) (by decide) hro1
    refine ⟨s2, ExS.ite (p := Gen.prog) hv28 (truthy_boolVal false)
      (ExS.seq (p := Gen.prog) he1 he2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm2, Mem.upd_same]
    · intro b hb1 hb2
      rw [hm2, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1, hm1, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1]
    · intro t; exact (kl2 t).trans (kl1 t)
    · exact hr2.trans hr1
    · have e1 := OutCells_append oblk (12 * k) [] (0, 1, 3) (fun i hi => by simp at hi) (by simp; omega)
      have e1' : OutCells oblk1 (12 * k) [(0, 1, 3)] := by simpa using e1
      have e2 := OutCells_append oblk1 (12 * k) [(0, 1, 3)] (1, 2, 3) e1' (by simp; rw [hoblk1_len]; omega)
      have q : 12 * k + 12 * [(0, 1, 3)].length = 12 * (k + 1) := by simp; omega
      rw [q] at e2
      refine ⟨_, by rw [hm2, Mem.upd_ne _ _ hne, Mem.upd_same], ?_⟩
      simpa using e2
  | true =>
    obtain ⟨s1, he1, hm1, kl1, hr1⟩ := emit_call_abc_exs s ob oblk k 0 1 2
      l6 hne hob hkb (by omega) (by omega) (by decide) (by decide) (by decide) hro
    let oblk1 := splice (splice (splice oblk (12 * k) (encodeLE 4 0))
        (12 * k + 4) (encodeLE 4 1)) (12 * k + 8) (encodeLE 4 2)
    have hob1 : s1.mem ob = some oblk1 := by
      rw [hm1, Mem.upd_ne _ _ (by exact hne), Mem.upd_same]
    have hkb1 : s1.mem 1013 = some (encodeLE 4 (k + 1)) := by
      rw [hm1, Mem.upd_same]
    have hoblk1_len : oblk1.length = oblk.length := by
      have h1 : 12 * k + 4 ≤ oblk.length := by omega
      have len0 : (splice oblk (12 * k) (encodeLE 4 0)).length = oblk.length :=
        splice_length _ _ _ (by simp [encodeLE_length]; exact h1)
      have h2 : 12 * k + 4 + 4 ≤ (splice oblk (12 * k) (encodeLE 4 0)).length := by
        rw [len0]; omega
      have len01 : (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4)
          (encodeLE 4 1)).length = oblk.length := by
        rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h2), len0]
      have h3 : 12 * k + 8 + 4 ≤
          (splice (splice oblk (12 * k) (encodeLE 4 0)) (12 * k + 4) (encodeLE 4 1)).length := by
        rw [len01]; omega
      simp only [oblk1]
      rw [splice_length _ _ _ (by simp [encodeLE_length]; exact h3), len01]
    have hlen1' : 12 * (k + 1 + 1) ≤ oblk1.length := by rw [hoblk1_len]; omega
    have hro1 : s1.ro = false := hr1.trans hro
    obtain ⟨s2, he2, hm2, kl2, hr2⟩ := emit_call_abc_exs s1 ob oblk1 (k + 1) 0 2 3
      ((kl1 6).trans l6) hne hob1 hkb1 (by omega) hlen1' (by decide) (by decide) (by decide) hro1
    refine ⟨s2, ExS.ite (p := Gen.prog) hv28 (truthy_boolVal true)
      (ExS.seq (p := Gen.prog) he1 he2), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm2, Mem.upd_same]
    · intro b hb1 hb2
      rw [hm2, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1, hm1, Mem.upd_ne _ _ hb2, Mem.upd_ne _ _ hb1]
    · intro t; exact (kl2 t).trans (kl1 t)
    · exact hr2.trans hr1
    · have e1 := OutCells_append oblk (12 * k) [] (0, 1, 2) (fun i hi => by simp at hi) (by simp; omega)
      have e1' : OutCells oblk1 (12 * k) [(0, 1, 2)] := by simpa using e1
      have e2 := OutCells_append oblk1 (12 * k) [(0, 1, 2)] (0, 2, 3) e1' (by simp; rw [hoblk1_len]; omega)
      have q : 12 * k + 12 * [(0, 1, 2)].length = 12 * (k + 1) := by simp; omega
      rw [q] at e2
      refine ⟨_, by rw [hm2, Mem.upd_ne _ _ hne, Mem.upd_same], ?_⟩
      simpa using e2


/-- n=4 rear block: `status=0`, split selection, emit pair.
    Assumes `d02_d13` (locals 26/27) already computed. -/
theorem tv4_choice (b : Bool) :
    TessValid 4 (if b then [(0, 1, 2), (0, 2, 3)] else [(0, 1, 3), (1, 2, 3)]) := by
  cases b <;> exact ⟨rfl, by decide⟩

theorem n4_rear_exs (s : State) (db qb ob : Nat)
    (dblk qblk oblk : Block) (gpts : Nat → Nat) (k : Nat)
    (d02 d13 : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l26 : s.locals 26 = some (boolVal d02))
    (l27 : s.locals 27 = some (boolVal d13))
    (hmd : s.mem db = some dblk)
    (hqb : qb < 4294967295) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hmq : s.mem qb = some qblk)
    (hb12 : 11 * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk gpts)
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 2) < 4294967296) (hlen : 12 * (k + 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.ite (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
              (.set 28 (.const (.int ⟨32, true⟩ 1)))
              (.ite (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
                (.set 28 (.const (.int ⟨32, true⟩ 0)))
                (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
                  (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 8))))
                    (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 8))
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 8))))
                      (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 8))
                          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 8))))
                        (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 8))
                            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 8))))
                          (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 8))
                              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 8))))
                            (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 8))
                                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 8))))
                              (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                                  (.bin .add (some ⟨64, false⟩)
                                    (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                                    (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                                  (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                                (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                                    (.bin .add (some ⟨64, false⟩)
                                      (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                                      (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                                    (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                                  (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                                    (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                        (.un .lnot ⟨32, true⟩ (.var 27)))
                                      (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                                      .skip)))))))))))))
            (.ite (.var 28)
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))]))
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])))))
        .normal s' ∧
      s'.locals 12 = some (.int ⟨32, false⟩ (if !d02 && !d13 then 1 else 0)) ∧
      s'.locals 26 = some (boolVal d02) ∧
      s'.locals 27 = some (boolVal d13) ∧
      s'.locals 28 = some (boolVal (if d02 && !d13 then true else if d13 && !d02 then false else quadSplit gpts)) ∧
      s'.mem 1013 = some (encodeLE 4 (k + 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1013 → s'.mem b = s.mem b) ∧
      s'.ro = s.ro ∧ ∃ ts out, s'.mem ob = some out ∧ OutCells out (12 * k) ts ∧ TessValid 4 ts := by
  obtain ⟨s1, hs0, hm0, hr0, l12_1, kp0⟩ := n4_status0_exs s
  have l0_1 : s1.locals 0 = some (.ptr db 0) := (kp0 0 (by omega)).trans l0
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := (kp0 6 (by omega)).trans l6
  have l26_1 : s1.locals 26 = some (boolVal d02) := (kp0 26 (by omega)).trans l26
  have l27_1 : s1.locals 27 = some (boolVal d13) := (kp0 27 (by omega)).trans l27
  have hmd1 : s1.mem db = some dblk := by rw [hm0]; exact hmd
  have hmq1 : s1.mem qb = some qblk := by rw [hm0]; exact hmq
  have hob1 : s1.mem ob = some oblk := by rw [hm0]; exact hob
  have hkb1 : s1.mem 1013 = some (encodeLE 4 k) := by rw [hm0]; exact hkb
  have hload1 : PtsLoad s1.mem qb 8 qblk gpts := fun t ht => by rw [hm0]; exact hload t ht
  obtain ⟨s2, hss, hm2, hr2, l28_2, l12_2, kp2⟩ :=
    n4_split_select_exs s1 db qb dblk qblk gpts d02 d13 l0_1 l12_1 l26_1 l27_1 hmd1 hqb hd8 hcell hmq1 hb12 hload1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) :=
    (kp2 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans l6_1
  have l26_2 : s2.locals 26 = some (boolVal d02) :=
    (kp2 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans l26_1
  have l27_2 : s2.locals 27 = some (boolVal d13) :=
    (kp2 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)).trans l27_1
  have hob2 : s2.mem ob = some oblk := by rw [hm2]; exact hob1
  have hkb2 : s2.mem 1013 = some (encodeLE 4 k) := by rw [hm2]; exact hkb1
  have hro2 : s2.ro = s.ro := hr2.trans hr0
  have hro2b : s2.ro = false := hro2.trans hro
  obtain ⟨s3, hep, h1013, hmem3, kl3, hr3, out3, hout3, hcells3⟩ := n4_emit_pair_exs s2 ob oblk k
    (if d02 && !d13 then true else if d13 && !d02 then false else quadSplit gpts)
    l6_2 l28_2 hne hob2 hkb2 hk hlen hro2b
  refine ⟨s3, ExS.seq (p := Gen.prog) hs0 (ExS.seq (p := Gen.prog) hss hep), ?_, ?_, ?_, ?_, h1013,
    (fun b hb1 hb2 => by rw [hmem3 b hb1 hb2, hm2, hm0]), hr3.trans hro2, _, out3, hout3, hcells3, ?_⟩
  · rw [kl3 12]; exact l12_2
  · rw [kl3 26]; exact l26_2
  · rw [kl3 27]; exact l27_2
  · rw [kl3 28]; exact l28_2
  · exact tv4_choice _



/-- Shorthand: the n=4 quad epsilon `(scale*scale)*TOBJ_TESS_REL` (local 17). -/
def n4Eps (g : Nat → Nat × Nat) : Nat :=
  F64.mulBits (F64.mulBits (scaleFold g 0 4) (scaleFold g 0 4)) relBits

/-- The rear half of the n=4 then-branch (`set 12`; split selection; emit pair),
    exactly as generated in `Gen.tobj_tess_polygon_core_d`. -/
def n4RearStmt : Stmt :=
  (.seq (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.ite (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
              (.set 28 (.const (.int ⟨32, true⟩ 1)))
              (.ite (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
                (.set 28 (.const (.int ⟨32, true⟩ 0)))
                (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
                  (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 8))
                      (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 8))))
                    (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 8))
                        (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 8))))
                      (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 8))
                          (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 8))))
                        (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 8))
                            (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 8))))
                          (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 8))
                              (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 8))))
                            (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 8))
                                (.load .f64 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 8))))
                              (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                                  (.bin .add (some ⟨64, false⟩)
                                    (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                                    (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                                  (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                                (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                                    (.bin .add (some ⟨64, false⟩)
                                      (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                                      (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                                    (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                                  (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                                    (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                        (.un .lnot ⟨32, true⟩ (.var 27)))
                                      (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                                      .skip)))))))))))))
            (.ite (.var 28)
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))]))
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])))))

/-- The same rear half at single precision: the projected-point reads are
    4-byte `.f32` and the accumulation runs in binary32. -/
def n4RearStmtF : Stmt :=
  (.seq (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.seq (.ite (.land (.var 26) (.un .lnot ⟨32, true⟩ (.var 27)))
              (.set 28 (.const (.int ⟨32, true⟩ 1)))
              (.ite (.land (.var 27) (.un .lnot ⟨32, true⟩ (.var 26)))
                (.set 28 (.const (.int ⟨32, true⟩ 0)))
                (.seq (.set 29 (.load .ptr (.field (.var 0) 0)))
                  (.seq (.set 30 (.bin .sub (some ⟨64, false⟩)
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 6)) 4))
                      (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 0)) 4))))
                    (.seq (.set 31 (.bin .sub (some ⟨64, false⟩)
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 7)) 4))
                        (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 1)) 4))))
                      (.seq (.set 32 (.bin .sub (some ⟨64, false⟩)
                          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 8)) 4))
                          (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 2)) 4))))
                        (.seq (.set 33 (.bin .sub (some ⟨64, false⟩)
                            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 9)) 4))
                            (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 3)) 4))))
                          (.seq (.set 34 (.bin .sub (some ⟨64, false⟩)
                              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 10)) 4))
                              (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 4)) 4))))
                            (.seq (.set 35 (.bin .sub (some ⟨64, false⟩)
                                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 11)) 4))
                                (.load .f32 (.index (.var 29) (.const (.int ⟨32, true⟩ 5)) 4))))
                              (.seq (.set 36 (.bin .add (some ⟨64, false⟩)
                                  (.bin .add (some ⟨64, false⟩)
                                    (.bin .mul (some ⟨64, false⟩) (.var 30) (.var 30))
                                    (.bin .mul (some ⟨64, false⟩) (.var 31) (.var 31)))
                                  (.bin .mul (some ⟨64, false⟩) (.var 32) (.var 32))))
                                (.seq (.set 37 (.bin .add (some ⟨64, false⟩)
                                    (.bin .add (some ⟨64, false⟩)
                                      (.bin .mul (some ⟨64, false⟩) (.var 33) (.var 33))
                                      (.bin .mul (some ⟨64, false⟩) (.var 34) (.var 34)))
                                    (.bin .mul (some ⟨64, false⟩) (.var 35) (.var 35))))
                                  (.seq (.set 28 (.bin .le none (.var 36) (.var 37)))
                                    (.ite (.land (.un .lnot ⟨32, true⟩ (.var 26))
                                        (.un .lnot ⟨32, true⟩ (.var 27)))
                                      (.set 12 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))
                                      .skip)))))))))))))
            (.ite (.var 28)
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))]))
              (.seq (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])
                (.call none Gen.fid_tobj_tess_emit
                  [(.var 6), (.const (.ptr 1013 0)),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))),
                   (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))])))))


/-- The complete n=4 then-branch of `Gen.tobj_tess_polygon_core_d`: scale call,
    eps, the four point pointers, the four orientations, the two diagonal tests,
    then `n4RearStmt`. -/
def n4ThenStmt : Stmt :=
  .seq (.call (some 16) Gen.fid_tobj_tess_scale2d
      [(.load .ptr (.field (.var 9) 0)), (.var 2)])
  (.seq (.set 17 (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
      (.const (.f64 4472406533629990549))))
  (.seq (.seq (.set 18 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8))
      (.seq (.set 19 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8))
      (.seq (.set 20 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8))
        (.set 21 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 6)) 8)))))
  (.seq (.set 22 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 19), (.var 20)]))
  (.seq (.set 23 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 20), (.var 21)]))
  (.seq (.set 24 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 20), (.var 21)]))
  (.seq (.set 25 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 21), (.var 18)]))
  (.seq (.set 26 (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 22)]) (.var 17))
          (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 23)]) (.var 17)))
        (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var 22) (.const (.f64 0)))
          (.bin .gt none (.var 23) (.const (.f64 0))))))
  (.seq (.set 27 (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 24)]) (.var 17))
          (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 25)]) (.var 17)))
        (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var 24) (.const (.f64 0)))
          (.bin .gt none (.var 25) (.const (.f64 0))))))
    n4RearStmt))))))))

/-- The complete n=4 then-branch at single precision. -/
def n4ThenF : Stmt :=
  .seq (.call (some 16) Gen.fid_tobj_tess_scale2d
      [(.load .ptr (.field (.var 9) 0)), (.var 2)])
  (.seq (.set 17 (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 16) (.var 16))
      (.const (.f64 4472406533629990549))))
  (.seq (.seq (.set 18 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 0)) 8))
      (.seq (.set 19 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 2)) 8))
      (.seq (.set 20 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 4)) 8))
        (.set 21 (.index (.load .ptr (.field (.var 9) 0)) (.const (.int ⟨32, true⟩ 6)) 8)))))
  (.seq (.set 22 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 19), (.var 20)]))
  (.seq (.set 23 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 20), (.var 21)]))
  (.seq (.set 24 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 20), (.var 21)]))
  (.seq (.set 25 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 21), (.var 18)]))
  (.seq (.set 26 (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 22)]) (.var 17))
          (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 23)]) (.var 17)))
        (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var 22) (.const (.f64 0)))
          (.bin .gt none (.var 23) (.const (.f64 0))))))
  (.seq (.set 27 (.land (.land (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 24)]) (.var 17))
          (.bin .gt none (.call Gen.fid_tobj_dabs [(.var 25)]) (.var 17)))
        (.bin .eq (some ⟨32, true⟩) (.bin .gt none (.var 24) (.const (.f64 0)))
          (.bin .gt none (.var 25) (.const (.f64 0))))))
    n4RearStmtF))))))))
/-- The n=4 then-branch refines to its spec: the composed run ends normally with
    the emitted-count cell `1013 = k+2`, status local 12 as in the generated
    code, and `ro` preserved.  Hypotheses: the quad NaN-freedom preconditions
    (`hn*`, `hneps`) that `quadD_eval` requires. -/
theorem n4_then_exs (s : State) (ob wb pb po db qb : Nat) (tail oblk pblk dblk qblk : Block)
    (gpts : Nat → Nat) (g : Nat → Nat × Nat) (k : Nat)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l2 : s.locals 2 = some (.int ⟨32, false⟩ 4))
    (l6 : s.locals 6 = some (.ptr ob 0))
    (l9 : s.locals 9 = some (.ptr wb 0))
    (hm : s.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail))
    (hmpb : s.mem pb = some pblk)
    (hb : pb < 4294967295) (ho : po < 4294967296)
    (hlenp : po + 16 * 4 ≤ pblk.length)
    (hloadx : ∀ i, i < 4 → (pblk.drop (po + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < 4 → (pblk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
    (hdb : s.mem db = some dblk) (hd8 : 8 ≤ dblk.length)
    (hcell : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr qb 0)))
    (hqb : qb < 4294967295)
    (hmq : s.mem qb = some qblk) (hb12 : 11 * 8 + 8 ≤ qblk.length)
    (hload : PtsLoad s.mem qb 8 qblk gpts)
    (hne : ob ≠ 1013) (hob : s.mem ob = some oblk)
    (hkb : s.mem 1013 = some (encodeLE 4 k))
    (hk : 3 * (k + 2) < 4294967296) (hlen : 12 * (k + 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s n4ThenStmt .normal s' ∧
      s'.locals 12 = some (.int ⟨32, false⟩
        (if !(quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
              (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))
            && !(quadD (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)
              (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2) (n4Eps g))
          then 1 else 0)) ∧
      s'.mem 1013 = some (encodeLE 4 (k + 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1013 → s'.mem b = s.mem b) ∧ s'.ro = s.ro ∧
      ∃ ts out, s'.mem ob = some out ∧ OutCells out (12 * k) ts ∧ TessValid 4 ts := by
  -- (1) scale call into local 16
  obtain ⟨s1, h16, hm1, hr1, l16, kp1⟩ := n4_set16_scale_exs s wb pb po tail pblk g 4
    (by omega) l9 l2 hm hmpb hb ho hlenp hloadx hloady hbits hx hy hro
  have l0_1 : s1.locals 0 = some (.ptr db 0) := (kp1 0 (by omega)).trans l0
  have l6_1 : s1.locals 6 = some (.ptr ob 0) := (kp1 6 (by omega)).trans l6
  have l9_1 : s1.locals 9 = some (.ptr wb 0) := (kp1 9 (by omega)).trans l9
  have hm_1 : s1.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm1]; exact hm
  have hmpb_1 : s1.mem pb = some pblk := by rw [hm1]; exact hmpb
  -- (2) eps into local 17
  obtain ⟨s2, h17, hm2, hr2, l17, kp2⟩ := n4_set17_eps_exs s1 (scaleFold g 0 4) l16
  have l0_2 : s2.locals 0 = some (.ptr db 0) := (kp2 0 (by omega)).trans l0_1
  have l6_2 : s2.locals 6 = some (.ptr ob 0) := (kp2 6 (by omega)).trans l6_1
  have l9_2 : s2.locals 9 = some (.ptr wb 0) := (kp2 9 (by omega)).trans l9_1
  have hm_2 : s2.mem wb = some (encodeLE 8 (ptrPack (.ptr pb po)) ++ tail) := by
    rw [hm2]; exact hm_1
  have hmpb_2 : s2.mem pb = some pblk := by rw [hm2]; exact hmpb_1
  -- (3) point pointers into locals 18-21
  obtain ⟨s3, hpts, hm3, hr3, l18, l19, l20, l21, kp3⟩ := n4_pts4_exs s2 wb pb po tail pblk
    l9_2 hm_2 hmpb_2 hb ho (by omega)
  have hsm3 : s3.mem = s.mem := by rw [hm3, hm2, hm1]
  have hsr3 : s3.ro = false := by rw [hr3, hr2, hr1]; exact hro
  have hmpb3 : s3.mem pb = some pblk := by rw [hsm3]; exact hmpb
  have l0_3 : s3.locals 0 = some (.ptr db 0) :=
    (kp3 0 (by omega) (by omega) (by omega) (by omega)).trans l0_2
  have l6_3 : s3.locals 6 = some (.ptr ob 0) :=
    (kp3 6 (by omega) (by omega) (by omega) (by omega)).trans l6_2
  have l17_3 : s3.locals 17 = some (.f64 (n4Eps g)) :=
    (kp3 17 (by omega) (by omega) (by omega) (by omega)).trans l17
  have hxa : ∀ i a, i < 4 → a = po + 16 * i → (pblk.drop a).take 8 = encodeLE 8 (g i).1 := by
    intro i a hi ha; subst ha; exact hloadx i hi
  have hya : ∀ i a, i < 4 → a = po + 16 * i + 8 → (pblk.drop a).take 8 = encodeLE 8 (g i).2 := by
    intro i a hi ha; subst ha; exact hloady i hi
  have h0x := hxa 0 po (by omega) (by omega)
  have h0y := hya 0 (po + 8) (by omega) (by omega)
  have h1x := hxa 1 (po + 16) (by omega) (by omega)
  have h1y := hya 1 (po + 24) (by omega) (by omega)
  have h2x := hxa 2 (po + 32) (by omega) (by omega)
  have h2y := hya 2 (po + 40) (by omega) (by omega)
  have h3x := hxa 3 (po + 48) (by omega) (by omega)
  have h3y := hya 3 (po + 56) (by omega) (by omega)
  -- (4) orientation leaves: 22 = o(18,19,20)
  have hor0 : EvE Gen.prog s3 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 19), (.var 20)])
      (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) :=
    orient2d_call_at s3 pb pb pb po (po + 16) (po + 32) (g 0).1 (g 0).2 (g 1).1 (g 1).2
      (g 2).1 (g 2).2 pblk pblk pblk _ _ _ (EvE.var l18) (EvE.var l19) (EvE.var l20)
      hmpb3 hmpb3 hmpb3 h0x h0y h1x h1y h2x h2y
      ⟨(hbits 0).1, (hbits 0).2, (hbits 1).1, (hbits 1).2, (hbits 2).1, (hbits 2).2⟩
  obtain ⟨u1, h22, mu1, ru1, l22, ku1⟩ := set1_exs 22 _ _ s3 hor0
  have l0_u1 : u1.locals 0 = some (.ptr db 0) := (ku1 0 (by omega)).trans l0_3
  have l6_u1 : u1.locals 6 = some (.ptr ob 0) := (ku1 6 (by omega)).trans l6_3
  have l17_u1 : u1.locals 17 = some (.f64 (n4Eps g)) := (ku1 17 (by omega)).trans l17_3
  have l18_u1 : u1.locals 18 = some (.ptr pb po) := (ku1 18 (by omega)).trans l18
  have l19_u1 : u1.locals 19 = some (.ptr pb (po + 16)) := (ku1 19 (by omega)).trans l19
  have l20_u1 : u1.locals 20 = some (.ptr pb (po + 32)) := (ku1 20 (by omega)).trans l20
  have l21_u1 : u1.locals 21 = some (.ptr pb (po + 48)) := (ku1 21 (by omega)).trans l21
  have hmpb_u1 : u1.mem pb = some pblk := by rw [mu1]; exact hmpb3
  -- 23 = o(18,20,21)
  have hor1 : EvE Gen.prog u1 (.call Gen.fid_tobj_orient2d [(.var 18), (.var 20), (.var 21)])
      (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    orient2d_call_at u1 pb pb pb po (po + 32) (po + 48) (g 0).1 (g 0).2 (g 2).1 (g 2).2
      (g 3).1 (g 3).2 pblk pblk pblk _ _ _ (EvE.var l18_u1) (EvE.var l20_u1) (EvE.var l21_u1)
      hmpb_u1 hmpb_u1 hmpb_u1 h0x h0y h2x h2y h3x h3y
      ⟨(hbits 0).1, (hbits 0).2, (hbits 2).1, (hbits 2).2, (hbits 3).1, (hbits 3).2⟩
  obtain ⟨u2, h23, mu2, ru2, l23, ku2⟩ := set1_exs 23 _ _ u1 hor1
  have l0_u2 : u2.locals 0 = some (.ptr db 0) := (ku2 0 (by omega)).trans l0_u1
  have l6_u2 : u2.locals 6 = some (.ptr ob 0) := (ku2 6 (by omega)).trans l6_u1
  have l17_u2 : u2.locals 17 = some (.f64 (n4Eps g)) := (ku2 17 (by omega)).trans l17_u1
  have l18_u2 : u2.locals 18 = some (.ptr pb po) := (ku2 18 (by omega)).trans l18_u1
  have l19_u2 : u2.locals 19 = some (.ptr pb (po + 16)) := (ku2 19 (by omega)).trans l19_u1
  have l20_u2 : u2.locals 20 = some (.ptr pb (po + 32)) := (ku2 20 (by omega)).trans l20_u1
  have l21_u2 : u2.locals 21 = some (.ptr pb (po + 48)) := (ku2 21 (by omega)).trans l21_u1
  have hmpb_u2 : u2.mem pb = some pblk := by rw [mu2]; exact hmpb_u1
  -- 24 = o(19,20,21)
  have hor2 : EvE Gen.prog u2 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 20), (.var 21)])
      (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    orient2d_call_at u2 pb pb pb (po + 16) (po + 32) (po + 48) (g 1).1 (g 1).2 (g 2).1 (g 2).2
      (g 3).1 (g 3).2 pblk pblk pblk _ _ _ (EvE.var l19_u2) (EvE.var l20_u2) (EvE.var l21_u2)
      hmpb_u2 hmpb_u2 hmpb_u2 h1x h1y h2x h2y h3x h3y
      ⟨(hbits 1).1, (hbits 1).2, (hbits 2).1, (hbits 2).2, (hbits 3).1, (hbits 3).2⟩
  obtain ⟨u3, h24, mu3, ru3, l24, ku3⟩ := set1_exs 24 _ _ u2 hor2
  have l0_u3 : u3.locals 0 = some (.ptr db 0) := (ku3 0 (by omega)).trans l0_u2
  have l6_u3 : u3.locals 6 = some (.ptr ob 0) := (ku3 6 (by omega)).trans l6_u2
  have l17_u3 : u3.locals 17 = some (.f64 (n4Eps g)) := (ku3 17 (by omega)).trans l17_u2
  have l18_u3 : u3.locals 18 = some (.ptr pb po) := (ku3 18 (by omega)).trans l18_u2
  have l19_u3 : u3.locals 19 = some (.ptr pb (po + 16)) := (ku3 19 (by omega)).trans l19_u2
  have l21_u3 : u3.locals 21 = some (.ptr pb (po + 48)) := (ku3 21 (by omega)).trans l21_u2
  have hmpb_u3 : u3.mem pb = some pblk := by rw [mu3]; exact hmpb_u2
  -- 25 = o(19,21,18)
  have hor3 : EvE Gen.prog u3 (.call Gen.fid_tobj_orient2d [(.var 19), (.var 21), (.var 18)])
      (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) :=
    orient2d_call_at u3 pb pb pb (po + 16) (po + 48) po (g 1).1 (g 1).2 (g 3).1 (g 3).2
      (g 0).1 (g 0).2 pblk pblk pblk _ _ _ (EvE.var l19_u3) (EvE.var l21_u3) (EvE.var l18_u3)
      hmpb_u3 hmpb_u3 hmpb_u3 h1x h1y h3x h3y h0x h0y
      ⟨(hbits 1).1, (hbits 1).2, (hbits 3).1, (hbits 3).2, (hbits 0).1, (hbits 0).2⟩
  obtain ⟨u4, h25, mu4, ru4, l25, ku4⟩ := set1_exs 25 _ _ u3 hor3
  have l0_u4 : u4.locals 0 = some (.ptr db 0) := (ku4 0 (by omega)).trans l0_u3
  have l6_u4 : u4.locals 6 = some (.ptr ob 0) := (ku4 6 (by omega)).trans l6_u3
  have l17_u4 : u4.locals 17 = some (.f64 (n4Eps g)) := (ku4 17 (by omega)).trans l17_u3
  have l22_u4 : u4.locals 22 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) :=
    (ku4 22 (by omega)).trans ((ku3 22 (by omega)).trans ((ku2 22 (by omega)).trans l22))
  have l23_u4 : u4.locals 23 = some (.f64 (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (ku4 23 (by omega)).trans ((ku3 23 (by omega)).trans l23)
  have l24_u4 : u4.locals 24 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (ku4 24 (by omega)).trans l24
  have l25_u4 : u4.locals 25 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) := l25
  have hmpb_u4 : u4.mem pb = some pblk := by rw [mu4]; exact hmpb_u3
  -- (5) d02 = quadD(22,23) into local 26
  have gd02 := quadD_eval u4 22 23 _ _ _ l22_u4 l23_u4 l17_u4 hn012 hn023 hneps
  obtain ⟨v1, h26, mv1, rv1, l26, kv1⟩ := set1_exs 26 _ _ u4 gd02
  have l24_v1 : v1.locals 24 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) :=
    (kv1 24 (by omega)).trans l24_u4
  have l25_v1 : v1.locals 25 = some (.f64 (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) :=
    (kv1 25 (by omega)).trans l25_u4
  have l17_v1 : v1.locals 17 = some (.f64 (n4Eps g)) := (kv1 17 (by omega)).trans l17_u4
  have l0_v1 : v1.locals 0 = some (.ptr db 0) := (kv1 0 (by omega)).trans l0_u4
  have l6_v1 : v1.locals 6 = some (.ptr ob 0) := (kv1 6 (by omega)).trans l6_u4
  -- (6) d13 = quadD(24,25) into local 27
  have gd13 := quadD_eval v1 24 25 _ _ _ l24_v1 l25_v1 l17_v1 hn123 hn130 hneps
  obtain ⟨v2, h27, mv2, rv2, l27, kv2⟩ := set1_exs 27 _ _ v1 gd13
  have l0_v2 : v2.locals 0 = some (.ptr db 0) := (kv2 0 (by omega)).trans l0_v1
  have l6_v2 : v2.locals 6 = some (.ptr ob 0) := (kv2 6 (by omega)).trans l6_v1
  have l26_v2 : v2.locals 26 = some (boolVal (quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
      (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))) :=
    (kv2 26 (by omega)).trans l26
  have hmem_v2 : v2.mem = s.mem := by rw [mv2, mv1, mu4, mu3, mu2, mu1, hsm3]
  have hro_v2 : v2.ro = false := by rw [rv2, rv1, ru4, ru3, ru2, ru1, hsr3]
  have hmd_v2 : v2.mem db = some dblk := by rw [hmem_v2]; exact hdb
  have hmq_v2 : v2.mem qb = some qblk := by rw [hmem_v2]; exact hmq
  have hload_v2 : PtsLoad v2.mem qb 8 qblk gpts := by rw [hmem_v2]; exact hload
  have hob_v2 : v2.mem ob = some oblk := by rw [hmem_v2]; exact hob
  have hkb_v2 : v2.mem 1013 = some (encodeLE 4 k) := by rw [hmem_v2]; exact hkb
  -- (7) rear half
  obtain ⟨w, hR, hw12, -, -, -, hwm, hwmem, hwro, hwts⟩ :=
    n4_rear_exs v2 db qb ob dblk qblk oblk gpts k
      (quadD (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)
        (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2) (n4Eps g))
      (quadD (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)
        (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2) (n4Eps g))
      l0_v2 l6_v2 l26_v2 l27 hmd_v2 hqb hd8 hcell hmq_v2 hb12 hload_v2 hne hob_v2 hkb_v2 hk hlen hro_v2
  refine ⟨w, ExS.seq (p := Gen.prog) h16 (ExS.seq (p := Gen.prog) h17
    (ExS.seq (p := Gen.prog) hpts (ExS.seq (p := Gen.prog) h22
    (ExS.seq (p := Gen.prog) h23 (ExS.seq (p := Gen.prog) h24
    (ExS.seq (p := Gen.prog) h25 (ExS.seq (p := Gen.prog) h26
    (ExS.seq (p := Gen.prog) h27 hR)))))))), hw12, hwm,
    (fun b hb1 hb2 => by rw [hwmem b hb1 hb2, hmem_v2]), hwro.trans (hro_v2.trans hro.symm), hwts⟩

end Obj.C.Proofs
