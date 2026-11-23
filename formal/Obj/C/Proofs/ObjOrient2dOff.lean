import Obj.C.Proofs.ObjOrient2d
namespace Obj.C.Proofs
open Obj.C Obj

/-- `p[0]` for a pointer at an arbitrary byte offset `o` inside its block. -/
theorem idx0g (s : State) (b : Nat) (blk : Block) (o v : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b o)) (hm : s.mem b = some blk) (ho : o ≤ blk.length) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ 0)) 8) (.ptr b o) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ 0 = 0 := by simp [IntTy.toInt]
  simp [ptrAdd, hm, h1, ho]

/-- `p[1]` for a pointer at an arbitrary byte offset `o` inside its block. -/
theorem idx1g (s : State) (b : Nat) (blk : Block) (o v : Nat)
    (hv : EvE Gen.prog s (.var v) (.ptr b o)) (hm : s.mem b = some blk) (ho : o + 8 ≤ blk.length) :
    EvE Gen.prog s (.index (.var v) (.const (.int ⟨32, true⟩ 1)) 8) (.ptr b (o + 8)) := by
  apply EvE.index hv (EvE.const _)
  have h1 : IntTy.toInt ⟨32, true⟩ 1 = 1 := by simp [IntTy.toInt]
  have hc : (0 : Int) ≤ (o : Int) + 8 ∧ (o : Int) + 8 ≤ (blk.length : Int) :=
    ⟨by omega, by omega⟩
  simp [ptrAdd, hm, h1, hc.1, hc.2]
  omega

/-- `orient2d` with each point at an arbitrary offset (`pa.length`, `pb.length`, `pc.length`)
    of its block, and an arbitrary read-only flag. -/
theorem tobj_orient2d_refines_off (m : Mem) (ab bb cb : Nat) (a0 a1 b0 b1 c0 c1 : Nat)
    (pa pb pc atail btail ctail : Block) (ro : Bool)
    (hmab : m ab = some (pa ++ encodeLE 8 a0 ++ encodeLE 8 a1 ++ atail))
    (hmbb : m bb = some (pb ++ encodeLE 8 b0 ++ encodeLE 8 b1 ++ btail))
    (hmcb : m cb = some (pc ++ encodeLE 8 c0 ++ encodeLE 8 c1 ++ ctail))
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧
      c0 < 2 ^ 64 ∧ c1 < 2 ^ 64) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_orient2d.params [.ptr ab pa.length, .ptr bb pb.length, .ptr cb pc.length], m, ro⟩
      Gen.tobj_orient2d.body (.ret (some (.f64 (orient2dGen a0 a1 b0 b1 c0 c1))))
      ⟨frameLocals Gen.tobj_orient2d.params [.ptr ab pa.length, .ptr bb pb.length, .ptr cb pc.length], m, ro⟩ := by
  obtain ⟨ha0, ha1, hb0, hb1, hc0, hc1⟩ := hbits
  let s0 : State := ⟨frameLocals Gen.tobj_orient2d.params [.ptr ab pa.length, .ptr bb pb.length, .ptr cb pc.length], m, ro⟩
  change ExS Gen.prog s0 Gen.tobj_orient2d.body
    (.ret (some (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)))) s0
  -- locals
  have l0 : s0.locals 0 = some (.ptr ab pa.length) := by
    simp [s0, frameLocals, Gen.tobj_orient2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr bb pb.length) := by
    simp [s0, frameLocals, Gen.tobj_orient2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr cb pc.length) := by
    simp [s0, frameLocals, Gen.tobj_orient2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- addresses p[0] and p[1] for each point
  have hv0 : EvE Gen.prog s0 (.var 0) (.ptr ab pa.length) := EvE.var l0
  have hv1 : EvE Gen.prog s0 (.var 1) (.ptr bb pb.length) := EvE.var l1
  have hv2 : EvE Gen.prog s0 (.var 2) (.ptr cb pc.length) := EvE.var l2
  -- loads: a0 at ab+0, a1 at ab+8, etc.
  have la0 : EvE Gen.prog s0 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))
      (.f64 a0) :=
    EvE.load (idx0g s0 ab _ pa.length 0 hv0 hmab (by simp)) (load_f64_splice m ab pa (encodeLE 8 a1 ++ atail) a0 (by rw [hmab]; simp only [List.append_assoc]) ha0)
  have la1 : EvE Gen.prog s0 (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))
      (.f64 a1) := by
    have hidx : EvE Gen.prog s0
        (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8) (.ptr ab (pa.length + 8)) :=
      idx1g s0 ab _ pa.length 0 hv0 hmab (by simp [encodeLE_length]; try omega)
    exact EvE.load hidx (by
      have h := load_f64_splice m ab (pa ++ encodeLE 8 a0) atail a1
        (by rw [hmab]) ha1
      rwa [show (pa ++ encodeLE 8 a0).length = pa.length + 8 by simp [encodeLE_length]] at h)
  have lb0 : EvE Gen.prog s0 (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
      (.f64 b0) :=
    EvE.load (idx0g s0 bb _ pb.length 1 hv1 hmbb (by simp)) (load_f64_splice m bb pb (encodeLE 8 b1 ++ btail) b0 (by rw [hmbb]; simp only [List.append_assoc]) hb0)
  have lb1 : EvE Gen.prog s0 (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
      (.f64 b1) := by
    have hidx : EvE Gen.prog s0
        (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8) (.ptr bb (pb.length + 8)) :=
      idx1g s0 bb _ pb.length 1 hv1 hmbb (by simp [encodeLE_length]; try omega)
    exact EvE.load hidx (by
      have h := load_f64_splice m bb (pb ++ encodeLE 8 b0) btail b1
        (by rw [hmbb]) hb1
      rwa [show (pb ++ encodeLE 8 b0).length = pb.length + 8 by simp [encodeLE_length]] at h)
  have lc0 : EvE Gen.prog s0 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
      (.f64 c0) :=
    EvE.load (idx0g s0 cb _ pc.length 2 hv2 hmcb (by simp)) (load_f64_splice m cb pc (encodeLE 8 c1 ++ ctail) c0 (by rw [hmcb]; simp only [List.append_assoc]) hc0)
  have lc1 : EvE Gen.prog s0 (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
      (.f64 c1) := by
    have hidx : EvE Gen.prog s0
        (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8) (.ptr cb (pc.length + 8)) :=
      idx1g s0 cb _ pc.length 2 hv2 hmcb (by simp [encodeLE_length]; try omega)
    exact EvE.load hidx (by
      have h := load_f64_splice m cb (pc ++ encodeLE 8 c0) ctail c1
        (by rw [hmcb]) hc1
      rwa [show (pc ++ encodeLE 8 c0).length = pc.length + 8 by simp [encodeLE_length]] at h)
  -- the four differences and two products, then the final add of a negation
  have hsub1 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
      (.f64 (F64.subBits b0 a0)) :=
    EvE.bin lb0 la0 (evalBin_f64_sub b0 a0)
  have hsub2 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
      (.f64 (F64.subBits c1 a1)) :=
    EvE.bin lc1 la1 (evalBin_f64_sub c1 a1)
  have hsub3 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
      (.f64 (F64.subBits b1 a1)) :=
    EvE.bin lb1 la1 (evalBin_f64_sub b1 a1)
  have hsub4 : EvE Gen.prog s0 (.bin .sub (some ⟨64, false⟩)
      (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
      (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
      (.f64 (F64.subBits c0 a0)) :=
    EvE.bin lc0 la0 (evalBin_f64_sub c0 a0)
  have hmul1 : EvE Gen.prog s0 (.bin .mul (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 0)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8)))
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 1)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8))))
      (.f64 (F64.mulBits (F64.subBits b0 a0) (F64.subBits c1 a1))) :=
    EvE.bin hsub1 hsub2 (evalBin_f64_mul _ _)
  have hmul2 : EvE Gen.prog s0 (.bin .mul (some ⟨64, false⟩)
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 1) (.const (.int ⟨32, true⟩ 1)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 1)) 8)))
      (.bin .sub (some ⟨64, false⟩)
        (.load .f64 (.index (.var 2) (.const (.int ⟨32, true⟩ 0)) 8))
        (.load .f64 (.index (.var 0) (.const (.int ⟨32, true⟩ 0)) 8))))
      (.f64 (F64.mulBits (F64.subBits b1 a1) (F64.subBits c0 a0))) :=
    EvE.bin hsub3 hsub4 (evalBin_f64_mul _ _)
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

end Obj.C.Proofs
