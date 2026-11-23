import Obj.C.Proofs.ObjSignedArea
import Obj.C.Proofs.ObjUpdateReflex
namespace Obj.C.Proofs
open Obj.C Obj

/-- Short-circuit `&&` on two boolean-valued subexpressions. -/
theorem evE_land_bool (p : Prog) (s : State) (a b : Expr) (x y : Bool)
    (ha : EvE p s a (boolVal x)) (hb : EvE p s b (boolVal y)) :
    EvE p s (.land a b) (boolVal (x && y)) := by
  cases x
  · exact EvE.land_false ha (by rw [truthy_boolVal])
  · exact EvE.land_true ha (by rw [truthy_boolVal]) hb (truthy_boolVal y)


/-- **`tobj_point_in_tri`** (fid 46).  The four points lie in one block `blk` at byte offsets
    `op` (p), `oa` (a), `ob` (b), `oc` (c); `wind`, `eps` are binary64 bit patterns.  The result is
    `d1 > eps && d2 > eps && d3 > eps` with `d1 = wind*orient(a,b,p)`, `d2 = wind*orient(b,c,p)`,
    `d3 = wind*orient(c,a,p)`. -/
theorem point_in_tri_refines (m : Mem) (pb op oa ob oc : Nat) (blk : Block)
    (p0 p1 a0 a1 b0 b1 c0 c1 wd ep : Nat) (ro : Bool)
    (hmb : m pb = some blk)
    (hop : op + 16 ≤ blk.length) (hoa : oa + 16 ≤ blk.length)
    (hob : ob + 16 ≤ blk.length) (hoc : oc + 16 ≤ blk.length)
    (hP : (blk.drop op).take 16 = encodeLE 8 p0 ++ encodeLE 8 p1)
    (hA : (blk.drop oa).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1)
    (hB : (blk.drop ob).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1)
    (hC : (blk.drop oc).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1)
    (hbits : p0 < 2 ^ 64 ∧ p1 < 2 ^ 64 ∧ a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧
      b1 < 2 ^ 64 ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hep : ep < 2 ^ 64) :
    ∃ sf, ExS Gen.prog
      ⟨frameLocals Gen.tobj_point_in_tri.params
        [.ptr pb op, .ptr pb oa, .ptr pb ob, .ptr pb oc, .f64 wd, .f64 ep], m, ro⟩
      Gen.tobj_point_in_tri.body
      (.ret (some (boolVal
        ((!f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1)) && !f64IsNaN ep
            && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1)) > f64Key ep))
          && (!f64IsNaN (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1)) && !f64IsNaN ep
            && decide (f64Key (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1)) > f64Key ep))
          && (!f64IsNaN (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1)) && !f64IsNaN ep
            && decide (f64Key (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1)) > f64Key ep)))))) sf := by
  obtain ⟨kp0, kp1, ka0, ka1, kb0, kb1, kc0, kc1⟩ := hbits
  let s0 : State := ⟨frameLocals Gen.tobj_point_in_tri.params
    [.ptr pb op, .ptr pb oa, .ptr pb ob, .ptr pb oc, .f64 wd, .f64 ep], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr pb op) := by
    simp [s0, frameLocals, Gen.tobj_point_in_tri, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr pb oa) := by
    simp [s0, frameLocals, Gen.tobj_point_in_tri, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr pb ob) := by
    simp [s0, frameLocals, Gen.tobj_point_in_tri, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3 : s0.locals 3 = some (.ptr pb oc) := by
    simp [s0, frameLocals, Gen.tobj_point_in_tri, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l4 : s0.locals 4 = some (.f64 wd) := by
    simp [s0, frameLocals, Gen.tobj_point_in_tri, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l5 : s0.locals 5 = some (.f64 ep) := by
    simp [s0, frameLocals, Gen.tobj_point_in_tri, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- d1 = wind * orient(a, b, p)
  have hc1 : EvE Gen.prog s0 (.call 45 [.var 1, .var 2, .var 0])
      (.f64 (orient2dGen a0 a1 b0 b1 p0 p1)) :=
    EvE.call (EvArgs.cons (EvE.var l1) (EvArgs.cons (EvE.var l2) (EvArgs.cons (EvE.var l0) EvArgs.nil)))
      rfl rfl (orient_pts m pb blk oa ob op a0 a1 b0 b1 p0 p1 true hmb hoa hob hop hA hB hP
        ⟨ka0, ka1, kb0, kb1, kp0, kp1⟩)
  -- locals 6, 7, 8 hold wind * orient
  have h6 : EvE Gen.prog s0 (.bin .mul (some ⟨64, false⟩) (.var 4) (.call 45 [.var 1, .var 2, .var 0]))
      (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1))) :=
    EvE.bin (EvE.var l4) hc1 (evalBin_f64_mul wd _)
  let s6 : State := { s0 with locals := s0.locals.upd 6 (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1))) }
  have hs6 : ExS Gen.prog s0 (.set 6 (.bin .mul (some ⟨64, false⟩) (.var 4)
      (.call 45 [.var 1, .var 2, .var 0]))) .normal s6 := ExS.set h6
  have l0_6 : s6.locals 0 = some (.ptr pb op) := by simp [s6, Locals.upd, l0]
  have l1_6 : s6.locals 1 = some (.ptr pb oa) := by simp [s6, Locals.upd, l1]
  have l2_6 : s6.locals 2 = some (.ptr pb ob) := by simp [s6, Locals.upd, l2]
  have l3_6 : s6.locals 3 = some (.ptr pb oc) := by simp [s6, Locals.upd, l3]
  have l4_6 : s6.locals 4 = some (.f64 wd) := by simp [s6, Locals.upd, l4]
  have l5_6 : s6.locals 5 = some (.f64 ep) := by simp [s6, Locals.upd, l5]
  have hc2 : EvE Gen.prog s6 (.call 45 [.var 2, .var 3, .var 0])
      (.f64 (orient2dGen b0 b1 c0 c1 p0 p1)) :=
    EvE.call (EvArgs.cons (EvE.var l2_6) (EvArgs.cons (EvE.var l3_6) (EvArgs.cons (EvE.var l0_6) EvArgs.nil)))
      rfl rfl (orient_pts m pb blk ob oc op b0 b1 c0 c1 p0 p1 true hmb hob hoc hop hB hC hP
        ⟨kb0, kb1, kc0, kc1, kp0, kp1⟩)
  have h7 : EvE Gen.prog s6 (.bin .mul (some ⟨64, false⟩) (.var 4) (.call 45 [.var 2, .var 3, .var 0]))
      (.f64 (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1))) :=
    EvE.bin (EvE.var l4_6) hc2 (evalBin_f64_mul wd _)
  let s7 : State := { s6 with locals := s6.locals.upd 7 (.f64 (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1))) }
  have hs7 : ExS Gen.prog s6 (.set 7 (.bin .mul (some ⟨64, false⟩) (.var 4)
      (.call 45 [.var 2, .var 3, .var 0]))) .normal s7 := ExS.set h7
  have l0_7 : s7.locals 0 = some (.ptr pb op) := by simp [s7, Locals.upd, l0_6]
  have l1_7 : s7.locals 1 = some (.ptr pb oa) := by simp [s7, Locals.upd, l1_6]
  have l2_7 : s7.locals 2 = some (.ptr pb ob) := by simp [s7, Locals.upd, l2_6]
  have l3_7 : s7.locals 3 = some (.ptr pb oc) := by simp [s7, Locals.upd, l3_6]
  have l4_7 : s7.locals 4 = some (.f64 wd) := by simp [s7, Locals.upd, l4_6]
  have l5_7 : s7.locals 5 = some (.f64 ep) := by simp [s7, Locals.upd, l5_6]
  have l6_6 : s6.locals 6 = some (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1))) := by
    simp [s6, Locals.upd]
  have l6_7 : s7.locals 6 = some (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1))) := by
    simp [s7, Locals.upd, l6_6]
  have l7_7 : s7.locals 7 = some (.f64 (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1))) := by
    simp [s7, Locals.upd]
  have hc3 : EvE Gen.prog s7 (.call 45 [.var 3, .var 1, .var 0])
      (.f64 (orient2dGen c0 c1 a0 a1 p0 p1)) :=
    EvE.call (EvArgs.cons (EvE.var l3_7) (EvArgs.cons (EvE.var l1_7) (EvArgs.cons (EvE.var l0_7) EvArgs.nil)))
      rfl rfl (orient_pts m pb blk oc oa op c0 c1 a0 a1 p0 p1 true hmb hoc hoa hop hC hA hP
        ⟨kc0, kc1, ka0, ka1, kp0, kp1⟩)
  have h8 : EvE Gen.prog s7 (.bin .mul (some ⟨64, false⟩) (.var 4) (.call 45 [.var 3, .var 1, .var 0]))
      (.f64 (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1))) :=
    EvE.bin (EvE.var l4_7) hc3 (evalBin_f64_mul wd _)
  let s8 : State := { s7 with locals := s7.locals.upd 8 (.f64 (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1))) }
  have hs8 : ExS Gen.prog s7 (.set 8 (.bin .mul (some ⟨64, false⟩) (.var 4)
      (.call 45 [.var 3, .var 1, .var 0]))) .normal s8 := ExS.set h8
  have l5_8 : s8.locals 5 = some (.f64 ep) := by simp [s8, Locals.upd, l5_7]
  have l6_8 : s8.locals 6 = some (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1))) := by
    simp [s8, Locals.upd, l6_7]
  have l7_8 : s8.locals 7 = some (.f64 (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1))) := by
    simp [s8, Locals.upd, l7_7]
  have l8_8 : s8.locals 8 = some (.f64 (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1))) := by
    simp [s8, Locals.upd]
  -- the three comparisons and the short-circuit conjunction
  have g6 : EvE Gen.prog s8 (.bin .gt none (.var 6) (.var 5)) (boolVal
      (!f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1)) && !f64IsNaN ep
        && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1)) > f64Key ep))) :=
    EvE.bin (EvE.var l6_8) (EvE.var l5_8) (evalBin_f64_gt _ _)
  have g7 : EvE Gen.prog s8 (.bin .gt none (.var 7) (.var 5)) (boolVal
      (!f64IsNaN (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1)) && !f64IsNaN ep
        && decide (f64Key (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1)) > f64Key ep))) :=
    EvE.bin (EvE.var l7_8) (EvE.var l5_8) (evalBin_f64_gt _ _)
  have g8 : EvE Gen.prog s8 (.bin .gt none (.var 8) (.var 5)) (boolVal
      (!f64IsNaN (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1)) && !f64IsNaN ep
        && decide (f64Key (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1)) > f64Key ep))) :=
    EvE.bin (EvE.var l8_8) (EvE.var l5_8) (evalBin_f64_gt _ _)
  have hret := evE_land_bool Gen.prog s8 _ _ _ _ (evE_land_bool Gen.prog s8 _ _ _ _ g6 g7) g8
  have hbody : Gen.tobj_point_in_tri.body = .seq (.set 6 (.bin .mul (some ⟨64, false⟩) (.var 4)
      (.call 45 [.var 1, .var 2, .var 0])))
      (.seq (.set 7 (.bin .mul (some ⟨64, false⟩) (.var 4) (.call 45 [.var 2, .var 3, .var 0])))
        (.seq (.set 8 (.bin .mul (some ⟨64, false⟩) (.var 4) (.call 45 [.var 3, .var 1, .var 0])))
          (.ret (some (.land (.land (.bin .gt none (.var 6) (.var 5)) (.bin .gt none (.var 7) (.var 5)))
            (.bin .gt none (.var 8) (.var 5))))))) := rfl
  refine ⟨s8, ?_⟩
  rw [hbody]
  exact ExS.seq hs6 (ExS.seq hs7 (ExS.seq hs8 (ExS.ret hret)))

end Obj.C.Proofs
