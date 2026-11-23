import Obj.C.Proofs.ObjOrient2dOff
import Obj.C.Proofs.ObjTessReflexSet
import Obj.C.Proofs.ObjTessCoreErr
import Obj.C.Proofs.ObjTessPt
import Obj.C.Proofs.ObjTessProject
import Obj.C.Proofs.ObjEmitFace
namespace Obj.C.Proofs
open Obj.C Obj

/-- Splitting a block at `o`: the 16 bytes there are the two doubles `x`, `y`, and the rest is the tail. -/
theorem block_split16 (blk : Block) (o : Nat) (x y : Nat)
    (h : (blk.drop o).take 16 = encodeLE 8 x ++ encodeLE 8 y) :
    blk = blk.take o ++ (encodeLE 8 x ++ encodeLE 8 y) ++ (blk.drop o).drop 16 := by
  have h2 := List.take_append_drop 16 (blk.drop o)
  rw [h] at h2
  have h1 := List.take_append_drop o blk
  calc blk = blk.take o ++ blk.drop o := h1.symm
    _ = blk.take o ++ (encodeLE 8 x ++ encodeLE 8 y ++ (blk.drop o).drop 16) := by rw [h2]
    _ = blk.take o ++ (encodeLE 8 x ++ encodeLE 8 y) ++ (blk.drop o).drop 16 := by
        simp [List.append_assoc]

/-- `orient2d` on three points that all lie in one block `blk` at byte offsets `oa, ob, oc`. -/
theorem orient_pts (m : Mem) (pb : Nat) (blk : Block) (oa ob oc : Nat)
    (a0 a1 b0 b1 c0 c1 : Nat) (ro : Bool)
    (hm : m pb = some blk)
    (ha : oa + 16 ≤ blk.length) (hb : ob + 16 ≤ blk.length) (hc : oc + 16 ≤ blk.length)
    (hA : (blk.drop oa).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1)
    (hB : (blk.drop ob).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1)
    (hC : (blk.drop oc).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧
      c0 < 2 ^ 64 ∧ c1 < 2 ^ 64) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_orient2d.params [.ptr pb oa, .ptr pb ob, .ptr pb oc], m, ro⟩
      Gen.tobj_orient2d.body (.ret (some (.f64 (orient2dGen a0 a1 b0 b1 c0 c1))))
      ⟨frameLocals Gen.tobj_orient2d.params [.ptr pb oa, .ptr pb ob, .ptr pb oc], m, ro⟩ := by
  have hA' := block_split16 blk oa a0 a1 hA
  have hB' := block_split16 blk ob b0 b1 hB
  have hC' := block_split16 blk oc c0 c1 hC
  have hla : (blk.take oa).length = oa := by simp [List.length_take]; omega
  have hlb : (blk.take ob).length = ob := by simp [List.length_take]; omega
  have hlc : (blk.take oc).length = oc := by simp [List.length_take]; omega
  have h := tobj_orient2d_refines_off m pb pb pb a0 a1 b0 b1 c0 c1
    (blk.take oa) (blk.take ob) (blk.take oc)
    ((blk.drop oa).drop 16) ((blk.drop ob).drop 16) ((blk.drop oc).drop 16) ro
    (by rw [hm]; congr 1; simpa [List.append_assoc] using hA')
    (by rw [hm]; congr 1; simpa [List.append_assoc] using hB')
    (by rw [hm]; congr 1; simpa [List.append_assoc] using hC')
    hbits
  rw [hla, hlb, hlc] at h
  exact h

/-- `tobj_tess_update_reflex` (fid 49), statement form: the three neighbour/point reads, the
    `orient2d` expression, the product with `wind`, the comparison with `-eps`, and the call to
    `set_reflex` with `cmp ? 1 : 0`. The final bitmap is the `set_reflex` effect for that flag. -/
theorem tobj_tess_update_reflex_refines (m : Mem)
    (wb pb po nb no vb vo rb ro_ cur p q x wd ed a0 a1 b0 b1 c0 c1 : Nat)
    (wblk pblk nblk vblk rblk : Block)
    (hw : m wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr vb vo)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro_)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hvb : vb < 4294967295) (hvo : vo < 4294967296)
    (hrb : rb < 4294967295) (hro : ro_ < 4294967296)
    (hpblk : m pb = some pblk) (hnblk : m nb = some nblk)
    (hvblk : m vb = some vblk) (hrblk : m rb = some rblk)
    (hcur : cur < 2147483648) (hp : p < 2147483648) (hq : q < 2147483648)
    (hvv : (vblk.drop (vo + cur * 4)).take 4 = encodeLE 4 p) (hvl : vo + cur * 4 + 4 ≤ vblk.length)
    (hnn : (nblk.drop (no + cur * 4)).take 4 = encodeLE 4 q) (hnl : no + cur * 4 + 4 ≤ nblk.length)
    (hpl : po + 2 * p * 8 + 16 ≤ pblk.length) (hcl : po + 2 * cur * 8 + 16 ≤ pblk.length)
    (hql : po + 2 * q * 8 + 16 ≤ pblk.length)
    (hA : (pblk.drop (po + 2 * p * 8)).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1)
    (hB : (pblk.drop (po + 2 * cur * 8)).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1)
    (hC : (pblk.drop (po + 2 * q * 8)).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hrl : ro_ + cur / 2 ^ 3 + 1 ≤ rblk.length)
    (hbyte : (rblk.drop (ro_ + cur / 2 ^ 3)).take 1 = encodeLE 1 x) (hx : x < 256) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_update_reflex.params
        [.ptr wb 0, .int ⟨32, false⟩ cur, .f64 wd, .f64 ed], m, false⟩
      Gen.tobj_tess_update_reflex.body .normal s'
      ∧ s'.mem = m.upd rb (rblk.take (ro_ + cur / 2 ^ 3)
          ++ encodeLE 1 (if (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
                || f64IsNaN (F64.negBits ed))
              && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
                < f64Key (F64.negBits ed)))
            then x ||| 2 ^ (cur &&& 7) else x &&& (255 - 2 ^ (cur &&& 7)))
          ++ rblk.drop (ro_ + cur / 2 ^ 3 + 1)) := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_update_reflex.params
    [.ptr wb 0, .int ⟨32, false⟩ cur, .f64 wd, .f64 ed], m, false⟩
  have l0 : s0.locals 0 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_tess_update_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, false⟩ cur) := by
    simp [s0, frameLocals, Gen.tobj_tess_update_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.f64 wd) := by
    simp [s0, frameLocals, Gen.tobj_tess_update_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3 : s0.locals 3 = some (.f64 ed) := by
    simp [s0, frameLocals, Gen.tobj_tess_update_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hw' : s0.mem wb = some wblk := hw
  -- 4 := p = prv[cur]
  have hfa16 : EvE Gen.prog s0 (.field (.var 0) 16) (.ptr wb 16) :=
    fa_at s0 (.var 0) wb 16 wblk (EvE.var l0) hw' (by omega)
  have hld16 : load s0.mem .ptr (.ptr wb 16) = .ok (.ptr vb vo) :=
    load_ptr_at_drop m wb 16 wblk vb vo hw hvb hvo (by omega) hc16
  have hpv : EvE Gen.prog s0 (.load .ptr (.field (.var 0) 16)) (.ptr vb vo) :=
    EvE.load hfa16 hld16
  have hidx4 : EvE Gen.prog s0 (.index (.load .ptr (.field (.var 0) 16)) (.var 1) 4)
      (.ptr vb (vo + cur * 4)) :=
    EvE.index hpv (EvE.var l1) (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      show (match m vb with
        | none => Res.ub
        | some blk => if vo + cur * 4 ≤ blk.length then Res.ok (Val.ptr vb (vo + cur * 4)) else Res.ub) = _
      rw [hvblk]
      dsimp only
      rw [if_pos (by omega)])
  have hv4 : EvE Gen.prog s0 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16))
      (.var 1) 4)) (.int ⟨32, false⟩ p) :=
    EvE.load hidx4 (load_u32_at m vb (vo + cur * 4) vblk p hvblk hvl hvv (by omega))
  let s1 : State := { s0 with locals := s0.locals.upd 4 (.int ⟨32, false⟩ p) }
  have hs1 : ExS Gen.prog s0 (.set 4 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16))
      (.var 1) 4))) .normal s1 := ExS.set hv4
  have l0' : s1.locals 0 = some (.ptr wb 0) := by simp [s1, Locals.upd, l0]
  have l1' : s1.locals 1 = some (.int ⟨32, false⟩ cur) := by simp [s1, Locals.upd, l1]
  have l2' : s1.locals 2 = some (.f64 wd) := by simp [s1, Locals.upd, l2]
  have l3' : s1.locals 3 = some (.f64 ed) := by simp [s1, Locals.upd, l3]
  have l4' : s1.locals 4 = some (.int ⟨32, false⟩ p) := by simp [s1, Locals.upd]
  -- 5 := q = nxt[cur]
  have hfa8 : EvE Gen.prog s1 (.field (.var 0) 8) (.ptr wb 8) :=
    fa_at s1 (.var 0) wb 8 wblk (EvE.var l0') hw (by omega)
  have hld8 : load s1.mem .ptr (.ptr wb 8) = .ok (.ptr nb no) :=
    load_ptr_at_drop m wb 8 wblk nb no hw hnb hno (by omega) hc8
  have hnpv : EvE Gen.prog s1 (.load .ptr (.field (.var 0) 8)) (.ptr nb no) :=
    EvE.load hfa8 hld8
  have hidx5 : EvE Gen.prog s1 (.index (.load .ptr (.field (.var 0) 8)) (.var 1) 4)
      (.ptr nb (no + cur * 4)) :=
    EvE.index hnpv (EvE.var l1') (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      show (match m nb with
        | none => Res.ub
        | some blk => if no + cur * 4 ≤ blk.length then Res.ok (Val.ptr nb (no + cur * 4)) else Res.ub) = _
      rw [hnblk]
      dsimp only
      rw [if_pos (by omega)])
  have hv5 : EvE Gen.prog s1 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8))
      (.var 1) 4)) (.int ⟨32, false⟩ q) :=
    EvE.load hidx5 (load_u32_at m nb (no + cur * 4) nblk q hnblk hnl hnn (by omega))
  let s2 : State := { s1 with locals := s1.locals.upd 5 (.int ⟨32, false⟩ q) }
  have hs2 : ExS Gen.prog s1 (.set 5 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8))
      (.var 1) 4))) .normal s2 := ExS.set hv5
  have l0'' : s2.locals 0 = some (.ptr wb 0) := by simp [s2, Locals.upd, l0']
  have l1'' : s2.locals 1 = some (.int ⟨32, false⟩ cur) := by simp [s2, Locals.upd, l1']
  have l2'' : s2.locals 2 = some (.f64 wd) := by simp [s2, Locals.upd, l2']
  have l3'' : s2.locals 3 = some (.f64 ed) := by simp [s2, Locals.upd, l3']
  have l4'' : s2.locals 4 = some (.int ⟨32, false⟩ p) := by simp [s2, Locals.upd, l4']
  have l5'' : s2.locals 5 = some (.int ⟨32, false⟩ q) := by simp [s2, Locals.upd]
  -- the three tess_pt expression calls (read-only frame, ro := true)
  have hpt_p : EvE Gen.prog s2 (.call 47 [.var 0, .var 4]) (.ptr pb (po + 2 * p * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0'') (EvArgs.cons (EvE.var l4'') EvArgs.nil)) rfl rfl
      (tobj_tess_pt_refines m wb pb po p wblk pblk true hw hc0 hpb hpo (by omega) hpblk (by omega)
        (by omega))
  have hpt_c : EvE Gen.prog s2 (.call 47 [.var 0, .var 1]) (.ptr pb (po + 2 * cur * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0'') (EvArgs.cons (EvE.var l1'') EvArgs.nil)) rfl rfl
      (tobj_tess_pt_refines m wb pb po cur wblk pblk true hw hc0 hpb hpo (by omega) hpblk (by omega)
        (by omega))
  have hpt_n : EvE Gen.prog s2 (.call 47 [.var 0, .var 5]) (.ptr pb (po + 2 * q * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0'') (EvArgs.cons (EvE.var l5'') EvArgs.nil)) rfl rfl
      (tobj_tess_pt_refines m wb pb po q wblk pblk true hw hc0 hpb hpo (by omega) hpblk (by omega)
        (by omega))
  -- o := wind * orient2d(pt(p), pt(cur), pt(q))
  have horient : EvE Gen.prog s2 (.call 45 [.call 47 [.var 0, .var 4], .call 47 [.var 0, .var 1],
      .call 47 [.var 0, .var 5]]) (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)) :=
    EvE.call (EvArgs.cons hpt_p (EvArgs.cons hpt_c (EvArgs.cons hpt_n EvArgs.nil))) rfl rfl
      (orient_pts m pb pblk (po + 2 * p * 8) (po + 2 * cur * 8) (po + 2 * q * 8)
        a0 a1 b0 b1 c0 c1 true hpblk hpl hcl hql hA hB hC hbits)
  have hmul : EvE Gen.prog s2 (.bin .mul (some ⟨64, false⟩) (.var 2) (.call 45 [.call 47 [.var 0, .var 4],
      .call 47 [.var 0, .var 1], .call 47 [.var 0, .var 5]]))
      (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))) :=
    EvE.bin (EvE.var l2'') horient (evalBin_f64_mul wd _)
  let s3 : State := { s2 with locals := s2.locals.upd 6 (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))) }
  have hs3 : ExS Gen.prog s2 (.set 6 (.bin .mul (some ⟨64, false⟩) (.var 2) (.call 45 [.call 47 [.var 0, .var 4],
      .call 47 [.var 0, .var 1], .call 47 [.var 0, .var 5]]))) .normal s3 := ExS.set hmul
  have l0x : s3.locals 0 = some (.ptr wb 0) := by simp [s3, Locals.upd, l0'']
  have l1x : s3.locals 1 = some (.int ⟨32, false⟩ cur) := by simp [s3, Locals.upd, l1'']
  have l3x : s3.locals 3 = some (.f64 ed) := by simp [s3, Locals.upd, l3'']
  have l6x : s3.locals 6 = some (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))) := by
    simp [s3, Locals.upd]
  -- the comparison `o < -eps` and the conditional flag
  have hcmpv : EvE Gen.prog s3 (.bin .lt none (.var 6) (.un .neg ⟨64, false⟩ (.var 3)))
      (boolVal (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          || f64IsNaN (F64.negBits ed))
        && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          < f64Key (F64.negBits ed)))) :=
    EvE.bin (EvE.var l6x) (EvE.un (EvE.var l3x) (evalUn_f64_neg ed))
      (by simp [evalBin, isPtr, evalBinInt, binF64])
  generalize hcm : (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          || f64IsNaN (F64.negBits ed))
        && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          < f64Key (F64.negBits ed))) = CMP at hcmpv ⊢
  have key : ∀ (b : Bool), EvE Gen.prog s3
      (if b then Expr.const (.int ⟨32, true⟩ 1) else Expr.const (.int ⟨32, true⟩ 0))
      (.int ⟨32, true⟩ (if b then 1 else 0)) := by
    intro b
    cases b <;> exact EvE.const _
  have hcond := EvE.cond hcmpv (truthy_boolVal_cdx CMP) (key CMP)
  have hargs : EvArgs Gen.prog s3 [.var 0, .var 1, .cond (.bin .lt none (.var 6) (.un .neg ⟨64, false⟩
      (.var 3))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))]
      [.ptr wb 0, .int ⟨32, false⟩ cur, .int ⟨32, true⟩ (if CMP then 1 else 0)] :=
    EvArgs.cons (EvE.var l0x) (EvArgs.cons (EvE.var l1x) (EvArgs.cons hcond EvArgs.nil))
  -- the statement call to set_reflex with the flag
  obtain ⟨s'', hs'', hmem''⟩ := tobj_tess_set_reflex_refines m wb rb ro_ cur x
    (if CMP then 1 else 0) wblk rblk hw hwl hc24 hrb hro hrblk hrl hbyte hx (by omega)
  have hcall : ExS Gen.prog s3 (.call none 29 [.var 0, .var 1, .cond (.bin .lt none (.var 6)
      (.un .neg ⟨64, false⟩ (.var 3))) (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))])
      .normal { s3 with mem := s''.mem } :=
    ExS.call hargs rfl rfl hs'' (Or.inl rfl)
  refine ⟨{ s3 with mem := s''.mem }, ExS.seq (ExS.seq hs1 hs2) (ExS.seq hs3 hcall), ?_⟩
  show s''.mem = _
  rw [hmem'']
  cases CMP <;> simp

end Obj.C.Proofs
