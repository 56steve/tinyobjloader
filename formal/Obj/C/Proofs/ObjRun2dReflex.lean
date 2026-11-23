import Obj.C.Proofs.ObjUpdateReflex
import Obj.C.Proofs.ObjRun2dInit
namespace Obj.C.Proofs
open Obj.C Obj

/-- The per-iteration body of `tobj_tess_run2d_loop1`: `o = wind*orient(prv, cur, nxt)`,
    `flag = o < -eps`, `set_reflex(w, cur, flag)`, `count += flag`.  `prv[cur]` / `nxt[cur]` are read
    inline (locals 11 is the loop index, 9 the count). -/
def reflexIterBody : Stmt :=
  .seq (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 8) (.call 45 [
      (.call 47 [(.var 0), (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 11) 4))]),
      (.call 47 [(.var 0), (.var 11)]),
      (.call 47 [(.var 0), (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 11) 4))])])))
    (.seq (.set 13 (.cond (.bin .lt none (.var 12) (.un .neg ⟨64, false⟩ (.var 6)))
        (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0))))
      (.seq (.call none 29 [(.var 0), (.var 11), (.var 13)])
        (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9))
          (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 13))))))))

theorem loop1_eq : Gen.tobj_tess_run2d_loop1 =
    .loop (.ite (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) reflexIterBody .brk)
      (.set 11 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 11))
        (.const (.int ⟨32, false⟩ 1))))) := by
  rfl


/-- One iteration of `tobj_tess_run2d_loop1` (see `reflexIterBody`). -/
theorem reflex_iter_refines (m : Mem)
    (wb pb po nb no vb vo rb ro_ cur p q x wd ed c a0 a1 b0 b1 c0 c1 : Nat)
    (wblk pblk nblk vblk rblk : Block) (s : State)
    (hsm : s.mem = m) (hsro : s.ro = false)
    (l0 : s.locals 0 = some (.ptr wb 0)) (l9 : s.locals 9 = some (.int ⟨32, false⟩ c))
    (l11 : s.locals 11 = some (.int ⟨32, false⟩ cur))
    (l6 : s.locals 6 = some (.f64 ed)) (l8 : s.locals 8 = some (.f64 wd))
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
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64) (hcn : c + 1 < 4294967296)
    (hrl : ro_ + cur / 2 ^ 3 + 1 ≤ rblk.length)
    (hbyte : (rblk.drop (ro_ + cur / 2 ^ 3)).take 1 = encodeLE 1 x) (hx : x < 256) :
    ∃ s', ExS Gen.prog s reflexIterBody .normal s'
      ∧ s'.mem = m.upd rb (rblk.take (ro_ + cur / 2 ^ 3)
          ++ encodeLE 1 (if (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
                || f64IsNaN (F64.negBits ed))
              && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
                < f64Key (F64.negBits ed)))
            then x ||| 2 ^ (cur &&& 7) else x &&& (255 - 2 ^ (cur &&& 7)))
          ++ rblk.drop (ro_ + cur / 2 ^ 3 + 1))
      ∧ s'.locals 9 = some (.int ⟨32, false⟩ (c + (if (!(f64IsNaN (F64.mulBits wd
                (orient2dGen a0 a1 b0 b1 c0 c1)) || f64IsNaN (F64.negBits ed))
              && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
                < f64Key (F64.negBits ed))) then 1 else 0)))
      ∧ (∀ k, k ≠ 9 → k ≠ 12 → k ≠ 13 → s'.locals k = s.locals k)
      ∧ s'.ro = s.ro := by
  subst hsm
  obtain ⟨kA0, kA1, kB0, kB1, kC0, kC1⟩ := hbits
  have hw' : s.mem wb = some wblk := hw
  have hnm : s.mem nb = some nblk := hnblk
  have hvm : s.mem vb = some vblk := hvblk
  -- p = prv[cur]
  have hfa16 : EvE Gen.prog s (.field (.var 0) 16) (.ptr wb 16) :=
    fa_at s (.var 0) wb 16 wblk (EvE.var l0) hw' (by omega)
  have hld16 : load s.mem .ptr (.ptr wb 16) = .ok (.ptr vb vo) :=
    load_ptr_at_drop s.mem wb 16 wblk vb vo hw' hvb hvo (by omega) hc16
  have hpv : EvE Gen.prog s (.load .ptr (.field (.var 0) 16)) (.ptr vb vo) :=
    EvE.load hfa16 hld16
  have hidx4 : EvE Gen.prog s (.index (.load .ptr (.field (.var 0) 16)) (.var 11) 4)
      (.ptr vb (vo + cur * 4)) :=
    EvE.index hpv (EvE.var l11) (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      simp only [hvm]
      rw [if_pos (by omega), Nat.mul_comm])
  have hv4 : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16))
      (.var 11) 4)) (.int ⟨32, false⟩ p) :=
    EvE.load hidx4 (load_u32_at s.mem vb (vo + cur * 4) vblk p hvm hvl hvv (by omega))
  -- q = nxt[cur]
  have hfa8 : EvE Gen.prog s (.field (.var 0) 8) (.ptr wb 8) :=
    fa_at s (.var 0) wb 8 wblk (EvE.var l0) hw' (by omega)
  have hld8 : load s.mem .ptr (.ptr wb 8) = .ok (.ptr nb no) :=
    load_ptr_at_drop s.mem wb 8 wblk nb no hw' hnb hno (by omega) hc8
  have hnpv : EvE Gen.prog s (.load .ptr (.field (.var 0) 8)) (.ptr nb no) :=
    EvE.load hfa8 hld8
  have hidx5 : EvE Gen.prog s (.index (.load .ptr (.field (.var 0) 8)) (.var 11) 4)
      (.ptr nb (no + cur * 4)) :=
    EvE.index hnpv (EvE.var l11) (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      simp only [hnm]
      rw [if_pos (by omega), Nat.mul_comm])
  have hv5 : EvE Gen.prog s (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8))
      (.var 11) 4)) (.int ⟨32, false⟩ q) :=
    EvE.load hidx5 (load_u32_at s.mem nb (no + cur * 4) nblk q hnm hnl hnn (by omega))
  -- the three points
  have hptP := tobj_tess_pt_refines s.mem wb pb po p wblk pblk true hw hc0 hpb hpo (by omega) hpblk (by omega) (by omega)
  have hptC := tobj_tess_pt_refines s.mem wb pb po cur wblk pblk true hw hc0 hpb hpo (by omega) hpblk (by omega) (by omega)
  have hptN := tobj_tess_pt_refines s.mem wb pb po q wblk pblk true hw hc0 hpb hpo (by omega) hpblk (by omega) (by omega)
  have horP := orient_pts s.mem pb pblk (po + 2 * p * 8) (po + 2 * cur * 8) (po + 2 * q * 8)
    a0 a1 b0 b1 c0 c1 true hpblk hpl hcl hql hA hB hC ⟨kA0, kA1, kB0, kB1, kC0, kC1⟩
  have hpp : EvE Gen.prog s (.call 47 [.var 0, .load (.int ⟨32, false⟩) (.index (.load .ptr
      (.field (.var 0) 16)) (.var 11) 4)]) (.ptr pb (po + 2 * p * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0) (EvArgs.cons hv4 EvArgs.nil)) rfl rfl hptP
  have hpc : EvE Gen.prog s (.call 47 [.var 0, .var 11]) (.ptr pb (po + 2 * cur * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var l11) EvArgs.nil)) rfl rfl hptC
  have hpn : EvE Gen.prog s (.call 47 [.var 0, .load (.int ⟨32, false⟩) (.index (.load .ptr
      (.field (.var 0) 8)) (.var 11) 4)]) (.ptr pb (po + 2 * q * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0) (EvArgs.cons hv5 EvArgs.nil)) rfl rfl hptN
  have horient : EvE Gen.prog s (.call 45 [.call 47 [.var 0, .load (.int ⟨32, false⟩) (.index
      (.load .ptr (.field (.var 0) 16)) (.var 11) 4)], .call 47 [.var 0, .var 11],
      .call 47 [.var 0, .load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8))
        (.var 11) 4)]]) (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)) :=
    EvE.call (EvArgs.cons hpp (EvArgs.cons hpc (EvArgs.cons hpn EvArgs.nil))) rfl rfl horP
  have h12 : EvE Gen.prog s (.bin .mul (some ⟨64, false⟩) (.var 8) (.call 45 [.call 47
      [.var 0, .load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 11) 4)],
      .call 47 [.var 0, .var 11], .call 47 [.var 0, .load (.int ⟨32, false⟩) (.index
        (.load .ptr (.field (.var 0) 8)) (.var 11) 4)]]))
      (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))) :=
    EvE.bin (EvE.var l8) horient (evalBin_f64_mul wd _)
  let sA : State := { s with locals := s.locals.upd 12 (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))) }
  have hsA : ExS Gen.prog s (.set 12 (.bin .mul (some ⟨64, false⟩) (.var 8) (.call 45 [.call 47
      [.var 0, .load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 11) 4)],
      .call 47 [.var 0, .var 11], .call 47 [.var 0, .load (.int ⟨32, false⟩) (.index
        (.load .ptr (.field (.var 0) 8)) (.var 11) 4)]]))) .normal sA := ExS.set h12
  have l0A : sA.locals 0 = some (.ptr wb 0) := by simp [sA, Locals.upd, l0]
  have l6A : sA.locals 6 = some (.f64 ed) := by simp [sA, Locals.upd, l6]
  have l8A : sA.locals 8 = some (.f64 wd) := by simp [sA, Locals.upd, l8]
  have l9A : sA.locals 9 = some (.int ⟨32, false⟩ c) := by simp [sA, Locals.upd, l9]
  have l11A : sA.locals 11 = some (.int ⟨32, false⟩ cur) := by simp [sA, Locals.upd, l11]
  have l12A : sA.locals 12 = some (.f64 (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))) := by
    simp [sA, Locals.upd]
  -- o < -eps
  have hcmpv : EvE Gen.prog sA (.bin .lt none (.var 12) (.un .neg ⟨64, false⟩ (.var 6)))
      (boolVal (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          || f64IsNaN (F64.negBits ed))
        && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          < f64Key (F64.negBits ed)))) :=
    EvE.bin (EvE.var l12A) (EvE.un (EvE.var l6A) (evalUn_f64_neg ed))
      (by simp [evalBin, isPtr, evalBinInt, binF64])
  generalize hcm : (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          || f64IsNaN (F64.negBits ed))
        && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
          < f64Key (F64.negBits ed))) = CMP at hcmpv ⊢
  have key : ∀ (b : Bool), EvE Gen.prog sA
      (if b then Expr.const (.int ⟨32, true⟩ 1) else Expr.const (.int ⟨32, true⟩ 0))
      (.int ⟨32, true⟩ (if b then 1 else 0)) := by
    intro b
    cases b <;> exact EvE.const _
  have hcond := EvE.cond hcmpv (truthy_boolVal_cdx CMP) (key CMP)
  let sB : State := { sA with locals := sA.locals.upd 13 (.int ⟨32, true⟩ (if CMP then 1 else 0)) }
  have hsB : ExS Gen.prog sA (.set 13 (.cond (.bin .lt none (.var 12) (.un .neg ⟨64, false⟩ (.var 6)))
      (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨32, true⟩ 0)))) .normal sB := ExS.set hcond
  have l0B : sB.locals 0 = some (.ptr wb 0) := by simp [sB, Locals.upd, l0A]
  have l11B : sB.locals 11 = some (.int ⟨32, false⟩ cur) := by simp [sB, Locals.upd, l11A]
  have l13B : sB.locals 13 = some (.int ⟨32, true⟩ (if CMP then 1 else 0)) := by
    simp [sB, Locals.upd]
  -- set_reflex(w, cur, flag)
  obtain ⟨s'', hs'', hmem''⟩ := tobj_tess_set_reflex_refines s.mem wb rb ro_ cur x
    (if CMP then 1 else 0) wblk rblk hw hwl hc24 hrb hro hrblk hrl hbyte hx (by omega)
  have hargs : EvArgs Gen.prog sB [.var 0, .var 11, .var 13]
      [.ptr wb 0, .int ⟨32, false⟩ cur, .int ⟨32, true⟩ (if CMP then 1 else 0)] :=
    EvArgs.cons (EvE.var l0B) (EvArgs.cons (EvE.var l11B) (EvArgs.cons (EvE.var l13B) EvArgs.nil))
  have hcall : ExS Gen.prog sB (.call none 29 [.var 0, .var 11, .var 13]) .normal
      { sB with mem := s''.mem } :=
    ExS.call hargs rfl rfl (by have hsBro : sB.ro = false := hsro; rw [hsBro]; exact hs'') (Or.inl rfl)
  -- count += flag
  let sC : State := { sB with mem := s''.mem }
  have l9C : sC.locals 9 = some (.int ⟨32, false⟩ c) := by simp [sC, sB, Locals.upd, l9A]
  have hc9 : EvE Gen.prog sC (.cast ⟨32, false⟩ (.var 9)) (.int ⟨32, false⟩ c) :=
    EvE.cast (EvE.var l9C) (cast_u32 c (by omega))
  have hc13 : EvE Gen.prog sC (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 13)))
      (.int ⟨32, false⟩ (if CMP then 1 else 0)) := by
    have hl13C : sC.locals 13 = some (.int ⟨32, true⟩ (if CMP then 1 else 0)) := by
      simp [sC, sB, Locals.upd]
    exact EvE.cast (EvE.cast (EvE.var hl13C) (cast_u32_i32_const _ (by cases CMP <;> simp)))
      (cast_u32 _ (by cases CMP <;> simp))
  have hadd : EvE Gen.prog sC (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 9))
      (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 13)))) (.int ⟨32, false⟩ (c + (if CMP then 1 else 0))) :=
    EvE.bin hc9 hc13 (add_u32 _ _ (by cases CMP <;> simp <;> omega))
  have hset9 : EvE Gen.prog sC (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩
      (.var 9)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 13)))))
      (.int ⟨32, false⟩ (c + (if CMP then 1 else 0))) :=
    EvE.cast hadd (cast_u32 _ (by cases CMP <;> simp <;> omega))
  have hs9 : ExS Gen.prog sC (.set 9 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩
      (.var 9)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.var 13)))))) .normal
      { sC with locals := sC.locals.upd 9 (.int ⟨32, false⟩ (c + (if CMP then 1 else 0))) } :=
    ExS.set hset9
  refine ⟨{ sC with locals := sC.locals.upd 9 (.int ⟨32, false⟩ (c + (if CMP then 1 else 0))) },
    ?_, ?_, ?_, ?_, rfl⟩
  · exact ExS.seq hsA (ExS.seq hsB (ExS.seq hcall hs9))
  · simp only [sC]
    rw [hmem'']
    cases CMP <;> simp
  · simp [Locals.upd]
  · intro k hk9 hk12 hk13
    simp [sC, sB, sA, Locals.upd, hk9, hk12, hk13]

end Obj.C.Proofs
