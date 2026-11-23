import Obj.C.Proofs.ObjTessCoreScratchCap
import Obj.C.Proofs.ObjTessWorkBind
namespace Obj.C.Proofs
open Obj.C Obj

/-- The `core_d` body prefix up to the work-bind call, followed by the continuation `T`
    (generated `Gen.tobj_tess_polygon_core_d` order): S1-S4, I1, set 2, I2, set 3 + loop 0,
    set 4, set 5, I3, set 6, set 7, I4, set 8, set 9, set 10, call 51.

    The `is_finite` prepass loop is a parameter: the single-precision
    `polygon_core_f` body uses `…_core_f_loop0` (4-byte `.f32` read) where the
    `_d` body uses `…_core_d_loop0` (8-byte `.f64`), and that leaf is the *only*
    difference between the two generated bodies. -/
def corePrefixWith (loop0 : Stmt) (T : Stmt) : Stmt :=
  .seq (.store .ptr (.field (.var 1) 0) (.const .null))
  (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 8) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
  (.seq (.store (.int ⟨32, true⟩) (.field (.var 1) 12) (.const (.int ⟨32, true⟩ 0)))
  (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))
  (.seq (.ite (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
  (.seq (.set 2 (.load (.int ⟨32, false⟩) (.field (.var 0) 8)))
  (.seq (.ite (.bin .lt (some ⟨32, false⟩) (.var 2) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
  (.seq (.seq (.set 3 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) loop0)
  (.seq (.set 4 (.bin .sub (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 2))))
  (.seq (.set 5 (.bin .mul (some ⟨32, false⟩) (.var 4) (.const (.int ⟨32, false⟩ 3))))
  (.seq (.ite (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (.bin .lt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))))) .skip)
  (.seq (.set 6 (.load .ptr (.field (.var 0) 32)))
  (.seq (.set 7 (.call Gen.fid_tobj_tess_scratch_size [(.var 2)]))
  (.seq (.ite (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3)))))) .skip)
  (.seq (.set 8 (.load .ptr (.field (.var 0) 48)))
  (.seq (.set 9 (.var 8))
  (.seq (.set 10 (.call Gen.fid_tobj_tess_align [(.const (.int ⟨64, false⟩ 32)), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))]))
  (.seq (.call none Gen.fid_tobj_tess_work_bind [(.var 9), (.index (.var 8) (.var 10) 1), (.var 7), (.var 2)])
    T)))))))))))))))))


/-- `corePrefix` at the `_d` prepass loop. -/
def corePrefix (T : Stmt) : Stmt := corePrefixWith Gen.tobj_tess_polygon_core_d_loop0 T

/-- `call` with the callee returning a value that is discarded (`dst = none`). -/
theorem ExS.call_ret_none {p : Prog} {s : State} {f args vs fn v s'} (hargs : EvArgs p s args vs)
    (hf : p f = some fn) (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body (.ret (some v)) s') :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  refine ⟨max K1 K2 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [execStmt, h1 m (by omega), Res.bind_eq, Res.bind_ok, hf, hlen, ite_true,
    h2 m (by omega)]
  rfl

theorem core_d_prefix_to_bind (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 8 * (3 * n) ≤ pblk.length)
    (hcell : ∀ i, i < 3 * n → (pblk.drop (i * 8)).take 8 = encodeLE 8 (gp i))
    (hgb : ∀ i, gp i < 2 ^ 64) (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (T : Stmt) (o : Outcome) (Q : State → Prop)
    (hT : ∀ s16 : State, s16.ro = false →
      (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) →
      s16.locals 0 = some (.ptr db 0) → s16.locals 1 = some (.ptr rb 0) →
      s16.locals 2 = some (.int ⟨32, false⟩ n) → s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) →
      s16.locals 6 = some (.ptr ob oo) → s16.locals 9 = some (.ptr sb 0) →
      (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) →
      (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length) →
      ∃ s', ExS Gen.prog s16 T o s' ∧ Q s') :
    ∃ s', ExS Gen.prog s (corePrefix T) o s' ∧ Q s' := by
  -- S1: result->out = NULL (8-byte pointer at 0)
  have ha1 : EvE Gen.prog s (.field (.var 1) 0) (.ptr rb 0) :=
    fa_at s (.var 1) rb 0 rblk (EvE.var l1) hrb (by omega)
  obtain ⟨s1, h1, hm1, hr1, lk1⟩ :=
    store_ptrv_exs s (.field (.var 1) 0) (.const .null) rb 0 .null rblk ha1
      (EvE.const _) hrb (by omega) hro
  have hr1' : s1.mem rb = some (rblk.take 0 ++ encodeLE 8 (ptrPack .null) ++ rblk.drop (0 + 8)) := by
    rw [hm1]; exact Mem.upd_same _ _ _
  have l0_1 : s1.locals 0 = some (.ptr db 0) := by rw [lk1]; exact l0
  have l1_1 : s1.locals 1 = some (.ptr rb 0) := by rw [lk1]; exact l1
  have hdb1 : s1.mem db = some dblk := by rw [hm1, Mem.upd_ne _ _ hne]; exact hdb
  -- S2: result->n_cap-ish (u32 at 8) = 0
  have ha2 : EvE Gen.prog s1 (.field (.var 1) 8) (.ptr rb 8) :=
    fa_at s1 (.var 1) rb 8 _ (EvE.var l1_1) hr1' (by simp)
  have hv2 : EvE Gen.prog s1 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by omega))
  obtain ⟨s2, h2, hm2, hr2, lk2⟩ :=
    store_intK_exs s1 ⟨32, false⟩ 4 rfl (.field (.var 1) 8) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))
      rb 8 _ 0 ha2 hv2 hr1' (by simp; omega) (by rw [hr1, hro])
  have hr2' : s2.mem rb = some (((rblk.take 0 ++ encodeLE 8 (ptrPack .null) ++ rblk.drop (0 + 8))).take 8
      ++ encodeLE 4 0 ++ (rblk.take 0 ++ encodeLE 8 (ptrPack .null) ++ rblk.drop (0 + 8)).drop (8 + 4)) := by
    rw [hm2]; exact Mem.upd_same _ _ _
  have hro1 : s1.ro = false := by rw [hr1, hro]
  have hro2 : s2.ro = false := by rw [hr2, hro1]
  have lR1 : (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk).length = rblk.length :=
    wk_len rblk _ 0 8 (encodeLE_length 8 _) (by omega)
  have lR2 : (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)).length = rblk.length :=
    (wk_len (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) _ 8 4 (encodeLE_length 4 _) (by rw [lR1]; omega)).trans lR1
  have hR1 : s1.mem rb = some (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) := by rw [hm1]; exact Mem.upd_same _ _ _
  have hR2 : s2.mem rb = some (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) := by rw [hm2]; exact Mem.upd_same _ _ _
  have l1_2 : s2.locals 1 = some (.ptr rb 0) := by rw [lk2, lk1]; exact l1
  -- S3: (i32 at 12) = 0
  have ha3 : EvE Gen.prog s2 (.field (.var 1) 12) (.ptr rb 12) :=
    fa_at s2 (.var 1) rb 12 _ (EvE.var l1_2) hR2 (by rw [lR2]; omega)
  have hv3 : EvE Gen.prog s2 (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) := EvE.const _
  obtain ⟨s3, h3, hm3, hr3, lk3⟩ :=
    store_intK_exs s2 ⟨32, true⟩ 4 rfl (.field (.var 1) 12) (.const (.int ⟨32, true⟩ 0))
      rb 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) 0 ha3 hv3 hR2 (by rw [lR2]; omega) hro2
  have hro3 : s3.ro = false := by rw [hr3, hro2]
  have hR3 : s3.mem rb = some (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) := by rw [hm3]; exact Mem.upd_same _ _ _
  have l1_3 : s3.locals 1 = some (.ptr rb 0) := by rw [lk3]; exact l1_2
  have lR3 : (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))).length = rblk.length :=
    (wk_len (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) _ 12 4 (encodeLE_length 4 _) (by rw [lR2]; omega)).trans lR2
  -- S4: (u32 at 16) = 2
  have ha4 : EvE Gen.prog s3 (.field (.var 1) 16) (.ptr rb 16) :=
    fa_at s3 (.var 1) rb 16 _ (EvE.var l1_3) hR3 (by rw [lR3]; omega)
  have hv4 : EvE Gen.prog s3 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) (.int ⟨32, false⟩ 2) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 2 (by omega))
  obtain ⟨s4, h4, hm4, hr4, lk4⟩ :=
    store_intK_exs s3 ⟨32, false⟩ 4 rfl (.field (.var 1) 16)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))) rb 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) 2 ha4 hv4 hR3
      (by rw [lR3]; omega) hro3
  have hro4 : s4.ro = false := by rw [hr4, hro3]
  have hR4 : s4.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm4]; exact Mem.upd_same _ _ _
  have lR4 : (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))).length = rblk.length :=
    (wk_len (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) _ 16 4 (encodeLE_length 4 _) (by rw [lR3]; omega)).trans lR3
  have hdb4 : s4.mem db = some dblk := by
    rw [hm4, Mem.upd_ne _ _ hne, hm3, Mem.upd_ne _ _ hne, hm2, Mem.upd_ne _ _ hne, hm1,
      Mem.upd_ne _ _ hne]
    exact hdb
  have l0_4 : s4.locals 0 = some (.ptr db 0) := by rw [lk4, lk3, lk2, lk1]; exact l0
  -- the guard `!desc || !desc->points` : true (points is NULL)
  -- I1 (desc->points non-NULL: guard not taken)
  have hld : load s4.mem .ptr (.ptr db 0) = .ok (.ptr pb 0) :=
    load_ptr_at_drop s4.mem db 0 dblk pb 0 hdb4 hpbb (by omega) (by omega) hpts
  have hP : EvE Gen.prog s4 (.load .ptr (.field (.var 0) 0)) (.ptr pb 0) :=
    EvE.load (fa_at s4 (.var 0) db 0 dblk (EvE.var l0_4) hdb4 (by omega)) hld
  have hV0 : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.var 0)) (boolVal false) :=
    EvE.un (EvE.var l0_4) (by simp [evalUn, truthy, boolVal])
  have hN : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0)))
      (boolVal false) :=
    EvE.un hP (by simp [evalUn, truthy, boolVal])
  have hC : EvE Gen.prog s4 (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0)))) (boolVal false) :=
    EvE.lor_false hV0 (by simp [truthy, boolVal]) hN (by simp [truthy, boolVal])
  have hI1 : ExS Gen.prog s4 (.ite (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
      .normal s4 :=
    ExS.ite hC (truthy_boolVal_cdx false) ExS.skip
  -- set 2 := desc->n
  have ha8 : EvE Gen.prog s4 (.field (.var 0) 8) (.ptr db 8) :=
    fa_at s4 (.var 0) db 8 dblk (EvE.var l0_4) hdb4 (by omega)
  have hld2 : load s4.mem (.int ⟨32, false⟩) (.ptr db 8) = .ok (.int ⟨32, false⟩ n) :=
    load_u32_at s4.mem db 8 dblk n hdb4 (by omega) hnb hnlt
  obtain ⟨s5, h5, hm5, hr5, l2_5, k5⟩ :=
    set1_exs 2 (.load (.int ⟨32, false⟩) (.field (.var 0) 8)) (.int ⟨32, false⟩ n) s4
      (EvE.load ha8 hld2)
  have hro5 : s5.ro = false := by rw [hr5, hro4]
  have l0_5 : s5.locals 0 = some (.ptr db 0) := (k5 0 (by omega)).trans l0_4
  have l1_4 : s4.locals 1 = some (.ptr rb 0) := by rw [lk4, lk3, lk2, lk1]; exact l1
  have l1_5 : s5.locals 1 = some (.ptr rb 0) := (k5 1 (by omega)).trans l1_4
  have hdb5 : s5.mem db = some dblk := by rw [hm5]; exact hdb4
  -- I2: n < 3 is false
  have hL : EvE Gen.prog s5 (.bin .lt (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (boolVal (decide (n < 3))) :=
    EvE.bin (EvE.var l2_5) (EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega)))
      (u32_lt_val n 3 hnlt (by omega))
  have hf3 : decide (n < 3) = false := by simpa using hn3
  have hI2 : ExS Gen.prog s5 (.ite (.bin .lt (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
      .normal s5 := by
    refine ExS.ite hL (truthy_boolVal_cdx _) ?_
    rw [hf3]
    exact ExS.skip
  -- set 3 := 0, then the is_finite prepass loop
  have hz : EvE Gen.prog s5 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨32, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_zero)
  obtain ⟨s6, h6, hm6, hr6, l3_6, k6⟩ := set1_exs 3 _ _ s5 hz
  have hro6 : s6.ro = false := by rw [hr6, hro5]
  have l0_6 : s6.locals 0 = some (.ptr db 0) := (k6 0 (by omega)).trans l0_5
  have l2_6 : s6.locals 2 = some (.int ⟨32, false⟩ n) := (k6 2 (by omega)).trans l2_5
  have hdb6 : s6.mem db = some dblk := by rw [hm6]; exact hdb5
  have hpb6 : s6.mem pb = some pblk := by
    rw [hm6, hm5, hm4, Mem.upd_ne _ _ hpbrb, hm3, Mem.upd_ne _ _ hpbrb, hm2, Mem.upd_ne _ _ hpbrb,
      hm1, Mem.upd_ne _ _ hpbrb]
    exact hpb
  obtain ⟨sL, hloop, l3L, hmL, hroL, hfrL⟩ :=
    core_d_loop0_ok s6 db pb n dblk pblk gp l0_6 l2_6 l3_6 hdb6 (by omega) hpts hpb6 hpbl hpbb
      hcell hgb hfin hn3big hro6
  have l0_L : sL.locals 0 = some (.ptr db 0) := (hfrL 0 (by omega)).trans l0_6
  have l2_L : sL.locals 2 = some (.int ⟨32, false⟩ n) := (hfrL 2 (by omega)).trans l2_6
  have hdbL : sL.mem db = some dblk := by rw [hmL]; exact hdb6
  -- set 4 := n - 2 ; set 5 := (n - 2) * 3
  have hs4 : EvE Gen.prog sL (.bin .sub (some ⟨32, false⟩) (.var 2) (.const (.int ⟨32, false⟩ 2)))
      (.int ⟨32, false⟩ (n - 2)) :=
    EvE.bin (EvE.var l2_L) (EvE.const _) (u32_sub_val' n 2 (by omega))
  obtain ⟨s7, h7, hm7, hr7, l4_7, k7⟩ := set1_exs 4 _ _ sL hs4
  have l2_7 : s7.locals 2 = some (.int ⟨32, false⟩ n) := (k7 2 (by omega)).trans l2_L
  have hs5 : EvE Gen.prog s7 (.bin .mul (some ⟨32, false⟩) (.var 4) (.const (.int ⟨32, false⟩ 3)))
      (.int ⟨32, false⟩ ((n - 2) * 3)) :=
    EvE.bin (EvE.var l4_7) (EvE.const _) (u32_mul_val (n - 2) 3 (by omega) (by omega) (by omega))
  obtain ⟨s8, h8, hm8, hr8, l5_8, k8⟩ := set1_exs 5 _ _ s7 hs5
  have hro8 : s8.ro = false := by rw [hr8, hr7, hroL]
  have hm8db : s8.mem = s4.mem := by rw [hm8, hm7, hmL, hm6, hm5]
  have hR4_8 : s8.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm8db]; exact hR4
  have hdb8 : s8.mem db = some dblk := by rw [hm8db]; exact hdb4
  have l0_8 : s8.locals 0 = some (.ptr db 0) := (k8 0 (by omega)).trans ((k7 0 (by omega)).trans l0_L)
  have l1_6 : s6.locals 1 = some (.ptr rb 0) := (k6 1 (by omega)).trans l1_5
  have l1_L : sL.locals 1 = some (.ptr rb 0) := (hfrL 1 (by omega)).trans l1_6
  have l1_7 : s7.locals 1 = some (.ptr rb 0) := (k7 1 (by omega)).trans l1_L
  have l1_8 : s8.locals 1 = some (.ptr rb 0) := (k8 1 (by omega)).trans l1_7
  have l5_8' : s8.locals 5 = some (.int ⟨32, false⟩ ((n - 2) * 3)) := l5_8
  have hO : EvE Gen.prog s8 (.load .ptr (.field (.var 0) 32)) (.ptr ob oo) :=
    EvE.load (fa_at s8 (.var 0) db 32 dblk (EvE.var l0_8) hdb8 (by omega))
      (load_ptr_at_drop s8.mem db 32 dblk ob oo hdb8 hob hoo (by omega) hout)
  have hnO : EvE Gen.prog s8 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (boolVal false) :=
    EvE.un hO (by simp [evalUn, truthy, boolVal])
  have hV40 : EvE Gen.prog s8 (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.int ⟨32, false⟩ c) :=
    EvE.load (fa_at s8 (.var 0) db 40 dblk (EvE.var l0_8) hdb8 (by omega))
      (load_u32_at s8.mem db 40 dblk c hdb8 (by omega) hcap hclt)
  have hlt5 : EvE Gen.prog s8 (.bin .lt (some ⟨32, false⟩)
      (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)) (boolVal (decide (c < (n - 2) * 3))) :=
    EvE.bin hV40 (EvE.var l5_8') (u32_lt_val c ((n - 2) * 3) hclt (by omega))
  have hI3c : EvE Gen.prog s8 (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (.bin .lt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)))
      (boolVal (decide (c < (n - 2) * 3))) :=
    EvE.lor_false hnO (by simp [truthy, boolVal]) hlt5 (truthy_boolVal_cdx _)
  -- I3 (not taken): out_tri_cap >= (n-2)*3
  have hf3 : decide (c < (n - 2) * 3) = false := by simp; omega
  have hI3skip : ExS Gen.prog s8 (.ite (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 32)))
      (.bin .lt (some ⟨32, false⟩) (.load (.int ⟨32, false⟩) (.field (.var 0) 40)) (.var 5)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16)
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))))
      .skip) .normal s8 := by
    refine ExS.ite hI3c (truthy_boolVal_cdx _) ?_
    rw [hf3]
    exact ExS.skip
  -- set 6 := desc->out_tri (non-NULL)
  obtain ⟨s10, h10, hm10, hr10, l6_10, k10⟩ := set1_exs 6 _ _ s8 hO
  have hro10 : s10.ro = false := by rw [hr10, hro8]
  have hm10db : s10.mem = s4.mem := by rw [hm10, hm8db]
  have hdb10 : s10.mem db = some dblk := by rw [hm10db]; exact hdb4
  have l0_10 : s10.locals 0 = some (.ptr db 0) := (k10 0 (by omega)).trans l0_8
  have l1_10 : s10.locals 1 = some (.ptr rb 0) := (k10 1 (by omega)).trans l1_8
  have l2_10 : s10.locals 2 = some (.int ⟨32, false⟩ n) :=
    (k10 2 (by omega)).trans ((k8 2 (by omega)).trans ((k7 2 (by omega)).trans l2_L))
  -- set 7 := scratch_size(n)
  have hcall13 : EvE Gen.prog s10 (.call Gen.fid_tobj_tess_scratch_size [.var 2])
      (.int u64 (scratchRef n)) :=
    tobj_tess_scratch_size_call s10 (.var 2) n (EvE.var l2_10) hnlt
  obtain ⟨s11, h11, hm11, hr11, l7_11, k11⟩ := set1_exs 7 _ _ s10 hcall13
  have hro11 : s11.ro = false := by rw [hr11, hro10]
  have hm11db : s11.mem = s4.mem := by rw [hm11, hm10db]
  have hR4_11 : s11.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm11db]; exact hR4
  have hdb11 : s11.mem db = some dblk := by rw [hm11db]; exact hdb4
  have l0_11 : s11.locals 0 = some (.ptr db 0) := (k11 0 (by omega)).trans l0_10
  have l1_11 : s11.locals 1 = some (.ptr rb 0) := (k11 1 (by omega)).trans l1_10
  -- I4: scratch pointer NULL -> store 3, return 3
  -- sb block is untouched by the result stores and the loop
  have hs4sb : s4.mem sb = some sblk := by
    rw [hm4, Mem.upd_ne _ _ hsbrb, hm3, Mem.upd_ne _ _ hsbrb, hm2, Mem.upd_ne _ _ hsbrb,
      hm1, Mem.upd_ne _ _ hsbrb]
    exact hs
  have hsm11 : s11.mem sb = some sblk := by rw [hm11db]; exact hs4sb
  have l2_11 : s11.locals 2 = some (.int ⟨32, false⟩ n) := (k11 2 (by omega)).trans l2_10
  -- I4 (not taken): scratch pointer non-NULL and capacity >= need
  have hSp : EvE Gen.prog s11 (.load .ptr (.field (.var 0) 48)) (.ptr sb 0) :=
    EvE.load (fa_at s11 (.var 0) db 48 dblk (EvE.var l0_11) hdb11 (by omega))
      (load_ptr_at_drop s11.mem db 48 dblk sb 0 hdb11 hsb (by omega) (by omega) hsptr)
  have hnS : EvE Gen.prog s11 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (boolVal false) :=
    EvE.un hSp (by simp [evalUn, truthy, boolVal])
  have hV56 : EvE Gen.prog s11 (.load (.int ⟨64, false⟩) (.field (.var 0) 56))
      (.int ⟨64, false⟩ cs) :=
    EvE.load (fa_at s11 (.var 0) db 56 dblk (EvE.var l0_11) hdb11 (by omega))
      (load_u64_at_cdx s11.mem db 56 dblk cs hdb11 (by omega) hscap hcsb)
  have hlt7 : EvE Gen.prog s11 (.bin .lt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7))
      (boolVal (decide (cs < scratchRef n))) :=
    EvE.bin hV56 (EvE.var l7_11) (u64_lt_val cs (scratchRef n))
  have hI4c : EvE Gen.prog s11 (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7)))
      (boolVal (decide (cs < scratchRef n))) :=
    EvE.lor_false hnS (by simp [truthy, boolVal]) hlt7 (truthy_boolVal_cdx _)
  have hF : decide (cs < scratchRef n) = false := by
    rw [decide_eq_false_iff_not]; omega
  have hI4skip : ExS Gen.prog s11 (.ite (.lor (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 48)))
      (.bin .lt (some ⟨64, false⟩) (.load (.int ⟨64, false⟩) (.field (.var 0) 56)) (.var 7)))
      (.seq (.store (.int ⟨32, false⟩) (.field (.var 1) 16)
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
        (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))))
      .skip) .normal s11 := by
    refine ExS.ite hI4c (truthy_boolVal_cdx _) ?_
    rw [hF]
    exact ExS.skip
  -- set 8 := desc->scratch (= sb, 0)
  obtain ⟨s13, h13, hm13, hr13, l8_13, k13⟩ := set1_exs 8 (.load .ptr (.field (.var 0) 48))
    (.ptr sb 0) s11 hSp
  have hro13 : s13.ro = false := by rw [hr13, hro11]
  have hm13db : s13.mem = s4.mem := by rw [hm13, hm11db]
  have hsm13 : s13.mem sb = some sblk := by rw [hm13db]; exact hs4sb
  have l2_13 : s13.locals 2 = some (.int ⟨32, false⟩ n) := (k13 2 (by omega)).trans l2_11
  have l7_13 : s13.locals 7 = some (.int ⟨64, false⟩ (scratchRef n)) :=
    (k13 7 (by omega)).trans l7_11
  -- set 9 := w (= sb, 0)
  obtain ⟨s14, h14, hm14, hr14, l9_14, k14⟩ := set1_exs 9 (.var 8) (.ptr sb 0) s13
    (EvE.var l8_13)
  have hro14 : s14.ro = false := by rw [hr14, hro13]
  have hsm14 : s14.mem sb = some sblk := by rw [hm14]; exact hsm13
  have l2_14 : s14.locals 2 = some (.int ⟨32, false⟩ n) := (k14 2 (by omega)).trans l2_13
  have l7_14 : s14.locals 7 = some (.int ⟨64, false⟩ (scratchRef n)) :=
    (k14 7 (by omega)).trans l7_13
  have l8_14 : s14.locals 8 = some (.ptr sb 0) := (k14 8 (by omega)).trans l8_13
  -- set 10 := align(32, 16) = 32 + ...
  have hal : EvE Gen.prog s14 (.call Gen.fid_tobj_tess_align
      [(.const (.int ⟨64, false⟩ 32)), (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU 32 16)) :=
    tobj_tess_align_call s14 _ _ 32 16 (EvE.const _)
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  obtain ⟨s15, h15, hm15, hr15, l10_15, k15⟩ := set1_exs 10 _ _ s14 hal
  have hro15 : s15.ro = false := by rw [hr15, hro14]
  have hsm15 : s15.mem sb = some sblk := by rw [hm15]; exact hsm14
  have l2_15 : s15.locals 2 = some (.int ⟨32, false⟩ n) := (k15 2 (by omega)).trans l2_14
  have l7_15 : s15.locals 7 = some (.int ⟨64, false⟩ (scratchRef n)) :=
    (k15 7 (by omega)).trans l7_14
  have l8_15 : s15.locals 8 = some (.ptr sb 0) := (k15 8 (by omega)).trans l8_14
  have l9_15 : s15.locals 9 = some (.ptr sb 0) := (k15 9 (by omega)).trans (by
    simpa using l9_14)
  -- call 51: work_bind(w = (sb,0), scratch = (sb, 0 + align(32,16)), need, n)
  have hbnd : 0 + alignU 32 16 ≤ sblk.length := by
    unfold scratchRef at hsblk; omega
  have hargs : EvArgs Gen.prog s15 [.var 9, .index (.var 8) (.var 10) 1, .var 7, .var 2]
      [.ptr sb 0, .ptr sb (0 + alignU 32 16), .int ⟨64, false⟩ (scratchRef n),
        .int ⟨32, false⟩ n] :=
    EvArgs.cons (EvE.var l9_15)
      (EvArgs.cons (idxU_at s15 (.var 8) (.var 10) sb 0 (alignU 32 16) sblk (EvE.var l8_15)
          (EvE.var l10_15) hsm15 (by omega))
        (EvArgs.cons (EvE.var l7_15) (EvArgs.cons (EvE.var l2_15) EvArgs.nil)))
  have a32 : alignU 32 16 = 32 := by decide
  have hsizeB : scratchRef n < 18446744073709551616 := by
    have b0 := alignU_le 32 16
    have b1 := alignU_le (n * 2 * 8) 16
    have b2 := alignU_le (n * 4) 16
    have b3 := alignU_le ((n + 7) / 8) 16
    unfold scratchRef
    omega
  let sW : State := ⟨frameLocals Gen.tobj_tess_work_bind.params
      [.ptr sb 0, .ptr sb (0 + alignU 32 16), .int ⟨64, false⟩ (scratchRef n),
        .int ⟨32, false⟩ n], s15.mem, s15.ro⟩
  have lw0 : sW.locals 0 = some (.ptr sb 0) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have lw1 : sW.locals 1 = some (.ptr sb (0 + alignU 32 16)) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have lw2 : sW.locals 2 = some (.int ⟨64, false⟩ (scratchRef n)) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have lw3 : sW.locals 3 = some (.int ⟨32, false⟩ n) := by
    simp [sW, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hwl : 32 ≤ sblk.length := by
    unfold scratchRef at hsblk; omega
  obtain ⟨sw, hwex, blk', hblk, hbl, c0, c8, c16, c24, _hFrame, hwo⟩ :=
    tobj_tess_work_bind_ok sW sb sb (0 + alignU 32 16) sblk sblk (scratchRef n) n lw0 lw1 lw2 lw3
      hsm15 hwl hsm15 (by unfold scratchRef at hsblk; omega) (by omega)
      (Nat.le_refl _) hsizeB hro15
  have hcallEx : ExS Gen.prog s15 (.call none Gen.fid_tobj_tess_work_bind
      [.var 9, .index (.var 8) (.var 10) 1, .var 7, .var 2]) .normal
      { s15 with mem := sw.mem } :=
    ExS.call_ret_none hargs rfl rfl hwex
  have hro16 : ({ s15 with mem := sw.mem } : State).ro = false := hro15
  have l0_15 : s15.locals 0 = some (.ptr db 0) :=
    (k15 0 (by omega)).trans ((k14 0 (by omega)).trans ((k13 0 (by omega)).trans l0_11))
  have l1_15 : s15.locals 1 = some (.ptr rb 0) :=
    (k15 1 (by omega)).trans ((k14 1 (by omega)).trans ((k13 1 (by omega)).trans l1_11))
  have l4_15 : s15.locals 4 = some (.int ⟨32, false⟩ (n - 2)) :=
    (k15 4 (by omega)).trans ((k14 4 (by omega)).trans ((k13 4 (by omega)).trans
      ((k11 4 (by omega)).trans ((k10 4 (by omega)).trans ((k8 4 (by omega)).trans l4_7)))))
  have l6_15 : s15.locals 6 = some (.ptr ob oo) :=
    (k15 6 (by omega)).trans ((k14 6 (by omega)).trans ((k13 6 (by omega)).trans
      ((k11 6 (by omega)).trans l6_10)))
  have hfr16 : ∀ b, b ≠ sb → b ≠ rb → ({ s15 with mem := sw.mem } : State).mem b = s.mem b := by
    intro b hb1 hb2
    show sw.mem b = s.mem b
    rw [hwo b hb1]
    show s15.mem b = s.mem b
    rw [hm15, hm14, hm13db, hm4, Mem.upd_ne _ _ hb2, hm3, Mem.upd_ne _ _ hb2, hm2,
      Mem.upd_ne _ _ hb2, hm1, Mem.upd_ne _ _ hb2]
  have hrb16 : ∃ rb1, ({ s15 with mem := sw.mem } : State).mem rb = some rb1 ∧ 20 ≤ rb1.length := by
    have hx : ({ s15 with mem := sw.mem } : State).mem rb = s4.mem rb := by
      show sw.mem rb = s4.mem rb
      rw [hwo rb (Ne.symm hsbrb)]
      show s15.mem rb = s4.mem rb
      rw [hm15, hm14, hm13db]
    rw [hx]
    exact ⟨_, hR4, by rw [lR4]; exact hrl⟩
  obtain ⟨sT, hTex, hQ⟩ := hT { s15 with mem := sw.mem } hro16
    ⟨blk', by simpa using hblk, hbl, c0, c8, c16, c24⟩ l0_15 l1_15 l2_15 l4_15 l6_15 l9_15
    hfr16 hrb16
  refine ⟨sT, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2 (ExS.seq (p := Gen.prog) h3
    (ExS.seq (p := Gen.prog) h4 (ExS.seq (p := Gen.prog) hI1 (ExS.seq (p := Gen.prog) h5
    (ExS.seq (p := Gen.prog) hI2 (ExS.seq (p := Gen.prog) (ExS.seq (p := Gen.prog) h6 hloop)
    (ExS.seq (p := Gen.prog) h7 (ExS.seq (p := Gen.prog) h8 (ExS.seq (p := Gen.prog) hI3skip
    (ExS.seq (p := Gen.prog) h10 (ExS.seq (p := Gen.prog) h11 (ExS.seq (p := Gen.prog) hI4skip
    (ExS.seq (p := Gen.prog) h13 (ExS.seq (p := Gen.prog) h14 (ExS.seq (p := Gen.prog) h15
    (ExS.seq (p := Gen.prog) hcallEx hTex))))))))))))))))), hQ⟩

end Obj.C.Proofs
