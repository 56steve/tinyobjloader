import Obj.C.Proofs.ObjTessFan
import Obj.C.Proofs.ObjTessProject
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Early-exit paths of `tobj_tess_polygon_core_d` (function id 56)

The body starts with four result-initialisation stores into `result`
(`params = [desc, result]`), then:
  * `!desc || !desc->points` returns 2;
  * `n < 3` returns 2.
These are proved here; the later guards (`is_finite` prepass, capacities,
work binding) and the n=3 / n=4 / n>=5 branches are not yet covered. -/

/-! #### general k-byte cell lemmas for one `m`-byte write -/

theorem wk_len (blk bs : List UInt8) (o m : Nat) (hbs : bs.length = m)
    (ho : o + m ≤ blk.length) :
    (blk.take o ++ bs ++ blk.drop (o + m)).length = blk.length := by
  simp [List.length_take, List.length_drop, hbs]; omega

theorem wk_self (blk bs : List UInt8) (o m : Nat) (hbs : bs.length = m)
    (ho : o + m ≤ blk.length) :
    ((blk.take o ++ bs ++ blk.drop (o + m)).drop o).take m = bs := by
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  simp [List.drop_take, hbs]

theorem wk_before (blk bs : List UInt8) (o m p k : Nat) (hbs : bs.length = m)
    (ho : o + m ≤ blk.length) (hp : p + k ≤ o) :
    ((blk.take o ++ bs ++ blk.drop (o + m)).drop p).take k = (blk.drop p).take k := by
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  rw [List.take_append_of_le_length (by simp; omega), List.drop_take, List.take_take]
  congr 1
  omega

theorem wk_after (blk bs : List UInt8) (o m p k : Nat) (hbs : bs.length = m)
    (ho : o + m ≤ blk.length) (hp : o + m ≤ p) :
    ((blk.take o ++ bs ++ blk.drop (o + m)).drop p).take k = (blk.drop p).take k := by
  have hlen : (blk.take o ++ bs).length ≤ p := by simp [hbs]; omega
  rw [List.drop_append, List.drop_eq_nil_of_le hlen, List.nil_append, List.drop_drop]
  congr 2
  simp [hbs]
  omega

/-! #### expression, store and load helpers -/

theorem truthy_boolVal_cdx (b : Bool) : truthy (boolVal b) = .ok b := by
  cases b <;> simp [truthy, boolVal]

theorem fa_at (s : State) (v : Expr) (rb o : Nat) (blk : Block)
    (hv : EvE Gen.prog s v (.ptr rb 0)) (hm : s.mem rb = some blk) (ho : o ≤ blk.length) :
    EvE Gen.prog s (.field v o) (.ptr rb o) :=
  EvE.field hv (by simp [ptrAddN, hm, ho])

theorem cast_u32_i32_const (c : Nat) (h : c < 2147483648) :
    evalCast ⟨32, false⟩ (.int ⟨32, true⟩ c) = .ok (.int ⟨32, false⟩ c) := by
  simp [evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  omega

/-- `*(rb + o) = (ty) n` for an integer type of `k` bytes. -/
theorem store_intK_exs (s : State) (t : IntTy) (k : Nat) (hk : t.bytes = k)
    (ae ve : Expr) (rb o : Nat) (blk : Block) (n : Nat)
    (ha : EvE Gen.prog s ae (.ptr rb o)) (he : EvE Gen.prog s ve (.int t n))
    (hm : s.mem rb = some blk) (ho : o + k ≤ blk.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (.store (.int t) ae ve) .normal s' ∧
      s'.mem = s.mem.upd rb (blk.take o ++ encodeLE k n ++ blk.drop (o + k)) ∧
      s'.ro = s.ro ∧ s'.locals = s.locals := by
  refine ⟨{ s with mem := s.mem.upd rb (blk.take o ++ encodeLE k n ++ blk.drop (o + k)) },
    ?_, rfl, rfl, rfl⟩
  apply ExS.store ha he hro
  subst hk
  have hguard : o + (encodeLE t.bytes n).length ≤ blk.length := by
    rw [encodeLE_length]; exact ho
  simp [store, writeBytes, hm, ho, List.append_assoc]

/-- Pointer-typed store of an arbitrary value `v` (8 bytes). -/
theorem store_ptrv_exs (s : State) (ae ve : Expr) (rb o : Nat) (v : Val) (blk : Block)
    (ha : EvE Gen.prog s ae (.ptr rb o)) (he : EvE Gen.prog s ve v)
    (hm : s.mem rb = some blk) (ho : o + 8 ≤ blk.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (.store .ptr ae ve) .normal s' ∧
      s'.mem = s.mem.upd rb (blk.take o ++ encodeLE 8 (ptrPack v) ++ blk.drop (o + 8)) ∧
      s'.ro = s.ro ∧ s'.locals = s.locals := by
  refine ⟨{ s with mem := s.mem.upd rb (blk.take o ++ encodeLE 8 (ptrPack v) ++ blk.drop (o + 8)) },
    ?_, rfl, rfl, rfl⟩
  apply ExS.store ha he hro
  simp [store, writeBytes, hm, encodeLE_length, ho, List.append_assoc]

/-- Loading a null pointer cell. -/
theorem load_ptr_null_at (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk)
    (hl : o + 8 ≤ blk.length) (hx : (blk.drop o).take 8 = encodeLE 8 0) :
    load m .ptr (.ptr b o) = .ok .null := by
  have hrb : readBytes m b o 8 = .ok (encodeLE 8 0) := by
    simp only [readBytes, hm]
    rw [if_pos hl, hx]
  have hsz : Ty.size .ptr = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  simp [decodeLE_encodeLE, ptrUnpack]

/-! #### `core_d`, desc->points null: returns 2 -/

/-- **Early exit: `desc->points == NULL`.**  The four result stores run, then the
    guard `!desc || !desc->points` returns 2. -/
theorem core_d_desc_null (s : State) (db rb : Nat) (dblk rblk : Block)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 8 ≤ dblk.length)
    (hnull : (dblk.drop 0).take 8 = encodeLE 8 0)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
        (.ret (some (.int ⟨32, false⟩ 2))) s' ∧
      ∃ rblk', s'.mem rb = some rblk' ∧ rblk'.length = rblk.length ∧
        (rblk'.drop 0).take 8 = encodeLE 8 0 ∧
        (rblk'.drop 8).take 4 = encodeLE 4 0 ∧
        (rblk'.drop 12).take 4 = encodeLE 4 0 ∧
        (rblk'.drop 16).take 4 = encodeLE 4 2 ∧
        (∀ b, b ≠ rb → s'.mem b = s.mem b) := by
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
  have hld : load s4.mem .ptr (.ptr db 0) = .ok .null :=
    load_ptr_null_at s4.mem db 0 dblk hdb4 (by omega) hnull
  have hP : EvE Gen.prog s4 (.load .ptr (.field (.var 0) 0)) .null :=
    EvE.load (fa_at s4 (.var 0) db 0 dblk (EvE.var l0_4) hdb4 (by omega)) hld
  have hV0 : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.var 0)) (boolVal false) :=
    EvE.un (EvE.var l0_4) (by simp [evalUn, truthy, boolVal])
  have hN : EvE Gen.prog s4 (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0)))
      (boolVal true) :=
    EvE.un hP (by simp [evalUn, truthy, boolVal])
  have hC : EvE Gen.prog s4 (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0)))) (boolVal true) :=
    EvE.lor_false hV0 (by simp [truthy, boolVal]) hN (by simp [truthy, boolVal])
  have hI1 : ExS Gen.prog s4 (.ite (.lor (.un .lnot ⟨32, true⟩ (.var 0)) (.un .lnot ⟨32, true⟩ (.load .ptr (.field (.var 0) 0))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
      (.ret (some (.int ⟨32, false⟩ 2))) s4 :=
    ExS.ite hC (truthy_boolVal_cdx true)
      (ExS.ret (EvE.cast (EvE.const _) (cast_u32_i32_const 2 (by omega))))
  refine ⟨s4, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2
    (ExS.seq (p := Gen.prog) h3 (ExS.seq (p := Gen.prog) h4 (ExS.seq_ret hI1)))),
    (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))), hR4, lR4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wk_before (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 0 8 (encodeLE_length 4 _) (by rw [lR3]; omega) (by omega),
      wk_before (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) (encodeLE 4 0) 12 4 0 8 (encodeLE_length 4 _) (by rw [lR2]; omega) (by omega),
      wk_before (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) (encodeLE 4 0) 8 4 0 8 (encodeLE_length 4 _) (by rw [lR1]; omega) (by omega)]
    exact wk_self rblk _ 0 8 (encodeLE_length 8 _) (by omega)
  · rw [wk_before (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 8 4 (encodeLE_length 4 _) (by rw [lR3]; omega) (by omega),
      wk_before (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) (encodeLE 4 0) 12 4 8 4 (encodeLE_length 4 _) (by rw [lR2]; omega) (by omega)]
    exact wk_self (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) (encodeLE 4 0) 8 4 (encodeLE_length 4 _) (by rw [lR1]; omega)
  · rw [wk_before (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 12 4 (encodeLE_length 4 _) (by rw [lR3]; omega) (by omega)]
    exact wk_self (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) (encodeLE 4 0) 12 4 (encodeLE_length 4 _) (by rw [lR2]; omega)
  · exact wk_self (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 (encodeLE_length 4 _) (by rw [lR3]; omega)
  · intro b hb
    rw [hm4, Mem.upd_ne _ _ hb, hm3, Mem.upd_ne _ _ hb, hm2, Mem.upd_ne _ _ hb, hm1,
      Mem.upd_ne _ _ hb]

/-- **Early exit: `n < 3`.**  The points pointer is non-NULL, so the desc guard is
    not taken; `n = desc->n` (u32 at 8) is loaded and `n < 3` returns 2. -/
theorem core_d_small_n (s : State) (db rb pb po n : Nat) (dblk rblk : Block)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 12 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hnlt : n < 4294967296) (hn3 : n < 3)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
        (.ret (some (.int ⟨32, false⟩ 2))) s' ∧
      ∃ rblk', s'.mem rb = some rblk' ∧ rblk'.length = rblk.length ∧
        (rblk'.drop 0).take 8 = encodeLE 8 0 ∧
        (rblk'.drop 8).take 4 = encodeLE 4 0 ∧
        (rblk'.drop 12).take 4 = encodeLE 4 0 ∧
        (rblk'.drop 16).take 4 = encodeLE 4 2 ∧
        (∀ b, b ≠ rb → s'.mem b = s.mem b) := by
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
  have hld : load s4.mem .ptr (.ptr db 0) = .ok (.ptr pb po) :=
    load_ptr_at_drop s4.mem db 0 dblk pb po hdb4 hpb hpo (by omega) hpts
  have hP : EvE Gen.prog s4 (.load .ptr (.field (.var 0) 0)) (.ptr pb po) :=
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
  -- set 2 := desc->n (u32 at 8)
  have ha8 : EvE Gen.prog s4 (.field (.var 0) 8) (.ptr db 8) :=
    fa_at s4 (.var 0) db 8 dblk (EvE.var l0_4) hdb4 (by omega)
  have hld2 : load s4.mem (.int ⟨32, false⟩) (.ptr db 8) = .ok (.int ⟨32, false⟩ n) :=
    load_u32_at s4.mem db 8 dblk n hdb4 (by omega) hnb hnlt
  obtain ⟨s5, h5, hm5, hr5, l2_5, k5⟩ :=
    set1_exs 2 (.load (.int ⟨32, false⟩) (.field (.var 0) 8)) (.int ⟨32, false⟩ n) s4
      (EvE.load ha8 hld2)
  have hro5 : s5.ro = false := by rw [hr5, hro4]
  have l0_5 : s5.locals 0 = some (.ptr db 0) := (k5 0 (by omega)).trans l0_4
  have hdb5 : s5.mem db = some dblk := by rw [hm5]; exact hdb4
  -- I2: n < 3  ->  return 2
  have hL : EvE Gen.prog s5 (.bin .lt (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (boolVal (decide (n < 3))) :=
    EvE.bin (EvE.var l2_5) (EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega)))
      (u32_lt_val n 3 hnlt (by omega))
  have hI2 : ExS Gen.prog s5 (.ite (.bin .lt (some ⟨32, false⟩) (.var 2)
      (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))
      (.ret (some (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 2))))) .skip)
      (.ret (some (.int ⟨32, false⟩ 2))) s5 := by
    refine ExS.ite hL (truthy_boolVal _) ?_
    have hd : decide (n < 3) = true := by simpa using hn3
    rw [hd]
    exact ExS.ret (EvE.cast (EvE.const _) (cast_u32_i32_const 2 (by omega)))
  have hR5 : s5.mem rb = some (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))) := by rw [hm5]; exact hR4
  have lR4' : (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))).length = rblk.length := lR4
  refine ⟨s5, ExS.seq (p := Gen.prog) h1 (ExS.seq (p := Gen.prog) h2
    (ExS.seq (p := Gen.prog) h3 (ExS.seq (p := Gen.prog) h4
    (ExS.seq (p := Gen.prog) hI1 (ExS.seq (p := Gen.prog) h5 (ExS.seq_ret hI2)))))),
    (List.take 16 (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) ++ encodeLE 4 2 ++ List.drop (16 + 4) (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)))), hR5, lR4', ?_, ?_, ?_, ?_, ?_⟩
  · rw [wk_before (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 0 8 (encodeLE_length 4 _) (by rw [lR3]; omega) (by omega),
      wk_before (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) (encodeLE 4 0) 12 4 0 8 (encodeLE_length 4 _) (by rw [lR2]; omega) (by omega),
      wk_before (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) (encodeLE 4 0) 8 4 0 8 (encodeLE_length 4 _) (by rw [lR1]; omega) (by omega)]
    exact wk_self rblk _ 0 8 (encodeLE_length 8 _) (by omega)
  · rw [wk_before (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 8 4 (encodeLE_length 4 _) (by rw [lR3]; omega) (by omega),
      wk_before (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) (encodeLE 4 0) 12 4 8 4 (encodeLE_length 4 _) (by rw [lR2]; omega) (by omega)]
    exact wk_self (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) (encodeLE 4 0) 8 4 (encodeLE_length 4 _) (by rw [lR1]; omega)
  · rw [wk_before (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 12 4 (encodeLE_length 4 _) (by rw [lR3]; omega) (by omega)]
    exact wk_self (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) (encodeLE 4 0) 12 4 (encodeLE_length 4 _) (by rw [lR2]; omega)
  · exact wk_self (List.take 12 (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk)) ++ encodeLE 4 0 ++ List.drop (12 + 4) (List.take 8 (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk) ++ encodeLE 4 0 ++ List.drop (8 + 4) (List.take 0 rblk ++ encodeLE 8 (ptrPack Val.null) ++ List.drop (0 + 8) rblk))) (encodeLE 4 2) 16 4 (encodeLE_length 4 _) (by rw [lR3]; omega)
  · intro b hb
    rw [hm5, hm4, Mem.upd_ne _ _ hb, hm3, Mem.upd_ne _ _ hb, hm2, Mem.upd_ne _ _ hb, hm1,
      Mem.upd_ne _ _ hb]

end Obj.C.Proofs
