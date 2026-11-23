import Obj.C.Proofs.ObjTessAlign
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_tess_work_bind` (function id 51), success path

`tobj_tess_work_bind(w, scratch, size, n)`: if `size < scratch_size(n)` it
returns 0; otherwise it stores four pointers into `w` (at offsets 0, 8, 16, 24)
into the scratch block, at offsets `0`, `A1`, `A1+A2`, `A1+A2+A3` where
`A1 = align(n*2*8, 16)` and `A2 = A3 = align(n*4, 16)`, and returns 1. -/

/-! #### list lemmas for an 8-byte write into a block -/

theorem wr_len (blk bs : List UInt8) (o : Nat) (hbs : bs.length = 8)
    (ho : o + 8 ≤ blk.length) :
    (blk.take o ++ bs ++ blk.drop (o + 8)).length = blk.length := by
  simp [List.length_take, List.length_drop, hbs]; omega

theorem wr_cell_self (blk bs : List UInt8) (o : Nat) (hbs : bs.length = 8)
    (ho : o + 8 ≤ blk.length) :
    ((blk.take o ++ bs ++ blk.drop (o + 8)).drop o).take 8 = bs := by
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  simp [List.drop_take, hbs]

theorem wr_cell_before (blk bs : List UInt8) (o p : Nat) (hbs : bs.length = 8)
    (ho : o + 8 ≤ blk.length) (hp : p + 8 ≤ o) :
    ((blk.take o ++ bs ++ blk.drop (o + 8)).drop p).take 8 = (blk.drop p).take 8 := by
  rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega)]
  rw [List.take_append_of_le_length (by simp; omega), List.drop_take, List.take_take]
  congr 1
  omega

theorem wr_cell_after (blk bs : List UInt8) (o p : Nat) (hbs : bs.length = 8)
    (ho : o + 8 ≤ blk.length) (hp : o + 8 ≤ p) :
    ((blk.take o ++ bs ++ blk.drop (o + 8)).drop p).take 8 = (blk.drop p).take 8 := by
  have hlen : (blk.take o ++ bs).length ≤ p := by simp [hbs]; omega
  rw [List.drop_append, List.drop_eq_nil_of_le hlen, List.nil_append, List.drop_drop]
  congr 2
  simp [hbs]
  omega

/-- One 8-byte pointer write `(sb, x)` at offset `o` of a block. -/
def wbCell (blk : Block) (o sb x : Nat) : Block :=
  blk.take o ++ encodeLE 8 (ptrPack (.ptr sb x)) ++ blk.drop (o + 8)

theorem wbCell_len (blk : Block) (o sb x : Nat) (ho : o + 8 ≤ blk.length) :
    (wbCell blk o sb x).length = blk.length :=
  wr_len blk _ o (encodeLE_length 8 _) ho

theorem wbCell_self (blk : Block) (o sb x : Nat) (ho : o + 8 ≤ blk.length) :
    ((wbCell blk o sb x).drop o).take 8 = encodeLE 8 (ptrPack (.ptr sb x)) :=
  wr_cell_self blk _ o (encodeLE_length 8 _) ho

theorem wbCell_before (blk : Block) (o sb x p : Nat) (ho : o + 8 ≤ blk.length) (hp : p + 8 ≤ o) :
    ((wbCell blk o sb x).drop p).take 8 = (blk.drop p).take 8 :=
  wr_cell_before blk _ o p (encodeLE_length 8 _) ho hp

theorem wr_range_after (blk bs : Block) (o p len : Nat)
    (hbs : bs.length = 8) (ho : o + 8 ≤ blk.length)
    (hp : o + 8 ≤ p) :
    ((blk.take o ++ bs ++ blk.drop (o + 8)).drop p).take len =
      (blk.drop p).take len := by
  have hprefix : (blk.take o ++ bs).length ≤ p := by simp [hbs]; omega
  rw [List.drop_append, List.drop_eq_nil_of_le hprefix, List.nil_append,
    List.drop_drop]
  congr 2
  simp [hbs]
  omega

theorem wbCell_range_after (blk : Block) (o sb x p len : Nat)
    (ho : o + 8 ≤ blk.length) (hp : o + 8 ≤ p) :
    ((wbCell blk o sb x).drop p).take len = (blk.drop p).take len :=
  wr_range_after blk (encodeLE 8 (ptrPack (.ptr sb x))) o p len
    (encodeLE_length 8 _) ho hp

/-! #### expression and store helpers -/

theorem truthy_boolVal_wb (b : Bool) : truthy (boolVal b) = .ok b := by
  cases b <;> simp [truthy, boolVal]

/-- `w->field` (a constant offset from a pointer local). -/
theorem fieldAddr_at (s : State) (v : Expr) (wb o : Nat) (blk : Block)
    (hv : EvE Gen.prog s v (.ptr wb 0)) (hm : s.mem wb = some blk) (ho : o ≤ blk.length) :
    EvE Gen.prog s (.field v o) (.ptr wb o) :=
  EvE.field hv (by simp [ptrAddN, hm, ho])

/-- `scratch[i]` with a `uint64_t` index and element size 1. -/
theorem idxU_at (s : State) (base ie : Expr) (sb so i : Nat) (blk : Block)
    (hb : EvE Gen.prog s base (.ptr sb so)) (hi : EvE Gen.prog s ie (.int u64 i))
    (hm : s.mem sb = some blk) (hk : so + i ≤ blk.length) :
    EvE Gen.prog s (.index base ie 1) (.ptr sb (so + i)) :=
  EvE.index hb hi (by simp [ptrAddN, hm, hk, u64])

/-- `*(wb + o) = (sb, x)` as a pointer store; the block `wb` becomes `blk` with
    the 8 bytes at `o` replaced. -/
theorem store_cell_exs (s : State) (ae ve : Expr) (wb o sb x : Nat) (blk : Block)
    (ha : EvE Gen.prog s ae (.ptr wb o)) (he : EvE Gen.prog s ve (.ptr sb x))
    (hm : s.mem wb = some blk) (ho : o + 8 ≤ blk.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (.store .ptr ae ve) .normal s' ∧
      s'.mem = s.mem.upd wb (wbCell blk o sb x) ∧
      s'.ro = s.ro ∧ s'.locals = s.locals := by
  refine ⟨{ s with mem := s.mem.upd wb (wbCell blk o sb x) }, ?_, rfl, rfl, rfl⟩
  apply ExS.store ha he hro
  simp [store, writeBytes, hm, encodeLE_length, ho, wbCell, List.append_assoc]

/-- Writes to one block keep the length of every other block (and of the same
    block). -/
theorem mem_len_upd (m : Mem) (wb sb : Nat) (blk B sblk : Block)
    (hm : m wb = some blk) (hB : B.length = blk.length) (hs : m sb = some sblk) :
    ∃ b2, (m.upd wb B) sb = some b2 ∧ b2.length = sblk.length := by
  by_cases h : sb = wb
  · subst h
    rw [hm] at hs
    cases hs
    exact ⟨B, Mem.upd_same _ _ _, hB⟩
  · exact ⟨sblk, by rw [Mem.upd_ne _ _ h]; exact hs, rfl⟩

/-- **`tobj_tess_work_bind` (success path) refines the pointer model.**  With
    `size ≥ scratch_size(n)` the body returns 1 and leaves `w` holding four
    pointers into the scratch block; the other blocks are untouched. -/
theorem tobj_tess_work_bind_ok (s : State) (wb sb so : Nat) (wblk sblk : Block) (size n : Nat)
    (l0 : s.locals 0 = some (.ptr wb 0))
    (l1 : s.locals 1 = some (.ptr sb so))
    (l2 : s.locals 2 = some (.int u64 size))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ n))
    (hw : s.mem wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hs : s.mem sb = some sblk)
    (hsl : so + (alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16) ≤ sblk.length)
    (hn : n < 4294967296) (hsz : scratchRef n ≤ size)
    (hsize : size < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_work_bind.body (.ret (some (.int ⟨32, true⟩ 1))) s' ∧
      ∃ blk', s'.mem wb = some blk' ∧ blk'.length = wblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (so + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (so + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8
          (ptrPack (.ptr sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8
          (ptrPack (.ptr sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16
            + alignU (n * 4) 16)))) ∧
        (∀ p len, 32 ≤ p → p + len ≤ wblk.length →
          (blk'.drop p).take len = (wblk.drop p).take len) ∧
        (∀ b, b ≠ wb → s'.mem b = s.mem b) := by
  have bA1 := alignU_le (n * 2 * 8) 16
  have bA2 := alignU_le (n * 4) 16
  -- (1) size guard: not taken on the success path
  have hcmp : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 2)
      (.call Gen.fid_tobj_tess_scratch_size [.var 3])) (boolVal (decide (size < scratchRef n))) :=
    EvE.bin (EvE.var l2) (tobj_tess_scratch_size_call s (.var 3) n (EvE.var l3) hn)
      (u64_lt_val size (scratchRef n))
  have hfalse : decide (size < scratchRef n) = false := by
    rw [decide_eq_false_iff_not]; omega
  have hite : ExS Gen.prog s (.ite (.bin .lt (some ⟨64, false⟩) (.var 2)
      (.call Gen.fid_tobj_tess_scratch_size [.var 3]))
      (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) .normal s := by
    refine ExS.ite hcmp (truthy_boolVal_wb _) ?_
    rw [hfalse]; exact ExS.skip
  -- (2) locals 4, 5, 6
  obtain ⟨s4, h4, hm4, hr4, l4, k4⟩ := setV_exs s 4 (.var 1) (.ptr sb so) (EvE.var l1)
  have l0_4 : s4.locals 0 = some (.ptr wb 0) := (k4 0 (by omega)).trans l0
  have l3_4 : s4.locals 3 = some (.int ⟨32, false⟩ n) := (k4 3 (by omega)).trans l3
  obtain ⟨s5, h5, hm5, hr5, l5, k5⟩ := setV_exs s4 5 (.cast ⟨64, false⟩ (.var 3)) (.int u64 n)
    (EvE.cast (EvE.var l3_4) (cast_u64_u32 n hn))
  have l0_5 : s5.locals 0 = some (.ptr wb 0) := (k5 0 (by omega)).trans l0_4
  have l4_5 : s5.locals 4 = some (.ptr sb so) := (k5 4 (by omega)).trans l4
  obtain ⟨s6, h6, hm6, hr6, l6, k6⟩ := setV_exs s5 6
    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int u64 0)
    (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))
  have l0_6 : s6.locals 0 = some (.ptr wb 0) := (k6 0 (by omega)).trans l0_5
  have l4_6 : s6.locals 4 = some (.ptr sb so) := (k6 4 (by omega)).trans l4_5
  have l5_6 : s6.locals 5 = some (.int u64 n) := (k6 5 (by omega)).trans l5
  have hm_s6 : s6.mem = s.mem := by rw [hm6, hm5, hm4]
  have hro6 : s6.ro = false := by rw [hr6, hr5, hr4]; exact hro
  have hw6 : s6.mem wb = some wblk := by rw [hm_s6]; exact hw
  have hs6 : s6.mem sb = some sblk := by rw [hm_s6]; exact hs
  -- (3) store 0: w->p2d = scratch + 0
  have ha0 : EvE Gen.prog s6 (.field (.var 0) 0) (.ptr wb 0) :=
    fieldAddr_at s6 (.var 0) wb 0 wblk (EvE.var l0_6) hw6 (by omega)
  have he0 : EvE Gen.prog s6 (.index (.var 4) (.var 6) 1) (.ptr sb (so + 0)) :=
    idxU_at s6 (.var 4) (.var 6) sb so 0 sblk (EvE.var l4_6) (EvE.var l6) hs6 (by omega)
  obtain ⟨s7, h7, hm7, hr7, lk7⟩ :=
    store_cell_exs s6 _ _ wb 0 sb (so + 0) wblk ha0 he0 hw6 (by omega) hro6
  have hwl7 : (wbCell wblk 0 sb (so + 0)).length = wblk.length :=
    wbCell_len wblk 0 sb (so + 0) (by omega)
  have hw7 : s7.mem wb = some (wbCell wblk 0 sb (so + 0)) := by
    rw [hm7]; exact Mem.upd_same _ _ _
  have hro7 : s7.ro = false := by rw [hr7, hro6]
  have l4_7 : s7.locals 4 = some (.ptr sb so) := by rw [lk7]; exact l4_6
  have l5_7 : s7.locals 5 = some (.int u64 n) := by rw [lk7]; exact l5_6
  have l6_7 : s7.locals 6 = some (.int u64 0) := by rw [lk7]; exact l6
  have l0_7 : s7.locals 0 = some (.ptr wb 0) := by rw [lk7]; exact l0_6
  obtain ⟨bb7, hbb7, hbbl7⟩ : ∃ bb, s7.mem sb = some bb ∧ bb.length = sblk.length := by
    rw [hm7]; exact mem_len_upd s6.mem wb sb wblk _ sblk hw6 hwl7 hs6
  have hsm7 : s7.mem sb = some bb7 := hbb7
  -- (4) off = 0 + align(sn*2*8, 16); store 1: w->nxt
  have E_A1 : EvE Gen.prog s7 (.call Gen.fid_tobj_tess_align
      [(.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2))))
        (.const (.int ⟨64, false⟩ 8))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU (n * 2 * 8) 16)) :=
    tobj_tess_align_call s7 _ _ (n * 2 * 8) 16
      (EvE.bin (EvE.bin (EvE.var l5_7) (EvE.cast (EvE.const _) (cast_u64_u32 2 (by omega)))
        (u64_mul_val n 2 (by omega))) (EvE.const _) (u64_mul_val (n * 2) 8 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  have E_set6_1 : EvE Gen.prog s7 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 6))
      (.cast ⟨64, false⟩ (.call Gen.fid_tobj_tess_align
        [(.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 5) (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 2))))
          (.const (.int ⟨64, false⟩ 8))),
         (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))]))))
      (.int u64 (0 + alignU (n * 2 * 8) 16)) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var l6_7) (cast_u64_u64 0 (by omega)))
      (EvE.cast E_A1 (cast_u64_u64 (alignU (n * 2 * 8) 16) (by omega)))
      (u64_add_val 0 (alignU (n * 2 * 8) 16) (by omega)))
      (cast_u64_u64 (0 + alignU (n * 2 * 8) 16) (by omega))
  obtain ⟨s8, h8, hm8, hr8, l6_8, k8⟩ := setV_exs s7 6 _ _ E_set6_1
  have hw8 : s8.mem wb = some (wbCell wblk 0 sb (so + 0)) := by rw [hm8, hw7]
  have hsm8 : s8.mem sb = some bb7 := by rw [hm8, hsm7]
  have hro8 : s8.ro = false := by rw [hr8, hro7]
  have l0_8 : s8.locals 0 = some (.ptr wb 0) := (k8 0 (by omega)).trans l0_7
  have l4_8 : s8.locals 4 = some (.ptr sb so) := (k8 4 (by omega)).trans l4_7
  have l5_8 : s8.locals 5 = some (.int u64 n) := (k8 5 (by omega)).trans l5_7
  have ha1 : EvE Gen.prog s8 (.field (.var 0) 8) (.ptr wb 8) :=
    fieldAddr_at s8 (.var 0) wb 8 _ (EvE.var l0_8) hw8 (by rw [hwl7]; omega)
  have he1 : EvE Gen.prog s8 (.index (.var 4) (.var 6) 1)
      (.ptr sb (so + (0 + alignU (n * 2 * 8) 16))) :=
    idxU_at s8 (.var 4) (.var 6) sb so (0 + alignU (n * 2 * 8) 16) bb7 (EvE.var l4_8)
      (EvE.var l6_8) hsm8 (by omega)
  obtain ⟨s9, h9, hm9, hr9, lk9⟩ :=
    store_cell_exs s8 _ _ wb 8 sb (so + (0 + alignU (n * 2 * 8) 16)) _ ha1 he1 hw8
      (by rw [hwl7]; omega) hro8
  have hw9 : s9.mem wb = some (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) := by rw [hm9]; exact Mem.upd_same _ _ _
  have hro9 : s9.ro = false := by rw [hr9, hro8]
  have hwl9 : (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))).length
      = wblk.length := (wbCell_len _ 8 sb _ (by rw [hwl7]; omega)).trans hwl7
  have l0_9 : s9.locals 0 = some (.ptr wb 0) := by rw [lk9]; exact l0_8
  have l4_9 : s9.locals 4 = some (.ptr sb so) := by rw [lk9]; exact l4_8
  have l5_9 : s9.locals 5 = some (.int u64 n) := by rw [lk9]; exact l5_8
  have l6_9 : s9.locals 6 = some (.int u64 (0 + alignU (n * 2 * 8) 16)) := by rw [lk9]; exact l6_8
  obtain ⟨bb9, hbb9, hbbl9⟩ : ∃ bb, s9.mem sb = some bb ∧ bb.length = sblk.length := by
    obtain ⟨b2, hb2, hb2l⟩ := mem_len_upd s8.mem wb sb _ _ bb7 hw8
      (wbCell_len _ 8 sb _ (by rw [hwl7]; omega)) hsm8
    exact ⟨b2, by rw [hm9]; exact hb2, by rw [hb2l, hbbl7]⟩
  -- (5) off = (0+A1) + align(sn*4,16); store 2: w->prv
  have E_A2 : EvE Gen.prog s9 (.call Gen.fid_tobj_tess_align
      [(.bin .mul (some ⟨64, false⟩) (.var 5) (.const (.int ⟨64, false⟩ 4))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU (n * 4) 16)) :=
    tobj_tess_align_call s9 _ _ (n * 4) 16
      (EvE.bin (EvE.var l5_9) (EvE.const _) (u64_mul_val n 4 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  have E_set6_2 : EvE Gen.prog s9 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 6))
      (.cast ⟨64, false⟩ (.call Gen.fid_tobj_tess_align
        [(.bin .mul (some ⟨64, false⟩) (.var 5) (.const (.int ⟨64, false⟩ 4))),
         (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))]))))
      (.int u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var l6_9) (cast_u64_u64 (0 + alignU (n * 2 * 8) 16) (by omega)))
      (EvE.cast E_A2 (cast_u64_u64 (alignU (n * 4) 16) (by omega)))
      (u64_add_val (0 + alignU (n * 2 * 8) 16) (alignU (n * 4) 16) (by omega)))
      (cast_u64_u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16) (by omega))
  obtain ⟨s10, h10, hm10, hr10, l6_10, k10⟩ := setV_exs s9 6 _ _ E_set6_2
  have hw10 : s10.mem wb = some (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) := by rw [hm10]; exact hw9
  have hro10 : s10.ro = false := by rw [hr10, hro9]
  have hsm10 : s10.mem sb = some bb9 := by rw [hm10]; exact hbb9
  have l0_10 : s10.locals 0 = some (.ptr wb 0) := (k10 0 (by omega)).trans l0_9
  have l4_10 : s10.locals 4 = some (.ptr sb so) := (k10 4 (by omega)).trans l4_9
  have l5_10 : s10.locals 5 = some (.int u64 n) := (k10 5 (by omega)).trans l5_9
  have ha2 : EvE Gen.prog s10 (.field (.var 0) 16) (.ptr wb 16) :=
    fieldAddr_at s10 (.var 0) wb 16 _ (EvE.var l0_10) hw10 (by rw [hwl9]; omega)
  have he2 : EvE Gen.prog s10 (.index (.var 4) (.var 6) 1)
      (.ptr sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) :=
    idxU_at s10 (.var 4) (.var 6) sb so _ bb9 (EvE.var l4_10) (EvE.var l6_10) hsm10 (by omega)
  obtain ⟨s11, h11, hm11, hr11, lk11⟩ :=
    store_cell_exs s10 _ _ wb 16 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)) _
      ha2 he2 hw10 (by rw [hwl9]; omega) hro10
  have hwl11 : (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))).length = wblk.length :=
    (wbCell_len _ 16 sb _ (by rw [hwl9]; omega)).trans hwl9
  have hw11 : s11.mem wb = some (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) := by
    rw [hm11]; exact Mem.upd_same _ _ _
  have hro11 : s11.ro = false := by rw [hr11, hro10]
  have l0_11 : s11.locals 0 = some (.ptr wb 0) := by rw [lk11]; exact l0_10
  have l4_11 : s11.locals 4 = some (.ptr sb so) := by rw [lk11]; exact l4_10
  have l5_11 : s11.locals 5 = some (.int u64 n) := by rw [lk11]; exact l5_10
  obtain ⟨bb11, hbb11, hbbl11⟩ : ∃ bb, s11.mem sb = some bb ∧ bb.length = sblk.length := by
    obtain ⟨b2, hb2, hb2l⟩ := mem_len_upd s10.mem wb sb _ _ bb9 hw10
      (wbCell_len _ 16 sb _ (by rw [hwl9]; omega)) hsm10
    exact ⟨b2, by rw [hm11]; exact hb2, by rw [hb2l, hbbl9]⟩
  have l6_11 : s11.locals 6 = some (.int u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)) := by
    rw [lk11]; exact l6_10
  -- (6) off = ((0+A1)+A2) + align(sn*4,16); store 3: w->reflex
  have E_A3 : EvE Gen.prog s11 (.call Gen.fid_tobj_tess_align
      [(.bin .mul (some ⟨64, false⟩) (.var 5) (.const (.int ⟨64, false⟩ 4))),
       (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))])
      (.int u64 (alignU (n * 4) 16)) :=
    tobj_tess_align_call s11 _ _ (n * 4) 16
      (EvE.bin (EvE.var l5_11) (EvE.const _) (u64_mul_val n 4 (by omega)))
      (EvE.cast (EvE.const _) (cast_u64_i32_const 16 (by omega))) (by omega) (by omega)
  have E_set6_3 : EvE Gen.prog s11 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.var 6))
      (.cast ⟨64, false⟩ (.call Gen.fid_tobj_tess_align
        [(.bin .mul (some ⟨64, false⟩) (.var 5) (.const (.int ⟨64, false⟩ 4))),
         (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 16)))]))))
      (.int u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16)) :=
    EvE.cast (EvE.bin (EvE.cast (EvE.var l6_11)
        (cast_u64_u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16) (by omega)))
      (EvE.cast E_A3 (cast_u64_u64 (alignU (n * 4) 16) (by omega)))
      (u64_add_val (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16) (alignU (n * 4) 16) (by omega)))
      (cast_u64_u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16) (by omega))
  obtain ⟨s12, h12, hm12, hr12, l6_12, k12⟩ := setV_exs s11 6 _ _ E_set6_3
  have hw12 : s12.mem wb = some (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) := by rw [hm12]; exact hw11
  have hro12 : s12.ro = false := by rw [hr12, hro11]
  have hsm12 : s12.mem sb = some bb11 := by rw [hm12]; exact hbb11
  have l0_12 : s12.locals 0 = some (.ptr wb 0) := (k12 0 (by omega)).trans l0_11
  have l4_12 : s12.locals 4 = some (.ptr sb so) := (k12 4 (by omega)).trans l4_11
  have l6_12' : s12.locals 6 = some (.int u64 (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16)) := l6_12
  have hwl12 : (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))).length = wblk.length := hwl11
  have ha3 : EvE Gen.prog s12 (.field (.var 0) 24) (.ptr wb 24) :=
    fieldAddr_at s12 (.var 0) wb 24 _ (EvE.var l0_12) hw12 (by rw [hwl12]; omega)
  have he3 : EvE Gen.prog s12 (.index (.var 4) (.var 6) 1)
      (.ptr sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))) :=
    idxU_at s12 (.var 4) (.var 6) sb so _ bb11 (EvE.var l4_12) (EvE.var l6_12') hsm12 (by omega)
  obtain ⟨s13, h13, hm13, hr13, lk13⟩ :=
    store_cell_exs s12 _ _ wb 24 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16
      + alignU (n * 4) 16)) _ ha3 he3 hw12 (by rw [hwl12]; omega) hro12
  have hwl13 : (wbCell (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) 24 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))).length
      = wblk.length := (wbCell_len _ 24 sb _ (by rw [hwl12]; omega)).trans hwl12
  have hw13 : s13.mem wb = some (wbCell (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb
      (so + (0 + alignU (n * 2 * 8) 16))) 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) 24 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))) := by
    rw [hm13]; exact Mem.upd_same _ _ _
  have hret : ExS Gen.prog s13 (.ret (some (.const (.int ⟨32, true⟩ 1))))
      (.ret (some (.int ⟨32, true⟩ 1))) s13 := ExS.ret (EvE.const _)
  -- cells of the final block
  have hchain := (ExS.seq (p := Gen.prog) hite (ExS.seq (p := Gen.prog) h4 (ExS.seq (p := Gen.prog) h5 (ExS.seq (p := Gen.prog) h6 (ExS.seq (p := Gen.prog) h7 (ExS.seq (p := Gen.prog) h8 (ExS.seq (p := Gen.prog) h9 (ExS.seq (p := Gen.prog) h10 (ExS.seq (p := Gen.prog) h11 (ExS.seq (p := Gen.prog) h12 (ExS.seq (p := Gen.prog) h13 hret)))))))))))
  let wb0 := wbCell wblk 0 sb (so + 0)
  let wb8 := wbCell wb0 8 sb (so + (0 + alignU (n * 2 * 8) 16))
  let wb16 := wbCell wb8 16 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))
  let wbFinal := wbCell wb16 24 sb
    (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))
  have hw13' : s13.mem wb = some wbFinal := by
    simpa [wbFinal, wb16, wb8, wb0] using hw13
  have hwl13' : wbFinal.length = wblk.length := by
    simpa [wbFinal, wb16, wb8, wb0] using hwl13
  have hlen0 : wb0.length = wblk.length := by
    dsimp [wb0]
    exact wbCell_len wblk 0 sb (so + 0) (by omega)
  have hlen8 : wb8.length = wblk.length := by
    dsimp [wb8]
    exact (wbCell_len wb0 8 sb (so + (0 + alignU (n * 2 * 8) 16)) (by rw [hlen0]; omega)).trans hlen0
  have hlen16 : wb16.length = wblk.length := by
    dsimp [wb16]
    exact (wbCell_len wb8 16 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)) (by rw [hlen8]; omega)).trans hlen8
  refine ⟨s13, hchain, wbFinal, hw13', hwl13', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wbCell_before (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) 24 sb _ 0 (by rw [hwl11]; omega) (by omega),
      wbCell_before (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb _ 0 (by rw [hwl9]; omega) (by omega),
      wbCell_before (wbCell wblk 0 sb (so + 0)) 8 sb _ 0 (by rw [hwl7]; omega) (by omega)]
    exact wbCell_self wblk 0 sb (so + 0) (by omega)
  · rw [wbCell_before (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) 24 sb _ 8 (by rw [hwl11]; omega) (by omega),
      wbCell_before (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb _ 8 (by rw [hwl9]; omega) (by omega)]
    exact wbCell_self (wbCell wblk 0 sb (so + 0)) 8 sb _ (by rw [hwl7]; omega)
  · rw [wbCell_before (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) 24 sb _ 16 (by rw [hwl11]; omega) (by omega)]
    exact wbCell_self (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb _ (by rw [hwl9]; omega)
  · exact wbCell_self (wbCell (wbCell (wbCell wblk 0 sb (so + 0)) 8 sb (so + (0 + alignU (n * 2 * 8) 16))) 16 sb (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) 24 sb _ (by rw [hwl11]; omega)
  · intro p len hp hlen
    change ((wbCell wb16 24 sb
      (so + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))).drop p).take len =
      (wblk.drop p).take len
    rw [wbCell_range_after wb16 24 sb _ p len (by rw [hlen16]; omega) (by omega)]
    rw [wbCell_range_after wb8 16 sb _ p len (by rw [hlen8]; omega) (by omega)]
    rw [wbCell_range_after wb0 8 sb _ p len (by rw [hlen0]; omega) (by omega)]
    rw [wbCell_range_after wblk 0 sb _ p len (by omega) (by omega)]
  · intro b hb
    rw [hm13, Mem.upd_ne _ _ hb, hm12, hm11, Mem.upd_ne _ _ hb, hm10, hm9, Mem.upd_ne _ _ hb,
      hm8, hm7, Mem.upd_ne _ _ hb, hm6, hm5, hm4]

/-- **`tobj_tess_work_bind` failure path.**  `size < scratch_size(n)`: returns 0 and
    leaves the state unchanged. -/
theorem tobj_tess_work_bind_fail (s : State) (size n : Nat)
    (l2 : s.locals 2 = some (.int u64 size))
    (l3 : s.locals 3 = some (.int ⟨32, false⟩ n))
    (hn : n < 4294967296) (hlt : size < scratchRef n) :
    ExS Gen.prog s Gen.tobj_tess_work_bind.body (.ret (some (.int ⟨32, true⟩ 0))) s := by
  have hcmp : EvE Gen.prog s (.bin .lt (some ⟨64, false⟩) (.var 2)
      (.call Gen.fid_tobj_tess_scratch_size [.var 3])) (boolVal (decide (size < scratchRef n))) :=
    EvE.bin (EvE.var l2) (tobj_tess_scratch_size_call s (.var 3) n (EvE.var l3) hn)
      (u64_lt_val size (scratchRef n))
  have htrue : decide (size < scratchRef n) = true := by simpa using hlt
  have hite : ExS Gen.prog s (.ite (.bin .lt (some ⟨64, false⟩) (.var 2)
      (.call Gen.fid_tobj_tess_scratch_size [.var 3]))
      (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip) (.ret (some (.int ⟨32, true⟩ 0))) s := by
    refine ExS.ite hcmp (truthy_boolVal_wb _) ?_
    rw [htrue]
    exact ExS.ret (EvE.const _)
  exact ExS.seq_ret hite

end Obj.C.Proofs



