import Obj.C.Proofs.ObjLineIndexLoop
import Obj.C.Proofs.ObjSmallHelpers
import Obj.C.Proofs.ObjAccessors
namespace Obj.C.Proofs
open Obj.C Obj

theorem tb (b : Bool) : truthy (boolVal b) = .ok b := by cases b <;> rfl

theorem crlfNext_unfold (b : Block) (e len : Nat) :
    crlfNext b e len =
      (if e < len ∧ b.getD e 0 = 13 ∧ e + 1 < len ∧ b.getD (e + 1) 0 = 10
       then e + 1 else e) := rfl

/-- `tobj_crlf_next` refines the pure `crlfNext`. -/
theorem tobj_crlf_next_refines (m : Mem) (vb : Nat) (blk : Block) (e len : Nat) (ro : Bool)
    (hm : m vb = some blk) (hlen : len ≤ blk.length)
    (hblk : blk.length < 18446744073709551616) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_crlf_next.params [.ptr vb 0, .int ⟨64, false⟩ e,
        .int ⟨64, false⟩ len], m, ro⟩
      Gen.tobj_crlf_next.body (.ret (some (.int ⟨64, false⟩ (crlfNext blk e len)))) s' ∧
      s'.mem = m := by
  let s0 : State := ⟨frameLocals Gen.tobj_crlf_next.params
    [.ptr vb 0, .int ⟨64, false⟩ e, .int ⟨64, false⟩ len], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.tobj_crlf_next, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ e) := by
    simp [s0, frameLocals, Gen.tobj_crlf_next, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int ⟨64, false⟩ len) := by
    simp [s0, frameLocals, Gen.tobj_crlf_next, List.idxOf?, List.findIdx?, List.findIdx?.go]
  unfold Gen.tobj_crlf_next
  dsimp only
  have hge1 : EvE Gen.prog s0 (.bin .ge (some ⟨64, false⟩) (.var 1) (.var 2))
      (boolVal (decide (e ≥ len))) :=
    EvE.bin (EvE.var l1) (EvE.var l2) (u64_ge_val e len)
  by_cases hge : e ≥ len
  · have hcf : crlfNext blk e len = e := by
      rw [crlfNext_unfold]; rw [if_neg (by omega)]
    refine ⟨s0, ?_, rfl⟩
    rw [hcf]
    have hite : ExS Gen.prog s0
        (.ite (.bin .ge (some ⟨64, false⟩) (.var 1) (.var 2)) (.ret (some (.var 1))) .skip)
        (.ret (some (.int ⟨64, false⟩ e))) s0 := by
      refine ExS.ite (bc := decide (e ≥ len)) hge1 (tb _) ?_
      rw [if_pos (by simpa using hge)]; exact ExS.ret (EvE.var l1)
    exact ExS.seq_ret hite
  · have hlt : e < len := by omega
    have hcast1 : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
        (.int ⟨64, false⟩ 1) :=
      EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega))
    have hadd1 : EvE Gen.prog s0
        (.bin .add (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
        (.int ⟨64, false⟩ (e + 1)) :=
      EvE.bin (EvE.var l1) hcast1 (u64_add_val e 1 (by omega))
    have hge2 : EvE Gen.prog s0
        (.bin .ge (some ⟨64, false⟩)
          (.bin .add (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
          (.var 2))
        (boolVal (decide (e + 1 ≥ len))) :=
      EvE.bin hadd1 (EvE.var l2) (u64_ge_val (e + 1) len)
    have hskip1 : ExS Gen.prog s0
        (.ite (.bin .ge (some ⟨64, false⟩) (.var 1) (.var 2)) (.ret (some (.var 1))) .skip)
        .normal s0 := by
      refine ExS.ite (bc := decide (e ≥ len)) hge1 (tb _) ?_
      rw [if_neg (by simpa using hge)]; exact ExS.skip
    have hgood : e < blk.length := by omega
    have hidx0 : EvE Gen.prog s0 (.index (.var 0) (.var 1) 1) (.ptr vb e) := by
      have := idx_byte_u64 s0 vb 0 blk e (.var 0) (.var 1) (EvE.var l0) hm (by omega) (EvE.var l1)
      simpa [Nat.zero_add] using this
    have hb0 : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1))
        (.int ⟨8, false⟩ (blk.getD e 0).toNat) := by
      have hget : blk.getD e 0 = blk[e]'hgood := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgood]; rfl
      have := load_u8_at s0.mem vb e blk hm hgood
      rw [hget]; simpa using EvE.load hidx0 this
    have hcast0 : EvE Gen.prog s0
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1)))
        (.int ⟨32, true⟩ (blk.getD e 0).toNat) :=
      EvE.cast hb0 (cast_i8_u32 _ (by have := UInt8.toNat_lt (blk.getD e 0); omega))
    have hne0 : EvE Gen.prog s0
        (.bin .ne (some ⟨32, true⟩)
          (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1)))
          (.const (.int ⟨32, true⟩ 13)))
        (boolVal (decide ((blk.getD e 0).toNat ≠ 13))) :=
      EvE.bin hcast0 (EvE.const _)
        (ne_i32 _ 13 (by have := UInt8.toNat_lt (blk.getD e 0); omega) (by omega))
    by_cases h13 : (blk.getD e 0).toNat = 13
    · have h13g : blk.getD e 0 = 13 := UInt8.toNat_inj.mp (by simpa using h13)
      have h13' : (blk[e]?.getD 0).toNat = 13 := by
        simpa [List.getD_eq_getElem?_getD] using h13
      have hskip2 : ExS Gen.prog s0
          (.ite (.bin .ne (some ⟨32, true⟩)
              (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1)))
              (.const (.int ⟨32, true⟩ 13))) (.ret (some (.var 1))) .skip)
          .normal s0 := by
        refine ExS.ite (bc := decide ((blk.getD e 0).toNat ≠ 13)) hne0 (tb _) ?_
        rw [if_neg (by simp [h13'])]; exact ExS.skip
      by_cases h1lt : e + 1 < len
      · have hgood1 : e + 1 < blk.length := by omega
        have hskip3 : ExS Gen.prog s0
            (.ite (.bin .ge (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
              (.var 2)) (.ret (some (.var 1))) .skip)
            .normal s0 := by
          refine ExS.ite (bc := decide (e + 1 ≥ len)) hge2 (tb _) ?_
          rw [if_neg (by simp [show ¬ e + 1 ≥ len by omega])]; exact ExS.skip
        have hidx1 : EvE Gen.prog s0
            (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 1)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1) (.ptr vb (e + 1)) := by
          have := idx_byte_u64 s0 vb 0 blk (e + 1) (.var 0)
            (.bin .add (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
            (EvE.var l0) hm (by omega) hadd1
          simpa [Nat.zero_add] using this
        have hb1 : EvE Gen.prog s0
            (.load (.int ⟨8, false⟩) (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 1)
              (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1))
            (.int ⟨8, false⟩ (blk.getD (e + 1) 0).toNat) := by
          have hget : blk.getD (e + 1) 0 = blk[e + 1]'hgood1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgood1]; rfl
          have := load_u8_at s0.mem vb (e + 1) blk hm hgood1
          rw [hget]; simpa using EvE.load hidx1 this
        have hcast1b : EvE Gen.prog s0
            (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
              (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1)))
            (.int ⟨32, true⟩ (blk.getD (e + 1) 0).toNat) :=
          EvE.cast hb1 (cast_i8_u32 _ (by have := UInt8.toNat_lt (blk.getD (e + 1) 0); omega))
        have hne1 : EvE Gen.prog s0
            (.bin .ne (some ⟨32, true⟩)
              (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
                (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 1)
                  (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1)))
              (.const (.int ⟨32, true⟩ 10)))
            (boolVal (decide ((blk.getD (e + 1) 0).toNat ≠ 10))) :=
          EvE.bin hcast1b (EvE.const _)
            (ne_i32 _ 10 (by have := UInt8.toNat_lt (blk.getD (e + 1) 0); omega) (by omega))
        by_cases h10 : (blk.getD (e + 1) 0).toNat = 10
        · have h10g : blk.getD (e + 1) 0 = 10 := UInt8.toNat_inj.mp (by simpa using h10)
          have h10' : (blk[e + 1]?.getD 0).toNat = 10 := by
            simpa [List.getD_eq_getElem?_getD] using h10
          have hit4 : ExS Gen.prog s0
              (.ite (.bin .ne (some ⟨32, true⟩)
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
                  (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 1)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1)))
                (.const (.int ⟨32, true⟩ 10))) (.ret (some (.var 1))) .skip)
              .normal s0 := by
            refine ExS.ite (bc := decide ((blk.getD (e + 1) 0).toNat ≠ 10)) hne1 (tb _) ?_
            rw [if_neg (by simp [h10'])]; exact ExS.skip
          have hcf : crlfNext blk e len = e + 1 := by
            rw [crlfNext_unfold]; rw [if_pos ⟨hlt, h13g, h1lt, h10g⟩]
          refine ⟨s0, ?_, rfl⟩
          rw [hcf]
          have hret : ExS Gen.prog s0
              (.ret (some (.bin .add (some ⟨64, false⟩) (.var 1)
                (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))))
              (.ret (some (.int ⟨64, false⟩ (e + 1)))) s0 := ExS.ret hadd1
          exact ExS.seq hskip1 (ExS.seq hskip2 (ExS.seq hskip3 (ExS.seq hit4 hret)))
        · have h10g : blk.getD (e + 1) 0 ≠ 10 := by
            intro hc; apply h10; rw [hc]; rfl
          have hit4 : ExS Gen.prog s0
              (.ite (.bin .ne (some ⟨32, true⟩)
                (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
                  (.index (.var 0) (.bin .add (some ⟨64, false⟩) (.var 1)
                    (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))) 1)))
                (.const (.int ⟨32, true⟩ 10))) (.ret (some (.var 1))) .skip)
              (.ret (some (.int ⟨64, false⟩ e))) s0 := by
            refine ExS.ite (bc := decide ((blk.getD (e + 1) 0).toNat ≠ 10)) hne1 (tb _) ?_
            rw [if_pos (by simpa using h10)]; exact ExS.ret (EvE.var l1)
          have hcf : crlfNext blk e len = e := by
            rw [crlfNext_unfold]; rw [if_neg]
            intro hc; exact h10g hc.2.2.2
          refine ⟨s0, ?_, rfl⟩
          rw [hcf]
          exact ExS.seq hskip1 (ExS.seq hskip2 (ExS.seq hskip3 (ExS.seq_ret hit4)))
      · have hge' : e + 1 ≥ len := by omega
        have hit3 : ExS Gen.prog s0
            (.ite (.bin .ge (some ⟨64, false⟩)
              (.bin .add (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
              (.var 2)) (.ret (some (.var 1))) .skip)
            (.ret (some (.int ⟨64, false⟩ e))) s0 := by
          refine ExS.ite (bc := decide (e + 1 ≥ len)) hge2 (tb _) ?_
          rw [if_pos (by simpa using hge')]; exact ExS.ret (EvE.var l1)
        have hcf : crlfNext blk e len = e := by
          rw [crlfNext_unfold]; rw [if_neg]
          intro hc; omega
        refine ⟨s0, ?_, rfl⟩
        rw [hcf]
        exact ExS.seq hskip1 (ExS.seq hskip2 (ExS.seq_ret hit3))
    · have h13g : blk.getD e 0 ≠ 13 := by
        intro hc; apply h13; rw [hc]; rfl
      have hit2 : ExS Gen.prog s0
          (.ite (.bin .ne (some ⟨32, true⟩)
            (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.var 1) 1)))
            (.const (.int ⟨32, true⟩ 13))) (.ret (some (.var 1))) .skip)
          (.ret (some (.int ⟨64, false⟩ e))) s0 := by
        refine ExS.ite (bc := decide ((blk.getD e 0).toNat ≠ 13)) hne0 (tb _) ?_
        rw [if_pos (by simpa using h13)]; exact ExS.ret (EvE.var l1)
      have hcf : crlfNext blk e len = e := by
        rw [crlfNext_unfold]; rw [if_neg]
        intro hc; exact h13g hc.2.1
      refine ⟨s0, ?_, rfl⟩
      rw [hcf]
      exact ExS.seq hskip1 (ExS.seq_ret hit2)

end Obj.C.Proofs
