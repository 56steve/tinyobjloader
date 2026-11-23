import Obj.C.Proofs.ObjLineIndex
namespace Obj.C.Proofs
open Obj.C Obj

/-- The store/set prefix of the line-index loop body (before the break/CRLF
    tests). -/
def liStoreStmt : Stmt :=
  .seq (.store (.int ⟨64, false⟩) (.field (.index (.var 2) (.var 3) 16) 0) (.var 4))
    (.seq (.store (.int ⟨64, false⟩) (.field (.index (.var 2) (.var 3) 16) 8)
        (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4)))
      (.set 3 (.bin .add (some ⟨64, false⟩)
        (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))))

/-- Store segment: write `(i, e-i)` at slot `n`, then set `count = n+1`. -/
theorem liStoreStmt_exs (s : State) (vb ob len i n e : Nat) (buf out : Block)
    (hbuf : s.mem vb = some buf) (hout : s.mem ob = some out)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h3 : s.locals 3 = some (.int ⟨64, false⟩ n))
    (h4 : s.locals 4 = some (.int ⟨64, false⟩ i))
    (h5 : s.locals 5 = some (.int ⟨64, false⟩ e))
    (hie : i ≤ e) (hcap : 16 * n + 16 ≤ out.length)
    (hnadd : n + 1 < 18446744073709551616) (hne : vb ≠ ob) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s liStoreStmt .normal s' ∧
      s'.mem ob = some (writeLineAt out n i (e - i)) ∧
      s'.mem vb = some buf ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (n + 1)) ∧
      s'.locals 4 = some (.int ⟨64, false⟩ i) ∧
      s'.locals 5 = some (.int ⟨64, false⟩ e) ∧
      s'.ro = false := by
  have hidx : EvE Gen.prog s (.index (.var 2) (.var 3) 16) (.ptr ob (n * 16)) :=
    EvE.index (EvE.var h2) (EvE.var h3) (by simp [ptrAddN, hout]; omega)
  have hf0 : EvE Gen.prog s (.field (.index (.var 2) (.var 3) 16) 0) (.ptr ob (n * 16)) :=
    EvE.field hidx (by simp [ptrAddN, hout]; omega)
  have hi : EvE Gen.prog s (.var 4) (.int ⟨64, false⟩ i) := EvE.var h4
  obtain ⟨s1, h1, hm1, hro1, hloc1⟩ :=
    store_intK_exs s ⟨64, false⟩ 8 rfl (.field (.index (.var 2) (.var 3) 16) 0) (.var 4)
      ob (n * 16) out i hf0 hi hout (by omega) hro
  have hsl1 : s1.mem ob = some (splice out (n * 16) (encodeLE 8 i)) := by
    rw [hm1]; simp [splice]
  have hlen1 : (splice out (n * 16) (encodeLE 8 i)).length = out.length :=
    splice_length out (n * 16) (encodeLE 8 i) (by simp [encodeLE_length]; omega)
  -- second store: field 8 of the same slot
  have h2' : s1.locals 2 = some (.ptr ob 0) := by rw [hloc1]; exact h2
  have h3' : s1.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hloc1]; exact h3
  have h4' : s1.locals 4 = some (.int ⟨64, false⟩ i) := by rw [hloc1]; exact h4
  have h5' : s1.locals 5 = some (.int ⟨64, false⟩ e) := by rw [hloc1]; exact h5
  have hidx2 : EvE Gen.prog s1 (.index (.var 2) (.var 3) 16)
      (.ptr ob (n * 16)) :=
    EvE.index (EvE.var h2') (EvE.var h3') (by
      simp [ptrAddN, hsl1]; omega)
  have hf8 : EvE Gen.prog s1 (.field (.index (.var 2) (.var 3) 16) 8)
      (.ptr ob (n * 16 + 8)) :=
    EvE.field hidx2 (by simp [ptrAddN, hsl1]; omega)
  have hsub : EvE Gen.prog s1 (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4))
      (.int ⟨64, false⟩ (e - i)) :=
    EvE.bin (EvE.var h5') (EvE.var h4') (u64_sub_val e i hie)
  have hcap1 : 16 * n + 16 ≤ (splice out (n * 16) (encodeLE 8 i)).length := by
    rw [hlen1]; exact hcap
  obtain ⟨s2, h2s, hm2, hro2, hloc2⟩ :=
    store_intK_exs s1 ⟨64, false⟩ 8 rfl (.field (.index (.var 2) (.var 3) 16) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4)) ob (n * 16 + 8)
      (splice out (n * 16) (encodeLE 8 i)) (e - i) hf8 hsub hsl1
      (by omega) (by rw [hro1]; exact hro)
  -- count = n+1
  have h3'' : s2.locals 3 = some (.int ⟨64, false⟩ n) := by rw [hloc2]; exact h3'
  have hcast : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega))
  have hc3 : EvE Gen.prog s2 (.var 3) (.int ⟨64, false⟩ n) := EvE.var h3''
  have hadd : EvE Gen.prog s2 (.bin .add (some ⟨64, false⟩)
      (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (.int ⟨64, false⟩ (n + 1)) :=
    EvE.bin hc3 hcast (u64_add_val n 1 hnadd)
  let s3 : State := { s2 with locals := s2.locals.upd 3 (.int ⟨64, false⟩ (n + 1)) }
  have hset : ExS Gen.prog s2
      (.set 3 (.bin .add (some ⟨64, false⟩)
        (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
      .normal s3 :=
    ExS.set hadd
  refine ⟨s3, ExS.seq h1 (ExS.seq h2s hset), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s3.mem ob = some (writeLineAt out n i (e - i))
    rw [writeLineAt_splice2 out n i (e - i) hcap]
    show s2.mem ob = some (splice (splice out (16 * n) (encodeLE 8 i)) (16 * n + 8) (encodeLE 8 (e - i)))
    rw [hm2]
    simp only [Mem.upd, if_true]
    rw [Nat.mul_comm n 16]
    conv_rhs => rw [splice]
    simp [encodeLE_length]
  · show s3.mem vb = some buf
    show s2.mem vb = some buf
    rw [hm2]
    rw [hm1]
    simp [Mem.upd, hne, hbuf]
  · show s3.locals 3 = some (.int ⟨64, false⟩ (n + 1))
    simp [s3]
  · show s3.locals 4 = some (.int ⟨64, false⟩ i)
    simp [s3, hloc2, hloc1, h4]
  · show s3.locals 5 = some (.int ⟨64, false⟩ e)
    simp [s3, hloc2, hloc1, h5]
  · show s3.ro = false
    simp [s3, hro2, hro1]
    exact hro

/-- Call `tobj_next_eol`, store the entry, advance the count. -/
theorem liCallStmt_exs (s : State) (vb ob len i n : Nat) (buf out : Block)
    (hbuf : s.mem vb = some buf) (hout : s.mem ob = some out)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (h1 : s.locals 1 = some (.int ⟨64, false⟩ len))
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h3 : s.locals 3 = some (.int ⟨64, false⟩ n))
    (h4 : s.locals 4 = some (.int ⟨64, false⟩ i))
    (hile : i ≤ len) (hlenb : len ≤ buf.length)
    (hb64 : buf.length < 18446744073709551616)
    (hcap : 16 * n + 16 ≤ out.length)
    (hnadd : n + 1 < 18446744073709551616) (hne : vb ≠ ob) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.seq (.set 5 (.call 15 [(.var 0), (.var 4), (.var 1)])) liStoreStmt) .normal s' ∧
      s'.mem ob = some (writeLineAt out n i (nextEolFrom buf i len - i)) ∧
      s'.mem vb = some buf ∧
      s'.locals 3 = some (.int ⟨64, false⟩ (n + 1)) ∧
      s'.locals 4 = some (.int ⟨64, false⟩ i) ∧
      s'.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) ∧
      s'.ro = false := by
  have hargs : EvArgs Gen.prog s [(.var 0), (.var 4), (.var 1)]
      [.ptr vb 0, .int ⟨64, false⟩ i, .int ⟨64, false⟩ len] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h4)
      (EvArgs.cons (EvE.var h1) EvArgs.nil))
  obtain ⟨sNE, hbNE, -⟩ :=
    tobj_next_eol_refines s.mem vb buf i len true hbuf hile hlenb hb64
  have hcall : EvE Gen.prog s (.call 15 [(.var 0), (.var 4), (.var 1)])
      (.int ⟨64, false⟩ (nextEolFrom buf i len)) :=
    EvE.call hargs (by rfl) (by simp [Gen.tobj_next_eol]) hbNE
  let s1 : State := { s with locals := s.locals.upd 5 (.int ⟨64, false⟩ (nextEolFrom buf i len)) }
  have hset : ExS Gen.prog s
      (.set 5 (.call 15 [(.var 0), (.var 4), (.var 1)])) .normal s1 :=
    ExS.set hcall
  have h0' : s1.locals 0 = some (.ptr vb 0) := by simp [s1, Locals.upd, h0]
  have h1' : s1.locals 1 = some (.int ⟨64, false⟩ len) := by simp [s1, Locals.upd, h1]
  have h2' : s1.locals 2 = some (.ptr ob 0) := by simp [s1, Locals.upd, h2]
  have h3' : s1.locals 3 = some (.int ⟨64, false⟩ n) := by simp [s1, Locals.upd, h3]
  have h4' : s1.locals 4 = some (.int ⟨64, false⟩ i) := by simp [s1, Locals.upd, h4]
  have h5' : s1.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) := by
    simp [s1, Locals.upd]
  have hro1 : s1.ro = false := by simp [s1, hro]
  have hie : i ≤ nextEolFrom buf i len := nextEolFrom_ge (by omega)
  obtain ⟨s2, hstore, hmo, hmb, h3p, h4p, h5p, hro2⟩ :=
    liStoreStmt_exs s1 vb ob len i n (nextEolFrom buf i len) buf out
      hbuf hout h0' h2' h3' h4' h5' hie hcap hnadd hne hro1
  exact ⟨s2, ExS.seq hset hstore, hmo, hmb, h3p, h4p, h5p, hro2⟩

end Obj.C.Proofs
