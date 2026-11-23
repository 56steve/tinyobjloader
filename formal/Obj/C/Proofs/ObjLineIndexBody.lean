import Obj.C.Proofs.ObjLineIndexCrlf
namespace Obj.C.Proofs
open Obj.C Obj

/-- `set 5 (call 15 [buf,i,len])`: store `nextEolFrom` into local 5. -/
theorem liSet5Call_exs (s : State) (vb : Nat) (buf : Block) (i len : Nat)
    (hbuf : s.mem vb = some buf)
    (h0 : s.locals 0 = some (.ptr vb 0))
    (h1 : s.locals 1 = some (.int ⟨64, false⟩ len))
    (h4 : s.locals 4 = some (.int ⟨64, false⟩ i))
    (hile : i ≤ len) (hlenb : len ≤ buf.length)
    (hb64 : buf.length < 18446744073709551616) :
    ∃ s', ExS Gen.prog s (.set 5 (.call 15 [(.var 0), (.var 4), (.var 1)])) .normal s' ∧
      s'.mem = s.mem ∧ s'.locals 5 = some (.int ⟨64, false⟩ (nextEolFrom buf i len)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 3 = s.locals 3 ∧
      s'.locals 4 = s.locals 4 ∧ s'.ro = s.ro := by
  have hargs : EvArgs Gen.prog s [(.var 0), (.var 4), (.var 1)]
      [.ptr vb 0, .int ⟨64, false⟩ i, .int ⟨64, false⟩ len] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h4) (EvArgs.cons (EvE.var h1) EvArgs.nil))
  obtain ⟨sNE, hbNE, -⟩ :=
    tobj_next_eol_refines s.mem vb buf i len true hbuf hile hlenb hb64
  have hcall : EvE Gen.prog s (.call 15 [(.var 0), (.var 4), (.var 1)])
      (.int ⟨64, false⟩ (nextEolFrom buf i len)) :=
    EvE.call hargs (by rfl) (by simp [Gen.tobj_next_eol]) hbNE
  let s1 : State := { s with locals := s.locals.upd 5 (.int ⟨64, false⟩ (nextEolFrom buf i len)) }
  have hset : ExS Gen.prog s (.set 5 (.call 15 [(.var 0), (.var 4), (.var 1)])) .normal s1 :=
    ExS.set hcall
  refine ⟨s1, hset, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd, h0]
  · simp [s1, Locals.upd, h1]
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd, h4]
  · simp [s1]

/-- First 8-byte store: `out[n].pos = i`. -/
theorem liStore0_exs (s : State) (vb ob : Nat) (out : Block) (n i : Nat)
    (hout : s.mem ob = some out) (hne : vb ≠ ob)
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h3 : s.locals 3 = some (.int ⟨64, false⟩ n))
    (h4 : s.locals 4 = some (.int ⟨64, false⟩ i))
    (hcap : 16 * n + 16 ≤ out.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.store (.int ⟨64, false⟩) (.field (.index (.var 2) (.var 3) 16) 0) (.var 4))
        .normal s' ∧
      s'.mem ob = some (splice out (n * 16) (encodeLE 8 i)) ∧
      s'.mem vb = s.mem vb ∧
      (∀ b, b ≠ ob → s'.mem b = s.mem b) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro := by
  have hidx : EvE Gen.prog s (.index (.var 2) (.var 3) 16) (.ptr ob (n * 16)) :=
    EvE.index (EvE.var h2) (EvE.var h3) (by simp [ptrAddN, hout]; omega)
  have hf0 : EvE Gen.prog s (.field (.index (.var 2) (.var 3) 16) 0) (.ptr ob (n * 16)) :=
    EvE.field hidx (by simp [ptrAddN, hout]; omega)
  obtain ⟨s1, h1, hm1, hro1, hloc1⟩ :=
    store_intK_exs s ⟨64, false⟩ 8 rfl (.field (.index (.var 2) (.var 3) 16) 0) (.var 4)
      ob (n * 16) out i hf0 (EvE.var h4) hout (by omega) hro
  refine ⟨s1, h1, ?_, ?_, ?_, hloc1, hro1⟩
  · rw [hm1]; simp [splice, encodeLE_length]
  · rw [hm1]; simp [Mem.upd, hne]
  · intro b hb; rw [hm1]; simp [Mem.upd, hb]

/-- Second 8-byte store: `out[n].len = e - i`. -/
theorem liStore1_exs (s : State) (vb ob : Nat) (out1 : Block) (n i e : Nat)
    (hout : s.mem ob = some out1) (hne : vb ≠ ob)
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h3 : s.locals 3 = some (.int ⟨64, false⟩ n))
    (h4 : s.locals 4 = some (.int ⟨64, false⟩ i))
    (h5 : s.locals 5 = some (.int ⟨64, false⟩ e))
    (hie : i ≤ e) (hcap : 16 * n + 16 ≤ out1.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.store (.int ⟨64, false⟩) (.field (.index (.var 2) (.var 3) 16) 8)
          (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4)))
        .normal s' ∧
      s'.mem ob = some (splice out1 (n * 16 + 8) (encodeLE 8 (e - i))) ∧
      s'.mem vb = s.mem vb ∧
      (∀ b, b ≠ ob → s'.mem b = s.mem b) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro := by
  have hidx2 : EvE Gen.prog s (.index (.var 2) (.var 3) 16) (.ptr ob (n * 16)) :=
    EvE.index (EvE.var h2) (EvE.var h3) (by simp [ptrAddN, hout]; omega)
  have hf8 : EvE Gen.prog s (.field (.index (.var 2) (.var 3) 16) 8) (.ptr ob (n * 16 + 8)) :=
    EvE.field hidx2 (by simp [ptrAddN, hout]; omega)
  have hsub : EvE Gen.prog s (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4))
      (.int ⟨64, false⟩ (e - i)) :=
    EvE.bin (EvE.var h5) (EvE.var h4) (u64_sub_val e i hie)
  obtain ⟨s2, h2s, hm2, hro2, hloc2⟩ :=
    store_intK_exs s ⟨64, false⟩ 8 rfl (.field (.index (.var 2) (.var 3) 16) 8)
      (.bin .sub (some ⟨64, false⟩) (.var 5) (.var 4)) ob (n * 16 + 8)
      out1 (e - i) hf8 hsub hout (by omega) hro
  refine ⟨s2, h2s, ?_, ?_, ?_, hloc2, hro2⟩
  · rw [hm2]
    simp [splice, encodeLE_length]
  · rw [hm2]; simp [Mem.upd, hne]
  · intro b hb; rw [hm2]; simp [Mem.upd, hb]

/-- `count = n+1`. -/
theorem liSet3_exs (s : State) (n : Nat)
    (h3 : s.locals 3 = some (.int ⟨64, false⟩ n))
    (hnadd : n + 1 < 18446744073709551616) :
    ∃ s', ExS Gen.prog s
        (.set 3 (.bin .add (some ⟨64, false⟩)
          (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))) .normal s' ∧
      s'.mem = s.mem ∧ s'.locals 3 = some (.int ⟨64, false⟩ (n + 1)) ∧
      s'.locals 0 = s.locals 0 ∧ s'.locals 1 = s.locals 1 ∧
      s'.locals 2 = s.locals 2 ∧ s'.locals 4 = s.locals 4 ∧
      s'.locals 5 = s.locals 5 ∧ s'.ro = s.ro := by
  have hcast : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨64, false⟩ 1) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 1 (by omega))
  have hadd : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩) (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))
      (.int ⟨64, false⟩ (n + 1)) :=
    EvE.bin (EvE.var h3) hcast (u64_add_val n 1 hnadd)
  let s1 : State := { s with locals := s.locals.upd 3 (.int ⟨64, false⟩ (n + 1)) }
  have hset : ExS Gen.prog s
      (.set 3 (.bin .add (some ⟨64, false⟩)
        (.var 3) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))))) .normal s1 :=
    ExS.set hadd
  refine ⟨s1, hset, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd]
  · simp [s1, Locals.upd]
  · simp [s1]

end Obj.C.Proofs
