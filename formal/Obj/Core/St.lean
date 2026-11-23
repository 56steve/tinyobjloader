import Obj.Core.Rec
/-!
# Parser state `tobj_core_st` and `tobj_core_emit`
-/
namespace Obj.Core
open Obj.C

/-- The parser state (pointer fields as values, counters as naturals). -/
structure CSt where
  buf : Val
  lim : Val
  out : Val
  cap : Nat
  nrec : Nat
  nv : Nat
  nvt : Nat
  nvn : Nat
  nev : Nat
  line : Nat
  ev1 : Nat
  sg : Nat
  err : Nat

def CSt.fields (σ : CSt) : List (Nat × Nat × Nat) :=
  [(0, 8, ptrPack σ.buf), (8, 8, ptrPack σ.lim), (16, 8, ptrPack σ.out), (24, 8, σ.cap), (32, 8, σ.nrec),
   (40, 8, σ.nv), (48, 8, σ.nvt), (56, 8, σ.nvn), (64, 8, σ.nev), (72, 8, σ.line), (80, 8, σ.ev1),
   (88, 4, σ.sg), (92, 4, σ.err)]

/-- `σ` lies at `blk[o, o+96)`. -/
def StAt (blk : Block) (o : Nat) (σ : CSt) : Prop :=
  o + 96 ≤ blk.length ∧ ∀ f ∈ σ.fields, Cell blk (o + f.1) f.2.1 f.2.2

/-- Output array: the first `min recs.length cap` slots hold `recs`. -/
def OutAt (OB : Block) (cap : Nat) (recs : List Rec) : Prop :=
  112 * cap ≤ OB.length ∧ ∀ j (hj : j < recs.length), j < cap → (OB.drop (112 * j)).take 112 = encRec recs[j]

theorem stAt_cell (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (off k v : Nat)
    (hm : (off, k, v) ∈ σ.fields) : Cell blk (o + off) k v := h.2 _ hm

theorem stAt_nrec (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 32) (encodeLE 8 v)) o { σ with nrec := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 32 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 32) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_nv (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 40) (encodeLE 8 v)) o { σ with nv := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 40 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 40) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_nvt (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 48) (encodeLE 8 v)) o { σ with nvt := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 48 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 48) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_nvn (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 56) (encodeLE 8 v)) o { σ with nvn := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 56 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 56) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_nev (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 64) (encodeLE 8 v)) o { σ with nev := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 64 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 64) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_line (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 72) (encodeLE 8 v)) o { σ with line := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 72 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 72) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_ev1 (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 64) :
    StAt (splice blk (o + 80) (encodeLE 8 v)) o { σ with ev1 := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 80 + (encodeLE 8 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 80) 0 (encodeLE 8 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_sg (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 32) :
    StAt (splice blk (o + 88) (encodeLE 4 v)) o { σ with sg := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 88 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 88) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)

theorem stAt_err (blk : Block) (o : Nat) (σ : CSt) (h : StAt blk o σ) (v : Nat) (hv : v < 2 ^ 32) :
    StAt (splice blk (o + 92) (encodeLE 4 v)) o { σ with err := v } := by
  obtain ⟨hl, hc⟩ := h
  have hl' : o + 92 + (encodeLE 4 v).length ≤ blk.length := by simp; omega
  refine ⟨by rw [splice_length _ _ _ hl']; exact hl, fun f hf => ?_⟩
  simp only [CSt.fields, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cell_splice_same _ _ _ _ (by omega) (by simpa using hv)
    | exact cell_splice_other blk (o + 92) 0 (encodeLE 4 v) _ _ _ hl' (hc _ (by simp [CSt.fields])) (by simp <;> omega)


/-- The output relation: no array, or an array whose first slots hold `recs`. -/
def OutRel (m : Mem) (σ : CSt) (recs : List Rec) : Prop :=
  match σ.out with
  | .null => True
  | .ptr ob 0 => ∃ OB, m ob = some OB ∧ OutAt OB σ.cap recs
  | _ => False

theorem outAt_snoc_full (OB : Block) (cap : Nat) (recs : List Rec) (r : Rec) (h : OutAt OB cap recs)
    (hk : cap ≤ recs.length) : OutAt OB cap (recs ++ [r]) := by
  refine ⟨h.1, fun j hj hjc => ?_⟩
  rw [List.getElem_append_left (by omega)]
  exact h.2 j (by omega) hjc

theorem outAt_snoc (OB : Block) (cap : Nat) (recs : List Rec) (r : Rec) (h : OutAt OB cap recs)
    (hk : recs.length < cap) :
    OutAt (splice OB (112 * recs.length) (encRec r)) cap (recs ++ [r]) := by
  have hl : 112 * recs.length + (encRec r).length ≤ OB.length := by rw [encRec_length]; have := h.1; omega
  refine ⟨by rw [splice_length _ _ _ hl]; exact h.1, fun j hj hjc => ?_⟩
  by_cases hj' : j < recs.length
  · rw [List.getElem_append_left hj', read_prefix OB _ _ hl _ _ (by omega)]
    exact h.2 j hj' hjc
  · have : j = recs.length := by simp at hj; omega
    subst this
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have := splice_inside OB (112 * recs.length) (encRec r) hl
    rwa [encRec_length] at this

/-- `memcpy(dst, src, n)` between distinct blocks, as a rewrite. -/
theorem memcpy_run (M : Mem) (db sb : Nat) (D B : Block) (doff soff n : Nat) (hne : db ≠ sb)
    (hD : M db = some D) (hB : M sb = some B) (hDl : doff + n ≤ D.length) (hBl : soff + n ≤ B.length)
    (hn : n < 2 ^ 64) :
    ∃ K s', (∀ k, K ≤ k → execStmt Gen.prog k
        ⟨frameLocals [0, 1, 2] [.ptr db doff, .ptr sb soff, .int u64 n], M, false⟩ Gen.tobj_memcpy.body =
        .ok (.ret (some (.ptr db doff)), s')) ∧
      s'.mem db = some (splice D doff ((B.drop soff).take n)) ∧ ∀ b, b ≠ db → s'.mem b = M b := by
  obtain ⟨s', ⟨K, hK⟩, h1, h2⟩ :=
    Obj.C.Proofs.memcpy_exs M db sb D B doff soff n hne hD hB hDl hBl hn
  exact ⟨K, s', fun k hk => by have := hK k hk; simp only [params_tobj_memcpy] at this; exact this, h1, h2⟩

/-- The `st` pointer of the handlers and the record buffer: distinct from the output array. -/
structure EmitCtx where
  sb : Nat
  so : Nat
  rb : Nat
  ro : Nat

set_option maxHeartbeats 4000000 in
/-- **`tobj_core_emit`**: append `r` (at `rb:ro`) to the stream. -/
theorem emit_run (m : Mem) (sb so : Nat) (SB : Block) (σ : CSt) (hS : m sb = some SB) (hst : StAt SB so σ)
    (rb ro : Nat) (RB : Block) (r : Rec) (hR : m rb = some RB) (hra : RecAt RB ro r) (recs : List Rec)
    (hrel : OutRel m σ recs) (hlen : recs.length = σ.nrec) (hn64 : σ.nrec + 1 < 2 ^ 64)
    (hcap : σ.cap < 2 ^ 57) (hso : so < 2 ^ 32) (hro : ro < 2 ^ 32) (hsr : sb ≠ rb)
    (hob : ∀ ob o, σ.out = .ptr ob o → ob ≠ sb ∧ ob ≠ rb) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1] [.ptr sb so, .ptr rb ro], m, false⟩ Gen.tobj_core_emit.body = .ok (.normal, s')) ∧
      s'.mem sb = some (splice SB (so + 32) (encodeLE 8 (σ.nrec + 1))) ∧
      OutRel s'.mem { σ with nrec := σ.nrec + 1 } (recs ++ [r]) ∧
      (∀ b, b ≠ sb → (∀ ob o, σ.out = .ptr ob o → b ≠ ob) → s'.mem b = m b) := by
  have c16 := stAt_cell SB so σ hst 16 8 (ptrPack σ.out) (by simp [CSt.fields])
  have c24 := stAt_cell SB so σ hst 24 8 σ.cap (by simp [CSt.fields])
  have c32 := stAt_cell SB so σ hst 32 8 σ.nrec (by simp [CSt.fields])
  have hl24 := load_int_cell m sb (so + 24) σ.cap ⟨64, false⟩ SB hS c24
  have hl32 := load_int_cell m sb (so + 32) σ.nrec ⟨64, false⟩ SB hS c32
  have hl16 := load_ptr_cell m sb (so + 16) σ.out SB hS c16
  have hsto := store_int_cell m sb (so + 32) (σ.nrec + 1) ⟨64, false⟩ SB hS (by simp [IntTy.bytes]; have := hst.1; omega)
  simp only [IntTy.bytes] at hsto
  have hp := fun k (hk : so + k ≤ SB.length) => ptrAddN_ptr m sb so k SB hS hk
  have hsl := hst.1
  have hrel' := hrel
  unfold OutRel at hrel'
  cases hout : σ.out with
  | null =>
    rw [hout] at hl16 hrel'
    refine ⟨60, ⟨(frameLocals [0, 1] [.ptr sb so, .ptr rb ro]).upd 2 (.int u64 σ.nrec), m.upd sb
      (splice SB (so + 32) (encodeLE 8 (σ.nrec + 1))), false⟩, ?_, by simp [Mem.upd], ?_, ?_⟩
    · apply fuel60; intro j
      mc_simp [Gen.tobj_core_emit, hl16, ptrUnpack_pack_null, hl24, hl32, hsto, hp]
    · simp [OutRel, hout]
    · intro b hb _; simp [Mem.upd, hb]
  | ptr ob oo =>
    rw [hout] at hl16 hrel'
    have hob' := hob ob oo hout
    cases oo with
    | succ _ => exact hrel'.elim
    | zero =>
    obtain ⟨OB, hOB, hoa⟩ := hrel'
    have hpu := ptrUnpack_pack ob 0 (by decide)
    by_cases hk : σ.nrec < σ.cap
    · have hix := ptrAddN_ptr m ob 0 (σ.nrec * 112) OB hOB (by have := hoa.1; simp; omega)
      obtain ⟨K, s1, hmc, hd, hfr⟩ := memcpy_run m ob rb OB RB (σ.nrec * 112) ro 112 hob'.2 hOB hR
        (by have := hoa.1; omega) hra.1 (by decide)
      rw [recAt_bytes RB ro r hra] at hd
      have hs1 : s1.mem sb = some SB := by rw [hfr sb (Ne.symm hob'.1)]; exact hS
      have hsto' := store_int_cell s1.mem sb (so + 32) (σ.nrec + 1) ⟨64, false⟩ SB hs1
        (by simp [IntTy.bytes]; omega)
      simp only [IntTy.bytes] at hsto'
      refine ⟨K + 60, ⟨(frameLocals [0, 1] [.ptr sb so, .ptr rb ro]).upd 2 (.int u64 σ.nrec), s1.mem.upd sb
        (splice SB (so + 32) (encodeLE 8 (σ.nrec + 1))), false⟩, ?_, by simp [Mem.upd], ?_, ?_⟩
      · intro n hn; obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 60 := ⟨n - K - 60, by omega⟩
        mc_simp [Gen.tobj_core_emit, hl16, hpu, hl24, hl32, hp, hk, hix, hmc, hsto']
      · simp only [OutRel, hout]
        refine ⟨splice OB (σ.nrec * 112) (encRec r), by simp [Mem.upd, hob'.1, hd], ?_⟩
        have := outAt_snoc OB σ.cap recs r hoa (by omega)
        rw [hlen, Nat.mul_comm] at this
        exact this
      · intro b hb hb2; simp [Mem.upd, hb]; exact hfr b (hb2 ob 0 rfl)
    · refine ⟨60, ⟨(frameLocals [0, 1] [.ptr sb so, .ptr rb ro]).upd 2 (.int u64 σ.nrec), m.upd sb
        (splice SB (so + 32) (encodeLE 8 (σ.nrec + 1))), false⟩, ?_, by simp [Mem.upd], ?_, ?_⟩
      · apply fuel60; intro j
        mc_simp [Gen.tobj_core_emit, hl16, hpu, hl24, hl32, hsto, hp, hk]
      · simp only [OutRel, hout]
        exact ⟨OB, by simp [Mem.upd, hob'.1, hOB], outAt_snoc_full OB σ.cap recs r hoa (by omega)⟩
      · intro b hb _; simp [Mem.upd, hb]
  | _ => rw [hout] at hrel'; exact hrel'.elim

end Obj.Core
