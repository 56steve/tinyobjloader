import Obj.Core.Reals
import Obj.C.Shape
/-!
# The handler environment

Everything a line handler of the verified core relies on: the input buffer,
the literal block, the parser state `*st`, the limits, the output relation
and the synthetic blocks of address-taken locals (whose sizes every
execution preserves, `exec_shape`).
-/
namespace Obj.Core
open Obj.C

/-- Synthetic blocks of the core with the size each needs (max over uses). -/
def SynSz : List (Nat × Nat) :=
  [(1001, 8), (1002, 8), (1003, 112), (1004, 112), (1005, 8), (1006, 1), (1007, 8), (1103, 8), (1104, 1),
   (1105, 112), (1106, 12), (1107, 8), (1108, 1), (1109, 112), (1111, 112), (1206, 112), (1302, 112)]

def synIds : List Nat := SynSz.map Prod.fst

theorem scrOK_shape (S : List (Nat × Nat)) (m m' : Mem) (h : ScrOK S m) (hs : Shape m m') : ScrOK S m' := by
  intro bk hb
  obtain ⟨B, hB, hl⟩ := h bk hb
  have := hs bk.1
  rw [hB] at this
  cases h' : m' bk.1 with
  | none => rw [h'] at this; cases this
  | some B' => rw [h'] at this; simp at this; exact ⟨B', rfl, by omega⟩

theorem scrOK_sub (S T : List (Nat × Nat)) (m : Mem) (h : ScrOK S m) (hST : ∀ x ∈ T, ∃ y ∈ S, y.1 = x.1 ∧ x.2 ≤ y.2) :
    ScrOK T m := by
  intro bk hb
  obtain ⟨y, hy, h1, h2⟩ := hST bk hb
  obtain ⟨B, hB, hl⟩ := h y hy
  exact ⟨B, h1 ▸ hB, by omega⟩

theorem scrOK_get (S : List (Nat × Nat)) (m : Mem) (h : ScrOK S m) (b k : Nat) (hb : (b, k) ∈ S) :
    ∃ B, m b = some B ∧ k ≤ B.length := h _ hb

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

/-- Limits struct at `lb:lo`. -/
def LimAt (LV LA LL : Nat) : Prop :=
  Cell LB lo 8 LV ∧ Cell LB (lo + 8) 8 LA ∧ Cell LB (lo + 16) 8 LL

def Env (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec) : Prop :=
  m vb = some blk ∧ m 4096 = some Gen.literals ∧ m lb = some LB ∧ LimAt lo LB LV LA LL ∧
  (∃ SB, m sb = some SB ∧ StAt SB so σ) ∧ σ.buf = .ptr vb 0 ∧ σ.lim = .ptr lb lo ∧
  OutRel m σ recs ∧ recs.length = σ.nrec ∧ ScrOK SynSz m

/-- The fixed blocks are not synthetic, distinct, and not the output array. -/
def EnvDis (σ : CSt) : Prop :=
  vb ∉ synIds ∧ sb ∉ synIds ∧ lb ∉ synIds ∧ vb ≠ 4096 ∧ sb ≠ 4096 ∧ lb ≠ 4096 ∧ vb ≠ sb ∧ sb ≠ lb ∧
  so < 2 ^ 32 ∧ lo < 2 ^ 32 ∧ vb < 2 ^ 32 ∧ lb < 2 ^ 32 ∧
  OutAvoid σ (vb :: sb :: lb :: 4096 :: synIds)

theorem synIds_ne (b : Nat) (h : b ∉ synIds) (x : Nat) (hx : x ∈ synIds) : b ≠ x := by
  rintro rfl; exact h hx

/-- Changing only synthetic blocks (preserving shape) keeps the environment. -/
theorem env_frame (LV LA LL : Nat) (m m' : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ)
    (hf : ∀ b, b ∉ synIds → m' b = m b) (hs : Shape m m') :
    Env blk vb sb so lb lo LB LV LA LL m' σ recs := by
  obtain ⟨h1, h2, h3, h4, ⟨SB, h5, h5'⟩, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, _, _, _, _, dav⟩ := hd
  refine ⟨by rw [hf vb d1]; exact h1, by rw [hf 4096 (by decide)]; exact h2, by rw [hf lb d3]; exact h3, h4,
    ⟨SB, by rw [hf sb d2]; exact h5, h5'⟩, h6, h7, ?_, h9, scrOK_shape _ _ _ h10 hs⟩
  exact outRel_congr m m' σ recs (fun ob o ho => hf ob (fun hm => dav ob o ho _ (by simp [hm]) rfl)) h8

theorem exec_shape_of {K : Nat} {s : State} {st : Stmt} {o : Outcome} {s' : State}
    (h : ∀ n, K ≤ n → execStmt Gen.prog n s st = .ok (o, s')) : Shape s.mem s'.mem :=
  exec_shape Gen.prog K s st o s' (h K (Nat.le_refl _))

/-- Not the output array. -/
def NotOut (σ : CSt) (b : Nat) : Prop := ∀ ob o, σ.out = .ptr ob o → b ≠ ob

/-- Counter bounds the handlers need. -/
def Bnd (σ : CSt) : Prop :=
  σ.nrec < 2 ^ 60 ∧ σ.cap < 2 ^ 57 ∧ σ.line < 2 ^ 62 ∧ σ.nv < 2 ^ 62 ∧ σ.nvt < 2 ^ 62 ∧ σ.nvn < 2 ^ 62 ∧
    σ.nev < 2 ^ 62 ∧ σ.ev1 < 2 ^ 62 ∧ σ.sg < 2 ^ 32 ∧ σ.err < 2 ^ 32

theorem bnd_nrec (σ : CSt) (h : Bnd σ) (hr : σ.nrec + 1 < 2 ^ 60) : Bnd { σ with nrec := σ.nrec + 1 } := by
  obtain ⟨_, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := h
  exact ⟨hr, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩

set_option maxHeartbeats 4000000 in
theorem env_warn (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (code : Nat) (hc : code < 2 ^ 32) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1] [.ptr sb so, .int ⟨32, false⟩ code], m, false⟩ Gen.tobj_core_warn.body = .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem { σ with nrec := σ.nrec + 1 } (recs ++ [warnRec code σ.line]) ∧
      (∀ b, b ≠ sb → b ≠ 1302 → NotOut σ b → s'.mem b = m b) := by
  obtain ⟨h1, h2, h3, h4, ⟨SB, h5, h5'⟩, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, dso, _, _, _, dav⟩ := hd
  obtain ⟨b1, b2, b3, _⟩ := hb
  obtain ⟨RB, hRB, hRl⟩ := scrOK_get _ _ h10 1302 112 (by simp [SynSz])
  have hs1302 : sb ≠ 1302 := synIds_ne sb d2 1302 (by simp [synIds, SynSz])
  obtain ⟨K, s', he, hsb, hrel, _, hfr⟩ := warn_run m sb so SB σ h5 h5' RB hRB hRl recs h8 h9 (by omega) b2
    dso hs1302 (fun ob o ho b hb' => dav ob o ho b (by simp at hb'; rcases hb' with rfl | rfl <;> simp [synIds, SynSz]))
    code hc (by omega)
  have hsh := exec_shape_of he
  refine ⟨K, s', he, ⟨?_, ?_, ?_, h4, ⟨_, hsb, stAt_nrec SB so σ h5' _ (by omega)⟩, h6, h7, hrel, by simp [h9],
    scrOK_shape _ _ _ h10 hsh⟩, fun b b1 b2 b3 => hfr b b1 b2 b3⟩
  · rw [hfr vb d7 (synIds_ne vb d1 1302 (by simp [synIds, SynSz])) (fun ob o ho => dav ob o ho vb (by simp) |>.symm)]; exact h1
  · rw [hfr 4096 (Ne.symm d5) (by decide) (fun ob o ho => dav ob o ho 4096 (by simp) |>.symm)]; exact h2
  · rw [hfr lb (Ne.symm d8) (synIds_ne lb d3 1302 (by simp [synIds, SynSz])) (fun ob o ho => dav ob o ho lb (by simp) |>.symm)]; exact h3

set_option maxHeartbeats 4000000 in
theorem env_emit (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (rb : Nat) (hrb : rb ∈ synIds) (RB : Block) (r : Rec) (hR : m rb = some RB) (hra : RecAt RB 0 r) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1] [.ptr sb so, .ptr rb 0], m, false⟩ Gen.tobj_core_emit.body = .ok (.normal, s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem { σ with nrec := σ.nrec + 1 } (recs ++ [r]) ∧
      (∀ b, b ≠ sb → NotOut σ b → s'.mem b = m b) := by
  obtain ⟨h1, h2, h3, h4, ⟨SB, h5, h5'⟩, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, dso, _, _, _, dav⟩ := hd
  obtain ⟨b1, b2, b3, _⟩ := hb
  have hsr : sb ≠ rb := synIds_ne sb d2 rb hrb
  obtain ⟨K, s', he, hsb, hrel, hfr⟩ := emit_run m sb so SB σ h5 h5' rb 0 RB r hR hra recs h8 h9 (by omega)
    b2 dso (by decide) hsr (fun ob o ho => ⟨dav ob o ho sb (by simp), dav ob o ho rb (by simp [hrb])⟩)
  have hsh := exec_shape_of he
  refine ⟨K, s', he, ⟨?_, ?_, ?_, h4, ⟨_, hsb, stAt_nrec SB so σ h5' _ (by omega)⟩, h6, h7, hrel, by simp [h9],
    scrOK_shape _ _ _ h10 hsh⟩, fun b b1 b2 => hfr b b1 b2⟩
  · rw [hfr vb d7 (fun ob o ho => dav ob o ho vb (by simp) |>.symm)]; exact h1
  · rw [hfr 4096 (Ne.symm d5) (fun ob o ho => dav ob o ho 4096 (by simp) |>.symm)]; exact h2
  · rw [hfr lb (Ne.symm d8) (fun ob o ho => dav ob o ho lb (by simp) |>.symm)]; exact h3

theorem envDis_congr (σ σ' : CSt) (h : EnvDis vb sb so lb lo σ) (ho : σ'.out = σ.out) : EnvDis vb sb so lb lo σ' := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, dav⟩ := h
  exact ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, fun ob o h' => dav ob o (ho ▸ h')⟩

/-- Rewriting the state block (fields other than `buf/lim/out/cap/nrec`). -/
theorem env_st (LV LA LL : Nat) (m : Mem) (σ σ' : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (SB' : Block)
    (hst : StAt SB' so σ') (hb : σ'.buf = σ.buf) (hlm : σ'.lim = σ.lim) (ho : σ'.out = σ.out)
    (hc : σ'.cap = σ.cap) (hn : σ'.nrec = σ.nrec) :
    Env blk vb sb so lb lo LB LV LA LL (m.upd sb SB') σ' recs := by
  obtain ⟨h1, h2, h3, h4, _, h6, h7, h8, h9, h10⟩ := h
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, _, _, _, _, dav⟩ := hd
  refine ⟨by simp [Mem.upd, d7, h1], by simp [Mem.upd, Ne.symm d5, h2], by simp [Mem.upd, Ne.symm d8, h3], h4,
    ⟨SB', by simp [Mem.upd], hst⟩, hb ▸ h6, hlm ▸ h7, ?_, hn ▸ h9, ?_⟩
  · have : OutRel (m.upd sb SB') σ recs :=
      outRel_congr m _ σ recs (fun ob o ho' => by simp [Mem.upd, dav ob o ho' sb (by simp)]) h8
    unfold OutRel at this ⊢; rw [ho, hc]; exact this
  · intro bk hbk
    obtain ⟨B, hB, hl⟩ := h10 bk hbk
    have : bk.1 ≠ sb := fun e => d2 (e ▸ List.mem_map_of_mem hbk)
    exact ⟨B, by simp [Mem.upd, this, hB], hl⟩

theorem env_stblock (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) : ∃ SB, m sb = some SB ∧ StAt SB so σ := h.2.2.2.2.1

/-- All reads through `st` and `st->lim` a handler performs. -/
theorem env_loads (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) :
    (∀ k, k ≤ 96 → ptrAddN m (.ptr sb so) k = .ok (.ptr sb (so + k))) ∧
    (∀ k, k ≤ 24 → ptrAddN m (.ptr lb lo) k = .ok (.ptr lb (lo + k))) ∧
    load m .ptr (.ptr sb so) = .ok (.ptr vb 0) ∧
    load m .ptr (.ptr sb (so + 8)) = .ok (.ptr lb lo) ∧
    load m (.int u64) (.ptr sb (so + 24)) = .ok (.int u64 σ.cap) ∧
    load m (.int u64) (.ptr sb (so + 32)) = .ok (.int u64 σ.nrec) ∧
    load m (.int u64) (.ptr sb (so + 40)) = .ok (.int u64 σ.nv) ∧
    load m (.int u64) (.ptr sb (so + 48)) = .ok (.int u64 σ.nvt) ∧
    load m (.int u64) (.ptr sb (so + 56)) = .ok (.int u64 σ.nvn) ∧
    load m (.int u64) (.ptr sb (so + 64)) = .ok (.int u64 σ.nev) ∧
    load m (.int u64) (.ptr sb (so + 72)) = .ok (.int u64 σ.line) ∧
    load m (.int u64) (.ptr sb (so + 80)) = .ok (.int u64 σ.ev1) ∧
    load m (.int ⟨32, false⟩) (.ptr sb (so + 88)) = .ok (.int ⟨32, false⟩ σ.sg) ∧
    load m (.int ⟨32, false⟩) (.ptr sb (so + 92)) = .ok (.int ⟨32, false⟩ σ.err) ∧
    load m (.int u64) (.ptr lb lo) = .ok (.int u64 LV) ∧
    load m (.int u64) (.ptr lb (lo + 8)) = .ok (.int u64 LA) ∧
    load m (.int u64) (.ptr lb (lo + 16)) = .ok (.int u64 LL) := by
  obtain ⟨_, _, h3, ⟨c0, c8, c16⟩, ⟨SB, h5, h5'⟩, h6, h7, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, dso, dlo, dvb, dlb, _⟩ := hd
  have hsl := h5'.1
  have hc := fun off k v (hm : (off, k, v) ∈ σ.fields) => stAt_cell SB so σ h5' off k v hm
  have hli := fun off k v (hm : (off, k, v) ∈ σ.fields) =>
    load_int_cell m sb (so + off) v ⟨8 * k, false⟩ SB h5 (by have := hc off k v hm; simpa [IntTy.bytes] using this)
  have hb := load_ptr_cell m sb (so + 0) σ.buf SB h5 (hc 0 8 _ (by simp [CSt.fields]))
  have hlm := load_ptr_cell m sb (so + 8) σ.lim SB h5 (hc 8 8 _ (by simp [CSt.fields]))
  rw [h6, ptrUnpack_pack _ _ (by omega)] at hb
  rw [h7, ptrUnpack_pack _ _ (by omega)] at hlm
  simp only [Nat.add_zero] at hb
  refine ⟨fun k hk => ptrAddN_ptr m sb so k SB h5 (by omega), fun k hk => ptrAddN_ptr m lb lo k LB h3
    (by have := c16.1; omega), hb, hlm, hli 24 8 _ (by simp [CSt.fields]), hli 32 8 _ (by simp [CSt.fields]),
    hli 40 8 _ (by simp [CSt.fields]), hli 48 8 _ (by simp [CSt.fields]), hli 56 8 _ (by simp [CSt.fields]),
    hli 64 8 _ (by simp [CSt.fields]), hli 72 8 _ (by simp [CSt.fields]), hli 80 8 _ (by simp [CSt.fields]),
    hli 88 4 _ (by simp [CSt.fields]), hli 92 4 _ (by simp [CSt.fields]),
    load_int_cell m lb lo LV u64 LB h3 (by simpa [IntTy.bytes] using c0),
    load_int_cell m lb (lo + 8) LA u64 LB h3 (by simpa [IntTy.bytes] using c8),
    load_int_cell m lb (lo + 16) LL u64 LB h3 (by simpa [IntTy.bytes] using c16)⟩

theorem shape_upd (m : Mem) (b : Nat) (B B' : Block) (hb : m b = some B) (hl : B'.length = B.length) :
    Shape m (m.upd b B') := by
  intro b'
  by_cases e : b' = b
  · subst e; simp [Mem.upd, hb, hl]
  · simp [Mem.upd, e]

/-- Rewriting a synthetic block in place keeps the environment. -/
theorem env_upd_syn (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ)
    (b : Nat) (hb : b ∈ synIds) (B B' : Block) (hB : m b = some B) (hl : B'.length = B.length) :
    Env blk vb sb so lb lo LB LV LA LL (m.upd b B') σ recs :=
  env_frame blk vb sb so lb lo LB LV LA LL m _ σ recs h hd
    (fun x hx => by have : x ≠ b := fun e => hx (e ▸ hb); simp [Mem.upd, this]) (shape_upd m b B B' hB hl)

end

end Obj.Core
