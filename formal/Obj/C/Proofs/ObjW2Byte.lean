import Mathlib.Tactic
import Obj.C.Proofs.ObjBnRoundDigits
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_w2_byte` (fid 77): the snprintf-style byte sink

The writer block `wb` holds `buf` (offset 0), `cap` (8), `len` (16). The
invariant `W2` says that after emitting the byte list `out`, `len = |out|` and,
when `buf` is a real pointer, its block is the original `blk0` with the first
`min(cap, |out|)` bytes replaced by `out`. -/

def bytesOf (l : List Nat) : Block := l.flatMap (fun c => encodeLE 1 c)

theorem bytesOf_length : ∀ l : List Nat, (bytesOf l).length = l.length
  | [] => rfl
  | c :: l => by
    simp only [bytesOf, List.flatMap_cons, List.length_append, encodeLE_length, List.length_cons]
    have := bytesOf_length l
    simp only [bytesOf] at this
    omega

theorem bytesOf_append (a b : List Nat) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf, List.flatMap_append]

def W2 (m : Mem) (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (out : List Nat) : Prop :=
  (∃ wblk, m wb = some wblk ∧ 24 ≤ wblk.length ∧ (wblk.drop 0).take 8 = encodeLE 8 (ptrPack bufv) ∧
    (wblk.drop 8).take 8 = encodeLE 8 cap ∧ (wblk.drop 16).take 8 = encodeLE 8 out.length) ∧
  cap < 18446744073709551616 ∧
  (bufv = .null ∨ ∃ bb, bufv = .ptr bb 0 ∧ bb ≠ wb ∧ bb < 4294967295 ∧ cap ≤ blk0.length ∧
    m bb = some (splice blk0 0 (bytesOf (out.take cap))))

/-- Locations a byte write may touch: the writer block and the buffer. -/
def W2Fr (wb : Nat) (bufv : Val) (m m' : Mem) : Prop :=
  ∀ x, x ≠ wb → (∀ bb, bufv = .ptr bb 0 → x ≠ bb) → m' x = m x

theorem load_null_at (m : Mem) (b o : Nat) (blk : Block) (hm : m b = some blk) (hb : o + 8 ≤ blk.length)
    (hbytes : (blk.drop o).take 8 = encodeLE 8 (ptrPack .null)) :
    load m .ptr (.ptr b o) = .ok .null := by
  have hrb : readBytes m b o 8 = .ok (encodeLE 8 (ptrPack .null)) := by
    simp only [readBytes, hm]; rw [if_pos hb, hbytes]
  have hsz : Ty.size .ptr = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  simp [decodeLE_encodeLE, ptrPack, ptrUnpack]

/-- `w->len := w->len + 1` with the resulting memory made explicit. -/
theorem w2LenIncr_exs' (s : State) (wb : Nat) (blk : Block) (len : Nat)
    (l0 : s.locals 0 = some (.ptr wb 0)) (hm : s.mem wb = some blk) (hlen : 24 ≤ blk.length)
    (hcell : (blk.drop 16).take 8 = encodeLE 8 len) (hlt1 : len + 1 < 18446744073709551616)
    (hro : s.ro = false) :
    ExS Gen.prog s w2LenIncr .normal
      { s with mem := s.mem.upd wb (splice blk 16 (encodeLE 8 (len + 1))) } := by
  have hf : EvE Gen.prog s (.field (.var 0) 16) (.ptr wb 16) :=
    fa_at s _ wb 16 blk (EvE.var l0) hm (by omega)
  have hld : EvE Gen.prog s (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ len) :=
    EvE.load hf (load_u64_w2 s.mem wb 16 blk len hm (by omega) hcell (by omega))
  have hcast : EvE Gen.prog s
      (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩)
        (.cast ⟨64, false⟩ (.load (.int ⟨64, false⟩) (.field (.var 0) 16)))
        (.const (.int ⟨64, false⟩ 1)))) (.int ⟨64, false⟩ (len + 1)) :=
    EvE.cast (EvE.bin (EvE.cast hld (cast_u64_w2 len (by omega))) (EvE.const _) (u64_add_w2 len 1 hlt1))
      (cast_u64_w2 (len + 1) hlt1)
  have hst := store_int s.mem wb 16 blk hm ⟨64, false⟩ (len + 1) (by simp [IntTy.bytes]; omega)
  unfold w2LenIncr
  exact ExS.store hf hcast hro (by simpa [IntTy.bytes] using hst)

theorem tobj_w2_byte_body (m : Mem) (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block) (out : List Nat)
    (c : Nat) (hW : W2 m wb bufv cap blk0 out) (hlen : out.length + 1 < 18446744073709551616) :
    ∃ m', ExS Gen.prog ⟨frameLocals Gen.tobj_w2_byte.params [.ptr wb 0, .int ⟨8, true⟩ c], m, false⟩
      Gen.tobj_w2_byte.body .normal
      ⟨frameLocals Gen.tobj_w2_byte.params [.ptr wb 0, .int ⟨8, true⟩ c], m', false⟩ ∧
      W2 m' wb bufv cap blk0 (out ++ [c]) ∧ W2Fr wb bufv m m' := by
  obtain ⟨⟨wblk, hmw, hlw, hb0, hb8, hb16⟩, hcap, hbuf⟩ := hW
  let s0 : State := ⟨frameLocals Gen.tobj_w2_byte.params [.ptr wb 0, .int ⟨8, true⟩ c], m, false⟩
  have l0 : s0.locals 0 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_w2_byte, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨8, true⟩ c) := by
    simp [s0, frameLocals, Gen.tobj_w2_byte, List.idxOf?, List.findIdx?, List.findIdx?.go]
  set len := out.length with hlendef
  have hf0 : EvE Gen.prog s0 (.field (.var 0) 0) (.ptr wb 0) := fa_at s0 _ wb 0 wblk (EvE.var l0) hmw (by omega)
  have hlenE : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.int ⟨64, false⟩ len) :=
    EvE.load (fa_at s0 _ wb 16 wblk (EvE.var l0) hmw (by omega))
      (load_u64_w2 m wb 16 wblk len hmw (by omega) hb16 (by omega))
  have hcapE : EvE Gen.prog s0 (.load (.int ⟨64, false⟩) (.field (.var 0) 8)) (.int ⟨64, false⟩ cap) :=
    EvE.load (fa_at s0 _ wb 8 wblk (EvE.var l0) hmw (by omega))
      (load_u64_w2 m wb 8 wblk cap hmw (by omega) hb8 hcap)
  have hbody : Gen.tobj_w2_byte.body =
      .seq (.ite (.land (.load .ptr (.field (.var 0) 0)) (.bin .lt (some ⟨64, false⟩)
          (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.load (.int ⟨64, false⟩) (.field (.var 0) 8))))
        (.store (.int ⟨8, true⟩) (.index (.load .ptr (.field (.var 0) 0))
          (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1) (.var 1)) .skip) w2LenIncr := rfl
  rw [hbody]
  -- the new writer block
  let wblk' := splice wblk 16 (encodeLE 8 (len + 1))
  have hl8 : (encodeLE 8 (len + 1)).length = 8 := encodeLE_length 8 _
  have hW' : ∀ m1 : Mem, m1 wb = some wblk → W2Fr wb bufv m m1 →
      (∃ wb', (m1.upd wb wblk') wb = some wb' ∧ 24 ≤ wb'.length ∧ (wb'.drop 0).take 8 = encodeLE 8 (ptrPack bufv) ∧
        (wb'.drop 8).take 8 = encodeLE 8 cap ∧ (wb'.drop 16).take 8 = encodeLE 8 (out ++ [c]).length) := by
    intro m1 _ _
    refine ⟨wblk', Mem.upd_same _ _ _, ?_, ?_, ?_, ?_⟩
    · show 24 ≤ (splice wblk 16 (encodeLE 8 (len + 1))).length
      rw [splice_length _ _ _ (by omega)]; exact hlw
    · rw [read_prefix _ _ _ (by omega) 0 8 (by omega)]; exact hb0
    · rw [read_prefix _ _ _ (by omega) 8 8 (by omega)]; exact hb8
    · have := splice_inside wblk 16 (encodeLE 8 (len + 1)) (by omega)
      rw [hl8] at this
      rw [List.length_append, List.length_singleton, ← hlendef]; exact this
  rcases hbuf with rfl | ⟨bb, rfl, hbw, hbb, hcapb, hmb⟩
  · -- null buffer: only `len` moves
    have hnull : EvE Gen.prog s0 (.load .ptr (.field (.var 0) 0)) .null :=
      EvE.load hf0 (load_null_at m wb 0 wblk hmw (by omega) hb0)
    have hland := EvE.land_false (b := .bin .lt (some ⟨64, false⟩)
      (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) (.load (.int ⟨64, false⟩) (.field (.var 0) 8)))
      hnull (by simp [truthy])
    have hinc := w2LenIncr_exs' s0 wb wblk len l0 hmw hlw hb16 hlen rfl
    refine ⟨m.upd wb wblk', ExS.seq (ExS.ite hland (bc := false) (truthy_boolVal false) ExS.skip) hinc,
      ⟨hW' m hmw (fun _ _ _ => rfl), hcap, Or.inl rfl⟩, ?_⟩
    intro x hx _; exact Mem.upd_ne _ _ hx
  · have hptr : EvE Gen.prog s0 (.load .ptr (.field (.var 0) 0)) (.ptr bb 0) :=
      EvE.load hf0 (load_ptr_at_drop m wb 0 wblk bb 0 hmw hbb (by norm_num) (by omega) hb0)
    have hlt := EvE.bin (p := Gen.prog) hlenE hcapE (u64_lt_val len cap)
    have hland := EvE.land_true hptr (by simp [truthy]) hlt (truthy_boolVal _)
    set B := splice blk0 0 (bytesOf (out.take cap)) with hB
    have hBl : B.length = blk0.length := by
      rw [hB, splice_length _ _ _ (by rw [bytesOf_length, List.length_take]; omega)]
    by_cases hlc : len < cap
    · rw [show decide (len < cap) = true from by simpa using hlc] at hland
      have hidx : EvE Gen.prog s0 (.index (.load .ptr (.field (.var 0) 0))
          (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1) (.ptr bb len) := by
        refine EvE.index hptr hlenE ?_
        rw [if_neg (by decide)]
        show ptrAddN m (.ptr bb 0) (len * 1) = _
        simp only [ptrAddN, hmb]
        rw [if_pos (by omega)]; simp
      have hst := store_int m bb len B hmb ⟨8, true⟩ c (by simp [IntTy.bytes]; omega)
      let m1 := m.upd bb (splice B len (encodeLE 1 c))
      have hS : ExS Gen.prog s0 (.store (.int ⟨8, true⟩) (.index (.load .ptr (.field (.var 0) 0))
          (.load (.int ⟨64, false⟩) (.field (.var 0) 16)) 1) (.var 1)) .normal { s0 with mem := m1 } :=
        ExS.store hidx (EvE.var l1) rfl (by simpa [IntTy.bytes] using hst)
      have hmw1 : m1 wb = some wblk := by show (m.upd bb _) wb = _; rw [Mem.upd_ne _ _ (Ne.symm hbw)]; exact hmw
      have hinc := w2LenIncr_exs' { s0 with mem := m1 } wb wblk len l0 hmw1 hlw hb16 hlen rfl
      have hfr1 : W2Fr wb (.ptr bb 0) m m1 := by
        intro x _ hx; exact Mem.upd_ne _ _ (hx bb rfl)
      refine ⟨m1.upd wb wblk', ExS.seq (ExS.ite hland (bc := true) (truthy_boolVal true) hS) hinc,
        ⟨hW' m1 hmw1 hfr1, hcap, Or.inr ⟨bb, rfl, hbw, hbb, hcapb, ?_⟩⟩, ?_⟩
      · rw [Mem.upd_ne _ _ hbw]; show (m.upd bb _) bb = _; rw [Mem.upd_same]
        have htk : out.take cap = out := List.take_of_length_le (by omega)
        have htk2 : (out ++ [c]).take cap = out ++ [c] :=
          List.take_of_length_le (by simp; omega)
        rw [htk2, bytesOf_append, hB, htk]
        have h1 := splice_append blk0 0 (bytesOf out) (bytesOf [c])
          (by rw [bytesOf_length, bytesOf_length]; simp; omega)
        rw [Nat.zero_add, bytesOf_length] at h1
        rw [← h1]; rfl
      · intro x hx hb
        rw [Mem.upd_ne _ _ hx]; exact hfr1 x hx hb
    · rw [show decide (len < cap) = false from by simpa using hlc] at hland
      have hinc := w2LenIncr_exs' s0 wb wblk len l0 hmw hlw hb16 hlen rfl
      refine ⟨m.upd wb wblk', ExS.seq (ExS.ite hland (bc := false) (truthy_boolVal false) ExS.skip) hinc,
        ⟨hW' m hmw (fun _ _ _ => rfl), hcap, Or.inr ⟨bb, rfl, hbw, hbb, hcapb, ?_⟩⟩, ?_⟩
      · rw [Mem.upd_ne _ _ hbw, List.take_append_of_le_length (by omega)]; exact hmb
      · intro x hx _; exact Mem.upd_ne _ _ hx

/-- Calling `tobj_w2_byte(w, c)` appends `c`. -/
theorem w2_byte_call (s : State) (we ce : Expr) (wb : Nat) (bufv : Val) (cap : Nat) (blk0 : Block)
    (out : List Nat) (c : Nat) (hwe : EvE Gen.prog s we (.ptr wb 0))
    (hce : EvE Gen.prog s ce (.int ⟨8, true⟩ c)) (hro : s.ro = false)
    (hW : W2 s.mem wb bufv cap blk0 out) (hlen : out.length + 1 < 18446744073709551616) :
    ∃ m', ExS Gen.prog s (.call none 77 [we, ce]) .normal { s with mem := m' } ∧
      W2 m' wb bufv cap blk0 (out ++ [c]) ∧ W2Fr wb bufv s.mem m' := by
  obtain ⟨m', hb, hW', hfr⟩ := tobj_w2_byte_body s.mem wb bufv cap blk0 out c hW hlen
  refine ⟨m', ?_, hW', hfr⟩
  have := bn_call_void (p := Gen.prog) (s := s) (f := 77)
    (EvArgs.cons hwe (EvArgs.cons hce EvArgs.nil)) rfl rfl (by rw [hro]; exact hb)
  exact this

end Obj.C.Proofs
