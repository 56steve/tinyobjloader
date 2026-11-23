import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Trim
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### A counted loop `for (c = lo; cond; c++) body` -/

theorem count_loop (c lo hi : Nat) (hhi : hi < 2147483647) (cond : Expr) (body : Stmt)
    (Inv : Nat → State → Prop)
    (hc : ∀ i s, Inv i s → s.locals c = some (.int ⟨32, true⟩ i))
    (ht : ∀ i s, lo ≤ i → i < hi → Inv i s → ∃ s', EvE Gen.prog s cond (boolVal true) ∧
      ExS Gen.prog s body .normal s' ∧ s'.locals c = s.locals c ∧
      Inv (i + 1) { s' with locals := s'.locals.upd c (.int ⟨32, true⟩ (i + 1)) })
    (hf : ∀ s, Inv hi s → EvE Gen.prog s cond (boolVal false))
    (s : State) (hlo : lo ≤ hi) (hs : Inv lo s) :
    ∃ sf, ExS Gen.prog s (.loop (.ite cond body .brk) (incStep c)) .normal sf ∧ Inv hi sf := by
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (body := .ite cond body .brk) (step := incStep c)
    (P := fun k s => k ≤ hi - lo ∧ Inv (hi - k) s) (Q := Inv hi) (n := hi - lo) (s := s)
    ⟨le_refl _, by rw [show hi - (hi - lo) = lo from by omega]; exact hs⟩
    (by
      intro k t ⟨hk, ht'⟩
      obtain ⟨t', hcnd, hb, hloc, hinv⟩ := ht (hi - (k + 1)) t (by omega) (by omega) ht'
      have hct : t'.locals c = some (.int ⟨32, true⟩ (hi - (k + 1))) := by rw [hloc]; exact hc _ _ ht'
      refine ⟨t', _, ExS.ite hcnd (bc := true) (truthy_boolVal true) hb,
        incStep_exs t' c (hi - (k + 1)) (by omega) hct, by omega, ?_⟩
      rw [show hi - k = hi - (k + 1) + 1 from by omega]; exact hinv)
    (by
      intro t ⟨_, ht'⟩
      rw [Nat.sub_zero] at ht'
      exact ⟨t, ExS.ite (hf t ht') (bc := false) (truthy_boolVal false) ExS.brk, ht'⟩)
  exact ⟨sf, hl, hq⟩

/-! ### Character expressions -/

theorem cast_i8_i32 (v : Nat) (hv : v < 128) :
    evalCast ⟨8, true⟩ (.int ⟨32, true⟩ v) = .ok (.int ⟨8, true⟩ v) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]; omega

/-- `(char)c` for a literal `c`. -/
theorem chr_const_eval (s : State) (v : Nat) (hv : v < 128) :
    EvE Gen.prog s (.cast ⟨8, true⟩ (.const (.int ⟨32, true⟩ v))) (.int ⟨8, true⟩ v) :=
  EvE.cast (EvE.const _) (cast_i8_i32 v hv)

theorem i32_add_small (a b : Nat) (h : a + b < 2147483648) :
    evalBin .add (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b) =
      .ok (.int ⟨32, true⟩ (a + b)) := by
  simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.toInt, IntTy.wrap, IntTy.modulus,
    IntTy.inRange, IntTy.minVal, IntTy.maxVal, Res.bind, show ¬ 2147483648 ≤ a from by omega,
    show ¬ 2147483648 ≤ b from by omega]
  rw [if_pos ⟨by omega, by omega⟩]
  congr 2; omega

theorem cast_i32_of_u8 (v : Nat) (hv : v < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ v) = .ok (.int ⟨32, true⟩ v) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]; omega

/-- `(char)('0' + ds[i])` for a decimal digit `ds[i]`. -/
theorem chr_digit_eval (s : State) (db : Block) (g : Nat → Nat) (nd i : Nat) (ie : Expr)
    (hm : s.mem 10004 = some db) (hds : DsF db g nd) (hi : i < nd) (hg : g i < 10) (hl : nd ≤ db.length)
    (hnd : nd < 2147483648) (hie : EvE Gen.prog s ie (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.cast ⟨8, true⟩ (.bin .add (some ⟨32, true⟩) (.const (.int ⟨32, true⟩ 48))
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0)) ie 1)))))
      (.int ⟨8, true⟩ (48 + g i)) := by
  have hidx := idx_byte_i32 s 10004 db i ie hm (by omega) (by omega) hie
  have hld := EvE.load hidx (load_ds s.mem db g nd i hm hds hi (by omega) hl)
  exact EvE.cast (EvE.bin (EvE.const _) (EvE.cast hld (cast_i32_of_u8 _ (by omega)))
    (i32_add_small 48 (g i) (by omega))) (cast_i8_i32 _ (by omega))

end Obj.C.Proofs
