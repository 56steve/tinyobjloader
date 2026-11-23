import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Rev
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Trailing-zero trim of the digit buffer (loop 3 of `tobj_w2_emit`) -/

/-- `while (ndig > 1 && g[ndig-1] == 0) ndig--`. -/
def trimN (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | k + 2 => if g (k + 1) = 0 then trimN g (k + 1) else k + 2

theorem trimN_pos (g : Nat → Nat) : ∀ m, 1 ≤ m → 1 ≤ trimN g m ∧ trimN g m ≤ m
  | 0 => by intro h; omega
  | 1 => by intro _; simp [trimN]
  | k + 2 => by
    intro _
    simp only [trimN]
    split
    · have := trimN_pos g (k + 1) (by omega); omega
    · omega

/-- The digits dropped by trimming are zeros. -/
theorem trimN_zeros (g : Nat → Nat) : ∀ m i, trimN g m ≤ i → i < m → g i = 0
  | 0 => by intro i _ h; omega
  | 1 => by intro i h1 h2; simp [trimN] at h1; omega
  | k + 2 => by
    intro i h1 h2
    simp only [trimN] at h1
    split at h1
    · rename_i h
      by_cases hi : i = k + 1
      · subst hi; exact h
      · exact trimN_zeros g (k + 1) i h1 (by omega)
    · omega

theorem cast_u32_of_u8 (v : Nat) (hv : v < 256) :
    evalCast ⟨32, false⟩ (.int ⟨8, false⟩ v) = .ok (.int ⟨32, false⟩ v) := by
  simp [evalCast, IntTy.modulus]; omega

def trBody : Stmt :=
  .ite (.land (.bin .gt (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1)))
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int ⟨8, false⟩) (.index (.const (.ptr 10004 0))
        (.bin .sub (some ⟨32, true⟩) (.var 6) (.const (.int ⟨32, true⟩ 1))) 1))) (.const (.int ⟨32, false⟩ 0))))
    (.set 6 (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 6)) (.const (.int ⟨32, true⟩ 1)))))
    .brk

theorem w2_loop3_ast : Gen.tobj_w2_emit_loop3 = .loop trBody .skip := rfl

theorem trim_loop (g : Nat → Nat) (nd : Nat) (db : Block) (hds : DsF db g nd) (hg : ∀ i, g i < 10)
    (hnd : nd ≤ 19) (hdl : 19 ≤ db.length) :
    ∀ m s, 1 ≤ m → m ≤ nd → s.locals 6 = some (.int ⟨32, true⟩ m) → s.mem 10004 = some db →
      ∃ sf, ExS Gen.prog s (.loop trBody .skip) .normal sf ∧ sf.mem = s.mem ∧ sf.ro = s.ro ∧
        sf.locals 6 = some (.int ⟨32, true⟩ (trimN g m)) ∧ ∀ i, i ≠ 6 → sf.locals i = s.locals i := by
  intro m
  induction m with
  | zero => intro s h; omega
  | succ m ih =>
    intro s h1 h2 l6 hm
    have hgt := EvE.bin (p := Gen.prog) (EvE.var l6) (EvE.const (.int ⟨32, true⟩ 1))
      (i32_gt_val (m + 1) 1 (by omega) (by norm_num))
    cases m with
    | zero =>
      rw [show decide (0 + 1 > 1) = false from by decide] at hgt
      have hb : ExS Gen.prog s trBody .brk s := by
        unfold trBody; exact ExS.ite (EvE.land_false hgt (truthy_boolVal false)) (bc := false)
          (truthy_boolVal false) ExS.brk
      exact ⟨s, ExS.loop_brk hb, rfl, rfl, by simpa [trimN] using l6, fun _ _ => rfl⟩
    | succ k =>
      rw [show decide (k + 1 + 1 > 1) = true from by simp] at hgt
      have hsub := EvE.bin (p := Gen.prog) (EvE.var l6) (EvE.const (.int ⟨32, true⟩ 1))
        (i32_sub_val (k + 1 + 1) 1 (by omega) (by omega) (by omega))
      have hidx := idx_byte_i32 s 10004 db (k + 1 + 1 - 1) _ hm (by omega) (by omega) hsub
      have hld := EvE.load hidx (load_ds s.mem db g nd (k + 1 + 1 - 1) hm hds (by omega)
        (by have := hg (k + 1 + 1 - 1); omega) (by omega))
      have heq := EvE.bin (p := Gen.prog) (EvE.cast hld (cast_u32_of_u8 _ (by have := hg (k + 1 + 1 - 1); omega)))
        (EvE.const (.int ⟨32, false⟩ 0)) (eq_u32 _ 0)
      simp only [show k + 1 + 1 - 1 = k + 1 from rfl] at heq
      by_cases hz : g (k + 1) = 0
      · rw [show decide (g (k + 1) = 0) = true from by simpa using hz] at heq
        have hland := EvE.land_true hgt (truthy_boolVal true) heq (truthy_boolVal true)
        have hdec : EvE Gen.prog s (.cast ⟨32, true⟩ (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 6))
            (.const (.int ⟨32, true⟩ 1)))) (.int ⟨32, true⟩ (k + 1)) :=
          EvE.cast (EvE.bin (EvE.cast (EvE.var l6) (bnCast_i32_i32 _ (by omega))) (EvE.const _)
            (i32_sub_val (k + 1 + 1) 1 (by omega) (by omega) (by omega))) (bnCast_i32_i32 _ (by omega))
        let s1 : State := { s with locals := s.locals.upd 6 (.int ⟨32, true⟩ (k + 1)) }
        have hb : ExS Gen.prog s trBody .normal s1 := by
          unfold trBody; exact ExS.ite hland (bc := true) (truthy_boolVal true) (ExS.set hdec)
        obtain ⟨sf, hl, hmf, hrof, l6f, hlof⟩ := ih s1 (by omega) (by omega) (by simp [s1, Locals.upd]) hm
        refine ⟨sf, ExS.loop_next hb (Or.inl rfl) ExS.skip hl, hmf, hrof, ?_, ?_⟩
        · rw [l6f]; simp [trimN, hz]
        · intro i hi; rw [hlof i hi]; simp [s1, Locals.upd, hi]
      · rw [show decide (g (k + 1) = 0) = false from by simpa using hz] at heq
        have hland := EvE.land_true hgt (truthy_boolVal true) heq (truthy_boolVal false)
        have hb : ExS Gen.prog s trBody .brk s := by
          unfold trBody; exact ExS.ite hland (bc := false) (truthy_boolVal false) ExS.brk
        exact ⟨s, ExS.loop_brk hb, rfl, rfl, by simpa [trimN, hz] using l6, fun _ _ => rfl⟩

end Obj.C.Proofs
