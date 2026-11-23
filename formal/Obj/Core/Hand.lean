import Obj.Core.St
/-! Handlers of the verified core: `tobj_core_warn`, ... -/
namespace Obj.Core
open Obj.C

theorem outRel_congr (m m' : Mem) (σ : CSt) (recs : List Rec)
    (h : ∀ ob o, σ.out = .ptr ob o → m' ob = m ob) (hr : OutRel m σ recs) : OutRel m' σ recs := by
  unfold OutRel at *
  cases hout : σ.out with
  | ptr ob o => rw [hout] at hr; cases o with
    | zero => obtain ⟨OB, h1, h2⟩ := hr; exact ⟨OB, by rw [h ob 0 hout]; exact h1, h2⟩
    | succ _ => exact hr.elim
  | null => trivial
  | _ => rw [hout] at hr; exact hr.elim

def warnRec (code line : Nat) : Rec := { recInit 11 with code := code, u0 := line }

/-- The output block is none of `bs`. -/
def OutAvoid (σ : CSt) (bs : List Nat) : Prop := ∀ ob o, σ.out = .ptr ob o → ∀ b ∈ bs, ob ≠ b

set_option maxHeartbeats 4000000 in
/-- **`tobj_core_warn`** appends `warnRec code σ.line`. -/
theorem warn_run (m : Mem) (sb so : Nat) (SB : Block) (σ : CSt) (hS : m sb = some SB) (hst : StAt SB so σ)
    (RB : Block) (hR : m 1302 = some RB) (hRl : 112 ≤ RB.length) (recs : List Rec)
    (hrel : OutRel m σ recs) (hlen : recs.length = σ.nrec) (hn64 : σ.nrec + 1 < 2 ^ 64) (hcap : σ.cap < 2 ^ 57)
    (hso : so < 2 ^ 32) (hsr : sb ≠ 1302) (hav : OutAvoid σ [sb, 1302]) (code : Nat) (hc : code < 2 ^ 32)
    (hline : σ.line < 2 ^ 64) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1] [.ptr sb so, .int ⟨32, false⟩ code], m, false⟩ Gen.tobj_core_warn.body = .ok (.normal, s')) ∧
      s'.mem sb = some (splice SB (so + 32) (encodeLE 8 (σ.nrec + 1))) ∧
      OutRel s'.mem { σ with nrec := σ.nrec + 1 } (recs ++ [warnRec code σ.line]) ∧
      (∃ RB', s'.mem 1302 = some RB' ∧ RB'.length = RB.length) ∧
      (∀ b, b ≠ sb → b ≠ 1302 → (∀ ob o, σ.out = .ptr ob o → b ≠ ob) → s'.mem b = m b) := by
  obtain ⟨li, hi⟩ := rec_init_run m 1302 0 11 RB hR hRl (by decide) (by decide)
  have hra0 := recAt_splice RB 0 (recInit 11) hRl (recInit_wf 11 (by decide))
  obtain ⟨X1, hX1⟩ : ∃ X, X = splice RB 0 (encRec (recInit 11)) := ⟨_, rfl⟩
  rw [← hX1] at hi hra0
  have hX1l : X1.length = RB.length := by rw [hX1]; exact splice_length _ _ _ (by rw [encRec_length]; omega)
  have hsc := store_int_upd m 1302 4 ⟨32, false⟩ code X1 (by simp; omega)
  simp only [Nat.reduceDiv] at hsc
  obtain ⟨X2, hX2⟩ : ∃ X, X = splice X1 4 (encodeLE 4 code) := ⟨_, rfl⟩
  rw [← hX2] at hsc
  have hX2l : X2.length = RB.length := by rw [hX2, splice_length' _ _ 4 _ (by omega)]; exact hX1l
  have hsu := store_int_upd m 1302 24 ⟨64, false⟩ σ.line X2 (by simp; omega)
  simp only [Nat.reduceDiv] at hsu
  obtain ⟨X3, hX3⟩ : ∃ X, X = splice X2 24 (encodeLE 8 σ.line) := ⟨_, rfl⟩
  rw [← hX3] at hsu
  have hra2 := recAt_code X1 0 _ hra0 code hc
  simp only [Nat.zero_add, ← hX2] at hra2
  have hra3 := recAt_u0 X2 0 _ hra2 σ.line hline
  simp only [Nat.zero_add, ← hX3] at hra3
  have hp4 := ptrAddN_upd m 1302 0 4 X1 (by omega)
  have hp24 := ptrAddN_upd m 1302 0 24 X2 (by omega)
  have hpa := ptrAdd_upd m 1302 24 0 X2 (by omega) (by simp; omega)
  have hS2 : (m.upd 1302 X2) sb = some SB := by simp [Mem.upd, hsr, hS]
  have hll := load_int_cell (m.upd 1302 X2) sb (so + 72) σ.line ⟨64, false⟩ SB hS2
    (stAt_cell SB so σ hst 72 8 σ.line (by simp [CSt.fields]))
  have hpst := fun k (hk : so + k ≤ SB.length) => ptrAddN_ptr (m.upd 1302 X2) sb so k SB hS2 hk
  have hsl := hst.1
  have hrel3 : OutRel (m.upd 1302 X3) σ recs :=
    outRel_congr m _ σ recs (fun ob o h => by simp [Mem.upd, hav ob o h 1302 (by simp)]) hrel
  obtain ⟨K, s', he, hsb, hrel', hfr⟩ := emit_run (m.upd 1302 X3) sb so SB σ (by simp [Mem.upd, hsr, hS]) hst
    1302 0 X3 (warnRec code σ.line) (by simp [Mem.upd]) hra3 recs hrel3 hlen hn64 hcap hso (by decide) hsr
    (fun ob o h => ⟨hav ob o h sb (by simp), hav ob o h 1302 (by simp)⟩)
  refine ⟨K + 200, ⟨frameLocals [0, 1] [.ptr sb so, .int ⟨32, false⟩ code], s'.mem, false⟩, fun n hn => ?_, hsb, hrel', ⟨X3, by
      rw [hfr 1302 (Ne.symm hsr) (fun ob o h => Ne.symm (hav ob o h 1302 (by simp)))]; simp [Mem.upd],
      by rw [hX3, splice_length' _ _ 8 _ (by omega)]; exact hX2l⟩, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 200 := ⟨n - K - 200, by omega⟩
    mc_simp [Gen.tobj_core_warn, hi, hsc, hsu, hp4, hp24, hpa, hll, hpst, he]
  · intro b h1 h2 h3
    rw [hfr b h1 h3]; simp [Mem.upd, h2]

end Obj.Core
