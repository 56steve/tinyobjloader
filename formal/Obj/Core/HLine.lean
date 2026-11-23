import Obj.Core.HVw
import Obj.Core.HF
import Obj.Core.HS
import Obj.Core.HVt
import Obj.Core.Chain
/-! The line dispatcher `tobj_core_line`. -/
namespace Obj.Core
open Obj.C

syntax "mc_simp_big" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| mc_simp_big [$ts,*]) => `(tactic| simp (config := {implicitDefEqProofs := false, maxSteps := 4000000})
      (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply, $ts,*])

def lnTail : Stmt := seqDrop 7 Gen.tobj_core_line.body

theorem ln_body : Gen.tobj_core_line.body =
    .seq (seqNth 0 Gen.tobj_core_line.body) (.seq (seqNth 1 Gen.tobj_core_line.body)
    (.seq (seqNth 2 Gen.tobj_core_line.body) (.seq (seqNth 3 Gen.tobj_core_line.body)
    (.seq (seqNth 4 Gen.tobj_core_line.body) (.seq (seqNth 5 Gen.tobj_core_line.body)
    (.seq (seqNth 6 Gen.tobj_core_line.body) lnTail)))))) := rfl

/-- Model of `tobj_core_kwcode`: directive code of the token `[q, te)`. -/
def kwCodeM (blk : Block) (q te : Nat) : Nat :=
  let kw := fun o n => kwM blk Gen.literals q te o n
  if kw 21 1 then 1 else if kw 23 2 then 2 else if kw 26 2 then 3 else if kw 29 1 then 4
  else if kw 31 1 then 5 else if kw 33 1 then 6 else if kw 35 2 then 7 else if kw 38 1 || kw 40 1 then 8
  else if kw 42 1 then 9 else if kw 44 6 then 10 else if kw 51 6 then 11 else 0

theorem kwCodeM_le (blk : Block) (q te : Nat) : kwCodeM blk q te ≤ 11 := by
  unfold kwCodeM; dsimp only; repeat' split
  all_goals omega

/-- Model of `tobj_core_line`: (continue?, new state, records). -/
def lineM (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat) : Bool × CSt × List Rec :=
  if LL < e - p ∨ 2 ^ 30 < e - p then (false, { σ with err := 7 }, []) else
  let q := skipM blk p e
  if e ≤ q then (true, σ, []) else
  if bAt blk q = 35 then (true, σ, []) else
  let te := tokendM blk q e
  match kwCodeM blk q te with
  | 1 => vM blk te e σ LV
  | 2 => (true, { { σ with nrec := σ.nrec + 1 } with nvn := σ.nvn + 1 }, [vnRec blk te e])
  | 3 => (true, { { σ with nrec := σ.nrec + 1 } with nvt := σ.nvt + 1 }, [vtRec blk te e])
  | 4 => fM blk te e σ LA
  | 5 => lM blk te e σ LA
  | 6 => (true, (pM blk te e σ).1, (pM blk te e σ).2)
  | 7 => if te < e then vwM blk te e σ else (true, σ, [])
  | 8 => (true, { σ with nrec := σ.nrec + 1 }, [segRec (skipM blk te e) (rtrimM blk (skipM blk te e) e) σ.line])
  | 9 => (true, sSt blk σ te e, [])
  | 10 => (true, evSt σ 2, [evRec 2 (skipM blk te e) (rtrimM blk (skipM blk te e) e) σ.line])
  | 11 => (true, evSt σ 1, [evRec 1 te e σ.line])
  | _ => (true, σ, [])

section
variable (blk : Block) (m : Mem) (vb : Nat) (hm : m vb = some blk) (hL : m 4096 = some Gen.literals)

def kwCh (k : Nat) : Stmt := chainAt (seqNth 0 (seqDrop 1 Gen.tobj_core_kwcode.body)) k

theorem kwc_body : Gen.tobj_core_kwcode.body = .seq (seqNth 0 Gen.tobj_core_kwcode.body)
    (.seq (kwCh 0) (seqDrop 2 Gen.tobj_core_kwcode.body)) := rfl
theorem kwCh_0 : kwCh 0 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 21), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))]) (.set 3 (.const (.int ⟨32, true⟩ 1))) (kwCh 1) := rfl
theorem kwCh_1 : kwCh 1 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 23), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))]) (.set 3 (.const (.int ⟨32, true⟩ 2))) (kwCh 2) := rfl
theorem kwCh_2 : kwCh 2 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 26), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))]) (.set 3 (.const (.int ⟨32, true⟩ 3))) (kwCh 3) := rfl
theorem kwCh_3 : kwCh 3 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 29), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))]) (.set 3 (.const (.int ⟨32, true⟩ 4))) (kwCh 4) := rfl
theorem kwCh_4 : kwCh 4 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 31), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))]) (.set 3 (.const (.int ⟨32, true⟩ 5))) (kwCh 5) := rfl
theorem kwCh_5 : kwCh 5 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 33), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))]) (.set 3 (.const (.int ⟨32, true⟩ 6))) (kwCh 6) := rfl
theorem kwCh_6 : kwCh 6 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 35), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))]) (.set 3 (.const (.int ⟨32, true⟩ 7))) (kwCh 7) := rfl
theorem kwCh_7 : kwCh 7 = .ite (.lor (.cast ⟨32, true⟩ (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 38), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))])) (.cast ⟨32, true⟩ (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 40), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))]))) (.set 3 (.const (.int ⟨32, true⟩ 8))) (kwCh 8) := rfl
theorem kwCh_8 : kwCh 8 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 42), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1))]) (.set 3 (.const (.int ⟨32, true⟩ 9))) (kwCh 9) := rfl
theorem kwCh_9 : kwCh 9 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 44), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 6))]) (.set 3 (.const (.int ⟨32, true⟩ 10))) (kwCh 10) := rfl
theorem kwCh_10 : kwCh 10 = .ite (.call 99 [.var 0, .var 1, .var 2, .const (.ptr 4096 51), .cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 6))]) (.set 3 (.const (.int ⟨32, true⟩ 11))) (kwCh 11) := rfl
theorem kwCh_11 : kwCh 11 = .skip := rfl

set_option maxHeartbeats 16000000 in
include hm hL in
theorem kwcode_run (q te : Nat) (hq : q ≤ te) (hte : te ≤ blk.length) (h64 : te < 2 ^ 60) :
    ∃ K s', ∀ n, K ≤ n → execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr vb 0, .int u64 q, .int u64 te], m, true⟩
      Gen.tobj_core_kwcode.body = .ok (.ret (some (.int ⟨32, true⟩ (kwCodeM blk q te))), s') := by
  obtain ⟨l21, k21⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 21 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l23, k23⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 23 2 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l26, k26⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 26 2 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l29, k29⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 29 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l31, k31⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 31 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l33, k33⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 33 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l35, k35⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 35 2 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l38, k38⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 38 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l40, k40⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 40 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l42, k42⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 42 1 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l44, k44⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 44 6 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  obtain ⟨l51, k51⟩ := kw_run blk Gen.literals m vb hm hL literals_ascii q te 51 6 true hq hte (by omega)
    (by simp [literals_len]) (by decide)
  have hL1 : ∃ L : Locals, L = (frameLocals [0, 1, 2] [.ptr vb 0, .int u64 q, .int u64 te]).upd 3 (.int ⟨32, true⟩ 0) :=
    ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ := hL1
  have g0 : L1 0 = some (.ptr vb 0) := by subst hL1; mc_simp
  have g1 : L1 1 = some (.int u64 q) := by subst hL1; mc_simp
  have g2 : L1 2 = some (.int u64 te) := by subst hL1; mc_simp
  -- the chain sets local 3 to the code
  have hch : ∀ f, te + 60 ≤ f → execStmt Gen.prog f ⟨L1, m, true⟩ (kwCh 0) =
      .ok (.normal, ⟨L1.upd 3 (.int ⟨32, true⟩ (kwCodeM blk q te)), m, true⟩) := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 60 := ⟨f - 60, by omega⟩
    unfold kwCodeM
    dsimp only
    by_cases c21 : kwM blk Gen.literals q te 21 1 = true
    · simp only [c21, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21]
      mc_simp
    have c21' : kwM blk Gen.literals q te 21 1 = false := by simpa using c21
    by_cases c23 : kwM blk Gen.literals q te 23 2 = true
    · simp only [c21', c23, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21']
      rw [kwCh_1]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23]
      mc_simp
    have c23' : kwM blk Gen.literals q te 23 2 = false := by simpa using c23
    by_cases c26 : kwM blk Gen.literals q te 26 2 = true
    · simp only [c21', c23', c26, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23']
      rw [kwCh_2]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26]
      mc_simp
    have c26' : kwM blk Gen.literals q te 26 2 = false := by simpa using c26
    by_cases c29 : kwM blk Gen.literals q te 29 1 = true
    · simp only [c21', c23', c26', c29, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26']
      rw [kwCh_3]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29]
      mc_simp
    have c29' : kwM blk Gen.literals q te 29 1 = false := by simpa using c29
    by_cases c31 : kwM blk Gen.literals q te 31 1 = true
    · simp only [c21', c23', c26', c29', c31, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29']
      rw [kwCh_4]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31]
      mc_simp
    have c31' : kwM blk Gen.literals q te 31 1 = false := by simpa using c31
    by_cases c33 : kwM blk Gen.literals q te 33 1 = true
    · simp only [c21', c23', c26', c29', c31', c33, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31']
      rw [kwCh_5]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33]
      mc_simp
    have c33' : kwM blk Gen.literals q te 33 1 = false := by simpa using c33
    by_cases c35 : kwM blk Gen.literals q te 35 2 = true
    · simp only [c21', c23', c26', c29', c31', c33', c35, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33']
      rw [kwCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33']
      rw [kwCh_6]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35]
      mc_simp
    have c35' : kwM blk Gen.literals q te 35 2 = false := by simpa using c35
    by_cases c38 : kwM blk Gen.literals q te 38 1 = true
    · simp only [c21', c23', c26', c29', c31', c33', c35', c38, Bool.true_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35']
      rw [kwCh_7]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38]
      mc_simp
    have c38' : kwM blk Gen.literals q te 38 1 = false := by simpa using c38
    by_cases c40 : kwM blk Gen.literals q te 40 1 = true
    · simp only [c21', c23', c26', c29', c31', c33', c35', c38', c40, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38']
      rw [kwCh_7]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40]
      mc_simp
    have c40' : kwM blk Gen.literals q te 40 1 = false := by simpa using c40
    by_cases c42 : kwM blk Gen.literals q te 42 1 = true
    · simp only [c21', c23', c26', c29', c31', c33', c35', c38', c40', c42, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_7]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40']
      rw [kwCh_8]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42]
      mc_simp
    have c42' : kwM blk Gen.literals q te 42 1 = false := by simpa using c42
    by_cases c44 : kwM blk Gen.literals q te 44 6 = true
    · simp only [c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_7]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_8]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42']
      rw [kwCh_9]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44]
      mc_simp
    have c44' : kwM blk Gen.literals q te 44 6 = false := by simpa using c44
    by_cases c51 : kwM blk Gen.literals q te 51 6 = true
    · simp only [c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51, Bool.false_or, if_true, if_false, Bool.false_eq_true]
      rw [kwCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_7]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_8]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_9]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44']
      rw [kwCh_10]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51]
      mc_simp
    have c51' : kwM blk Gen.literals q te 51 6 = false := by simpa using c51
    simp only [c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51', Bool.false_or, if_false, Bool.false_eq_true]
    rw [kwCh_0]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_1]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_2]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_3]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_4]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_5]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_6]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_7]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_8]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_9]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_10]
    refine (exec_ite_false' ?_ ?_).trans ?_
    · omega
    · mc_simp [g0, g1, g2, k21, k23, k26, k29, k31, k33, k35, k38, k40, k42, k44, k51, c21', c23', c26', c29', c31', c33', c35', c38', c40', c42', c44', c51']
    rw [kwCh_11]
    mc_simp
    exact (upd_self _ _ _ (by subst hL1; mc_simp)).symm
  refine ⟨te + 100, ⟨L1.upd 3 (.int ⟨32, true⟩ (kwCodeM blk q te)), m, true⟩, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ j, n = j + te + 100 := ⟨n - te - 100, by omega⟩
  rw [kwc_body]
  subst hL1
  mc_simp [seqNth, seqDrop, Gen.tobj_core_kwcode, hch]
end

def lnCh (k : Nat) : Stmt := chainAt (seqNth 0 (seqDrop 1 lnTail)) k

theorem lnTail_eq : lnTail = .seq (seqNth 0 lnTail) (.seq (lnCh 0) (seqDrop 2 lnTail)) := rfl
theorem lnCh_0 : lnCh 0 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 1)))
    (iteT (lnCh 0)) (lnCh 1) := rfl
theorem lnCh_1 : lnCh 1 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 2)))
    (iteT (lnCh 1)) (lnCh 2) := rfl
theorem lnCh_2 : lnCh 2 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 3)))
    (iteT (lnCh 2)) (lnCh 3) := rfl
theorem lnCh_3 : lnCh 3 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 4)))
    (iteT (lnCh 3)) (lnCh 4) := rfl
theorem lnCh_4 : lnCh 4 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 5)))
    (iteT (lnCh 4)) (lnCh 5) := rfl
theorem lnCh_5 : lnCh 5 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 6)))
    (iteT (lnCh 5)) (lnCh 6) := rfl
theorem lnCh_6 : lnCh 6 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 7)))
    (iteT (lnCh 6)) (lnCh 7) := rfl
theorem lnCh_7 : lnCh 7 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 8)))
    (iteT (lnCh 7)) (lnCh 8) := rfl
theorem lnCh_8 : lnCh 8 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 9)))
    (iteT (lnCh 8)) (lnCh 9) := rfl
theorem lnCh_9 : lnCh 9 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 10)))
    (iteT (lnCh 9)) (lnCh 10) := rfl
theorem lnCh_10 : lnCh 10 = .ite (.bin .eq (some ⟨32, true⟩) (.var 7) (.const (.int ⟨32, true⟩ 11)))
    (iteT (lnCh 10)) (lnCh 11) := rfl
theorem lnCh_11 : lnCh 11 = .skip := rfl
theorem lnCh6_inner : iteT (lnCh 6) = .ite (iteC (iteT (lnCh 6))) (iteT (iteT (lnCh 6))) .skip := rfl

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 32000000 in
theorem line_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (p e : Nat) (hroom : σ.nrec + 3 * e + 8 < 2 ^ 60) (hp : p ≤ e) (he : e ≤ blk.length) (he64 : e < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩ Gen.tobj_core_line.body =
        .ok (.ret (some (.int ⟨8, false⟩ (if (lineM blk p e σ LV LA LL).1 then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (lineM blk p e σ LV LA LL).2.1
        (recs ++ (lineM blk p e σ LV LA LL).2.2) := by
  have hE := h
  have hm := h.1
  have hL := h.2.1
  obtain ⟨pa, plm, lbuf, llim, _, _, _, _, _, _, _, _, _, _, _, _, lLL⟩ :=
    env_loads blk vb sb so lb lo LB LV LA LL m σ recs h hd
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  by_cases hA : LL < e - p ∨ 2 ^ 30 < e - p
  · have : lineM blk p e σ LV LA LL = (false, { σ with err := 7 }, []) := by simp [lineM, hA]
    rw [this]
    obtain ⟨SB, hSB, hst⟩ := env_stblock blk vb sb so lb lo LB LV LA LL m σ recs h
    have hse := store_int_cell m sb (so + 92) 7 ⟨32, false⟩ SB hSB (by simp [IntTy.bytes]; have := hst.1; omega)
    simp only [IntTy.bytes] at hse
    have hEf := env_st blk vb sb so lb lo LB LV LA LL m σ _ recs h hd _ (stAt_err SB so σ hst 7 (by decide))
      rfl rfl rfl rfl rfl
    refine ⟨100, ⟨L0, m.upd sb (splice SB (so + 92) (encodeLE 4 7)), false⟩, fun n hn => ?_, by simpa using hEf⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 100 := ⟨n - 100, by omega⟩
    subst hL0
    rw [ln_body]
    rcases hA with hA | hA
    · mc_simp [seqNth, Gen.tobj_core_line, pa, plm, llim, lLL, hp, hA, hse]
    · by_cases hA' : LL < e - p
      · mc_simp [seqNth, Gen.tobj_core_line, pa, plm, llim, lLL, hp, hA', hse]
      · mc_simp [seqNth, Gen.tobj_core_line, pa, plm, llim, lLL, hp, hA, hA', hse]
  have hA1 : ¬ LL < e - p := fun h' => hA (Or.inl h')
  have hA2 : ¬ 2 ^ 30 < e - p := fun h' => hA (Or.inr h')
  have hsk := skip_run blk m vb hm p e true he (by omega) hp
  have hq := skipM_le blk p e hp
  generalize hQ : skipM blk p e = q at hsk hq
  by_cases hB : e ≤ q
  · have : lineM blk p e σ LV LA LL = (true, σ, []) := by simp [lineM, hA, hQ, hB]
    rw [this]
    refine ⟨e + 100, ⟨(L0.upd 3 (.ptr vb 0)).upd 4 (.int u64 q), m, false⟩, fun n hn => ?_, by simpa using hE⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    subst hL0
    rw [ln_body]
    mc_simp [seqNth, Gen.tobj_core_line, pa, plm, llim, lLL, hp, hA1, hA2, lbuf, hsk, hB]
  have lb8 := load_u8 m vb q blk hm (by omega)
  have pb := ptrAddN_ptr m vb 0 q blk hm (by omega)
  have hbq := bAt_lt blk q
  by_cases hC : bAt blk q = 35
  · have : lineM blk p e σ LV LA LL = (true, σ, []) := by simp [lineM, hA, hQ, hB, hC]
    rw [this]
    refine ⟨e + 100, ⟨(L0.upd 3 (.ptr vb 0)).upd 4 (.int u64 q), m, false⟩, fun n hn => ?_, by simpa using hE⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + e + 100 := ⟨n - e - 100, by omega⟩
    subst hL0
    rw [ln_body]
    mc_simp [seqNth, Gen.tobj_core_line, pa, plm, llim, lLL, hp, hA1, hA2, lbuf, hsk, hB, pb, lb8, hC]
  have hqe : q < e := by omega
  have hte := tokend_run blk m vb hm q e true he (by omega) hq
  have hT1 := tokendM_le blk q e hq
  have hT2 := tokendM_ge blk q e
  generalize hT : tokendM blk q e = te at hte hT1 hT2
  obtain ⟨Kk, sk, hkc⟩ := kwcode_run blk m vb hm hL q te hT2 (by omega) (by omega)
  have hkl := kwCodeM_le blk q te
  have hlm : lineM blk p e σ LV LA LL = match kwCodeM blk q te with
    | 1 => vM blk te e σ LV
    | 2 => (true, { { σ with nrec := σ.nrec + 1 } with nvn := σ.nvn + 1 }, [vnRec blk te e])
    | 3 => (true, { { σ with nrec := σ.nrec + 1 } with nvt := σ.nvt + 1 }, [vtRec blk te e])
    | 4 => fM blk te e σ LA
    | 5 => lM blk te e σ LA
    | 6 => (true, (pM blk te e σ).1, (pM blk te e σ).2)
    | 7 => if te < e then vwM blk te e σ else (true, σ, [])
    | 8 => (true, { σ with nrec := σ.nrec + 1 }, [segRec (skipM blk te e) (rtrimM blk (skipM blk te e) e) σ.line])
    | 9 => (true, sSt blk σ te e, [])
    | 10 => (true, evSt σ 2, [evRec 2 (skipM blk te e) (rtrimM blk (skipM blk te e) e) σ.line])
    | 11 => (true, evSt σ 1, [evRec 1 te e σ.line])
    | _ => (true, σ, []) := by
    simp only [lineM, hA, hQ, hB, hC, hT, if_false, false_or]
  rw [hlm]
  generalize hK : kwCodeM blk q te = kc at hkc hkl ⊢
  have hmain : ∀ K r, (∀ n, K ≤ n → execStmt Gen.prog n ⟨(((L0.upd 3 (.ptr vb 0)).upd 4 (.int u64 q)).upd 5
      (.int u64 te)).upd 6 (.int ⟨8, false⟩ 1), m, false⟩ lnTail = r) →
      ∀ n, K + e + 100 ≤ n → execStmt Gen.prog n ⟨frameLocals [0, 1, 2] [.ptr sb so, .int u64 p, .int u64 e], m, false⟩
        Gen.tobj_core_line.body = r := by
    intro K r htl n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K + e + 100 := ⟨n - K - e - 100, by omega⟩
    subst hL0
    rw [ln_body]
    mc_simp [seqNth, Gen.tobj_core_line, pa, plm, llim, lLL, hp, hA1, hA2, lbuf, hsk, hB, pb, lb8, hC, hte, htl]
  have hL7 : ∃ L : Locals, L = (((L0.upd 3 (.ptr vb 0)).upd 4 (.int u64 q)).upd 5 (.int u64 te)).upd 6
      (.int ⟨8, false⟩ 1) := ⟨_, rfl⟩
  obtain ⟨L7, hL7⟩ := hL7
  rw [← hL7] at hmain
  have hl3 : L7 3 = some (.ptr vb 0) := by subst hL7; mc_simp
  have hl0 : L7 0 = some (.ptr sb so) := by subst hL7 hL0; mc_simp
  have hl2 : L7 2 = some (.int u64 e) := by subst hL7 hL0; mc_simp
  have hl4 : L7 4 = some (.int u64 q) := by subst hL7; mc_simp
  have hl5 : L7 5 = some (.int u64 te) := by subst hL7; mc_simp
  have hl6 : L7 6 = some (.int ⟨8, false⟩ 1) := by subst hL7; mc_simp
  obtain h | h | h | h | h | h | h | h | h | h | h | h : kc = 0 ∨ kc = 1 ∨ kc = 2 ∨ kc = 3 ∨ kc = 4 ∨ kc = 5 ∨
    kc = 6 ∨ kc = 7 ∨ kc = 8 ∨ kc = 9 ∨ kc = 10 ∨ kc = 11 := by omega
  · subst h
    dsimp only
    refine ⟨Kk + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 0), m, false⟩, hmain (Kk + e + 200 + 20) _ (fun n hn => ?_), by simpa using hE⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + e + 200 + 20 := ⟨n - (Kk + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 0), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 0), m, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + e + 200 := ⟨f - (Kk + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_7]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_8]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_9]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_10]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_11]
      mc_simp
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    obtain ⟨K1, s1, hex1, hE1⟩ := v_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb (by omega) te e (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨(L7.upd 7 (.int ⟨32, true⟩ 1)).upd 6 (.int ⟨8, false⟩ (if (vM blk te e σ LV).1 then 1 else 0)), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 1), m, false⟩ (lnCh 0) = .ok (.normal, ⟨(L7.upd 7 (.int ⟨32, true⟩ 1)).upd 6 (.int ⟨8, false⟩ (if (vM blk te e σ LV).1 then 1 else 0)), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    obtain ⟨K1, s1, hex1, hE1⟩ := vn_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb te e (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 2), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 2), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 2), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    obtain ⟨K1, s1, hex1, hE1⟩ := vt_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb te e (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 3), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 3), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 3), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    obtain ⟨K1, s1, hex1, hE1⟩ := f_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb te e (by omega) (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨(L7.upd 7 (.int ⟨32, true⟩ 4)).upd 6 (.int ⟨8, false⟩ (if (fM blk te e σ LA).1 then 1 else 0)), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 4), m, false⟩ (lnCh 0) = .ok (.normal, ⟨(L7.upd 7 (.int ⟨32, true⟩ 4)).upd 6 (.int ⟨8, false⟩ (if (fM blk te e σ LA).1 then 1 else 0)), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    obtain ⟨K1, s1, hex1, hE1⟩ := l_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb te e (by omega) (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨(L7.upd 7 (.int ⟨32, true⟩ 5)).upd 6 (.int ⟨8, false⟩ (if (lM blk te e σ LA).1 then 1 else 0)), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 5), m, false⟩ (lnCh 0) = .ok (.normal, ⟨(L7.upd 7 (.int ⟨32, true⟩ 5)).upd 6 (.int ⟨8, false⟩ (if (lM blk te e σ LA).1 then 1 else 0)), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_4]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    obtain ⟨K1, s1, hex1, hE1⟩ := p_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb te e (by omega) (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 6), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 6), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 6), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_5]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    by_cases htl : te < e
    · simp only [htl, if_true]
      obtain ⟨K1, s1, hex1, hE1⟩ := vw_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb te e (by omega) (by omega) he he64
      refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨(L7.upd 7 (.int ⟨32, true⟩ 7)).upd 6 (.int ⟨8, false⟩ (if (vwM blk te e σ).1 then 1 else 0)), s1.mem, false⟩,
        hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
      have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 7), m, false⟩ (lnCh 0) = .ok (.normal, ⟨(L7.upd 7 (.int ⟨32, true⟩ 7)).upd 6 (.int ⟨8, false⟩ (if (vwM blk te e σ).1 then 1 else 0)), s1.mem, false⟩) := by
        intro f hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
        rw [lnCh_0]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_1]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_2]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_3]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_4]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_5]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_6]
        refine (exec_ite_true' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh6_inner]
        refine (exec_ite_true' ?_ ?_).trans ?_
        · omega
        · simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
          mc_simp [hl0, hl2, hl5, htl]
        simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
        mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, htl, hex1]
      rw [lnTail_eq]
      mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
    · simp only [htl, if_false, ↓reduceIte]
      refine ⟨Kk + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 7), m, false⟩, hmain (Kk + e + 200 + 20) _ (fun n hn => ?_), by simpa using hE⟩
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + e + 200 + 20 := ⟨n - (Kk + e + 200 + 20), by omega⟩
      have hch : ∀ f, Kk + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 7), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 7), m, false⟩) := by
        intro f hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + e + 200 := ⟨f - (Kk + e + 200), by omega⟩
        rw [lnCh_0]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_1]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_2]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_3]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_4]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_5]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_6]
        refine (exec_ite_true' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh6_inner]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
          mc_simp [hl0, hl2, hl5, htl]
        mc_simp
      rw [lnTail_eq]
      mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    have hns := skipM_le blk te e hT1
    have hsk2 := skip_run blk m vb hm te e true he (by omega) hT1
    have hrt := rtrim_run blk m vb hm (skipM blk te e) e true he (by omega) hns
    have hne1 := downTo_ge (fun x => isSp (bAt blk x)) e (skipM blk te e) hns
    have hne2 := downTo_le (fun x => isSp (bAt blk x)) e (skipM blk te e)
    obtain ⟨K1, s1, hex1, hE1⟩ := seg_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb (skipM blk te e)
      (rtrimM blk (skipM blk te e) e) (by unfold rtrimM; omega) (by unfold rtrimM; omega)
    refine ⟨Kk + K1 + 3 * e + 300 + 20 + e + 100, ⟨((L7.upd 7 (.int ⟨32, true⟩ 8)).upd 8 (.int u64 (skipM blk te e))).upd 9
      (.int u64 (rtrimM blk (skipM blk te e) e)), s1.mem, false⟩, hmain (Kk + K1 + 3 * e + 300 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + 3 * e + 300 + 20 := ⟨n - (Kk + K1 + 3 * e + 300 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + 3 * e + 300 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 8), m, false⟩ (lnCh 0) = .ok (.normal, ⟨((L7.upd 7 (.int ⟨32, true⟩ 8)).upd 8 (.int u64 (skipM blk te e))).upd 9 (.int u64 (rtrimM blk (skipM blk te e) e)), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + 3 * e + 300 := ⟨f - (Kk + K1 + 3 * e + 300), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_7]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hsk2, hrt, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    obtain ⟨K1, s1, o, hex1, ho, hE1⟩ := s_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd te e (by omega) he he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 9), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), by simpa using hE1⟩
    rcases ho with rfl | rfl
    · skip
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
      have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 9), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 9), s1.mem, false⟩) := by
        intro f hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
        rw [lnCh_0]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_1]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_2]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_3]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_4]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_5]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_6]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_7]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_8]
        refine (exec_ite_true' ?_ ?_).trans ?_
        · omega
        · mc_simp
        simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
        mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
      rw [lnTail_eq]
      mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
    · skip
      obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
      have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 9), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 9), s1.mem, false⟩) := by
        intro f hf
        obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
        rw [lnCh_0]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_1]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_2]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_3]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_4]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_5]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_6]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_7]
        refine (exec_ite_false' ?_ ?_).trans ?_
        · omega
        · mc_simp
        rw [lnCh_8]
        refine (exec_ite_true' ?_ ?_).trans ?_
        · omega
        · mc_simp
        simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
        mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
      rw [lnTail_eq]
      mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    have hns := skipM_le blk te e hT1
    have hsk2 := skip_run blk m vb hm te e true he (by omega) hT1
    have hrt := rtrim_run blk m vb hm (skipM blk te e) e true he (by omega) hns
    have hne1 := downTo_ge (fun x => isSp (bAt blk x)) e (skipM blk te e) hns
    have hne2 := downTo_le (fun x => isSp (bAt blk x)) e (skipM blk te e)
    obtain ⟨K1, s1, hex1, hE1⟩ := event_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb 2 (skipM blk te e)
      (rtrimM blk (skipM blk te e) e) (by decide) (by unfold rtrimM; omega) (by unfold rtrimM; omega)
    refine ⟨Kk + K1 + 3 * e + 300 + 20 + e + 100, ⟨((L7.upd 7 (.int ⟨32, true⟩ 10)).upd 10 (.int u64 (skipM blk te e))).upd 11
      (.int u64 (rtrimM blk (skipM blk te e) e)), s1.mem, false⟩, hmain (Kk + K1 + 3 * e + 300 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + 3 * e + 300 + 20 := ⟨n - (Kk + K1 + 3 * e + 300 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + 3 * e + 300 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 10), m, false⟩ (lnCh 0) = .ok (.normal, ⟨((L7.upd 7 (.int ⟨32, true⟩ 10)).upd 10 (.int u64 (skipM blk te e))).upd 11 (.int u64 (rtrimM blk (skipM blk te e) e)), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + 3 * e + 300 := ⟨f - (Kk + K1 + 3 * e + 300), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_7]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_8]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_9]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hsk2, hrt, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
  · subst h
    dsimp only
    simp only [↓reduceIte]
    obtain ⟨K1, s1, hex1, hE1⟩ := event_run blk vb sb so lb lo LB LV LA LL m σ recs hE hd hb 1 te e (by decide) (by omega) he64
    refine ⟨Kk + K1 + e + 200 + 20 + e + 100, ⟨L7.upd 7 (.int ⟨32, true⟩ 11), s1.mem, false⟩, hmain (Kk + K1 + e + 200 + 20) _ (fun n hn => ?_), hE1⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + Kk + K1 + e + 200 + 20 := ⟨n - (Kk + K1 + e + 200 + 20), by omega⟩
    have hch : ∀ f, Kk + K1 + e + 200 ≤ f → execStmt Gen.prog f ⟨L7.upd 7 (.int ⟨32, true⟩ 11), m, false⟩ (lnCh 0) = .ok (.normal, ⟨L7.upd 7 (.int ⟨32, true⟩ 11), s1.mem, false⟩) := by
      intro f hf
      obtain ⟨g, rfl⟩ : ∃ g, f = g + Kk + K1 + e + 200 := ⟨f - (Kk + K1 + e + 200), by omega⟩
      rw [lnCh_0]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_1]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_2]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_3]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_4]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_5]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_6]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_7]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_8]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_9]
      refine (exec_ite_false' ?_ ?_).trans ?_
      · omega
      · mc_simp
      rw [lnCh_10]
      refine (exec_ite_true' ?_ ?_).trans ?_
      · omega
      · mc_simp
      simp only [iteT, iteC, lnCh, chainAt, iteE, seqNth, seqDrop, lnTail, Gen.tobj_core_line]
      mc_simp [hl0, hl2, hl3, hl4, hl5, hl6, hex1]
    rw [lnTail_eq]
    mc_simp [seqNth, seqDrop, lnTail, Gen.tobj_core_line, hl0, hl2, hl3, hl4, hl5, hl6, hkc, hch]
end

end Obj.Core
