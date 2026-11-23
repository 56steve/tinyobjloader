import Obj.C.Proofs.ObjRun2dCallerBridge
import Obj.C.Proofs.ObjTessCoreBodyCheck
/-!
# `run2d` does not depend on the initial value of its counter

`tobj_tess_run2d` begins by storing 0 into its counter cell (block 1004), so
running it from any 4-byte counter value is the same as running it from 0.
This lifts the `= encodeLE 4 0` precondition of `tobj_tess_run2d_refines`,
which is needed to call the tessellator repeatedly (each call leaves `n - 2`).
-/
namespace Obj.C.Proofs
open Obj.C Obj

theorem mem_upd_upd' (m : Mem) (b : Nat) (x y : Block) : (m.upd b x).upd b y = m.upd b y := by
  funext k; simp only [Mem.upd]; split <;> rfl

theorem counter_store (m : Mem) (x : Nat) (hc : m 1004 = some (encodeLE 4 x)) :
    store m (.int u32) (.ptr 1004 0) (.int u32 0) = .ok (m.upd 1004 (encodeLE 4 0)) := by
  simp only [store, writeBytes, hc, u32, IntTy.bytes]
  rw [if_pos (by simp [encodeLE_length])]
  simp [encodeLE]

theorem counterInit_eq (p : Prog) (f : Nat) (L : Locals) (m : Mem) (ro : Bool) (x : Nat)
    (hc : m 1004 = some (encodeLE 4 x)) :
    execStmt p f ⟨L, m, ro⟩ l3Run2dCounterInit =
      execStmt p f ⟨L, m.upd 1004 (encodeLE 4 0), ro⟩ l3Run2dCounterInit := by
  have h1 := counter_store m x hc
  have h2 := counter_store (m.upd 1004 (encodeLE 4 0)) 0 (by simp [Mem.upd])
  rw [mem_upd_upd'] at h2
  have hcast : evalCast u32 (.int IntTy.i32 0) = .ok (.int u32 0) := by simp [evalCast, IntTy.toInt, IntTy.wrap, u32, IntTy.i32, IntTy.modulus]
  rcases f with _ | _ | _ | f
  · rfl
  · simp [execStmt, l3Run2dCounterInit, evalExpr]
  · simp [execStmt, l3Run2dCounterInit, evalExpr]
  · simp [execStmt, l3Run2dCounterInit, evalExpr, hcast, h1, h2]

theorem run2d_body_counter (p : Prog) (f : Nat) (L : Locals) (m : Mem) (ro : Bool) (x : Nat)
    (hc : m 1004 = some (encodeLE 4 x)) :
    execStmt p f ⟨L, m, ro⟩ Gen.tobj_tess_run2d.body =
      execStmt p f ⟨L, m.upd 1004 (encodeLE 4 0), ro⟩ Gen.tobj_tess_run2d.body := by
  rw [l3Run2d_body_parts]
  cases f with
  | zero => rfl
  | succ f =>
    simp only [execStmt]
    rw [counterInit_eq p f L m ro x hc]

theorem run54_counter (f : Nat) (s : State) (db x : Nat) (h0 : s.locals 0 = some (.ptr db 0)) (hdb : db ≠ 1004)
    (hc : s.mem 1004 = some (encodeLE 4 x)) :
    execStmt Gen.prog f s run54Gen = execStmt Gen.prog f { s with mem := s.mem.upd 1004 (encodeLE 4 0) } run54Gen := by
  have hp : Gen.prog 54 = some Gen.tobj_tess_run2d := rfl
  have hpa : ∀ k, ptrAddN (s.mem.upd 1004 (encodeLE 4 0)) (.ptr db 0) k = ptrAddN s.mem (.ptr db 0) k := fun k => by
    simp [ptrAddN, Mem.upd, hdb]
  have hld : ∀ ty o, load (s.mem.upd 1004 (encodeLE 4 0)) ty (.ptr db o) = load s.mem ty (.ptr db o) := fun ty o => by
    simp [load, readBytes, Mem.upd, hdb]
  have hld' : ∀ ty, (ptrAddN s.mem (.ptr db 0) 24).bind (fun pa => load (s.mem.upd 1004 (encodeLE 4 0)) ty pa) =
      (ptrAddN s.mem (.ptr db 0) 24).bind (fun pa => load s.mem ty pa) := fun ty => by
    cases hm : s.mem db with
    | none => simp [ptrAddN, hm, Res.bind]
    | some B =>
      by_cases hl : 0 + 24 ≤ B.length
      · simp [ptrAddN, hm, hl, Res.bind, hld]
      · simp [ptrAddN, hm, hl, Res.bind]
  have hargs : ∀ g, evalArgs Gen.prog g { s with mem := s.mem.upd 1004 (encodeLE 4 0) }
      [(.var 9), (.var 2), (.var 6), (.load (.int ⟨32, false⟩) (.field (.var 0) 24))] =
      evalArgs Gen.prog g s [(.var 9), (.var 2), (.var 6), (.load (.int ⟨32, false⟩) (.field (.var 0) 24))] := by
    intro g
    rcases g with _ | _ | _ | _ | _ | _ | _ | g <;>
      simp [evalArgs, evalExpr, h0, hpa, hld']
  cases f with
  | zero => rfl
  | succ f =>
    simp only [run54Gen, execStmt, hargs f, hp]
    cases hv : evalArgs Gen.prog f s [(.var 9), (.var 2), (.var 6), (.load (.int ⟨32, false⟩) (.field (.var 0) 24))] with
    | ok vs =>
      simp only [Res.bind_eq, Res.bind]
      split
      · rw [run2d_body_counter Gen.prog f _ s.mem s.ro x hc]
      · rfl
    | ub => rfl
    | timeout => rfl

theorem tobj_tess_run2d_refines_any
    (s : State) (db sb ob n flags cap po no vo ro : Nat)
    (X Y : Nat → Nat) (dblk blk outBlk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y)
    (hScratch : s.mem sb = some blk)
    (hOutputMem : s.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter : ∃ x, s.mem 1004 = some (encodeLE 4 x)) (hdb1004 : db ≠ 1004)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr sb 0))
    (hdb : s.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hCapacityBound : cap < 4294967296)
    (hCapacityEnough : 3 * (n - 2) ≤ cap)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb)
    (hro : s.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hx : ∀ j, j < n → f64IsNaN (dabsBits (X j)) = false)
    (hy : ∀ j, j < n → f64IsNaN (dabsBits (Y j)) = false)
    (hed : l3ProjectedEpsilonValue X Y n < 2 ^ 64)
    (hEps : ∀ r, r ≤ 2 →
      F64.mulBits (l3ProjectedEpsilonValue X Y n) (l3EpsSel r) < 2 ^ 64) :
    ∃ (sc : State) (status : Val) (ts : List Tri) (out : Block),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧
      sc.mem ob = some out ∧
      OutCells out 0 ts ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n ts ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sc.mem b = s.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  obtain ⟨xc, hxc⟩ := hCounter
  have e : ∀ b, b ≠ 1004 → (s.mem.upd 1004 (encodeLE 4 0)) b = s.mem b := fun b hb => by simp [Mem.upd, hb]
  obtain ⟨sc, status, ts, out, ⟨K, hK⟩, h1, h2, h3, h4, h5, h6, h7⟩ :=
    tobj_tess_run2d_refines { s with mem := s.mem.upd 1004 (encodeLE 4 0) } db sb ob n flags cap po no vo ro X Y
      dblk blk outBlk hLayout hPoints (by simp [Mem.upd, Ne.symm hCounterScratch, hScratch])
      (by simp [Mem.upd, hObCounter, hOutputMem]) hOutputLength (by simp [Mem.upd]) h0 h2 h6 h9
      (by simp [Mem.upd, hdb1004, hdb]) hdbLength hflags hflagsBound hCapacityBound hCapacityEnough hsb hNoHeader
      hn3 hnSigned hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap hPrevBitmap hObCounter hObScratch
      hCounterScratch hro hXY hx hy hed hEps
  refine ⟨sc, status, ts, out, ⟨K, fun n hn => (run54_counter n s db xc h0 hdb1004 hxc).trans (hK n hn)⟩, h1, h2, h3, h4,
    h5, fun b b1 b2 b3 => (h6 b b1 b2 b3).trans (e b b2), h7⟩

end Obj.C.Proofs
