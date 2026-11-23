import Obj.C.Proofs.ObjAccessors
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_skip_bom`

`return len >= 3 && buf[0]==0xEF && buf[1]==0xBB && buf[2]==0xBF ? 3 : 0`,
with no memory access beyond the three prefix bytes. -/

def isBom (len b0 b1 b2 : Nat) : Bool :=
  decide (3 ≤ len) && decide (b0 = 239) && decide (b1 = 187) && decide (b2 = 191)

def skipBomVal (len b0 b1 b2 : Nat) : Nat := if isBom len b0 b1 b2 then 3 else 0

def eGeLen : Expr := .bin .ge (some ⟨64, false⟩) (.var 1) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 3)))

def eByte (c : Nat) : Expr :=
  .cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 0) (.const (.int ⟨32, true⟩ c)) 1))

def eEqByte (c v : Nat) : Expr := .bin .eq (some ⟨32, true⟩) (eByte c) (.const (.int ⟨32, true⟩ v))

theorem land_boolA {p : Prog} {s : State} {a b : Expr} {ba bb : Bool}
    (ha : EvE p s a (boolVal ba)) (hb : EvE p s b (boolVal bb)) :
    EvE p s (.land a b) (boolVal (ba && bb)) := by
  cases ba with
  | false =>
      have hf : truthy (boolVal false) = .ok false := rfl
      simpa using EvE.land_false ha hf
  | true =>
      have ht : truthy (boolVal true) = .ok true := rfl
      have hbb : truthy (boolVal bb) = .ok bb := by cases bb <;> rfl
      simpa using EvE.land_true ha ht hb hbb

def eL01 : Expr := .land eGeLen (eEqByte 0 239)
def eL012 : Expr := .land eL01 (eEqByte 1 187)
def eGuard : Expr := .land eL012 (eEqByte 2 191)

/-- **`tobj_skip_bom` refines `skipBomVal`.** -/
theorem tobj_skip_bom_refines (m : Mem) (vb : Nat) (blk : Block) (len b0 b1 b2 : Nat) (ro : Bool)
    (hm : m vb = some blk) (h3 : 3 ≤ blk.length)
    (hb0 : (blk[0]'(by omega)).toNat = b0)
    (hb1 : (blk[1]'(by omega)).toNat = b1)
    (hb2 : (blk[2]'(by omega)).toNat = b2)
    (hb0lt : b0 < 256) (hb1lt : b1 < 256) (hb2lt : b2 < 256) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_skip_bom.params [.ptr vb 0, .int u64 len], m, ro⟩
      Gen.tobj_skip_bom.body (.ret (some (.int u64 (skipBomVal len b0 b1 b2))))
      ⟨frameLocals Gen.tobj_skip_bom.params [.ptr vb 0, .int u64 len], m, ro⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_skip_bom.params [.ptr vb 0, .int u64 len], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.tobj_skip_bom, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u64 len) := by
    simp [s0, frameLocals, Gen.tobj_skip_bom, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hv : EvE Gen.prog s0 (.var 0) (.ptr vb 0) := EvE.var l0
  have hge : EvE Gen.prog s0 eGeLen (boolVal (decide (3 ≤ len))) :=
    EvE.bin (EvE.var l1) (EvE.cast (EvE.const _) (cast_u64_i32_const 3 (by omega)))
      (u64_ge_val len 3)
  have hidx (c : Nat) (hc : c < 3) : EvE Gen.prog s0 (.index (.var 0) (.const (.int ⟨32, true⟩ c)) 1)
      (.ptr vb c) := by
    simpa using index_const_at s0 vb blk 0 0 c 1 hv hm (by omega) (by omega)
  have hload (c : Nat) (hc : c < 3) : EvE Gen.prog s0 (.load (.int ⟨8, false⟩)
      (.index (.var 0) (.const (.int ⟨32, true⟩ c)) 1)) (.int ⟨8, false⟩
        (if c = 0 then b0 else if c = 1 then b1 else b2)) := by
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
    · have h := load_u8_at m vb 0 blk hm (by omega); rw [hb0] at h; simpa using EvE.load (hidx 0 (by omega)) h
    · have h := load_u8_at m vb 1 blk hm (by omega); rw [hb1] at h; simpa using EvE.load (hidx 1 (by omega)) h
    · have h := load_u8_at m vb 2 blk hm (by omega); rw [hb2] at h; simpa using EvE.load (hidx 2 (by omega)) h
  have hbyte (c v : Nat) (hc3 : c < 3) (hv' : (if c = 0 then b0 else if c = 1 then b1 else b2) = v)
      (hlt : v < 256) : EvE Gen.prog s0 (eByte c) (.int ⟨32, true⟩ v) := by
    rw [← hv']
    exact EvE.cast (hload c (by omega)) (cast_i8_u32 _ (by rw [hv']; omega))
  have he (c v lit : Nat) (hc3 : c < 3) (hv' : (if c = 0 then b0 else if c = 1 then b1 else b2) = v)
      (hlt : v < 256) (hlit : lit < 2147483648) :
      EvE Gen.prog s0 (eEqByte c lit) (boolVal (decide (v = lit))) :=
    EvE.bin (hbyte c v hc3 hv' hlt) (EvE.const _) (evalBin_eq_i32 v lit (by omega) hlit)
  have hb0' : (if (0 : Nat) = 0 then b0 else if 0 = 1 then b1 else b2) = b0 := by simp
  have hb1' : (if (1 : Nat) = 0 then b0 else if 1 = 1 then b1 else b2) = b1 := by simp
  have hb2' : (if (2 : Nat) = 0 then b0 else if 2 = 1 then b1 else b2) = b2 := by simp
  have he0 : EvE Gen.prog s0 (eEqByte 0 239) (boolVal (decide (b0 = 239))) := by
    have := he 0 b0 239 (by omega) hb0' hb0lt (by omega); simpa using this
  have he1 : EvE Gen.prog s0 (eEqByte 1 187) (boolVal (decide (b1 = 187))) := by
    have := he 1 b1 187 (by omega) hb1' hb1lt (by omega); simpa using this
  have he2 : EvE Gen.prog s0 (eEqByte 2 191) (boolVal (decide (b2 = 191))) := by
    have := he 2 b2 191 (by omega) hb2' hb2lt (by omega); simpa using this
  have ht (b : Bool) : truthy (boolVal b) = .ok b := by cases b <;> rfl
  have h01 : EvE Gen.prog s0 eL01 (boolVal (decide (3 ≤ len) && decide (b0 = 239))) :=
    land_boolA hge he0
  have h012 : EvE Gen.prog s0 eL012
      (boolVal (decide (3 ≤ len) && decide (b0 = 239) && decide (b1 = 187))) :=
    land_boolA h01 he1
  have hguard : EvE Gen.prog s0 eGuard (boolVal (isBom len b0 b1 b2)) :=
    land_boolA h012 he2
  by_cases hb : isBom len b0 b1 b2 = true
  · have hret3 : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 3))) (.int u64 3) :=
      EvE.cast (EvE.const _) (cast_u64_i32_const 3 (by omega))
    have hite : ExS Gen.prog s0
        (.ite eGuard (.ret (some (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 3))))) .skip)
        (.ret (some (.int u64 3))) s0 :=
      ExS.ite (p := Gen.prog) (s := s0) hguard (bc := true) (by simp [truthy, boolVal, hb])
        (ExS.ret hret3)
    have hgoal : skipBomVal len b0 b1 b2 = 3 := by simp [skipBomVal, hb]
    rw [hgoal]
    exact ExS.seq_ret hite
  · have hfalse : isBom len b0 b1 b2 = false := by
      cases h : isBom len b0 b1 b2 <;> simp_all
    have hite : ExS Gen.prog s0
        (.ite eGuard (.ret (some (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 3))))) .skip)
        .normal s0 :=
      ExS.ite (p := Gen.prog) (s := s0) hguard (bc := false) (by simp [truthy, boolVal, hfalse])
        (ExS.skip (p := Gen.prog) (s := s0))
    have hret0 : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int u64 0) :=
      EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
    have hgoal : skipBomVal len b0 b1 b2 = 0 := by simp [skipBomVal, hfalse]
    rw [hgoal]
    exact ExS.seq hite (ExS.ret hret0)

end Obj.C.Proofs
