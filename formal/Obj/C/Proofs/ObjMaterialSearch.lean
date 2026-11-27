import Obj.C.Proofs.ObjMatchCi
import Obj.C.Proofs.ObjFixIndex
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_material_get_param` — pure binary search

The C loop keeps `lo < hi`, computes `mid = lo + (hi-lo)/2`, compares
`unknown_params[mid].key` with the query (result `cmp mid`), and either returns
`unknown_params[mid].value` or narrows `[lo,hi)`.  `matSearch` is that search,
returning the `(block, offset)` of the value pointer. -/

def matSearch (cmp : Nat → Int) (vb vo : Nat → Nat) (lo hi : Nat) : Option (Nat × Nat) :=
  if h : lo < hi then
    let mid := lo + (hi - lo) / 2
    if cmp mid = 0 then some (vb mid, vo mid)
    else if cmp mid < 0 then matSearch cmp vb vo (mid + 1) hi
    else matSearch cmp vb vo lo mid
  else none
termination_by hi - lo
decreasing_by
  · have hlt : (hi - lo) / 2 < hi - lo := Nat.div_lt_self (by omega) (by decide)
    omega
  · have hd : lo ≤ lo + (hi - lo) / 2 := Nat.le_add_right _ _
    omega

theorem matSearch_mid_lt {lo hi : Nat} (h : lo < hi) :
    lo + (hi - lo) / 2 < hi := by
  have hlt : (hi - lo) / 2 < hi - lo := Nat.div_lt_self (by omega) (by decide)
  omega

theorem matSearch_stop {cmp : Nat → Int} {vb vo : Nat → Nat} {lo hi : Nat} (h : ¬ lo < hi) :
    matSearch cmp vb vo lo hi = none := by
  rw [matSearch]; simp [h]

theorem matSearch_zero {cmp : Nat → Int} {vb vo : Nat → Nat} {lo hi : Nat}
    (h : lo < hi) (hz : cmp (lo + (hi - lo) / 2) = 0) :
    matSearch cmp vb vo lo hi
      = some (vb (lo + (hi - lo) / 2), vo (lo + (hi - lo) / 2)) := by
  rw [matSearch]; simp [h, hz]

theorem matSearch_up {cmp : Nat → Int} {vb vo : Nat → Nat} {lo hi : Nat}
    (h : lo < hi) (hnz : cmp (lo + (hi - lo) / 2) ≠ 0)
    (hlt : cmp (lo + (hi - lo) / 2) < 0) :
    matSearch cmp vb vo lo hi
      = matSearch cmp vb vo (lo + (hi - lo) / 2 + 1) hi := by
  rw [matSearch]; simp [h, hnz, hlt]

theorem matSearch_down {cmp : Nat → Int} {vb vo : Nat → Nat} {lo hi : Nat}
    (h : lo < hi) (hnz : cmp (lo + (hi - lo) / 2) ≠ 0)
    (hge : ¬ cmp (lo + (hi - lo) / 2) < 0) :
    matSearch cmp vb vo lo hi
      = matSearch cmp vb vo lo (lo + (hi - lo) / 2) := by
  rw [matSearch]; simp [h, hnz, hge]

def msMidExpr : Expr :=
  .bin .add (some u64) (.var 2)
    (.bin .div (some u64)
      (.bin .sub (some u64) (.var 3) (.var 2))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))

theorem ms_mid_ev (s : State) (lo hi : Nat)
    (h2 : s.locals 2 = some (.int u64 lo)) (h3 : s.locals 3 = some (.int u64 hi))
    (hle : lo ≤ hi) (h64 : hi < 18446744073709551616) :
    EvE Gen.prog s msMidExpr (.int u64 (lo + (hi - lo) / 2)) := by
  have hsub : EvE Gen.prog s (.bin .sub (some u64) (.var 3) (.var 2)) (.int u64 (hi - lo)) :=
    EvE.bin (EvE.var h3) (EvE.var h2) (u64_sub_val hi lo hle)
  have hc2 : EvE Gen.prog s (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))) (.int u64 2) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 2 (by omega))
  have hdiv : EvE Gen.prog s
      (.bin .div (some u64) (.bin .sub (some u64) (.var 3) (.var 2))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 2))))
      (.int u64 ((hi - lo) / 2)) :=
    EvE.bin hsub hc2 (u64_div_val (hi - lo) 2 (by decide) (by omega) (by omega))
  exact EvE.bin (EvE.var h2) hdiv (u64_add_val lo ((hi - lo) / 2) (by omega))

def msKeyF : Expr :=
  .load .ptr (.field (.index (.load .ptr (.field (.var 0) 1152)) (.var 4) 16) 0)
def msValF : Expr :=
  .load .ptr (.field (.index (.load .ptr (.field (.var 0) 1152)) (.var 4) 16) 8)
def msKeyD : Expr :=
  .load .ptr (.field (.index (.load .ptr (.field (.var 0) 1984)) (.var 4) 16) 0)
def msValD : Expr :=
  .load .ptr (.field (.index (.load .ptr (.field (.var 0) 1984)) (.var 4) 16) 8)

def msLoopBody (key val : Expr) : Stmt :=
  .ite (.bin .lt (some u64) (.var 2) (.var 3))
    (.seq (.set 4 msMidExpr)
      (.seq (.set 5 (.call 11 [key, (.var 1)]))
        (.seq (.ite (.bin .eq (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            (.ret (some val)) .skip)
          (.ite (.bin .lt (some ⟨32, true⟩) (.var 5) (.const (.int ⟨32, true⟩ 0)))
            (.set 2 (.bin .add (some u64) (.var 4) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 1)))))
            (.set 3 (.var 4))))))
    .brk

theorem ms_loopF_ast :
    Gen.tobj_material_get_param_f_loop0 = .loop (msLoopBody msKeyF msValF) .skip := rfl
theorem ms_loopD_ast :
    Gen.tobj_material_get_param_d_loop0 = .loop (msLoopBody msKeyD msValD) .skip := rfl

theorem binInt_lt_i32 (a b : Nat) :
    binInt .lt ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (IntTy.toInt ⟨32, true⟩ a < IntTy.toInt ⟨32, true⟩ b))) := by
  simp [binInt, intOf, pure]

theorem evalBin_lt_i32_val (a b : Nat) :
    evalBin .lt (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (boolVal (decide (IntTy.toInt ⟨32, true⟩ a < IntTy.toInt ⟨32, true⟩ b))) := by
  simp only [evalBin]; rw [if_neg (by simp [isPtr])]
  show evalBinInt .lt (some ⟨32, true⟩) _ _ = _
  simpa [Obj.C.evalBinInt] using binInt_lt_i32 a b

theorem i32_wrap_toInt {z : Int} (h : -2147483648 ≤ z ∧ z ≤ 2147483647) :
    IntTy.toInt ⟨32, true⟩ (IntTy.wrap ⟨32, true⟩ z) = z := toInt_i32_wrap z h

theorem i32_wrap_zero {z : Int} (h : -2147483648 ≤ z ∧ z ≤ 2147483647) :
    (IntTy.wrap ⟨32, true⟩ z = 0) ↔ z = 0 := by
  constructor
  · intro hz
    have hz2 : IntTy.i32.wrap z = 0 := hz
    have hw := toInt_i32_wrap z h
    rw [hz2] at hw
    have h0 : IntTy.i32.toInt 0 = (0 : Int) := by simp [IntTy.toInt]
    rw [h0] at hw
    exact hw.symm
  · intro hz
    subst hz
    simp [IntTy.wrap, IntTy.modulus]

end Obj.C.Proofs
