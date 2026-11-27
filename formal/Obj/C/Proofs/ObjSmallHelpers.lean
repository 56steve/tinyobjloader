import Mathlib.Tactic
import Obj.C.Proofs.ObjW2Tail
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Gap 3 — the loader's small helpers

Overflow-checked size arithmetic (`tobj_size_mul`, `tobj_size_add`,
`tobj_size_to_int`) and the libc-free byte helpers (`tobj_memset`,
`tobj_strlen`, `tobj_memcmp`, `tobj_strcmp`). The remaining loader helpers
(`tobj_slice_eq`, `tobj_next_eol`, `tobj_match_ci`, accessors) are in their own
modules. -/

def SIZE_MAX : Nat := 18446744073709551615

theorem cond_u8 (s : State) (b : Bool) :
    EvE Gen.prog s (.cond (.const (.int ⟨32, true⟩ (if b then 1 else 0))) (.const (.int ⟨8, false⟩ 1))
      (.const (.int ⟨8, false⟩ 0))) (.int ⟨8, false⟩ (if b then 1 else 0)) := by
  refine EvE.cond (EvE.const _) (bc := b) (by cases b <;> simp [truthy]) ?_
  cases b <;> exact EvE.const _

theorem size_max_eval (s : State) :
    EvE Gen.prog s (.cast ⟨64, false⟩ (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1))))
      (.int ⟨64, false⟩ SIZE_MAX) := by
  have hneg : evalUn .neg ⟨32, true⟩ (.int ⟨32, true⟩ 1) = .ok (.int ⟨32, true⟩ 4294967295) := by
    simp [evalUn, intOf, IntTy.toInt, IntTy.wrap, IntTy.modulus, IntTy.inRange,
      IntTy.minVal, IntTy.maxVal, arith]
  have hcast : evalCast ⟨64, false⟩ (.int ⟨32, true⟩ 4294967295) =
      .ok (.int ⟨64, false⟩ SIZE_MAX) := by
    simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus, SIZE_MAX]
  exact EvE.cast (EvE.un (EvE.const _) hneg) hcast

/-- **`tobj_size_to_int` saturates at `INT_MAX`.** -/
theorem tobj_size_to_int_refines (m : Mem) (v : Nat) (hv : v < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.tobj_size_to_int.params [.int ⟨64, false⟩ v], m, false⟩
      Gen.tobj_size_to_int.body (.ret (some (.int ⟨32, true⟩ (if v > 2147483647 then 2147483647 else v))))
      ⟨frameLocals Gen.tobj_size_to_int.params [.int ⟨64, false⟩ v], m, false⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_size_to_int.params [.int ⟨64, false⟩ v], m, false⟩
  have l0 : s0.locals 0 = some (.int ⟨64, false⟩ v) := by
    simp [s0, frameLocals, Gen.tobj_size_to_int, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hgt := EvE.bin (p := Gen.prog) (EvE.var l0) (EvE.cast (EvE.const (.int ⟨32, true⟩ 2147483647)) (cast_u64_i32_const 2147483647 (by omega)))
    (u64_gt_val v 2147483647)
  refine ExS.ret (EvE.cond hgt (truthy_boolVal _) ?_)
  by_cases h : v > 2147483647
  · simp only [h, decide_true, ite_true]; exact EvE.const _
  · simp only [h, decide_false, ite_false]
    exact EvE.cast (EvE.var l0) (by simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]; omega)

theorem ret_u8 (s : State) (b : Bool) :
    ExS Gen.prog s (.ret (some (.cond (.const (.int ⟨32, true⟩ (if b then 1 else 0))) (.const (.int ⟨8, false⟩ 1))
      (.const (.int ⟨8, false⟩ 0))))) (.ret (some (.int ⟨8, false⟩ (if b then 1 else 0)))) s :=
  ExS.ret (cond_u8 s b)

/-- **`tobj_size_add`**: returns 1 and stores `a + b` iff it fits in `size_t`. -/
theorem tobj_size_add_refines (m : Mem) (a b ob oo : Nat) (oblk : Block) (hm : m ob = some oblk)
    (hl : oo + 8 ≤ oblk.length) (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_size_add.params [.int ⟨64, false⟩ a, .int ⟨64, false⟩ b, .ptr ob oo], m, false⟩
      Gen.tobj_size_add.body (.ret (some (.int ⟨8, false⟩ (if a + b ≤ SIZE_MAX then 1 else 0)))) s' ∧
      (a + b ≤ SIZE_MAX → s'.mem = m.upd ob (splice oblk oo (encodeLE 8 (a + b)))) ∧
      (SIZE_MAX < a + b → s'.mem = m) := by
  let s0 : State := ⟨frameLocals Gen.tobj_size_add.params [.int ⟨64, false⟩ a, .int ⟨64, false⟩ b, .ptr ob oo], m, false⟩
  have l0 : s0.locals 0 = some (.int ⟨64, false⟩ a) := by
    simp [s0, frameLocals, Gen.tobj_size_add, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ b) := by
    simp [s0, frameLocals, Gen.tobj_size_add, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr ob oo) := by
    simp [s0, frameLocals, Gen.tobj_size_add, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hsub := EvE.bin (p := Gen.prog) (size_max_eval s0) (EvE.var l1) (u64_sub_val SIZE_MAX b (by unfold SIZE_MAX; omega))
  have hgt := EvE.bin (p := Gen.prog) (EvE.var l0) hsub (u64_gt_val a (SIZE_MAX - b))
  have hbM : b ≤ SIZE_MAX := by unfold SIZE_MAX; omega
  by_cases hov : SIZE_MAX < a + b
  · rw [show decide (a > SIZE_MAX - b) = true from by simp; omega] at hgt
    refine ⟨s0, ExS.seq_ret (ExS.ite hgt (bc := true) (truthy_boolVal true) ?_), fun h => absurd h (Nat.not_le.mpr hov),
      fun _ => rfl⟩
    have := ret_u8 s0 false
    simpa [Nat.not_le.mpr hov] using this
  · rw [show decide (a > SIZE_MAX - b) = false from by simp; omega] at hgt
    have hadd : EvE Gen.prog s0 (.bin .add (some ⟨64, false⟩) (.var 0) (.var 1)) (.int ⟨64, false⟩ (a + b)) :=
      EvE.bin (p := Gen.prog) (EvE.var l0) (EvE.var l1) (u64_add_val a b (by unfold SIZE_MAX at hov; omega))
    have hst := store_int s0.mem ob oo oblk hm ⟨64, false⟩ (a + b) (by simp [IntTy.bytes]; omega)
    have hS := ExS.store (p := Gen.prog) (s := s0) (ty := .int ⟨64, false⟩) (EvE.var l2) hadd rfl
      (by simpa [IntTy.bytes] using hst)
    refine ⟨{ s0 with mem := s0.mem.upd ob (splice oblk oo (encodeLE 8 (a + b))) },
      ExS.seq (ExS.ite hgt (bc := false) (truthy_boolVal false) ExS.skip) (ExS.seq hS ?_),
      fun _ => rfl, fun h => absurd h hov⟩
    have := ret_u8 { s0 with mem := s0.mem.upd ob (splice oblk oo (encodeLE 8 (a + b))) } true
    simpa [show a + b ≤ SIZE_MAX from by omega, IntTy.bytes] using this

/-- **`tobj_size_mul`**: returns 1 and stores `a * b` iff it fits in `size_t`. -/
theorem tobj_size_mul_refines (m : Mem) (a b ob oo : Nat) (oblk : Block) (hm : m ob = some oblk)
    (hl : oo + 8 ≤ oblk.length) (ha : a < 18446744073709551616) (hb : b < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_size_mul.params [.int ⟨64, false⟩ a, .int ⟨64, false⟩ b, .ptr ob oo], m, false⟩
      Gen.tobj_size_mul.body (.ret (some (.int ⟨8, false⟩ (if a * b ≤ SIZE_MAX then 1 else 0)))) s' ∧
      (a * b ≤ SIZE_MAX → s'.mem = m.upd ob (splice oblk oo (encodeLE 8 (a * b)))) ∧
      (SIZE_MAX < a * b → s'.mem = m) := by
  let s0 : State := ⟨frameLocals Gen.tobj_size_mul.params [.int ⟨64, false⟩ a, .int ⟨64, false⟩ b, .ptr ob oo], m, false⟩
  have l0 : s0.locals 0 = some (.int ⟨64, false⟩ a) := by
    simp [s0, frameLocals, Gen.tobj_size_mul, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨64, false⟩ b) := by
    simp [s0, frameLocals, Gen.tobj_size_mul, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.ptr ob oo) := by
    simp [s0, frameLocals, Gen.tobj_size_mul, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hne := EvE.bin (p := Gen.prog) (EvE.var l0)
    (EvE.cast (EvE.const (.int ⟨32, true⟩ 0)) (cast_u64_i32_const 0 (by omega)))
    (u64_ne_val a 0)
  have hstore : ∀ t : State, t.mem = m → t.locals = s0.locals → t.ro = false → a * b ≤ SIZE_MAX →
      ExS Gen.prog t (.seq (.store (.int ⟨64, false⟩) (.var 2) (.bin .mul (some ⟨64, false⟩) (.var 0) (.var 1)))
        (.ret (some (.cond (.const (.int ⟨32, true⟩ 1)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))))))
        (.ret (some (.int ⟨8, false⟩ 1))) { t with mem := m.upd ob (splice oblk oo (encodeLE 8 (a * b))) } := by
    intro t htm htl htr hle
    have t0 : t.locals 0 = some (.int ⟨64, false⟩ a) := by rw [htl]; exact l0
    have t1 : t.locals 1 = some (.int ⟨64, false⟩ b) := by rw [htl]; exact l1
    have t2 : t.locals 2 = some (.ptr ob oo) := by rw [htl]; exact l2
    have hmul : EvE Gen.prog t (.bin .mul (some ⟨64, false⟩) (.var 0) (.var 1)) (.int ⟨64, false⟩ (a * b)) :=
      EvE.bin (p := Gen.prog) (EvE.var t0) (EvE.var t1) (u64_mul_val a b (by unfold SIZE_MAX at hle; omega))
    have hst := store_int t.mem ob oo oblk (by rw [htm]; exact hm) ⟨64, false⟩ (a * b) (by simp [IntTy.bytes]; omega)
    have hS := ExS.store (p := Gen.prog) (s := t) (ty := .int ⟨64, false⟩) (EvE.var t2) hmul htr
      (by simpa [IntTy.bytes] using hst)
    rw [htm] at hS
    have := ret_u8 { t with mem := m.upd ob (splice oblk oo (encodeLE 8 (a * b))) } true
    exact ExS.seq hS (by simpa using this)
  by_cases ha0 : a = 0
  · rw [show decide (a ≠ 0) = false from by simpa using ha0] at hne
    have hland := EvE.land_false (b := .bin .gt (some ⟨64, false⟩) (.var 1) (.bin .div (some ⟨64, false⟩)
      (.cast ⟨64, false⟩ (.un .neg ⟨32, true⟩ (.const (.int ⟨32, true⟩ 1)))) (.var 0))) hne (truthy_boolVal false)
    have hle : a * b ≤ SIZE_MAX := by rw [ha0]; simp [SIZE_MAX]
    refine ⟨{ s0 with mem := m.upd ob (splice oblk oo (encodeLE 8 (a * b))) },
      ExS.seq (ExS.ite hland (bc := false) (truthy_boolVal false) ExS.skip) ?_, fun _ => rfl,
      fun h => absurd hle (Nat.not_le.mpr h)⟩
    rw [if_pos hle]
    exact hstore s0 rfl rfl rfl hle
  · rw [show decide (a ≠ 0) = true from by simpa using ha0] at hne
    have hdiv := EvE.bin (p := Gen.prog) (size_max_eval s0) (EvE.var l0)
      (u64_div_val SIZE_MAX a (Nat.pos_of_ne_zero ha0) (by unfold SIZE_MAX; omega) ha)
    have hgt := EvE.bin (p := Gen.prog) (EvE.var l1) hdiv (u64_gt_val b (SIZE_MAX / a))
    have hkey : SIZE_MAX / a < b ↔ SIZE_MAX < b * a := Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero ha0)
    by_cases hov : SIZE_MAX < a * b
    · rw [show decide (b > SIZE_MAX / a) = true from decide_eq_true (hkey.mpr (by rw [Nat.mul_comm]; exact hov))] at hgt
      have hland := EvE.land_true hne (truthy_boolVal true) hgt (truthy_boolVal true)
      refine ⟨s0, ExS.seq_ret (ExS.ite hland (bc := true) (truthy_boolVal true) ?_), fun h => absurd h (Nat.not_le.mpr hov),
        fun _ => rfl⟩
      have := ret_u8 s0 false
      simpa [Nat.not_le.mpr hov] using this
    · rw [show decide (b > SIZE_MAX / a) = false from decide_eq_false (fun h => hov (by have := hkey.mp h; rw [Nat.mul_comm]; exact this))] at hgt
      have hland := EvE.land_true hne (truthy_boolVal true) hgt (truthy_boolVal false)
      have hle : a * b ≤ SIZE_MAX := Nat.le_of_not_lt hov
      refine ⟨{ s0 with mem := m.upd ob (splice oblk oo (encodeLE 8 (a * b))) },
        ExS.seq (ExS.ite hland (bc := false) (truthy_boolVal false) ExS.skip) ?_, fun _ => rfl,
        fun h => absurd h hov⟩
      rw [if_pos hle]
      exact hstore s0 rfl rfl rfl hle

/-! #### `tobj_strlen` -/

theorem u64_inc_eval (s : State) (v i : Nat) (hi : i + 1 < 18446744073709551616)
    (h : s.locals v = some (.int ⟨64, false⟩ i)) :
    EvE Gen.prog s (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var v))
      (.const (.int ⟨64, false⟩ 1)))) (.int ⟨64, false⟩ (i + 1)) :=
  EvE.cast (EvE.bin (EvE.cast (EvE.var h) (cast_u64_w2 i (by omega))) (EvE.const _) (u64_add_w2 i 1 hi))
    (cast_u64_w2 (i + 1) hi)

theorem idx_byte_u64 (s : State) (b o : Nat) (blk : Block) (i : Nat) (be ie : Expr)
    (hbe : EvE Gen.prog s be (.ptr b o)) (hm : s.mem b = some blk) (hj : o + i ≤ blk.length)
    (hie : EvE Gen.prog s ie (.int ⟨64, false⟩ i)) :
    EvE Gen.prog s (.index be ie 1) (.ptr b (o + i)) := by
  refine EvE.index hbe hie ?_
  rw [if_neg (by decide)]
  show ptrAddN s.mem (.ptr b o) (i * 1) = _
  simp only [ptrAddN, hm]
  rw [if_pos (by omega)]; simp

def strlenBody : Stmt :=
  .ite (.load (.int ⟨8, true⟩) (.index (.var 0) (.var 1) 1))
    (.set 1 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 1)) (.const (.int ⟨64, false⟩ 1)))))
    .brk

theorem strlen_loop_ast : Gen.tobj_strlen_loop0 = .loop strlenBody .skip := rfl

/-- **`tobj_strlen` returns the offset of the first NUL.** -/
theorem tobj_strlen_refines (m : Mem) (sb so : Nat) (blk : Block) (L : Nat) (hm : m sb = some blk)
    (hL : so + L < blk.length) (hnul : blk[so + L]? = some 0)
    (hnz : ∀ i, i < L → ∃ c, blk[so + i]? = some c ∧ c ≠ 0) (hLb : L + 1 < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_strlen.params [.ptr sb so], m, false⟩ Gen.tobj_strlen.body
      (.ret (some (.int ⟨64, false⟩ L))) s' := by
  let s0 : State := ⟨frameLocals Gen.tobj_strlen.params [.ptr sb so], m, false⟩
  have l0 : s0.locals 0 = some (.ptr sb so) := by
    simp [s0, frameLocals, Gen.tobj_strlen, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hloop : ∀ k (t : State), t.mem = m → t.locals 0 = some (.ptr sb so) → k ≤ L →
      t.locals 1 = some (.int ⟨64, false⟩ (L - k)) →
      ∃ t', ExS Gen.prog t (.loop strlenBody .skip) .normal t' ∧ t'.locals 1 = some (.int ⟨64, false⟩ L) := by
    intro k
    induction k with
    | zero =>
      intro t htm hl0 _ hl1
      rw [Nat.sub_zero] at hl1
      have hidx := idx_byte_u64 t sb so blk L _ _ (EvE.var hl0) (by rw [htm]; exact hm) (by omega) (EvE.var hl1)
      have hld := EvE.load hidx (load_i8_at t.mem sb (so + L) blk (by rw [htm]; exact hm) hL)
      have hz : (blk[so + L]'hL).toNat = 0 := by
        rw [List.getElem?_eq_getElem hL] at hnul; simp at hnul; rw [hnul]; rfl
      rw [hz] at hld
      exact ⟨t, ExS.loop_brk (by unfold strlenBody; exact ExS.ite hld (bc := false) (by simp [truthy]) ExS.brk), hl1⟩
    | succ k ih =>
      intro t htm hl0 hk hl1
      set i := L - (k + 1) with hi
      have hiL : i < L := by omega
      obtain ⟨c, hc, hc0⟩ := hnz i hiL
      have hlt : so + i < blk.length := by omega
      have hidx := idx_byte_u64 t sb so blk i _ _ (EvE.var hl0) (by rw [htm]; exact hm) (by omega) (EvE.var hl1)
      have hld := EvE.load hidx (load_i8_at t.mem sb (so + i) blk (by rw [htm]; exact hm) hlt)
      have hcv : (blk[so + i]'hlt) = c := by rw [List.getElem?_eq_getElem hlt] at hc; exact Option.some.inj hc
      have hnz' : (blk[so + i]'hlt).toNat ≠ 0 := by
        rw [hcv]; intro h; exact hc0 (UInt8.toNat_inj.mp (by rw [h]; rfl))
      let t1 : State := { t with locals := t.locals.upd 1 (.int ⟨64, false⟩ (i + 1)) }
      have hb : ExS Gen.prog t strlenBody .normal t1 := by
        unfold strlenBody
        exact ExS.ite hld (bc := true) (by simp [truthy, hnz']) (ExS.set (u64_inc_eval t 1 i (by omega) hl1))
      obtain ⟨t', hl, hl1'⟩ := ih t1 htm (by simpa [t1, Locals.upd] using hl0) (by omega)
        (by simp [t1, Locals.upd]; omega)
      exact ⟨t', ExS.loop_next hb (Or.inl rfl) ExS.skip hl, hl1'⟩
  let s1 : State := { s0 with locals := s0.locals.upd 1 (.int ⟨64, false⟩ 0) }
  have hS1 : ExS Gen.prog s0 (.set 1 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s1 :=
    ExS.set (EvE.cast (EvE.const _) (by simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]))
  obtain ⟨t', hl, hl1⟩ := hloop L s1 rfl (by simpa [s1, Locals.upd] using l0) le_rfl (by simp [s1, Locals.upd])
  have hbody : Gen.tobj_strlen.body = .seq (.set 1 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.seq (.loop strlenBody .skip) (.ret (some (.var 1)))) := rfl
  rw [hbody]
  exact ⟨t', ExS.seq hS1 (ExS.seq hl (ExS.ret (EvE.var hl1)))⟩

/-! #### `tobj_memset` -/

def memsetBody : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 4) (.var 2))
    (.store (.int ⟨8, false⟩) (.index (.var 3) (.var 4) 1) (.cast ⟨8, false⟩ (.var 1))) .brk

def memsetStep : Stmt :=
  .set 4 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 4)) (.const (.int ⟨64, false⟩ 1))))

theorem memset_loop_ast : Gen.tobj_memset_loop0 = .loop memsetBody memsetStep := rfl

theorem cast_u8_i32 (c : Nat) (hc : c < 4294967296) :
    evalCast ⟨8, false⟩ (.int ⟨32, true⟩ c) = .ok (.int ⟨8, false⟩ (c % 256)) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]
  split <;> omega

/-- **`tobj_memset` fills `n` bytes with `c mod 256`.** -/
theorem tobj_memset_refines (m : Mem) (db dof : Nat) (blk : Block) (c n : Nat) (hm : m db = some blk)
    (hn : dof + n ≤ blk.length) (hc : c < 4294967296) (hnb : n + 1 < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_memset.params [.ptr db dof, .int ⟨32, true⟩ c, .int ⟨64, false⟩ n], m, false⟩
      Gen.tobj_memset.body (.ret (some (.ptr db dof))) s' ∧
      s'.mem db = some (splice blk dof (List.replicate n ((c % 256).toUInt8))) ∧
      ∀ x, x ≠ db → s'.mem x = m x := by
  let s0 : State := ⟨frameLocals Gen.tobj_memset.params [.ptr db dof, .int ⟨32, true⟩ c, .int ⟨64, false⟩ n], m, false⟩
  have l0 : s0.locals 0 = some (.ptr db dof) := by
    simp [s0, frameLocals, Gen.tobj_memset, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, true⟩ c) := by
    simp [s0, frameLocals, Gen.tobj_memset, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int ⟨64, false⟩ n) := by
    simp [s0, frameLocals, Gen.tobj_memset, List.idxOf?, List.findIdx?, List.findIdx?.go]
  set byte : UInt8 := (c % 256).toUInt8 with hbyte
  have henc : encodeLE 1 (c % 256) = [byte] := by simp [encodeLE, hbyte, Nat.mod_mod]
  have hlenS : ∀ i, i ≤ n → (splice blk dof (List.replicate i byte)).length = blk.length := fun i hi =>
    splice_length _ _ _ (by simp; omega)
  let Inv : Nat → State → Prop := fun k t =>
    k ≤ n ∧ t.ro = false ∧ t.locals 1 = some (.int ⟨32, true⟩ c) ∧ t.locals 2 = some (.int ⟨64, false⟩ n) ∧
    t.locals 3 = some (.ptr db dof) ∧ t.locals 0 = some (.ptr db dof) ∧
    t.locals 4 = some (.int ⟨64, false⟩ (n - k)) ∧
    t.mem db = some (splice blk dof (List.replicate (n - k) byte)) ∧ (∀ x, x ≠ db → t.mem x = m x)
  let s1 : State := { s0 with locals := (s0.locals.upd 3 (.ptr db dof)).upd 4 (.int ⟨64, false⟩ 0) }
  have hinv : Inv n s1 :=
    ⟨le_rfl, rfl, by simpa [s1, Locals.upd] using l1, by simpa [s1, Locals.upd] using l2, by simp [s1, Locals.upd],
      by simpa [s1, Locals.upd] using l0, by simp [s1, Locals.upd], by simp [s1, s0, hm, splice_nil], fun _ _ => rfl⟩
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog) (body := memsetBody) (step := memsetStep)
    (P := Inv) (Q := Inv 0) (n := n) (s := s1) hinv
    (by
      intro k t ⟨hk, hro, t1, t2, t3, t0, t4, htm, hfr⟩
      set i := n - (k + 1) with hi
      have hin : i < n := by omega
      have hlt := EvE.bin (p := Gen.prog) (EvE.var t4) (EvE.var t2) (u64_lt_val i n)
      rw [show decide (i < n) = true from by simpa using hin] at hlt
      have hidx := idx_byte_u64 t db dof _ i _ _ (EvE.var t3) htm (by rw [hlenS i (by omega)]; omega) (EvE.var t4)
      have hst := store_int t.mem db (dof + i) _ htm ⟨8, false⟩ (c % 256)
        (by simp [IntTy.bytes]; rw [hlenS i (by omega)]; omega)
      have hS := ExS.store (p := Gen.prog) (s := t) (ty := .int ⟨8, false⟩) hidx
        (EvE.cast (EvE.var t1) (cast_u8_i32 c hc)) hro (by simpa [IntTy.bytes] using hst)
      let nb := splice (splice blk dof (List.replicate i byte)) (dof + i) (encodeLE 1 (c % 256))
      let t' : State := { t with mem := t.mem.upd db nb }
      have hstep := ExS.set (p := Gen.prog) (s := t') (i := 4) (u64_inc_eval t' 4 i (by omega) t4)
      refine ⟨t', { t' with locals := t'.locals.upd 4 (.int ⟨64, false⟩ (i + 1)) },
        by unfold memsetBody; exact ExS.ite hlt (bc := true) (truthy_boolVal true) hS,
        by unfold memsetStep; exact hstep, by omega, hro, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [t', Locals.upd] using t1
      · simpa [t', Locals.upd] using t2
      · simpa [t', Locals.upd] using t3
      · simpa [t', Locals.upd] using t0
      · simp [t', Locals.upd]; omega
      · show (t.mem.upd db _) db = _
        rw [Mem.upd_same]
        show some (splice (splice blk dof (List.replicate i byte)) (dof + i) (encodeLE 1 (c % 256))) = _
        rw [henc]
        have h1 := splice_append blk dof (List.replicate i byte) [byte] (by simp; omega)
        simp only [List.length_replicate] at h1
        rw [h1, show n - k = i + 1 from by omega, List.replicate_succ']
      · intro x hx; show (t.mem.upd db _) x = _; rw [Mem.upd_ne _ _ hx]; exact hfr x hx)
    (by
      intro t ⟨hk, hro, t1, t2, t3, t0, t4, htm, hfr⟩
      have hlt := EvE.bin (p := Gen.prog) (EvE.var t4) (EvE.var t2) (u64_lt_val (n - 0) n)
      rw [show decide (n - 0 < n) = false from by simp] at hlt
      exact ⟨t, by unfold memsetBody; exact ExS.ite hlt (bc := false) (truthy_boolVal false) ExS.brk,
        ⟨hk, hro, t1, t2, t3, t0, t4, htm, hfr⟩⟩)
  obtain ⟨_, _, _, _, _, hf0, _, hfm, hfr⟩ := hq
  simp only [Nat.sub_zero] at hfm
  have hbody : Gen.tobj_memset.body = .seq (.set 3 (.var 0)) (.seq (.seq (.set 4 (.cast ⟨64, false⟩
      (.const (.int ⟨32, true⟩ 0)))) (.loop memsetBody memsetStep)) (.ret (some (.var 0)))) := rfl
  rw [hbody]
  have hS3 := ExS.set (p := Gen.prog) (s := s0) (i := 3) (EvE.var l0)
  have hS4 := ExS.set (p := Gen.prog) (s := { s0 with locals := s0.locals.upd 3 (.ptr db dof) }) (i := 4)
    (EvE.cast (EvE.const (.int ⟨32, true⟩ 0)) (cast_u64_i32_const 0 (by omega)))
  exact ⟨sf, ExS.seq hS3 (ExS.seq (ExS.seq hS4 hl) (ExS.ret (EvE.var hf0))), hfm, hfr⟩

/-! #### `tobj_memcmp` -/

/-- First byte difference over `[i, i+k)` (as `int`), or 0. -/
def mcmpI (fa fb : Nat → Nat) : Nat → Nat → Int
  | _, 0 => 0
  | i, k + 1 => if fa i ≠ fb i then (fa i : Int) - fb i else mcmpI fa fb (i + 1) k

theorem mcmpI_range (fa fb : Nat → Nat) (hfa : ∀ i, fa i < 256) (hfb : ∀ i, fb i < 256) :
    ∀ k i, -255 ≤ mcmpI fa fb i k ∧ mcmpI fa fb i k ≤ 255
  | 0, i => by simp [mcmpI]
  | k + 1, i => by
    simp only [mcmpI]
    split
    · have := hfa i; have := hfb i; omega
    · exact mcmpI_range fa fb hfa hfb k (i + 1)

def mcmpBody : Stmt :=
  .ite (.bin .lt (some ⟨64, false⟩) (.var 5) (.var 2))
    (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 3) (.var 5) 1)))
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 4) (.var 5) 1))))
      (.ret (some (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 3) (.var 5) 1)))
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 4) (.var 5) 1)))))) .skip) .brk

def mcmpStep : Stmt :=
  .set 5 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 5)) (.const (.int ⟨64, false⟩ 1))))

theorem memcmp_loop_ast : Gen.tobj_memcmp_loop0 = .loop mcmpBody mcmpStep := rfl

/-- **`tobj_memcmp` returns the first byte difference.** -/
theorem tobj_memcmp_refines (m : Mem) (ab ao bb bo n : Nat) (blkA blkB : Block)
    (hma : m ab = some blkA) (hmb : m bb = some blkB)
    (hna : ao + n ≤ blkA.length) (hnb : bo + n ≤ blkB.length) (hn : n + 1 < 18446744073709551616) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_memcmp.params [.ptr ab ao, .ptr bb bo, .int ⟨64, false⟩ n], m, false⟩
      Gen.tobj_memcmp.body
      (.ret (some (.int ⟨32, true⟩ (w32 (mcmpI (fun i => (blkA.getD (ao + i) 0).toNat)
        (fun i => (blkB.getD (bo + i) 0).toNat) 0 n))))) s' := by
  set fa := fun i => (blkA.getD (ao + i) 0).toNat with hfa
  set fb := fun i => (blkB.getD (bo + i) 0).toNat with hfb
  let s0 : State := ⟨frameLocals Gen.tobj_memcmp.params [.ptr ab ao, .ptr bb bo, .int ⟨64, false⟩ n], m, false⟩
  have l0 : s0.locals 0 = some (.ptr ab ao) := by
    simp [s0, frameLocals, Gen.tobj_memcmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr bb bo) := by
    simp [s0, frameLocals, Gen.tobj_memcmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int ⟨64, false⟩ n) := by
    simp [s0, frameLocals, Gen.tobj_memcmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfa256 : ∀ i, fa i < 256 := fun i => (blkA.getD (ao + i) 0).toNat_lt
  have hfb256 : ∀ i, fb i < 256 := fun i => (blkB.getD (bo + i) 0).toNat_lt
  -- reading byte `i` of each side
  have rd : ∀ (t : State) (i : Nat), t.mem = m → t.locals 3 = some (.ptr ab ao) → t.locals 4 = some (.ptr bb bo) →
      t.locals 5 = some (.int ⟨64, false⟩ i) → i < n →
      EvE Gen.prog t (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 3) (.var 5) 1))) (.int ⟨32, true⟩ (fa i)) ∧
      EvE Gen.prog t (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 4) (.var 5) 1))) (.int ⟨32, true⟩ (fb i)) := by
    intro t i htm t3 t4 t5 hi
    have hA := idx_byte_u64 t ab ao blkA i _ _ (EvE.var t3) (by rw [htm]; exact hma) (by omega) (EvE.var t5)
    have hB := idx_byte_u64 t bb bo blkB i _ _ (EvE.var t4) (by rw [htm]; exact hmb) (by omega) (EvE.var t5)
    have hLA := load_u8_at t.mem ab (ao + i) blkA (by rw [htm]; exact hma) (by omega)
    have hLB := load_u8_at t.mem bb (bo + i) blkB (by rw [htm]; exact hmb) (by omega)
    have eA : (blkA[ao + i]'(by omega)).toNat = fa i := by
      simp only [hfa, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show ao + i < blkA.length by omega)]; rfl
    have eB : (blkB[bo + i]'(by omega)).toNat = fb i := by
      simp only [hfb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show bo + i < blkB.length by omega)]; rfl
    rw [eA] at hLA; rw [eB] at hLB
    exact ⟨EvE.cast (EvE.load hA hLA) (cast_i32_of_u8 _ (hfa256 i)), EvE.cast (EvE.load hB hLB) (cast_i32_of_u8 _ (hfb256 i))⟩
  have hloop : ∀ k (t : State), t.mem = m → t.locals 2 = some (.int ⟨64, false⟩ n) →
      t.locals 3 = some (.ptr ab ao) → t.locals 4 = some (.ptr bb bo) → k ≤ n →
      t.locals 5 = some (.int ⟨64, false⟩ (n - k)) →
      ∃ t', ExS Gen.prog t (.seq (.loop mcmpBody mcmpStep) (.ret (some (.const (.int ⟨32, true⟩ 0)))))
        (.ret (some (.int ⟨32, true⟩ (w32 (mcmpI fa fb (n - k) k))))) t' := by
    intro k
    induction k with
    | zero =>
      intro t htm t2 t3 t4 _ t5
      have hlt := EvE.bin (p := Gen.prog) (EvE.var t5) (EvE.var t2) (u64_lt_val (n - 0) n)
      rw [show decide (n - 0 < n) = false from by simp] at hlt
      have hb : ExS Gen.prog t mcmpBody .brk t := by
        unfold mcmpBody; exact ExS.ite hlt (bc := false) (truthy_boolVal false) ExS.brk
      exact ⟨t, ExS.seq (ExS.loop_brk hb) (by simp only [mcmpI]; exact ExS.ret (const_w32 t 0 (by norm_num)))⟩
    | succ k ih =>
      intro t htm t2 t3 t4 hk t5
      set i := n - (k + 1) with hi
      have hin : i < n := by omega
      have hlt := EvE.bin (p := Gen.prog) (EvE.var t5) (EvE.var t2) (u64_lt_val i n)
      rw [show decide (i < n) = true from by simpa using hin] at hlt
      obtain ⟨hA, hB⟩ := rd t i htm t3 t4 t5 hin
      have hne := EvE.bin (p := Gen.prog) hA hB (i32_ne_val (fa i) (fb i) (by have := hfa256 i; omega) (by have := hfb256 i; omega))
      have hrec : mcmpI fa fb (n - (k + 1)) (k + 1) = if fa i ≠ fb i then (fa i : Int) - fb i else mcmpI fa fb (i + 1) k := by
        rw [← hi]; rfl
      by_cases hd : fa i ≠ fb i
      · rw [show decide (fa i ≠ fb i) = true from by simpa using hd] at hne
        have hA' : EvE Gen.prog t (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 3) (.var 5) 1)))
            (.int ⟨32, true⟩ (w32 (fa i : Int))) := by
          rw [w32_nat_eq _ (by have := hfa256 i; omega)]; exact hA
        have hB' : EvE Gen.prog t (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.index (.var 4) (.var 5) 1)))
            (.int ⟨32, true⟩ (w32 (fb i : Int))) := by
          rw [w32_nat_eq _ (by have := hfb256 i; omega)]; exact hB
        have hsub := EvE.bin (p := Gen.prog) hA' hB'
          (i32_binop_w .sub (fa i) (fb i) ((fa i : Int) - fb i) ⟨by omega, by have := hfa256 i; omega⟩
            ⟨by omega, by have := hfb256 i; omega⟩ ⟨by have := hfb256 i; omega, by have := hfa256 i; omega⟩
            (Or.inr ⟨rfl, rfl⟩))
        have hb : ExS Gen.prog t mcmpBody (.ret (some (.int ⟨32, true⟩ (w32 ((fa i : Int) - fb i))))) t := by
          unfold mcmpBody
          exact ExS.ite hlt (bc := true) (truthy_boolVal true)
            (ExS.ite hne (bc := true) (truthy_boolVal true) (ExS.ret hsub))
        refine ⟨t, ?_⟩
        rw [hrec, if_pos hd]
        exact ExS.seq_ret (ExS.loop_ret hb)
      · rw [show decide (fa i ≠ fb i) = false from by simpa using hd] at hne
        have hb : ExS Gen.prog t mcmpBody .normal t := by
          unfold mcmpBody
          exact ExS.ite hlt (bc := true) (truthy_boolVal true)
            (ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip)
        let t1 : State := { t with locals := t.locals.upd 5 (.int ⟨64, false⟩ (i + 1)) }
        have hst : ExS Gen.prog t mcmpStep .normal t1 := by
          unfold mcmpStep; exact ExS.set (u64_inc_eval t 5 i (by omega) t5)
        obtain ⟨t', h'⟩ := ih t1 htm (by simpa [t1, Locals.upd] using t2) (by simpa [t1, Locals.upd] using t3)
          (by simpa [t1, Locals.upd] using t4) (by omega) (by simp [t1, Locals.upd]; omega)
        rw [show n - k = i + 1 from by omega] at h'
        refine ⟨t', ?_⟩
        rw [hrec, if_neg hd]
        rcases ExS.seq_inv h' with ⟨tl, hl1, hl2⟩ | ⟨tl, o, hl1, _, hr, heq⟩
        · exact ExS.seq (ExS.loop_next hb (Or.inl rfl) hst hl1) hl2
        · subst hr; subst heq
          exact ExS.seq_ret (ExS.loop_next hb (Or.inl rfl) hst hl1)
  -- assemble
  have hbody : Gen.tobj_memcmp.body = .seq (.set 3 (.var 0)) (.seq (.set 4 (.var 1))
      (.seq (.seq (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.loop mcmpBody mcmpStep))
        (.ret (some (.const (.int ⟨32, true⟩ 0)))))) := rfl
  rw [hbody]
  let s1 : State := { s0 with locals := s0.locals.upd 3 (.ptr ab ao) }
  let s2 : State := { s1 with locals := s1.locals.upd 4 (.ptr bb bo) }
  let s3 : State := { s2 with locals := s2.locals.upd 5 (.int ⟨64, false⟩ 0) }
  have hS3 : ExS Gen.prog s2 (.set 5 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0)))) .normal s3 :=
    ExS.set (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))
  obtain ⟨t', h⟩ := hloop n s3 rfl (by simpa [s3, s2, s1, Locals.upd] using l2) (by simp [s3, s2, s1, Locals.upd])
    (by simp [s3, s2, s1, Locals.upd]) le_rfl (by simp [s3, Locals.upd])
  rw [Nat.sub_self] at h
  have hS1 : ExS Gen.prog s0 (.set 3 (.var 0)) .normal s1 := ExS.set (EvE.var l0)
  have hS2 : ExS Gen.prog s1 (.set 4 (.var 1)) .normal s2 := ExS.set (EvE.var (by simpa [s1, Locals.upd] using l1))
  refine ⟨t', ExS.seq hS1 (ExS.seq hS2 ?_)⟩
  rcases ExS.seq_inv h with ⟨tl, hl1, hl2⟩ | ⟨tl, o, hl1, _, hr, heq⟩
  · exact ExS.seq (ExS.seq hS3 hl1) hl2
  · subst hr; subst heq
    exact ExS.seq_ret (ExS.seq hS3 hl1)

/-! #### `tobj_strcmp` -/

theorem cast_u8_i8 (v : Nat) (hv : v < 256) :
    evalCast ⟨8, false⟩ (.int ⟨8, true⟩ v) = .ok (.int ⟨8, false⟩ v) := by
  simp [evalCast, IntTy.toInt, IntTy.wrap, IntTy.modulus]; split <;> omega

def scmpBody : Stmt :=
  .ite (.const (.int ⟨32, true⟩ 1))
    (.seq (.seq (.set 3 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.index (.var 0) (.var 2) 1))))
        (.set 4 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.index (.var 1) (.var 2) 1)))))
      (.seq (.ite (.bin .ne (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3)) (.cast ⟨32, true⟩ (.var 4)))
          (.ret (some (.bin .sub (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 3)) (.cast ⟨32, true⟩ (.var 4))))) .skip)
        (.ite (.un .lnot ⟨32, true⟩ (.var 3)) (.ret (some (.const (.int ⟨32, true⟩ 0)))) .skip)))
    .brk

def scmpStep : Stmt :=
  .set 2 (.cast ⟨64, false⟩ (.bin .add (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 2)) (.const (.int ⟨64, false⟩ 1))))

theorem strcmp_loop_ast : Gen.tobj_strcmp_loop0 = .loop scmpBody scmpStep := rfl

/-- **`tobj_strcmp`**: at the first index `L` where the strings differ or `a` ends, the
    result is the byte difference (0 when both end there). -/
theorem tobj_strcmp_refines (m : Mem) (ab ao bb bo L : Nat) (blkA blkB : Block)
    (hma : m ab = some blkA) (hmb : m bb = some blkB)
    (hla : ao + L < blkA.length) (hlb : bo + L < blkB.length) (hL : L + 1 < 18446744073709551616)
    (heq : ∀ j, j < L → (blkA.getD (ao + j) 0).toNat = (blkB.getD (bo + j) 0).toNat ∧
      (blkA.getD (ao + j) 0).toNat ≠ 0)
    (hstop : (blkA.getD (ao + L) 0).toNat ≠ (blkB.getD (bo + L) 0).toNat ∨ (blkA.getD (ao + L) 0).toNat = 0) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.tobj_strcmp.params [.ptr ab ao, .ptr bb bo], m, false⟩
      Gen.tobj_strcmp.body
      (.ret (some (.int ⟨32, true⟩ (w32 (if (blkA.getD (ao + L) 0).toNat ≠ (blkB.getD (bo + L) 0).toNat
        then ((blkA.getD (ao + L) 0).toNat : Int) - (blkB.getD (bo + L) 0).toNat else 0))))) s' := by
  set fa := fun i => (blkA.getD (ao + i) 0).toNat with hfa
  set fb := fun i => (blkB.getD (bo + i) 0).toNat with hfb
  have hfa256 : ∀ i, fa i < 256 := fun i => (blkA.getD (ao + i) 0).toNat_lt
  have hfb256 : ∀ i, fb i < 256 := fun i => (blkB.getD (bo + i) 0).toNat_lt
  let s0 : State := ⟨frameLocals Gen.tobj_strcmp.params [.ptr ab ao, .ptr bb bo], m, false⟩
  have l0 : s0.locals 0 = some (.ptr ab ao) := by
    simp [s0, frameLocals, Gen.tobj_strcmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.ptr bb bo) := by
    simp [s0, frameLocals, Gen.tobj_strcmp, List.idxOf?, List.findIdx?, List.findIdx?.go]
  -- one iteration: load both bytes
  have hrd : ∀ (t : State) (i : Nat), t.mem = m → t.locals 0 = some (.ptr ab ao) → t.locals 1 = some (.ptr bb bo) →
      t.locals 2 = some (.int ⟨64, false⟩ i) → i ≤ L →
      ExS Gen.prog t (.seq (.set 3 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.index (.var 0) (.var 2) 1))))
        (.set 4 (.cast ⟨8, false⟩ (.load (.int ⟨8, true⟩) (.index (.var 1) (.var 2) 1))))) .normal
        { t with locals := (t.locals.upd 3 (.int ⟨8, false⟩ (fa i))).upd 4 (.int ⟨8, false⟩ (fb i)) } := by
    intro t i htm t0 t1 t2 hi
    have hA := idx_byte_u64 t ab ao blkA i _ _ (EvE.var t0) (by rw [htm]; exact hma) (by omega) (EvE.var t2)
    have hLA := load_i8_at t.mem ab (ao + i) blkA (by rw [htm]; exact hma) (by omega)
    have eA : (blkA[ao + i]'(by omega)).toNat = fa i := by
      simp only [hfa, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show ao + i < blkA.length by omega)]; rfl
    rw [eA] at hLA
    let t3 : State := { t with locals := t.locals.upd 3 (.int ⟨8, false⟩ (fa i)) }
    have t3_1 : t3.locals 1 = some (.ptr bb bo) := by simpa [t3, Locals.upd] using t1
    have t3_2 : t3.locals 2 = some (.int ⟨64, false⟩ i) := by simpa [t3, Locals.upd] using t2
    have hB := idx_byte_u64 t3 bb bo blkB i _ _ (EvE.var t3_1) (by show t.mem bb = _; rw [htm]; exact hmb) (by omega) (EvE.var t3_2)
    have hLB := load_i8_at t3.mem bb (bo + i) blkB (by show t.mem bb = _; rw [htm]; exact hmb) (by omega)
    have eB : (blkB[bo + i]'(by omega)).toNat = fb i := by
      simp only [hfb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show bo + i < blkB.length by omega)]; rfl
    rw [eB] at hLB
    exact ExS.seq (ExS.set (EvE.cast (EvE.load hA hLA) (cast_u8_i8 _ (hfa256 i))))
      (ExS.set (EvE.cast (EvE.load hB hLB) (cast_u8_i8 _ (hfb256 i))))
  have hloop : ∀ k (t : State), t.mem = m → t.locals 0 = some (.ptr ab ao) → t.locals 1 = some (.ptr bb bo) →
      k ≤ L → t.locals 2 = some (.int ⟨64, false⟩ (L - k)) → t.ro = false →
      ∃ t', ExS Gen.prog t (.loop scmpBody scmpStep)
        (.ret (some (.int ⟨32, true⟩ (w32 (if fa L ≠ fb L then (fa L : Int) - fb L else 0))))) t' := by
    intro k
    induction k with
    | zero =>
      intro t htm t0 t1 _ t2 _
      rw [Nat.sub_zero] at t2
      have hr := hrd t L htm t0 t1 t2 le_rfl
      let tt : State := { t with locals := (t.locals.upd 3 (.int ⟨8, false⟩ (fa L))).upd 4 (.int ⟨8, false⟩ (fb L)) }
      have v3 : tt.locals 3 = some (.int ⟨8, false⟩ (fa L)) := by simp [tt, Locals.upd]
      have v4 : tt.locals 4 = some (.int ⟨8, false⟩ (fb L)) := by simp [tt, Locals.upd]
      have hA := EvE.cast (p := Gen.prog) (EvE.var v3) (cast_i32_of_u8 _ (hfa256 L))
      have hB := EvE.cast (p := Gen.prog) (EvE.var v4) (cast_i32_of_u8 _ (hfb256 L))
      have hne := EvE.bin (p := Gen.prog) hA hB (i32_ne_val (fa L) (fb L) (by have := hfa256 L; omega) (by have := hfb256 L; omega))
      by_cases hd : fa L ≠ fb L
      · rw [show decide (fa L ≠ fb L) = true from by simpa using hd] at hne
        have hA' : EvE Gen.prog tt (.cast ⟨32, true⟩ (.var 3)) (.int ⟨32, true⟩ (w32 (fa L : Int))) := by
          rw [w32_nat_eq _ (by have := hfa256 L; omega)]; exact hA
        have hB' : EvE Gen.prog tt (.cast ⟨32, true⟩ (.var 4)) (.int ⟨32, true⟩ (w32 (fb L : Int))) := by
          rw [w32_nat_eq _ (by have := hfb256 L; omega)]; exact hB
        have hsub := EvE.bin (p := Gen.prog) hA' hB'
          (i32_binop_w .sub (fa L) (fb L) ((fa L : Int) - fb L) ⟨by omega, by have := hfa256 L; omega⟩
            ⟨by omega, by have := hfb256 L; omega⟩ ⟨by have := hfb256 L; omega, by have := hfa256 L; omega⟩
            (Or.inr ⟨rfl, rfl⟩))
        refine ⟨tt, ExS.loop_ret ?_⟩
        rw [if_pos hd]
        unfold scmpBody
        exact ExS.ite (EvE.const _) (bc := true) (by simp [truthy])
          (ExS.seq hr (ExS.seq_ret (ExS.ite hne (bc := true) (truthy_boolVal true) (ExS.ret hsub))))
      · rw [show decide (fa L ≠ fb L) = false from by simpa using hd] at hne
        have h0 : fa L = 0 := hstop.elim (fun h => absurd h hd) id
        have hnot : EvE Gen.prog tt (.un .lnot ⟨32, true⟩ (.var 3)) (boolVal true) :=
          EvE.un (EvE.var v3) (by simp [evalUn, truthy, boolVal, h0])
        refine ⟨tt, ExS.loop_ret ?_⟩
        rw [if_neg hd]
        unfold scmpBody
        exact ExS.ite (EvE.const _) (bc := true) (by simp [truthy])
          (ExS.seq hr (ExS.seq (ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip)
            (ExS.ite hnot (bc := true) (truthy_boolVal true) (ExS.ret (const_w32 tt 0 (by norm_num))))))
    | succ k ih =>
      intro t htm t0 t1 hk t2 hro
      set i := L - (k + 1) with hi
      have hiL : i < L := by omega
      obtain ⟨heqi, hnzi⟩ := heq i hiL
      have hr := hrd t i htm t0 t1 t2 (by omega)
      let tt : State := { t with locals := (t.locals.upd 3 (.int ⟨8, false⟩ (fa i))).upd 4 (.int ⟨8, false⟩ (fb i)) }
      have v3 : tt.locals 3 = some (.int ⟨8, false⟩ (fa i)) := by simp [tt, Locals.upd]
      have v4 : tt.locals 4 = some (.int ⟨8, false⟩ (fb i)) := by simp [tt, Locals.upd]
      have hne := EvE.bin (p := Gen.prog) (EvE.cast (EvE.var v3) (cast_i32_of_u8 _ (hfa256 i)))
        (EvE.cast (EvE.var v4) (cast_i32_of_u8 _ (hfb256 i)))
        (i32_ne_val (fa i) (fb i) (by have := hfa256 i; omega) (by have := hfb256 i; omega))
      rw [show decide (fa i ≠ fb i) = false from decide_eq_false (fun h => h heqi)] at hne
      have hnot : EvE Gen.prog tt (.un .lnot ⟨32, true⟩ (.var 3)) (boolVal false) :=
        EvE.un (EvE.var v3) (by have : fa i ≠ 0 := hnzi; simp [evalUn, truthy, boolVal, this])
      have hb : ExS Gen.prog t scmpBody .normal tt := by
        unfold scmpBody
        exact ExS.ite (EvE.const _) (bc := true) (by simp [truthy])
          (ExS.seq hr (ExS.seq (ExS.ite hne (bc := false) (truthy_boolVal false) ExS.skip)
            (ExS.ite hnot (bc := false) (truthy_boolVal false) ExS.skip)))
      have t2' : tt.locals 2 = some (.int ⟨64, false⟩ i) := by simpa [tt, Locals.upd] using t2
      let t1' : State := { tt with locals := tt.locals.upd 2 (.int ⟨64, false⟩ (i + 1)) }
      have hst : ExS Gen.prog tt scmpStep .normal t1' := by
        unfold scmpStep; exact ExS.set (u64_inc_eval tt 2 i (by omega) t2')
      obtain ⟨t', h'⟩ := ih t1' htm (by simpa [t1', tt, Locals.upd] using t0) (by simpa [t1', tt, Locals.upd] using t1)
        (by omega) (by simp [t1', Locals.upd]; omega) hro
      exact ⟨t', ExS.loop_next hb (Or.inl rfl) hst h'⟩
  have hbody : Gen.tobj_strcmp.body = .seq (.set 2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (.loop scmpBody scmpStep) := rfl
  rw [hbody]
  let s1 : State := { s0 with locals := s0.locals.upd 2 (.int ⟨64, false⟩ 0) }
  obtain ⟨t', h⟩ := hloop L s1 rfl (by simpa [s1, Locals.upd] using l0) (by simpa [s1, Locals.upd] using l1)
    le_rfl (by simp [s1, Locals.upd]) rfl
  exact ⟨t', ExS.seq (ExS.set (EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega)))) h⟩

end Obj.C.Proofs
