import Obj.C.Proofs.ObjAccessors
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `ff_reset_elem_{f,d}`

Nine zero stores into one builder block (one `bool`, one `int`, seven
`size_t` counters).  Pure model `ffReset{F,D}`: the block after the splices. -/

theorem Mem.upd_upd_same (m : Mem) (b : Nat) (x y : Block) :
    (m.upd b x).upd b y = m.upd b y := by
  funext b'; by_cases h : b' = b <;> simp [Mem.upd, h]

theorem zeroStore_exs (s : State) (t : IntTy) (k : Nat) (hk : t.bytes = k)
    (ae ve : Expr) (vb off : Nat) (blk : Block)
    (ha : EvE Gen.prog s ae (.ptr vb off)) (he : EvE Gen.prog s ve (.int t 0))
    (hm : s.mem vb = some blk) (ho : off + k ≤ blk.length) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s (.store (.int t) ae ve) .normal s' ∧
      s'.mem = s.mem.upd vb (splice blk off (encodeLE k 0)) ∧
      s'.locals = s.locals ∧ s'.ro = s.ro := by
  obtain ⟨s', h, hmem, hro', hloc⟩ :=
    store_intK_exs s t k hk ae ve vb off blk 0 ha he hm ho hro
  exact ⟨s', h, by simpa [splice] using hmem, hloc, hro'⟩

def ffResetF (blk : Block) : Block := splice (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)) 1136 (encodeLE 8 0)

theorem ff_reset_elem_f_refines (m : Mem) (vb : Nat) (blk : Block)
    (hm : m vb = some blk) (hlen : 1144 ≤ blk.length) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0], m, false⟩
      Gen.ff_reset_elem_f.body .normal s' ∧
      s'.mem = m.upd vb (ffResetF blk) ∧
      s'.locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) ∧ s'.ro = false ∧
      (∀ b, b ≠ vb → s'.mem b = m b) := by
  let s0 : State := ⟨frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.ff_reset_elem_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hm0 : s0.mem = m := rfl
  have rz0 : s0.ro = false := rfl
  have lc0 : s0.locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := rfl
  have hb1 : (blk).length = blk.length := rfl
  have hf1 : EvE Gen.prog s0 (.field (.var 0) 885) (.ptr vb 885) :=
    EvE.field (EvE.var l0) (by simpa using ptrAddN_ok_at s0 vb 0 (blk) 885 (by rw [hm0]; exact hm) (by rw [hb1]; omega))
  have hv1 : EvE Gen.prog s0 (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))) (.int ⟨8, false⟩ 0) :=
    EvE.cond (EvE.const _) (bc := false) (by rfl) (EvE.const _)
  obtain ⟨s1, hst1, hmem1, hloc1, hro1⟩ :=
    zeroStore_exs s0 ⟨8, false⟩ 1 (by rfl) (.field (.var 0) 885) (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))) vb 885 (blk) hf1 hv1
      (by rw [hm0]; exact hm) (by rw [hb1]; omega) rz0
  have hm1 : (s1).mem = m.upd vb (splice (blk) 885 (encodeLE 1 0)) := by
    rw [hmem1, hm0]
  have rz1 : (s1).ro = false := by
    exact (hro1).trans rz0
  have lc1 : (s1).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc1).trans lc0
  have hb2 : (splice (blk) 885 (encodeLE 1 0)).length = blk.length := by
    rw [splice_length (blk) 885 (encodeLE 1 0)
      (by rw [encodeLE_length, hb1]; omega), hb1]
  have ls2 : (s1).locals 0 = some (.ptr vb 0) := by
    rw [hloc1]; exact l0
  have hf2 : EvE Gen.prog s1 (.field (.var 0) 888) (.ptr vb 888) :=
    EvE.field (EvE.var ls2) (by simpa using ptrAddN_ok_at s1 vb 0 (splice (blk) 885 (encodeLE 1 0)) 888 (by rw [hm1]; simp [Mem.upd]) (by rw [hb2]; omega))
  have hv2 : EvE Gen.prog s1 (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) :=
    EvE.const _
  obtain ⟨s2, hst2, hmem2, hloc2, hro2⟩ :=
    zeroStore_exs s1 ⟨32, true⟩ 4 (by rfl) (.field (.var 0) 888) (.const (.int ⟨32, true⟩ 0)) vb 888 (splice (blk) 885 (encodeLE 1 0)) hf2 hv2
      (by rw [hm1]; simp [Mem.upd]) (by rw [hb2]; omega) rz1
  have hm2 : (s2).mem = m.upd vb (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) := by
    rw [hmem2, hm1]
    exact Mem.upd_upd_same m vb _ _
  have rz2 : (s2).ro = false := by
    exact (hro2).trans rz1
  have lc2 : (s2).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc2).trans lc1
  have hb3 : (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)).length = blk.length := by
    rw [splice_length (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)
      (by rw [encodeLE_length, hb2]; omega), hb2]
  have ls3 : (s2).locals 0 = some (.ptr vb 0) := by
    rw [hloc2]; exact ls2
  have hf3 : EvE Gen.prog s2 (.field (.field (.var 0) 936) 8) (.ptr vb 944) := by
    have h1 : EvE Gen.prog s2 (.field (.var 0) 936) (.ptr vb 936) :=
      EvE.field (EvE.var ls3) (by simpa using ptrAddN_ok_at s2 vb 0 (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 936 (by rw [hm2]; simp [Mem.upd]) (by rw [hb3]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s2 vb 936 (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 8 (by rw [hm2]; simp [Mem.upd]) (by rw [hb3]; omega))
  have hv3 : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s3, hst3, hmem3, hloc3, hro3⟩ :=
    zeroStore_exs s2 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 936) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 944 (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) hf3 hv3
      (by rw [hm2]; simp [Mem.upd]) (by rw [hb3]; omega) rz2
  have hm3 : (s3).mem = m.upd vb (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) := by
    rw [hmem3, hm2]
    exact Mem.upd_upd_same m vb _ _
  have rz3 : (s3).ro = false := by
    exact (hro3).trans rz2
  have lc3 : (s3).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc3).trans lc2
  have hb4 : (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)
      (by rw [encodeLE_length, hb3]; omega), hb3]
  have ls4 : (s3).locals 0 = some (.ptr vb 0) := by
    rw [hloc3]; exact ls3
  have hf4 : EvE Gen.prog s3 (.field (.field (.var 0) 968) 8) (.ptr vb 976) := by
    have h1 : EvE Gen.prog s3 (.field (.var 0) 968) (.ptr vb 968) :=
      EvE.field (EvE.var ls4) (by simpa using ptrAddN_ok_at s3 vb 0 (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 968 (by rw [hm3]; simp [Mem.upd]) (by rw [hb4]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s3 vb 968 (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 8 (by rw [hm3]; simp [Mem.upd]) (by rw [hb4]; omega))
  have hv4 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s4, hst4, hmem4, hloc4, hro4⟩ :=
    zeroStore_exs s3 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 968) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 976 (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) hf4 hv4
      (by rw [hm3]; simp [Mem.upd]) (by rw [hb4]; omega) rz3
  have hm4 : (s4).mem = m.upd vb (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) := by
    rw [hmem4, hm3]
    exact Mem.upd_upd_same m vb _ _
  have rz4 : (s4).ro = false := by
    exact (hro4).trans rz3
  have lc4 : (s4).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc4).trans lc3
  have hb5 : (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)
      (by rw [encodeLE_length, hb4]; omega), hb4]
  have ls5 : (s4).locals 0 = some (.ptr vb 0) := by
    rw [hloc4]; exact ls4
  have hf5 : EvE Gen.prog s4 (.field (.field (.var 0) 1000) 8) (.ptr vb 1008) := by
    have h1 : EvE Gen.prog s4 (.field (.var 0) 1000) (.ptr vb 1000) :=
      EvE.field (EvE.var ls5) (by simpa using ptrAddN_ok_at s4 vb 0 (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1000 (by rw [hm4]; simp [Mem.upd]) (by rw [hb5]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s4 vb 1000 (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 8 (by rw [hm4]; simp [Mem.upd]) (by rw [hb5]; omega))
  have hv5 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s5, hst5, hmem5, hloc5, hro5⟩ :=
    zeroStore_exs s4 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1000) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1008 (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) hf5 hv5
      (by rw [hm4]; simp [Mem.upd]) (by rw [hb5]; omega) rz4
  have hm5 : (s5).mem = m.upd vb (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) := by
    rw [hmem5, hm4]
    exact Mem.upd_upd_same m vb _ _
  have rz5 : (s5).ro = false := by
    exact (hro5).trans rz4
  have lc5 : (s5).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc5).trans lc4
  have hb6 : (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)
      (by rw [encodeLE_length, hb5]; omega), hb5]
  have ls6 : (s5).locals 0 = some (.ptr vb 0) := by
    rw [hloc5]; exact ls5
  have hf6 : EvE Gen.prog s5 (.field (.field (.var 0) 1032) 8) (.ptr vb 1040) := by
    have h1 : EvE Gen.prog s5 (.field (.var 0) 1032) (.ptr vb 1032) :=
      EvE.field (EvE.var ls6) (by simpa using ptrAddN_ok_at s5 vb 0 (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1032 (by rw [hm5]; simp [Mem.upd]) (by rw [hb6]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s5 vb 1032 (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 8 (by rw [hm5]; simp [Mem.upd]) (by rw [hb6]; omega))
  have hv6 : EvE Gen.prog s5 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s6, hst6, hmem6, hloc6, hro6⟩ :=
    zeroStore_exs s5 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1032) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1040 (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) hf6 hv6
      (by rw [hm5]; simp [Mem.upd]) (by rw [hb6]; omega) rz5
  have hm6 : (s6).mem = m.upd vb (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) := by
    rw [hmem6, hm5]
    exact Mem.upd_upd_same m vb _ _
  have rz6 : (s6).ro = false := by
    exact (hro6).trans rz5
  have lc6 : (s6).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc6).trans lc5
  have hb7 : (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)
      (by rw [encodeLE_length, hb6]; omega), hb6]
  have ls7 : (s6).locals 0 = some (.ptr vb 0) := by
    rw [hloc6]; exact ls6
  have hf7 : EvE Gen.prog s6 (.field (.field (.var 0) 1064) 8) (.ptr vb 1072) := by
    have h1 : EvE Gen.prog s6 (.field (.var 0) 1064) (.ptr vb 1064) :=
      EvE.field (EvE.var ls7) (by simpa using ptrAddN_ok_at s6 vb 0 (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1064 (by rw [hm6]; simp [Mem.upd]) (by rw [hb7]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s6 vb 1064 (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 8 (by rw [hm6]; simp [Mem.upd]) (by rw [hb7]; omega))
  have hv7 : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s7, hst7, hmem7, hloc7, hro7⟩ :=
    zeroStore_exs s6 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1064) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1072 (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) hf7 hv7
      (by rw [hm6]; simp [Mem.upd]) (by rw [hb7]; omega) rz6
  have hm7 : (s7).mem = m.upd vb (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) := by
    rw [hmem7, hm6]
    exact Mem.upd_upd_same m vb _ _
  have rz7 : (s7).ro = false := by
    exact (hro7).trans rz6
  have lc7 : (s7).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc7).trans lc6
  have hb8 : (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)
      (by rw [encodeLE_length, hb7]; omega), hb7]
  have ls8 : (s7).locals 0 = some (.ptr vb 0) := by
    rw [hloc7]; exact ls7
  have hf8 : EvE Gen.prog s7 (.field (.field (.var 0) 1096) 8) (.ptr vb 1104) := by
    have h1 : EvE Gen.prog s7 (.field (.var 0) 1096) (.ptr vb 1096) :=
      EvE.field (EvE.var ls8) (by simpa using ptrAddN_ok_at s7 vb 0 (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1096 (by rw [hm7]; simp [Mem.upd]) (by rw [hb8]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s7 vb 1096 (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 8 (by rw [hm7]; simp [Mem.upd]) (by rw [hb8]; omega))
  have hv8 : EvE Gen.prog s7 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s8, hst8, hmem8, hloc8, hro8⟩ :=
    zeroStore_exs s7 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1096) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1104 (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) hf8 hv8
      (by rw [hm7]; simp [Mem.upd]) (by rw [hb8]; omega) rz7
  have hm8 : (s8).mem = m.upd vb (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)) := by
    rw [hmem8, hm7]
    exact Mem.upd_upd_same m vb _ _
  have rz8 : (s8).ro = false := by
    exact (hro8).trans rz7
  have lc8 : (s8).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc8).trans lc7
  have hb9 : (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)
      (by rw [encodeLE_length, hb8]; omega), hb8]
  have ls9 : (s8).locals 0 = some (.ptr vb 0) := by
    rw [hloc8]; exact ls8
  have hf9 : EvE Gen.prog s8 (.field (.field (.var 0) 1128) 8) (.ptr vb 1136) := by
    have h1 : EvE Gen.prog s8 (.field (.var 0) 1128) (.ptr vb 1128) :=
      EvE.field (EvE.var ls9) (by simpa using ptrAddN_ok_at s8 vb 0 (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)) 1128 (by rw [hm8]; simp [Mem.upd]) (by rw [hb9]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s8 vb 1128 (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)) 8 (by rw [hm8]; simp [Mem.upd]) (by rw [hb9]; omega))
  have hv9 : EvE Gen.prog s8 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s9, hst9, hmem9, hloc9, hro9⟩ :=
    zeroStore_exs s8 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1128) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1136 (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)) hf9 hv9
      (by rw [hm8]; simp [Mem.upd]) (by rw [hb9]; omega) rz8
  have hm9 : (s9).mem = m.upd vb (splice (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 944 (encodeLE 8 0)) 976 (encodeLE 8 0)) 1008 (encodeLE 8 0)) 1040 (encodeLE 8 0)) 1072 (encodeLE 8 0)) 1104 (encodeLE 8 0)) 1136 (encodeLE 8 0)) := by
    rw [hmem9, hm8]
    exact Mem.upd_upd_same m vb _ _
  have rz9 : (s9).ro = false := by
    exact (hro9).trans rz8
  have lc9 : (s9).locals = (frameLocals Gen.ff_reset_elem_f.params [.ptr vb 0]) := by
    exact (hloc9).trans lc8
  refine ⟨s9, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hst1 (ExS.seq hst2 (ExS.seq hst3 (ExS.seq hst4 (ExS.seq hst5 (ExS.seq hst6 (ExS.seq hst7 (ExS.seq hst8 (hst9))))))))
  · rw [hm9]
    simp [ffResetF]
  · exact lc9
  · exact rz9
  · intro b hb
    rw [hm9]
    simp [Mem.upd, hb]

def ffResetD (blk : Block) : Block := splice (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)) 1160 (encodeLE 8 0)

theorem ff_reset_elem_d_refines (m : Mem) (vb : Nat) (blk : Block)
    (hm : m vb = some blk) (hlen : 1168 ≤ blk.length) :
    ∃ s', ExS Gen.prog ⟨frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0], m, false⟩
      Gen.ff_reset_elem_d.body .normal s' ∧
      s'.mem = m.upd vb (ffResetD blk) ∧
      s'.locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) ∧ s'.ro = false ∧
      (∀ b, b ≠ vb → s'.mem b = m b) := by
  let s0 : State := ⟨frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0], m, false⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.ff_reset_elem_d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hm0 : s0.mem = m := rfl
  have rz0 : s0.ro = false := rfl
  have lc0 : s0.locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := rfl
  have hb1 : (blk).length = blk.length := rfl
  have hf1 : EvE Gen.prog s0 (.field (.var 0) 885) (.ptr vb 885) :=
    EvE.field (EvE.var l0) (by simpa using ptrAddN_ok_at s0 vb 0 (blk) 885 (by rw [hm0]; exact hm) (by rw [hb1]; omega))
  have hv1 : EvE Gen.prog s0 (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))) (.int ⟨8, false⟩ 0) :=
    EvE.cond (EvE.const _) (bc := false) (by rfl) (EvE.const _)
  obtain ⟨s1, hst1, hmem1, hloc1, hro1⟩ :=
    zeroStore_exs s0 ⟨8, false⟩ 1 (by rfl) (.field (.var 0) 885) (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1)) (.const (.int ⟨8, false⟩ 0))) vb 885 (blk) hf1 hv1
      (by rw [hm0]; exact hm) (by rw [hb1]; omega) rz0
  have hm1 : (s1).mem = m.upd vb (splice (blk) 885 (encodeLE 1 0)) := by
    rw [hmem1, hm0]
  have rz1 : (s1).ro = false := by
    exact (hro1).trans rz0
  have lc1 : (s1).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc1).trans lc0
  have hb2 : (splice (blk) 885 (encodeLE 1 0)).length = blk.length := by
    rw [splice_length (blk) 885 (encodeLE 1 0)
      (by rw [encodeLE_length, hb1]; omega), hb1]
  have ls2 : (s1).locals 0 = some (.ptr vb 0) := by
    rw [hloc1]; exact l0
  have hf2 : EvE Gen.prog s1 (.field (.var 0) 888) (.ptr vb 888) :=
    EvE.field (EvE.var ls2) (by simpa using ptrAddN_ok_at s1 vb 0 (splice (blk) 885 (encodeLE 1 0)) 888 (by rw [hm1]; simp [Mem.upd]) (by rw [hb2]; omega))
  have hv2 : EvE Gen.prog s1 (.const (.int ⟨32, true⟩ 0)) (.int ⟨32, true⟩ 0) :=
    EvE.const _
  obtain ⟨s2, hst2, hmem2, hloc2, hro2⟩ :=
    zeroStore_exs s1 ⟨32, true⟩ 4 (by rfl) (.field (.var 0) 888) (.const (.int ⟨32, true⟩ 0)) vb 888 (splice (blk) 885 (encodeLE 1 0)) hf2 hv2
      (by rw [hm1]; simp [Mem.upd]) (by rw [hb2]; omega) rz1
  have hm2 : (s2).mem = m.upd vb (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) := by
    rw [hmem2, hm1]
    exact Mem.upd_upd_same m vb _ _
  have rz2 : (s2).ro = false := by
    exact (hro2).trans rz1
  have lc2 : (s2).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc2).trans lc1
  have hb3 : (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)).length = blk.length := by
    rw [splice_length (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)
      (by rw [encodeLE_length, hb2]; omega), hb2]
  have ls3 : (s2).locals 0 = some (.ptr vb 0) := by
    rw [hloc2]; exact ls2
  have hf3 : EvE Gen.prog s2 (.field (.field (.var 0) 960) 8) (.ptr vb 968) := by
    have h1 : EvE Gen.prog s2 (.field (.var 0) 960) (.ptr vb 960) :=
      EvE.field (EvE.var ls3) (by simpa using ptrAddN_ok_at s2 vb 0 (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 960 (by rw [hm2]; simp [Mem.upd]) (by rw [hb3]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s2 vb 960 (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 8 (by rw [hm2]; simp [Mem.upd]) (by rw [hb3]; omega))
  have hv3 : EvE Gen.prog s2 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s3, hst3, hmem3, hloc3, hro3⟩ :=
    zeroStore_exs s2 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 960) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 968 (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) hf3 hv3
      (by rw [hm2]; simp [Mem.upd]) (by rw [hb3]; omega) rz2
  have hm3 : (s3).mem = m.upd vb (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) := by
    rw [hmem3, hm2]
    exact Mem.upd_upd_same m vb _ _
  have rz3 : (s3).ro = false := by
    exact (hro3).trans rz2
  have lc3 : (s3).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc3).trans lc2
  have hb4 : (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)
      (by rw [encodeLE_length, hb3]; omega), hb3]
  have ls4 : (s3).locals 0 = some (.ptr vb 0) := by
    rw [hloc3]; exact ls3
  have hf4 : EvE Gen.prog s3 (.field (.field (.var 0) 992) 8) (.ptr vb 1000) := by
    have h1 : EvE Gen.prog s3 (.field (.var 0) 992) (.ptr vb 992) :=
      EvE.field (EvE.var ls4) (by simpa using ptrAddN_ok_at s3 vb 0 (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 992 (by rw [hm3]; simp [Mem.upd]) (by rw [hb4]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s3 vb 992 (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 8 (by rw [hm3]; simp [Mem.upd]) (by rw [hb4]; omega))
  have hv4 : EvE Gen.prog s3 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s4, hst4, hmem4, hloc4, hro4⟩ :=
    zeroStore_exs s3 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 992) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1000 (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) hf4 hv4
      (by rw [hm3]; simp [Mem.upd]) (by rw [hb4]; omega) rz3
  have hm4 : (s4).mem = m.upd vb (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) := by
    rw [hmem4, hm3]
    exact Mem.upd_upd_same m vb _ _
  have rz4 : (s4).ro = false := by
    exact (hro4).trans rz3
  have lc4 : (s4).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc4).trans lc3
  have hb5 : (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)
      (by rw [encodeLE_length, hb4]; omega), hb4]
  have ls5 : (s4).locals 0 = some (.ptr vb 0) := by
    rw [hloc4]; exact ls4
  have hf5 : EvE Gen.prog s4 (.field (.field (.var 0) 1024) 8) (.ptr vb 1032) := by
    have h1 : EvE Gen.prog s4 (.field (.var 0) 1024) (.ptr vb 1024) :=
      EvE.field (EvE.var ls5) (by simpa using ptrAddN_ok_at s4 vb 0 (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1024 (by rw [hm4]; simp [Mem.upd]) (by rw [hb5]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s4 vb 1024 (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 8 (by rw [hm4]; simp [Mem.upd]) (by rw [hb5]; omega))
  have hv5 : EvE Gen.prog s4 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s5, hst5, hmem5, hloc5, hro5⟩ :=
    zeroStore_exs s4 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1024) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1032 (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) hf5 hv5
      (by rw [hm4]; simp [Mem.upd]) (by rw [hb5]; omega) rz4
  have hm5 : (s5).mem = m.upd vb (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) := by
    rw [hmem5, hm4]
    exact Mem.upd_upd_same m vb _ _
  have rz5 : (s5).ro = false := by
    exact (hro5).trans rz4
  have lc5 : (s5).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc5).trans lc4
  have hb6 : (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)
      (by rw [encodeLE_length, hb5]; omega), hb5]
  have ls6 : (s5).locals 0 = some (.ptr vb 0) := by
    rw [hloc5]; exact ls5
  have hf6 : EvE Gen.prog s5 (.field (.field (.var 0) 1056) 8) (.ptr vb 1064) := by
    have h1 : EvE Gen.prog s5 (.field (.var 0) 1056) (.ptr vb 1056) :=
      EvE.field (EvE.var ls6) (by simpa using ptrAddN_ok_at s5 vb 0 (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1056 (by rw [hm5]; simp [Mem.upd]) (by rw [hb6]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s5 vb 1056 (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 8 (by rw [hm5]; simp [Mem.upd]) (by rw [hb6]; omega))
  have hv6 : EvE Gen.prog s5 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s6, hst6, hmem6, hloc6, hro6⟩ :=
    zeroStore_exs s5 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1056) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1064 (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) hf6 hv6
      (by rw [hm5]; simp [Mem.upd]) (by rw [hb6]; omega) rz5
  have hm6 : (s6).mem = m.upd vb (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) := by
    rw [hmem6, hm5]
    exact Mem.upd_upd_same m vb _ _
  have rz6 : (s6).ro = false := by
    exact (hro6).trans rz5
  have lc6 : (s6).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc6).trans lc5
  have hb7 : (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)
      (by rw [encodeLE_length, hb6]; omega), hb6]
  have ls7 : (s6).locals 0 = some (.ptr vb 0) := by
    rw [hloc6]; exact ls6
  have hf7 : EvE Gen.prog s6 (.field (.field (.var 0) 1088) 8) (.ptr vb 1096) := by
    have h1 : EvE Gen.prog s6 (.field (.var 0) 1088) (.ptr vb 1088) :=
      EvE.field (EvE.var ls7) (by simpa using ptrAddN_ok_at s6 vb 0 (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1088 (by rw [hm6]; simp [Mem.upd]) (by rw [hb7]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s6 vb 1088 (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 8 (by rw [hm6]; simp [Mem.upd]) (by rw [hb7]; omega))
  have hv7 : EvE Gen.prog s6 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s7, hst7, hmem7, hloc7, hro7⟩ :=
    zeroStore_exs s6 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1088) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1096 (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) hf7 hv7
      (by rw [hm6]; simp [Mem.upd]) (by rw [hb7]; omega) rz6
  have hm7 : (s7).mem = m.upd vb (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) := by
    rw [hmem7, hm6]
    exact Mem.upd_upd_same m vb _ _
  have rz7 : (s7).ro = false := by
    exact (hro7).trans rz6
  have lc7 : (s7).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc7).trans lc6
  have hb8 : (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)
      (by rw [encodeLE_length, hb7]; omega), hb7]
  have ls8 : (s7).locals 0 = some (.ptr vb 0) := by
    rw [hloc7]; exact ls7
  have hf8 : EvE Gen.prog s7 (.field (.field (.var 0) 1120) 8) (.ptr vb 1128) := by
    have h1 : EvE Gen.prog s7 (.field (.var 0) 1120) (.ptr vb 1120) :=
      EvE.field (EvE.var ls8) (by simpa using ptrAddN_ok_at s7 vb 0 (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1120 (by rw [hm7]; simp [Mem.upd]) (by rw [hb8]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s7 vb 1120 (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 8 (by rw [hm7]; simp [Mem.upd]) (by rw [hb8]; omega))
  have hv8 : EvE Gen.prog s7 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s8, hst8, hmem8, hloc8, hro8⟩ :=
    zeroStore_exs s7 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1120) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1128 (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) hf8 hv8
      (by rw [hm7]; simp [Mem.upd]) (by rw [hb8]; omega) rz7
  have hm8 : (s8).mem = m.upd vb (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)) := by
    rw [hmem8, hm7]
    exact Mem.upd_upd_same m vb _ _
  have rz8 : (s8).ro = false := by
    exact (hro8).trans rz7
  have lc8 : (s8).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc8).trans lc7
  have hb9 : (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)).length = blk.length := by
    rw [splice_length (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)
      (by rw [encodeLE_length, hb8]; omega), hb8]
  have ls9 : (s8).locals 0 = some (.ptr vb 0) := by
    rw [hloc8]; exact ls8
  have hf9 : EvE Gen.prog s8 (.field (.field (.var 0) 1152) 8) (.ptr vb 1160) := by
    have h1 : EvE Gen.prog s8 (.field (.var 0) 1152) (.ptr vb 1152) :=
      EvE.field (EvE.var ls9) (by simpa using ptrAddN_ok_at s8 vb 0 (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)) 1152 (by rw [hm8]; simp [Mem.upd]) (by rw [hb9]; omega))
    exact EvE.field h1 (by simpa using ptrAddN_ok_at s8 vb 1152 (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)) 8 (by rw [hm8]; simp [Mem.upd]) (by rw [hb9]; omega))
  have hv9 : EvE Gen.prog s8 (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int ⟨64, false⟩ 0) :=
    EvE.cast (EvE.const _) (cast_u64_i32_const 0 (by omega))
  obtain ⟨s9, hst9, hmem9, hloc9, hro9⟩ :=
    zeroStore_exs s8 ⟨64, false⟩ 8 (by rfl) (.field (.field (.var 0) 1152) 8) (.cast ⟨64, false⟩ (.const (.int ⟨32, true⟩ 0))) vb 1160 (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)) hf9 hv9
      (by rw [hm8]; simp [Mem.upd]) (by rw [hb9]; omega) rz8
  have hm9 : (s9).mem = m.upd vb (splice (splice (splice (splice (splice (splice (splice (splice (splice (blk) 885 (encodeLE 1 0)) 888 (encodeLE 4 0)) 968 (encodeLE 8 0)) 1000 (encodeLE 8 0)) 1032 (encodeLE 8 0)) 1064 (encodeLE 8 0)) 1096 (encodeLE 8 0)) 1128 (encodeLE 8 0)) 1160 (encodeLE 8 0)) := by
    rw [hmem9, hm8]
    exact Mem.upd_upd_same m vb _ _
  have rz9 : (s9).ro = false := by
    exact (hro9).trans rz8
  have lc9 : (s9).locals = (frameLocals Gen.ff_reset_elem_d.params [.ptr vb 0]) := by
    exact (hloc9).trans lc8
  refine ⟨s9, ?_, ?_, ?_, ?_, ?_⟩
  · exact ExS.seq hst1 (ExS.seq hst2 (ExS.seq hst3 (ExS.seq hst4 (ExS.seq hst5 (ExS.seq hst6 (ExS.seq hst7 (ExS.seq hst8 (hst9))))))))
  · rw [hm9]
    simp [ffResetD]
  · exact lc9
  · exact rz9
  · intro b hb
    rw [hm9]
    simp [Mem.upd, hb]
end Obj.C.Proofs
