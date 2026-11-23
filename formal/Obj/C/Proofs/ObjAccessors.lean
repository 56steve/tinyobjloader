import Obj.C.Proofs.ObjTessProject
import Obj.C.Proofs.ObjTessCoreErr
import Obj.C.Proofs.ObjTessAlign
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Loader accessor helpers

`tobj_arena_block_data`, `tobj_vec_at`, `b_fail_{f,d}` and the six
`cnt_{v,vt,vn}_{f,d}` accessors.  These are the small, loop-free helpers the
loader's bookkeeping uses; all of them are already translated in `Gen.lean`. -/

theorem load_u64_at (m : Mem) (b o : Nat) (blk : Block) (x : Nat)
    (hm : m b = some blk) (hl : o + 8 ≤ blk.length)
    (hx : (blk.drop o).take 8 = encodeLE 8 x) (hlt : x < 18446744073709551616) :
    load m (.int u64) (.ptr b o) = .ok (.int u64 x) := by
  have hrb : readBytes m b o 8 = .ok (encodeLE 8 x) := by
    simp only [readBytes, hm]
    rw [if_pos hl, hx]
  have hsz : Ty.size (.int u64) = 8 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  have h1 : (256 : Nat) ^ 8 = 18446744073709551616 := by decide
  rw [decodeLE_encodeLE, h1, Nat.mod_eq_of_lt hlt]
  rfl

theorem cast_u64_u32_const' (c : Nat) (h : c < 4294967296) :
    evalCast ⟨64, false⟩ (.int ⟨32, false⟩ c) = .ok (.int u64 c) := by
  simp [evalCast, u64, IntTy.modulus]
  omega

theorem ret_false_u8 (s : State) :
    ExS Gen.prog s (.ret (some (.cond (.const (.int ⟨32, true⟩ 0)) (.const (.int ⟨8, false⟩ 1))
      (.const (.int ⟨8, false⟩ 0))))) (.ret (some (.int ⟨8, false⟩ 0))) s :=
  ExS.ret (EvE.cond (EvE.const _) (bc := false) (by simp [truthy]) (EvE.const _))

/-- **`tobj_arena_block_data`**: `(char *)b + TOBJ_ARENA_HDR`, where
    `TOBJ_ARENA_HDR = (sizeof(tobj_arena_block) + 15) & ~15 = 32`. -/
theorem tobj_arena_block_data_refines (m : Mem) (vb : Nat) (blk : Block) (ro : Bool)
    (hm : m vb = some blk) (hl : 32 ≤ blk.length) :
    ExS Gen.prog ⟨frameLocals Gen.tobj_arena_block_data.params [.ptr vb 0], m, ro⟩
      Gen.tobj_arena_block_data.body (.ret (some (.ptr vb 32)))
      ⟨frameLocals Gen.tobj_arena_block_data.params [.ptr vb 0], m, ro⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_arena_block_data.params [.ptr vb 0], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.tobj_arena_block_data, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hv : EvE Gen.prog s0 (.var 0) (.ptr vb 0) := EvE.var l0
  have hc15 : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15))) (.int u64 15) :=
    EvE.cast (EvE.const _) (cast_u64_u32_const' 15 (by omega))
  have hadd : EvE Gen.prog s0 (.bin .add (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 24))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15)))) (.int u64 39) :=
    EvE.bin (EvE.const _) hc15 (u64_add_val 24 15 (by omega))
  have hnot : EvE Gen.prog s0 (.un .bnot ⟨64, false⟩
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15)))) (.int u64 18446744073709551600) :=
    EvE.un hc15 (evalUn_bnot_u64 15 (by omega))
  have hband : EvE Gen.prog s0 (.bin .band (some ⟨64, false⟩)
      (.bin .add (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 24))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15))))
      (.un .bnot ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15)))))
      (.int u64 32) :=
    EvE.bin hadd hnot (evalBin_band_u64 39 18446744073709551600)
  have hidx : EvE Gen.prog s0 (.index (.var 0)
      (.bin .band (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩) (.const (.int ⟨64, false⟩ 24))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15))))
        (.un .bnot ⟨64, false⟩ (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 15))))) 1)
      (.ptr vb 32) :=
    EvE.index hv hband (by
      change ptrAddN s0.mem (.ptr vb 0) 32 = .ok (.ptr vb 32)
      exact ptrAddN_ok_at s0 vb 0 blk 32 (by simpa [s0] using hm) (by simpa using hl))
  change ExS Gen.prog s0 Gen.tobj_arena_block_data.body (.ret (some (.ptr vb 32))) s0
  exact ExS.ret hidx

/-- **`tobj_vec_at`**: `(unsigned char *)v->data + i * v->elem`. -/
theorem tobj_vec_at_refines (m : Mem) (vb db dof elem i : Nat) (vblk dblk : Block) (ro : Bool)
    (hm : m vb = some vblk)
    (hdata : (vblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr db dof)))
    (helem : (vblk.drop 24).take 8 = encodeLE 8 elem)
    (hl : 32 ≤ vblk.length)
    (hdb : db < 4294967295) (hdo : dof < 4294967296)
    (helem_lt : elem < 18446744073709551616)
    (hmul : i * elem < 18446744073709551616)
    (hdblk : m db = some dblk) (hbnd : dof + i * elem ≤ dblk.length) :
    ExS Gen.prog ⟨frameLocals Gen.tobj_vec_at.params [.ptr vb 0, .int u64 i], m, ro⟩
      Gen.tobj_vec_at.body (.ret (some (.ptr db (dof + i * elem))))
      ⟨frameLocals Gen.tobj_vec_at.params [.ptr vb 0, .int u64 i], m, ro⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_vec_at.params [.ptr vb 0, .int u64 i], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, Gen.tobj_vec_at, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u64 i) := by
    simp [s0, frameLocals, Gen.tobj_vec_at, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hv : EvE Gen.prog s0 (.var 0) (.ptr vb 0) := EvE.var l0
  have hf0 : EvE Gen.prog s0 (.field (.var 0) 0) (.ptr vb 0) := fa_at s0 (.var 0) vb 0 vblk hv hm (by omega)
  have hpl : load m .ptr (.ptr vb 0) = .ok (.ptr db dof) :=
    load_ptr_at_drop m vb 0 vblk db dof hm hdb hdo (by omega) hdata
  have hp : EvE Gen.prog s0 (.load .ptr (.field (.var 0) 0)) (.ptr db dof) :=
    EvE.load hf0 hpl
  have hf24 : EvE Gen.prog s0 (.field (.var 0) 24) (.ptr vb 24) := fa_at s0 (.var 0) vb 24 vblk hv hm (by omega)
  have hel : EvE Gen.prog s0 (.load (.int u64) (.field (.var 0) 24)) (.int u64 elem) :=
    EvE.load hf24 (load_u64_at m vb 24 vblk elem hm (by omega) helem helem_lt)
  have hi : EvE Gen.prog s0 (.var 1) (.int u64 i) := EvE.var l1
  have hmulE : EvE Gen.prog s0 (.bin .mul (some ⟨64, false⟩) (.var 1)
      (.load (.int u64) (.field (.var 0) 24))) (.int u64 (i * elem)) :=
    EvE.bin hi hel (u64_mul_val i elem hmul)
  have hidx : EvE Gen.prog s0 (.index (.load .ptr (.field (.var 0) 0))
      (.bin .mul (some ⟨64, false⟩) (.var 1) (.load (.int u64) (.field (.var 0) 24))) 1)
      (.ptr db (dof + i * elem)) :=
    EvE.index hp hmulE (by
      change ptrAddN s0.mem (.ptr db dof) ((i * elem) * 1) = .ok (.ptr db (dof + i * elem))
      simpa using ptrAddN_ok_at s0 db dof dblk (i * elem) (by simpa [s0] using hdblk) hbnd)
  change ExS Gen.prog s0 Gen.tobj_vec_at.body (.ret (some (.ptr db (dof + i * elem)))) s0
  exact ExS.ret hidx

theorem cast_u32_self (a : Nat) (h : a < 4294967296) :
    evalCast ⟨32, false⟩ (.int u32 a) = .ok (.int u32 a) := by
  simp [evalCast, u32, IntTy.modulus]; omega

/-- **`b_fail_f`**: if the builder's error cell is still `TOBJ_OK` (0), store
    `e` there; always return `false`. -/
theorem b_fail_f_refines (m : Mem) (bb : Nat) (blk : Block) (err e : Nat)
    (hm : m bb = some blk) (hl : 96 + 4 ≤ blk.length)
    (herr : (blk.drop 96).take 4 = encodeLE 4 err)
    (herr_lt : err < 4294967296) (he_lt : e < 4294967296) :
    ∃ s', ExS Gen.prog
        ⟨frameLocals Gen.b_fail_f.params [.ptr bb 0, .int u32 e], m, false⟩
        Gen.b_fail_f.body (.ret (some (.int ⟨8, false⟩ 0))) s' ∧
      s'.mem = (if err = 0 then m.upd bb (splice blk 96 (encodeLE 4 e)) else m) ∧
      s'.locals = (frameLocals Gen.b_fail_f.params [.ptr bb 0, .int u32 e]) ∧
      s'.ro = false := by
  let s0 : State := ⟨frameLocals Gen.b_fail_f.params [.ptr bb 0, .int u32 e], m, false⟩
  have l0 : s0.locals 0 = some (.ptr bb 0) := by
    simp [s0, frameLocals, Gen.b_fail_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int u32 e) := by
    simp [s0, frameLocals, Gen.b_fail_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hf : EvE Gen.prog s0 (.field (.var 0) 96) (.ptr bb 96) :=
    EvE.field (EvE.var l0)
      (ptrAddN_ok_at s0 bb 0 blk 96 (by simpa [s0] using hm) (by omega))
  have hload : EvE Gen.prog s0 (.load (.int u32) (.field (.var 0) 96)) (.int u32 err) :=
    EvE.load hf (load_u32_at m bb 96 blk err hm (by omega) herr herr_lt)
  have hc1 : EvE Gen.prog s0 (.cast ⟨32, false⟩ (.load (.int u32) (.field (.var 0) 96))) (.int u32 err) :=
    EvE.cast hload (cast_u32_self err herr_lt)
  have hc2 : EvE Gen.prog s0 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by omega))
  have heq : EvE Gen.prog s0
      (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int u32) (.field (.var 0) 96)))
        (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
      (boolVal (decide (err = 0))) :=
    EvE.bin hc1 hc2 (eq_u32 err 0)
  by_cases hz : err = 0
  · obtain ⟨s1, hst, hmem, hro, hloc⟩ :=
      store_intK_exs s0 u32 4 rfl (.field (.var 0) 96) (.var 1) bb 96 blk e
        hf (EvE.var l1) hm (by omega) rfl
    have hite : ExS Gen.prog s0
        (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int u32) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.store (.int u32) (.field (.var 0) 96) (.var 1)) .skip) .normal s1 :=
      ExS.ite (p := Gen.prog) (s := s0) heq (bc := true)
        (by simp [truthy, boolVal, hz]) hst
    refine ⟨s1, ExS.seq hite (ret_false_u8 s1), ?_, ?_, ?_⟩
    · rw [hmem]
      simp [s0, splice, hz]
    · simpa [s0] using hloc
    · simpa [s0] using hro
  · have hite : ExS Gen.prog s0
        (.ite (.bin .eq (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.load (.int u32) (.field (.var 0) 96)))
          (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))
          (.store (.int u32) (.field (.var 0) 96) (.var 1)) .skip) .normal s0 :=
      ExS.ite (p := Gen.prog) (s := s0) heq (bc := false)
        (by simp [truthy, boolVal, hz]) (ExS.skip (p := Gen.prog) (s := s0))
    refine ⟨s0, ExS.seq hite (ret_false_u8 s0), ?_, ?_, ?_⟩
    · simp [s0, hz]
    · rfl
    · rfl

theorem b_fail_d_eq_f : Gen.b_fail_d = Gen.b_fail_f := rfl

/-- **`b_fail_d`**: the `double` twin of `b_fail_f`. -/
theorem b_fail_d_refines (m : Mem) (bb : Nat) (blk : Block) (err e : Nat)
    (hm : m bb = some blk) (hl : 96 + 4 ≤ blk.length)
    (herr : (blk.drop 96).take 4 = encodeLE 4 err)
    (herr_lt : err < 4294967296) (he_lt : e < 4294967296) :
    ∃ s', ExS Gen.prog
        ⟨frameLocals Gen.b_fail_d.params [.ptr bb 0, .int u32 e], m, false⟩
        Gen.b_fail_d.body (.ret (some (.int ⟨8, false⟩ 0))) s' ∧
      s'.mem = (if err = 0 then m.upd bb (splice blk 96 (encodeLE 4 e)) else m) ∧
      s'.locals = (frameLocals Gen.b_fail_d.params [.ptr bb 0, .int u32 e]) ∧
      s'.ro = false := by
  rw [b_fail_d_eq_f]
  simpa using b_fail_f_refines m bb blk err e hm hl herr herr_lt he_lt

/-! ### `cnt_{v,vt,vn}_{f,d}`

`return b->prefilled ? b->run_num{v,vt,vn} : b->av.count / k`.  The loaded
bytes/words are the hypotheses, so callers only have to discharge cell facts. -/

theorem cast_i8_u32 (x : Nat) (hx : x < 4294967296) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ x) = .ok (.int ⟨32, true⟩ x) := by
  simp [evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  omega

def cntVal (pre run cnt k : Nat) : Nat :=
  if pre ≠ 0 then run else cnt / k

theorem cnt_refines (func : Func) (preOff runOff cntOff k : Nat) (body : Expr)
    (hparams : func.params = [0])
    (hbody : func.body = .ret (some body))
    (hshape : body = .cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 0) preOff)))
      (.load (.int u64) (.field (.var 0) runOff))
      (.bin .div (some ⟨64, false⟩)
        (.load (.int u64) (.field (.field (.var 0) cntOff) 8))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))))
    (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat)
    (hm : m vb = some blk)
    (hpreOff : preOff < blk.length) (hrunOff : runOff + 8 ≤ blk.length) (hcntOff : cntOff + 16 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb preOff) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb runOff) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb (cntOff + 8)) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616)
    (hk0 : 0 < k) (hk32 : k < 4294967296) (hk_lt : k < 18446744073709551616)
    (ro : Bool) :
    ExS Gen.prog ⟨frameLocals func.params [.ptr vb 0], m, ro⟩ func.body
      (.ret (some (.int u64 (cntVal pre run cnt k))))
      ⟨frameLocals func.params [.ptr vb 0], m, ro⟩ := by
  let s0 : State := ⟨frameLocals func.params [.ptr vb 0], m, ro⟩
  have l0 : s0.locals 0 = some (.ptr vb 0) := by
    simp [s0, frameLocals, hparams, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hfp : EvE Gen.prog s0 (.field (.var 0) preOff) (.ptr vb preOff) :=
    EvE.field (EvE.var l0)
      (by simpa using ptrAddN_ok_at s0 vb 0 blk preOff (by simpa [s0] using hm) (by omega))
  have hlp : EvE Gen.prog s0 (.load (.int ⟨8, false⟩) (.field (.var 0) preOff)) (.int ⟨8, false⟩ pre) :=
    EvE.load hfp hpre
  have hcast : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 0) preOff)))
      (.int ⟨32, true⟩ pre) := EvE.cast hlp (cast_i8_u32 pre (by omega))
  have hfr : EvE Gen.prog s0 (.field (.var 0) runOff) (.ptr vb runOff) :=
    EvE.field (EvE.var l0)
      (by simpa using ptrAddN_ok_at s0 vb 0 blk runOff (by simpa [s0] using hm) (by omega))
  have hlr : EvE Gen.prog s0 (.load (.int u64) (.field (.var 0) runOff)) (.int u64 run) :=
    EvE.load hfr hrun
  have hfc0 : EvE Gen.prog s0 (.field (.field (.var 0) cntOff) 8) (.ptr vb (cntOff + 8)) := by
    have h1 : EvE Gen.prog s0 (.field (.var 0) cntOff) (.ptr vb cntOff) :=
      EvE.field (EvE.var l0)
        (by simpa using ptrAddN_ok_at s0 vb 0 blk cntOff (by simpa [s0] using hm) (by omega))
    exact EvE.field h1
      (by simpa using ptrAddN_ok_at s0 vb cntOff blk 8 (by simpa [s0] using hm) (by omega))
  have hlc : EvE Gen.prog s0 (.load (.int u64) (.field (.field (.var 0) cntOff) 8)) (.int u64 cnt) :=
    EvE.load hfc0 hcnt
  have hck : EvE Gen.prog s0 (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k))) (.int u64 k) :=
    EvE.cast (EvE.const _) (cast_u64_u32_const' k hk32)
  have hdiv : EvE Gen.prog s0 (.bin .div (some ⟨64, false⟩)
      (.load (.int u64) (.field (.field (.var 0) cntOff) 8))
      (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))) (.int u64 (cnt / k)) :=
    EvE.bin hlc hck (u64_div_val cnt k hk0 hcnt_lt hk_lt)
  have hcond : EvE Gen.prog s0
      (.cond (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩) (.field (.var 0) preOff)))
        (.load (.int u64) (.field (.var 0) runOff))
        (.bin .div (some ⟨64, false⟩)
          (.load (.int u64) (.field (.field (.var 0) cntOff) 8))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ k)))))
      (.int u64 (cntVal pre run cnt k)) := by
    refine EvE.cond hcast (bc := pre != 0) (by simp [truthy]) ?_
    by_cases hp : pre ≠ 0
    · have hb : (pre != 0) = true := by simpa using hp
      simp only [hb, ite_true]; simpa [cntVal, hp] using hlr
    · have hb : (pre != 0) = false := by simp [show pre = 0 from by omega]
      simp only [hb, ite_false]; simpa [cntVal, hp] using hdiv
  rw [hbody, hshape]
  exact ExS.ret hcond

theorem cnt_v_f_refines (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat) (ro : Bool)
    (hm : m vb = some blk) (h1 : 1264 < blk.length) (h2 : 1272 + 8 ≤ blk.length)
    (h3 : 136 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb 1264) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb 1272) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb 128) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.cnt_v_f.params [.ptr vb 0], m, ro⟩ Gen.cnt_v_f.body
      (.ret (some (.int u64 (cntVal pre run cnt 3))))
      ⟨frameLocals Gen.cnt_v_f.params [.ptr vb 0], m, ro⟩ :=
  cnt_refines Gen.cnt_v_f 1264 1272 120 3 _ rfl rfl rfl m vb blk pre run cnt
    hm h1 h2 h3 hpre hrun hcnt hpre_lt hcnt_lt (by omega) (by omega) (by omega) ro

theorem cnt_v_d_refines (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat) (ro : Bool)
    (hm : m vb = some blk) (h1 : 1288 < blk.length) (h2 : 1296 + 8 ≤ blk.length)
    (h3 : 136 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb 1288) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb 1296) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb 128) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.cnt_v_d.params [.ptr vb 0], m, ro⟩ Gen.cnt_v_d.body
      (.ret (some (.int u64 (cntVal pre run cnt 3))))
      ⟨frameLocals Gen.cnt_v_d.params [.ptr vb 0], m, ro⟩ :=
  cnt_refines Gen.cnt_v_d 1288 1296 120 3 _ rfl rfl rfl m vb blk pre run cnt
    hm h1 h2 h3 hpre hrun hcnt hpre_lt hcnt_lt (by omega) (by omega) (by omega) ro

theorem cnt_vt_f_refines (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat) (ro : Bool)
    (hm : m vb = some blk) (h1 : 1264 < blk.length) (h2 : 1280 + 8 ≤ blk.length)
    (h3 : 232 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb 1264) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb 1280) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb 224) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.cnt_vt_f.params [.ptr vb 0], m, ro⟩ Gen.cnt_vt_f.body
      (.ret (some (.int u64 (cntVal pre run cnt 2))))
      ⟨frameLocals Gen.cnt_vt_f.params [.ptr vb 0], m, ro⟩ :=
  cnt_refines Gen.cnt_vt_f 1264 1280 216 2 _ rfl rfl rfl m vb blk pre run cnt
    hm h1 h2 h3 hpre hrun hcnt hpre_lt hcnt_lt (by omega) (by omega) (by omega) ro

theorem cnt_vt_d_refines (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat) (ro : Bool)
    (hm : m vb = some blk) (h1 : 1288 < blk.length) (h2 : 1304 + 8 ≤ blk.length)
    (h3 : 232 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb 1288) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb 1304) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb 224) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.cnt_vt_d.params [.ptr vb 0], m, ro⟩ Gen.cnt_vt_d.body
      (.ret (some (.int u64 (cntVal pre run cnt 2))))
      ⟨frameLocals Gen.cnt_vt_d.params [.ptr vb 0], m, ro⟩ :=
  cnt_refines Gen.cnt_vt_d 1288 1304 216 2 _ rfl rfl rfl m vb blk pre run cnt
    hm h1 h2 h3 hpre hrun hcnt hpre_lt hcnt_lt (by omega) (by omega) (by omega) ro

theorem cnt_vn_f_refines (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat) (ro : Bool)
    (hm : m vb = some blk) (h1 : 1264 < blk.length) (h2 : 1288 + 8 ≤ blk.length)
    (h3 : 200 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb 1264) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb 1288) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb 192) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.cnt_vn_f.params [.ptr vb 0], m, ro⟩ Gen.cnt_vn_f.body
      (.ret (some (.int u64 (cntVal pre run cnt 3))))
      ⟨frameLocals Gen.cnt_vn_f.params [.ptr vb 0], m, ro⟩ :=
  cnt_refines Gen.cnt_vn_f 1264 1288 184 3 _ rfl rfl rfl m vb blk pre run cnt
    hm h1 h2 h3 hpre hrun hcnt hpre_lt hcnt_lt (by omega) (by omega) (by omega) ro

theorem cnt_vn_d_refines (m : Mem) (vb : Nat) (blk : Block) (pre run cnt : Nat) (ro : Bool)
    (hm : m vb = some blk) (h1 : 1288 < blk.length) (h2 : 1312 + 8 ≤ blk.length)
    (h3 : 200 ≤ blk.length)
    (hpre : load m (.int ⟨8, false⟩) (.ptr vb 1288) = .ok (.int ⟨8, false⟩ pre))
    (hrun : load m (.int u64) (.ptr vb 1312) = .ok (.int u64 run))
    (hcnt : load m (.int u64) (.ptr vb 192) = .ok (.int u64 cnt))
    (hpre_lt : pre < 256) (hcnt_lt : cnt < 18446744073709551616) :
    ExS Gen.prog ⟨frameLocals Gen.cnt_vn_d.params [.ptr vb 0], m, ro⟩ Gen.cnt_vn_d.body
      (.ret (some (.int u64 (cntVal pre run cnt 3))))
      ⟨frameLocals Gen.cnt_vn_d.params [.ptr vb 0], m, ro⟩ :=
  cnt_refines Gen.cnt_vn_d 1288 1312 184 3 _ rfl rfl rfl m vb blk pre run cnt
    hm h1 h2 h3 hpre hrun hcnt hpre_lt hcnt_lt (by omega) (by omega) (by omega) ro

end Obj.C.Proofs
