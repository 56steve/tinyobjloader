import Obj.C.Proofs.ObjTessPt
import Obj.C.Proofs.ObjTessProject
namespace Obj.C.Proofs
open Obj.C Obj

theorem load_u8_cell (m : Mem) (b o : Nat) (blk : Block) (x : Nat)
    (hm : m b = some blk) (hl : o + 1 ≤ blk.length)
    (hx : (blk.drop o).take 1 = encodeLE 1 x) (hlt : x < 256) :
    load m (.int ⟨8, false⟩) (.ptr b o) = .ok (.int ⟨8, false⟩ x) := by
  have hrb : readBytes m b o 1 = .ok (encodeLE 1 x) := by
    simp only [readBytes, hm]
    rw [if_pos hl, hx]
  have hsz : Ty.size (.int ⟨8, false⟩) = 1 := rfl
  simp only [load, hsz, hrb, Res.bind_eq, Res.bind_ok]
  have h256 : (256 : Nat) ^ 1 = 256 := by decide
  rw [decodeLE_encodeLE, h256, Nat.mod_eq_of_lt hlt]
  rfl

theorem evalCast_u8_i32 (x : Nat) (hx : x < 256) :
    evalCast ⟨32, true⟩ (.int ⟨8, false⟩ x) = .ok (.int ⟨32, true⟩ x) := by
  simp [evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]
  omega

theorem toInt_u32 (k : Nat) (hk : k < 4294967296) :
    IntTy.toInt ⟨32, false⟩ k = (k : Int) := by
  unfold IntTy.toInt
  simp

theorem toInt_i32 (x : Nat) (hx : x < 2147483648) :
    IntTy.toInt ⟨32, true⟩ x = (x : Int) := by
  unfold IntTy.toInt
  have hn : ¬ (x ≥ 2 ^ (32 - 1)) := by
    intro h; have : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
    omega
  simp [hn]

theorem binInt_shr_i32 (x k : Nat) (hk : k < 32) (hx : x < 2147483648) :
    binInt .shr ⟨32, true⟩ (.int ⟨32, true⟩ x) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨32, true⟩ (x / 2 ^ k)) := by
  have hkT : k < 4294967296 := by omega
  have hxT := toInt_i32 x hx
  have hkU := toInt_u32 k hkT
  have hw : (⟨32, true⟩ : IntTy).width = 32 := rfl
  have hkI : (k : Int) < ((32 : Nat) : Int) := by exact_mod_cast hk
  have hq : (x : Int) / (2 : Int) ^ k = ((x / 2 ^ k : Nat) : Int) := by
    rw [show (2 : Int) ^ k = ((2 ^ k : Nat) : Int) by push_cast; rfl, Int.natCast_ediv]
  have hqlt : x / 2 ^ k < 4294967296 := by
    have : x / 2 ^ k ≤ x := Nat.div_le_self _ _
    omega
  have hwr : (⟨32, true⟩ : IntTy).wrap ((x / 2 ^ k : Nat) : Int) = x / 2 ^ k := by
    unfold IntTy.wrap IntTy.modulus
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by
      show x / 2 ^ k < 2 ^ 32; omega))]
    rw [Int.toNat_natCast]
  simp only [binInt, intOf, if_true, hxT, hkU, guard, Res.bind_eq, Res.bind_ok, pure, Res.bind]
  have hg : ((decide (0 ≤ (k : Int)) && decide ((k : Int) < ((32 : Nat) : Int))) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _, hkI⟩
  rw [if_pos hg, if_neg (by decide : ¬ (BinOp.shr = BinOp.shl)), Int.toNat_natCast, hq, hwr]

theorem binInt_shr_u32 (x k : Nat) (hk : k < 32) (hx : x < 4294967296) :
    binInt .shr ⟨32, false⟩ (.int ⟨32, false⟩ x) (.int ⟨32, true⟩ k)
      = .ok (.int ⟨32, false⟩ (x / 2 ^ k)) := by
  have hkT : k < 2147483648 := by omega
  have hkS : (⟨32, true⟩ : IntTy).toInt k = (k : Int) := by
    unfold IntTy.toInt
    have hn : ¬ (k ≥ 2 ^ (32 - 1)) := by
      intro h; have : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
      omega
    simp [hn]
  have hkI : (k : Int) < ((32 : Nat) : Int) := by exact_mod_cast hk
  have hg : ((decide (0 ≤ (k : Int)) && decide ((k : Int) < ((32 : Nat) : Int))) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _, hkI⟩
  simp only [binInt, intOf, if_true, hkS, guard, Res.bind_eq, Res.bind_ok, pure, Res.bind]
  rw [if_pos hg, if_neg (by decide : ¬ (BinOp.shr = BinOp.shl)), Int.toNat_natCast]
  rfl

theorem evalBin_shr_i32 (x k : Nat) (hk : k < 32) (hx : x < 2147483648) :
    evalBin .shr (some ⟨32, true⟩) (.int ⟨32, true⟩ x) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨32, true⟩ (x / 2 ^ k)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  exact binInt_shr_i32 x k hk hx

theorem evalBin_shr_u32 (x k : Nat) (hk : k < 32) (hx : x < 4294967296) :
    evalBin .shr (some ⟨32, false⟩) (.int ⟨32, false⟩ x) (.int ⟨32, true⟩ k)
      = .ok (.int ⟨32, false⟩ (x / 2 ^ k)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  exact binInt_shr_u32 x k hk hx

theorem cast_u32_to_i32 (v : Nat) (h : v < 4294967296) :
    evalCast ⟨32, true⟩ (.int ⟨32, false⟩ v) = .ok (.int ⟨32, true⟩ v) := by
  have hm : v % IntTy.modulus ⟨32, true⟩ = v := Nat.mod_eq_of_lt h
  simp only [evalCast, Bool.false_eq_true, if_false, hm]

/-- `tobj_tess_is_reflex`: the bit `i` of the reflex bitmap, which is the byte at
    `rb + ro + i/8`, where `w->reflex` is the pointer stored at offset 24 of the work block. -/
theorem tobj_tess_is_reflex_refines (m : Mem) (wb rb ro i x : Nat) (wblk rblk : Block)
    (rof : Bool)
    (hw : m wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro)))
    (hpb : rb < 4294967295) (hpo : ro < 4294967296)
    (hm : m rb = some rblk) (hlen : ro + i / 2 ^ 3 + 1 ≤ rblk.length)
    (hbyte : (rblk.drop (ro + i / 2 ^ 3)).take 1 = encodeLE 1 x) (hx : x < 256)
    (hi : i < 4294967296) :
    ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_is_reflex.params [.ptr wb 0, .int ⟨32, false⟩ i], m, rof⟩
      Gen.tobj_tess_is_reflex.body
      (.ret (some (.int ⟨32, true⟩ ((x / 2 ^ (i &&& 7)) &&& 1))))
      ⟨frameLocals Gen.tobj_tess_is_reflex.params [.ptr wb 0, .int ⟨32, false⟩ i], m, rof⟩ := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_is_reflex.params [.ptr wb 0, .int ⟨32, false⟩ i], m, rof⟩
  have l0 : s0.locals 0 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_tess_is_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, false⟩ i) := by
    simp [s0, frameLocals, Gen.tobj_tess_is_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hw' : s0.mem wb = some wblk := hw
  have hm' : s0.mem rb = some rblk := hm
  have hf24 : EvE Gen.prog s0 (.field (.var 0) 24) (.ptr wb 24) :=
    fa_at s0 (.var 0) wb 24 wblk (EvE.var l0) hw' (by omega)
  have hld : load s0.mem .ptr (.ptr wb 24) = .ok (.ptr rb ro) :=
    load_ptr_at_drop m wb 24 wblk rb ro hw hpb hpo (by omega) hc
  have hrb : EvE Gen.prog s0 (.load .ptr (.field (.var 0) 24)) (.ptr rb ro) :=
    EvE.load hf24 hld
  have hq : EvE Gen.prog s0 (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3)))
      (.int ⟨32, false⟩ (i / 2 ^ 3)) :=
    EvE.bin (EvE.var l1) (EvE.const _) (evalBin_shr_u32 i 3 (by decide) hi)
  have hidx : EvE Gen.prog s0
      (.index (.load .ptr (.field (.var 0) 24))
        (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)
      (.ptr rb (ro + i / 2 ^ 3)) :=
    EvE.index hrb hq (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      simp only [s0, hm', Nat.mul_one, hm]
      rw [if_pos (by omega)])
  have hbv : EvE Gen.prog s0 (.load (.int ⟨8, false⟩)
      (.index (.load .ptr (.field (.var 0) 24))
        (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1))
      (.int ⟨8, false⟩ x) :=
    EvE.load hidx (load_u8_cell m rb (ro + i / 2 ^ 3) rblk x hm (by omega) hbyte hx)
  have hc32 : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
      (.index (.load .ptr (.field (.var 0) 24))
        (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
      (.int ⟨32, true⟩ x) :=
    EvE.cast hbv (evalCast_u8_i32 x hx)
  have hmask : EvE Gen.prog s0 (.bin .band (some ⟨32, false⟩) (.var 1)
      (.const (.int ⟨32, false⟩ 7))) (.int ⟨32, false⟩ (i &&& 7)) :=
    EvE.bin (EvE.var l1) (EvE.const _) (evalBin_band_u32 i 7)
  have hk : i &&& 7 < 32 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hsh : EvE Gen.prog s0 (.bin .shr (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.load .ptr (.field (.var 0) 24))
          (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
      (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))
      (.int ⟨32, true⟩ (x / 2 ^ (i &&& 7))) :=
    EvE.bin hc32 hmask (evalBin_shr_i32 x (i &&& 7) hk (by omega))
  have hxq : x / 2 ^ (i &&& 7) < 2147483648 := by
    have : x / 2 ^ (i &&& 7) ≤ x := Nat.div_le_self _ _
    omega
  have hcu : EvE Gen.prog s0 (.cast ⟨32, false⟩ (.bin .shr (some ⟨32, true⟩)
      (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
        (.index (.load .ptr (.field (.var 0) 24))
          (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
      (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))
      (.int ⟨32, false⟩ (x / 2 ^ (i &&& 7))) :=
    EvE.cast hsh (cast_u32_i32_const _ hxq)
  have hband : EvE Gen.prog s0 (.bin .band (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.bin .shr (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))
      (.const (.int ⟨32, false⟩ 1)))
      (.int ⟨32, false⟩ ((x / 2 ^ (i &&& 7)) &&& 1)) :=
    EvE.bin hcu (EvE.const _) (evalBin_band_u32 _ 1)
  have hfin : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.bin .band (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.bin .shr (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))
      (.const (.int ⟨32, false⟩ 1))))
      (.int ⟨32, true⟩ ((x / 2 ^ (i &&& 7)) &&& 1)) :=
    EvE.cast hband (cast_u32_to_i32 _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)))
  have hbody : Gen.tobj_tess_is_reflex.body = .ret (some (.cast ⟨32, true⟩ (.bin .band (some ⟨32, false⟩)
      (.cast ⟨32, false⟩ (.bin .shr (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))
      (.const (.int ⟨32, false⟩ 1))))) := rfl
  rw [hbody]
  exact ExS.ret hfin

end Obj.C.Proofs
