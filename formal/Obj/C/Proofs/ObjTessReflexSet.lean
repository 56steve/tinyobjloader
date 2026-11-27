import Obj.C.Proofs.ObjTessReflex
namespace Obj.C.Proofs
open Obj.C Obj

theorem evalBin_shl_one_u32 (k : Nat) (hk : k < 8) :
    evalBin .shl (some ⟨32, false⟩) (.int ⟨32, false⟩ 1) (.int ⟨32, false⟩ k)
      = .ok (.int ⟨32, false⟩ (2 ^ k)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  have hkI : (k : Int) < ((32 : Nat) : Int) := by omega
  have hk' : ¬ (2147483648 ≤ k) := by omega
  have hkT : (⟨32, false⟩ : IntTy).toInt k = (k : Int) := by
    unfold IntTy.toInt; simp
  have hm : 2 ^ k % IntTy.modulus ⟨32, false⟩ = 2 ^ k := by
    unfold IntTy.modulus
    rw [Nat.mod_eq_of_lt]
    show 2 ^ k < 2 ^ 32
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [binInt, intOf, if_true, hkT, guard, Res.bind_eq, Res.bind_ok, pure, Res.bind,
    Int.toNat_natCast, Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
  have hg : ((decide (0 ≤ (k : Int)) && decide ((k : Int) < ((32 : Nat) : Int))) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _, hkI⟩
  rw [if_pos hg, hm]

theorem evalBin_bor_i32 (a b : Nat) :
    evalBin .bor (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (.int ⟨32, true⟩ (a ||| b)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp [binInt, intOf]

theorem evalBin_band_i32 (a b : Nat) :
    evalBin .band (some ⟨32, true⟩) (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ b)
      = .ok (.int ⟨32, true⟩ (a &&& b)) := by
  unfold evalBin
  rw [if_neg (by simp [isPtr])]
  unfold evalBinInt
  simp [binInt, intOf]

theorem cast_u32_u8 (n : Nat) :
    evalCast ⟨8, false⟩ (.int ⟨32, false⟩ n) = .ok (.int ⟨8, false⟩ (n % 256)) := by
  simp [evalCast, IntTy.wrap, IntTy.modulus, IntTy.toInt]

theorem cast_i32_u8 (n : Nat) (h : n < 2147483648) :
    evalCast ⟨8, false⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨8, false⟩ (n % 256)) := by
  unfold evalCast
  simp only [IntTy.wrap, IntTy.modulus, IntTy.toInt, if_true, ite_true]
  have hn : ¬ (n ≥ 2 ^ (32 - 1)) := by
    have : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
    omega
  simp only [hn, and_false, if_false]
  congr 2

theorem cast_i32_i32 (n : Nat) (h : n < 2147483648) :
    evalCast ⟨32, true⟩ (.int ⟨32, true⟩ n) = .ok (.int ⟨32, true⟩ n) := by
  unfold evalCast
  simp only [IntTy.wrap, IntTy.modulus, IntTy.toInt, ite_true]
  have hn : ¬ (n ≥ 2 ^ (32 - 1)) := by
    have : (2 : Nat) ^ (32 - 1) = 2147483648 := by decide
    omega
  simp only [hn, and_false, if_false]
  congr 2
  omega

theorem evalUn_bnot_u32 (a : Nat) :
    evalUn .bnot ⟨32, false⟩ (.int ⟨32, false⟩ a)
      = .ok (.int ⟨32, false⟩ (IntTy.modulus ⟨32, false⟩ - 1 - a)) := by
  unfold evalUn
  simp [intOf]

/-- `tobj_tess_set_reflex` (fid 29): the bit `i` of the reflex bitmap is set when `vv != 0`
    and cleared otherwise; only the byte at `rb + ro + i/8` changes. -/
theorem tobj_tess_set_reflex_refines (m : Mem) (wb rb ro i x vv : Nat) (wblk rblk : Block)
    (hw : m wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro)))
    (hpb : rb < 4294967295) (hpo : ro < 4294967296)
    (hm : m rb = some rblk) (hlen : ro + i / 2 ^ 3 + 1 ≤ rblk.length)
    (hbyte : (rblk.drop (ro + i / 2 ^ 3)).take 1 = encodeLE 1 x) (hx : x < 256)
    (hi : i < 4294967296) :
    ∃ s', ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_set_reflex.params
        [.ptr wb 0, .int ⟨32, false⟩ i, .int ⟨32, true⟩ vv], m, false⟩
      Gen.tobj_tess_set_reflex.body .normal s'
      ∧ s'.mem = m.upd rb (rblk.take (ro + i / 2 ^ 3)
          ++ encodeLE 1 (if vv = 0 then x &&& (255 - 2 ^ (i &&& 7)) else x ||| 2 ^ (i &&& 7))
          ++ rblk.drop (ro + i / 2 ^ 3 + 1)) := by
  let s0 : State := ⟨frameLocals Gen.tobj_tess_set_reflex.params
    [.ptr wb 0, .int ⟨32, false⟩ i, .int ⟨32, true⟩ vv], m, false⟩
  have l0 : s0.locals 0 = some (.ptr wb 0) := by
    simp [s0, frameLocals, Gen.tobj_tess_set_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1 : s0.locals 1 = some (.int ⟨32, false⟩ i) := by
    simp [s0, frameLocals, Gen.tobj_tess_set_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2 : s0.locals 2 = some (.int ⟨32, true⟩ vv) := by
    simp [s0, frameLocals, Gen.tobj_tess_set_reflex, List.idxOf?, List.findIdx?, List.findIdx?.go]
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
  have hk8 : i &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hshl : EvE Gen.prog s0 (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
      (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))
      (.int ⟨32, false⟩ (2 ^ (i &&& 7))) :=
    EvE.bin (EvE.const _) hmask (evalBin_shl_one_u32 _ hk8)
  have hp256 : 2 ^ (i &&& 7) < 256 := by
    have : 2 ^ (i &&& 7) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hmod : 2 ^ (i &&& 7) % 256 = 2 ^ (i &&& 7) := Nat.mod_eq_of_lt hp256
  have hI31 : (255 : Nat) < 2147483648 := by decide
  -- store address (shared by both branches)
  have hsto_ae := hidx
  by_cases hv : vv = 0
  · -- clear branch: byte := (x & ~(1 << k)) & 0xff
    have hbnot : EvE Gen.prog s0 (.un .bnot ⟨32, false⟩ (.bin .shl (some ⟨32, false⟩)
        (.const (.int ⟨32, false⟩ 1))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))
        (.int ⟨32, false⟩ (IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7))) :=
      EvE.un hshl (evalUn_bnot_u32 _)
    have hcu8 : EvE Gen.prog s0 (.cast ⟨8, false⟩ (.un .bnot ⟨32, false⟩ (.bin .shl (some ⟨32, false⟩)
        (.const (.int ⟨32, false⟩ 1))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))))
        (.int ⟨8, false⟩ ((IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256)) :=
      EvE.cast hbnot (cast_u32_u8 _)
    have hcm : (IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256 < 256 := Nat.mod_lt _ (by decide)
    have hci8 : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.cast ⟨8, false⟩ (.un .bnot ⟨32, false⟩
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
          (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))))
        (.int ⟨32, true⟩ ((IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256)) :=
      EvE.cast hcu8 (evalCast_u8_i32 _ hcm)
    have hci32 : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.cast ⟨32, true⟩ (.cast ⟨8, false⟩
        (.un .bnot ⟨32, false⟩ (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
          (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))))))
        (.int ⟨32, true⟩ ((IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256)) :=
      EvE.cast hci8 (cast_i32_i32 _ (Nat.lt_of_lt_of_le hcm (by decide)))
    have hband : EvE Gen.prog s0 (.bin .band (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.cast ⟨32, true⟩ (.cast ⟨32, true⟩ (.cast ⟨8, false⟩ (.un .bnot ⟨32, false⟩
          (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
            (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))))))
        (.int ⟨32, true⟩ (x &&& ((IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256))) :=
      EvE.bin hc32 hci32 (evalBin_band_i32 _ _)
    have hvalc : EvE Gen.prog s0 (.cast ⟨8, false⟩ (.bin .band (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.cast ⟨32, true⟩ (.cast ⟨32, true⟩ (.cast ⟨8, false⟩ (.un .bnot ⟨32, false⟩
          (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
            (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))))))))
        (.int ⟨8, false⟩ ((x &&& ((IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256)) % 256)) :=
      EvE.cast hband (cast_i32_u8 _ (Nat.lt_of_le_of_lt Nat.and_le_left (by omega)))
    obtain ⟨s1, hs1, hmem1, -, -⟩ := store_intK_exs s0 ⟨8, false⟩ 1 (by decide) _ _ rb
      (ro + i / 2 ^ 3) rblk _ hidx hvalc hm' hlen rfl
    have hM : IntTy.modulus ⟨32, false⟩ = 4294967296 := rfl
    have hkey : (IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256 = 255 - 2 ^ (i &&& 7) := by
      rw [hM]; omega
    have hn : (x &&& ((IntTy.modulus ⟨32, false⟩ - 1 - 2 ^ (i &&& 7)) % 256)) % 256
        = x &&& (255 - 2 ^ (i &&& 7)) := by
      rw [hkey, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
    refine ⟨s1, ?_, ?_⟩
    · apply ExS.ite (EvE.var l2) (vc := .int ⟨32, true⟩ vv) (bc := false) (by simp [truthy, hv])
      exact hs1
    · rw [hmem1, if_pos hv, hn]
  · have hcu8s : EvE Gen.prog s0 (.cast ⟨8, false⟩ (.bin .shl (some ⟨32, false⟩)
        (.const (.int ⟨32, false⟩ 1))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))
        (.int ⟨8, false⟩ (2 ^ (i &&& 7) % 256)) :=
      EvE.cast hshl (cast_u32_u8 _)
    have hc8s : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.cast ⟨8, false⟩ (.bin .shl (some ⟨32, false⟩)
        (.const (.int ⟨32, false⟩ 1))
        (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))))
        (.int ⟨32, true⟩ (2 ^ (i &&& 7) % 256)) :=
      EvE.cast hcu8s (evalCast_u8_i32 _ (Nat.mod_lt _ (by decide)))
    have hc32s : EvE Gen.prog s0 (.cast ⟨32, true⟩ (.cast ⟨32, true⟩ (.cast ⟨8, false⟩
        (.bin .shl (some ⟨32, false⟩) (.const (.int ⟨32, false⟩ 1))
          (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))))
        (.int ⟨32, true⟩ (2 ^ (i &&& 7) % 256)) :=
      EvE.cast hc8s (cast_i32_i32 _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)))
    have hor : x ||| 2 ^ (i &&& 7) < 256 :=
      Nat.or_lt_two_pow (n := 8) (by show x < 2 ^ 8; omega) (by show 2 ^ (i &&& 7) < 2 ^ 8; omega)
    have hbor : EvE Gen.prog s0 (.bin .bor (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.cast ⟨32, true⟩ (.cast ⟨32, true⟩ (.cast ⟨8, false⟩ (.bin .shl (some ⟨32, false⟩)
          (.const (.int ⟨32, false⟩ 1))
          (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7))))))))
        (.int ⟨32, true⟩ (x ||| 2 ^ (i &&& 7) % 256)) :=
      EvE.bin hc32 hc32s (evalBin_bor_i32 x _)
    have hvals : EvE Gen.prog s0 (.cast ⟨8, false⟩ (.bin .bor (some ⟨32, true⟩)
        (.cast ⟨32, true⟩ (.load (.int ⟨8, false⟩)
          (.index (.load .ptr (.field (.var 0) 24))
            (.bin .shr (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, true⟩ 3))) 1)))
        (.cast ⟨32, true⟩ (.cast ⟨32, true⟩ (.cast ⟨8, false⟩ (.bin .shl (some ⟨32, false⟩)
          (.const (.int ⟨32, false⟩ 1))
          (.bin .band (some ⟨32, false⟩) (.var 1) (.const (.int ⟨32, false⟩ 7)))))))))
        (.int ⟨8, false⟩ ((x ||| 2 ^ (i &&& 7) % 256) % 256)) :=
      EvE.cast hbor (cast_i32_u8 _ (Nat.lt_of_lt_of_le (Nat.or_lt_two_pow (n := 8)
        (by show x < 2 ^ 8; omega) (by show 2 ^ (i &&& 7) % 256 < 2 ^ 8; omega)) (by decide))) 
    obtain ⟨s1, hs1, hmem1, -, -⟩ := store_intK_exs s0 ⟨8, false⟩ 1 (by decide) _ _ rb
      (ro + i / 2 ^ 3) rblk _ hidx hvals hm' hlen rfl
    have hn : (x ||| 2 ^ (i &&& 7) % 256) % 256 = x ||| 2 ^ (i &&& 7) := by
      rw [hmod, Nat.mod_eq_of_lt hor]
    refine ⟨s1, ?_, ?_⟩
    · apply ExS.ite (EvE.var l2) (vc := .int ⟨32, true⟩ vv) (bc := true) (by simp [truthy, hv])
      exact hs1
    · rw [hmem1, if_neg hv, hn]

end Obj.C.Proofs
