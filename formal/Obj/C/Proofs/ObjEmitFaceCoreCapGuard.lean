import Obj.C.Proofs.ObjEmitFaceFanPhase
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The second capacity guard of `emit_face_f`, before the core copy:
    `count + ntri * 3 > cap` triggers a failure return. -/
theorem emit_face_f_core_cap_guard
    (s : State) (b : Nat) (arity count ntri cap : Nat) (bblk : Block)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l1 : s.locals 1 = some (.int ⟨64, false⟩ arity))
    (l13 : s.locals 13 = some (.int IntTy.u32 ntri))
    (hm : s.mem b = some bblk) (hblen : 544 ≤ bblk.length)
    (hcountCell : (bblk.drop 504).take 8 = encodeLE 8 count)
    (hcapCell : (bblk.drop 40).take 8 = encodeLE 8 cap)
    (hlim : count + ntri * 3 ≤ cap)
    (hcountlt : count < 18446744073709551616) (hcaplt : cap < 18446744073709551616)
    (hntri : ntri < 4294967296) :
    ∃ s', ExS Gen.prog s
      (.ite (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8))
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
        (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8)))
        (.ret (some (.callW 21 [(.var 0), (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 7)))]))) .skip)
      .normal s' := by
  have hf496 : EvE Gen.prog s (.field (.var 0) 496) (.ptr b 496) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 496) (r := .ptr b 496) (EvE.var l0)
    simp [ptrAddN, hm]; omega
  have hf504 : EvE Gen.prog s (.field (.field (.var 0) 496) 8) (.ptr b 504) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 8) (r := .ptr b 504) hf496
    simp [ptrAddN, hm]; omega
  have hf32 : EvE Gen.prog s (.field (.field (.var 0) 32) 8) (.ptr b 40) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 8) (r := .ptr b 40)
    · apply EvE.field (p := Gen.prog) (s := s) (off := 32) (r := .ptr b 32) (EvE.var l0)
      simp [ptrAddN, hm]; omega
    · simp [ptrAddN, hm]; omega
  have hcnt : EvE Gen.prog s (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8))
      (.int ⟨64, false⟩ count) := by
    apply EvE.load hf504
    have hc : Obj.Core.Cell bblk 504 8 count := ⟨by omega, hcountCell, by omega⟩
    simpa using (Obj.Core.load_int_cell s.mem b 504 count (⟨64, false⟩ : IntTy) bblk hm hc)
  have hcap : EvE Gen.prog s (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8))
      (.int ⟨64, false⟩ cap) := by
    apply EvE.load hf32
    have hc : Obj.Core.Cell bblk 40 8 cap := ⟨by omega, hcapCell, by omega⟩
    simpa using (Obj.Core.load_int_cell s.mem b 40 cap (⟨64, false⟩ : IntTy) bblk hm hc)
  have hv13 : EvE Gen.prog s (.var 13) (.int IntTy.u32 ntri) := EvE.var l13
  have hvcast : EvE Gen.prog s (.cast ⟨64, false⟩ (.var 13)) (.int ⟨64, false⟩ ntri) := by
    apply EvE.cast hv13
    simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.u32,
      Nat.mod_eq_of_lt (by omega : ntri < 18446744073709551616)]
  have hmul : EvE Gen.prog s
      (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13))
        (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3))))
      (.int ⟨64, false⟩ (ntri * 3)) := by
    exact EvE.bin hvcast (EvE.cast (EvE.const (.int ⟨32, false⟩ 3)) (cast_u64_u32 3 (by omega)))
      (u64_mul_val ntri 3 (by omega))
  have hsum : EvE Gen.prog s
      (.bin .add (some ⟨64, false⟩)
        (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8))
        (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13))
          (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
      (.int ⟨64, false⟩ (count + ntri * 3)) :=
    EvE.bin hcnt hmul (u64_add_val count (ntri * 3) (by omega))
  have hnotgt : ¬ count + ntri * 3 > cap := by omega
  have hgt : EvE Gen.prog s
      (.bin .gt (some ⟨64, false⟩)
        (.bin .add (some ⟨64, false⟩)
          (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 496) 8))
          (.bin .mul (some ⟨64, false⟩) (.cast ⟨64, false⟩ (.var 13))
            (.cast ⟨64, false⟩ (.const (.int ⟨32, false⟩ 3)))))
        (.load (Ty.int ⟨64, false⟩) (.field (.field (.var 0) 32) 8)))
      (boolVal false) :=
    EvE.bin hsum hcap (by simpa [evalBin, hnotgt, u64, IntTy.u64] using
      (u64_gt_val (count + ntri * 3) cap))
  exact ⟨s, ExS.ite hgt (bc := false) (by simp [truthy, boolVal]) ExS.skip⟩

end Obj.C.Proofs
