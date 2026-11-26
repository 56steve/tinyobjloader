import Obj.C.Proofs.ObjEmitFaceFanLoop
import Obj.C.Proofs.ObjEmitFace
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

theorem emit_face_f_fan_addr
    (s : State) (tri ntri k q : Nat) (blk : Block)
    (h15 : s.locals 15 = some (.ptr tri 0))
    (h25 : s.locals 25 = some (.int IntTy.u32 k))
    (hm : s.mem tri = some blk)
    (hk : k ≤ ntri) (hklt : k < ntri) (hq : q < 3)
    (hntri : ntri < 4294967296) (h3ntri : 3 * ntri < 4294967296)
    (hlen : 12 * ntri ≤ blk.length) :
    EvE Gen.prog s (.index (.var 15) (.bin .add (some IntTy.u32)
      (.bin .mul (some IntTy.u32) (.cast IntTy.u32 (.const (.int IntTy.i32 3))) (.var 25))
      (.cast IntTy.u32 (.const (.int IntTy.i32 q)))) 4)
      (.ptr tri (12 * k + 4 * q)) := by
  have hkmul : k * 3 ≤ ntri * 3 := Nat.mul_le_mul_right 3 hk
  have hk3 : k * 3 < 4294967296 := by omega
  have hk3' : 3 * k < 4294967296 := by rw [Nat.mul_comm]; exact hk3
  have hk3le : 3 * k ≤ 3 * ntri := Nat.mul_le_mul_left 3 hk
  have h12le : 12 * k ≤ 12 * ntri := Nat.mul_le_mul_left 12 hk
  have h12k : 12 * k + 12 ≤ 12 * ntri := by omega
  have haddbound : 3 * k + q < 4294967296 := by omega
  apply EvE.index (EvE.var h15)
  · apply EvE.bin
    · apply EvE.bin
      · exact EvE.cast (p := Gen.prog) (s := s) (t := IntTy.u32) (va := Val.int IntTy.i32 3) (v := Val.int IntTy.u32 3)
          (EvE.const (.int IntTy.i32 3))
          (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32, Nat.mod_eq_of_lt (by omega : 3 < 4294967296)])
      · exact EvE.var h25
      · simpa [evalBin, u32, IntTy.u32] using (u32_mul_val 3 k hk3' (by omega) (by omega))
    · exact EvE.cast (p := Gen.prog) (s := s) (t := IntTy.u32) (va := Val.int IntTy.i32 q) (v := Val.int IntTy.u32 q)
        (EvE.const (.int IntTy.i32 q))
        (by simp [evalCast, IntTy.wrap, IntTy.toInt, IntTy.modulus, IntTy.i32, IntTy.u32,
          Nat.mod_eq_of_lt (by omega : q < 4294967296), show ¬ 2147483648 ≤ q by omega])
    · simpa [evalBin, u32, IntTy.u32, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, Nat.mod_eq_of_lt haddbound]
        using (u32_add_val (3 * k) q haddbound)
  · have harith : (q + k * 3) * 4 = q * 4 + k * 12 := by omega
    have hbound : 12 * k + 4 * q + 4 ≤ blk.length := by omega
    have hbound' : q * 4 + k * 12 ≤ blk.length := by omega
    simp [ptrAddN, hm, harith]
    simpa [harith, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hbound'

theorem emit_face_f_fan_store_bound {blk : Block} {ntri k q : Nat}
    (hlen : 12 * ntri ≤ blk.length) (hk : k < ntri) (hq : q < 3) :
    12 * k + 4 * q + 4 ≤ blk.length := by
  have hkmul : 12 * k ≤ 12 * ntri := Nat.mul_le_mul_left 12 (Nat.le_of_lt hk)
  omega

end Obj.C.Proofs
