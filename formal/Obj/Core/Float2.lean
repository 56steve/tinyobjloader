import Obj.Core.Float
import Obj.C.Proofs.ObjMemcpy
/-!
# Verified core: double <-> bits through scratch cells (`tobj_memcpy`)

`tobj_core_u64_to_double` and `tobj_core_trunc_{bits,int}`.  Both use the
synthetic 8-byte blocks 1001 and 1002 of their address-taken locals.
-/
namespace Obj.Core
open Obj.C

/-- `memcpy(&dst_blk, &src_blk, 8)` between two 8-byte scratch cells, as a rewrite. -/
theorem memcpy8_run (M : Mem) (db sb : Nat) (D B : Block) (hne : db ≠ sb) (hD : M db = some D)
    (hB : M sb = some B) (hDl : 8 ≤ D.length) (hBl : 8 ≤ B.length) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
        ⟨frameLocals [0, 1, 2] [.ptr db 0, .ptr sb 0, .int u64 8], M, false⟩ Gen.tobj_memcpy.body =
        .ok (.ret (some (.ptr db 0)), s')) ∧
      s'.mem db = some (splice D 0 ((B.drop 0).take 8)) ∧ ∀ b, b ≠ db → s'.mem b = M b := by
  obtain ⟨s', ⟨K, hK⟩, h1, h2⟩ :=
    Obj.C.Proofs.memcpy_exs M db sb D B 0 0 8 hne hD hB (by omega) (by omega) (by decide)
  exact ⟨K, s', fun n hn => by have := hK n hn; simp only [params_tobj_memcpy] at this; exact this, h1, h2⟩

theorem take8_splice (B : Block) (v : Nat) (h : 8 ≤ B.length) :
    ((splice B 0 (encodeLE 8 v)).drop 0).take 8 = encodeLE 8 v := by
  have := splice_inside B 0 (encodeLE 8 v) (by simp; omega)
  simpa using this

theorem f64BitsM_lt (mm : Nat) : f64BitsM mm < 2 ^ 64 := by
  have hl := bitlenM_le mm
  have hm52 : ∀ x, x &&& 4503599627370495 < 2 ^ 64 := fun x =>
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  unfold f64BitsM
  split
  · decide
  · split
    · exact Nat.or_lt_two_pow (by omega) (hm52 _)
    · exact Nat.or_lt_two_pow (by omega) (hm52 _)

/-- Scratch cells of the bit-cast helpers. -/
def Scr8 (m : Mem) : Prop :=
  (∃ D, m 1001 = some D ∧ 8 ≤ D.length) ∧ (∃ B, m 1002 = some B ∧ 8 ≤ B.length)

theorem scr8_frame (m m' : Mem) (h : Scr8 m) (h1 : ∃ D, m' 1001 = some D ∧ 8 ≤ D.length)
    (h2 : ∃ B, m' 1002 = some B ∧ 8 ≤ B.length) : Scr8 m' := ⟨h1, h2⟩

set_option maxHeartbeats 2000000 in
/-- **`tobj_core_u64_to_double` refines `f64BitsM`** (the result is the double with
    those bits); only the scratch cells 1001/1002 change. -/
theorem u64_to_double_run (mm : Nat) (m : Mem) (hmm : mm < 2 ^ 64) (hs : Scr8 m) :
    ∃ K s', (∀ n, K ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.int u64 mm], m, false⟩ Gen.tobj_core_u64_to_double.body =
      .ok (.ret (some (.f64 (f64BitsM mm))), s')) ∧
      (∀ b, b ≠ 1001 → b ≠ 1002 → s'.mem b = m b) ∧ Scr8 s'.mem := by
  obtain ⟨⟨D, hD, hDl⟩, ⟨B, hB, hBl⟩⟩ := hs
  obtain ⟨lf, hf⟩ := f64_bits_run mm (m.upd 1001 (splice D 0 (encodeLE 8 0))) true hmm
  have hs1 := store_f64_cell m 1001 0 0 D hD (by omega)
  let M1 := m.upd 1001 (splice D 0 (encodeLE 8 0))
  have hM1b : M1 1002 = some B := by simp [M1, Mem.upd, hB]
  have hs2 := store_int_cell M1 1002 0 (f64BitsM mm) ⟨64, false⟩ B hM1b (by simp [IntTy.bytes]; omega)
  let M2 := M1.upd 1002 (splice B 0 (encodeLE 8 (f64BitsM mm)))
  have hM2d : M2 1001 = some (splice D 0 (encodeLE 8 0)) := by simp [M2, M1, Mem.upd]
  have hM2b : M2 1002 = some (splice B 0 (encodeLE 8 (f64BitsM mm))) := by simp [M2, Mem.upd]
  obtain ⟨K, s1, hmc, hd1, hfr⟩ := memcpy8_run M2 1001 1002 _ _ (by decide) hM2d hM2b
    (by rw [splice_length' D 0 8 0 (by omega)]; omega) (by rw [splice_length' B 0 8 _ (by omega)]; omega)
  rw [take8_splice B _ hBl] at hd1
  have hcell := cell_splice_same (splice D 0 (encodeLE 8 0)) 0 8 (f64BitsM mm)
    (by rw [splice_length' D 0 8 0 (by omega)]; omega) (by have := f64BitsM_lt mm; simpa using this)
  have hld := load_f64_cell s1.mem 1001 0 _ _ hd1 hcell
  refine ⟨K + 400, ⟨frameLocals [0] [.int u64 mm], s1.mem, false⟩, fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 400 := ⟨n - K - 400, by omega⟩
    simp only [M2, M1, IntTy.bytes] at hs2 hmc
    mc_simp [Gen.tobj_core_u64_to_double, hs1, hf, hs2, hmc, hld, IntTy.bytes]
  · intro b h1 h2
    rw [hfr b h1]; simp [M2, M1, Mem.upd, h1, h2]
  · refine ⟨⟨_, hd1, ?_⟩, ⟨splice B 0 (encodeLE 8 (f64BitsM mm)), by rw [hfr 1002 (by decide)]; exact hM2b, ?_⟩⟩
    · rw [splice_length _ _ _ (by rw [splice_length' D 0 8 0 (by omega)]; simp; omega),
        splice_length' D 0 8 0 (by omega)]; exact hDl
    · rw [splice_length' B 0 8 _ (by omega)]; exact hBl

/-- `tobj_core_trunc_bits` model: truncation of a double given by its bits. -/
def truncBitsM (bits : Nat) : Nat :=
  if bits / 4503599627370496 &&& 2047 < 1023 then 0 else
    (bits &&& 4503599627370495 ||| 4503599627370496) / 2 ^ (52 - ((bits / 4503599627370496 &&& 2047) - 1023))

theorem truncBitsM_lt (bits : Nat) (hex : bits / 4503599627370496 &&& 2047 ≤ 1053) :
    truncBitsM bits < 2147483648 := by
  unfold truncBitsM
  split
  · omega
  · have hm : bits &&& 4503599627370495 ||| 4503599627370496 < 2 ^ 53 :=
      Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)) (by omega)
    have hk : 22 ≤ 52 - ((bits / 4503599627370496 &&& 2047) - 1023) := by omega
    have hp : 2 ^ 22 ≤ 2 ^ (52 - ((bits / 4503599627370496 &&& 2047) - 1023)) :=
      Nat.pow_le_pow_right (by decide) hk
    have h53 : (2 : Nat) ^ 53 = 2147483648 * 2 ^ 22 := by rfl
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    exact Nat.lt_of_lt_of_le hm (by rw [h53]; exact Nat.mul_le_mul_left _ hp)

set_option maxHeartbeats 2000000 in
/-- **`tobj_core_trunc_bits` refines `truncBitsM`** (exponent at most that of 2^31). -/
theorem trunc_bits_run (bits : Nat) (m : Mem) (ro : Bool) (hb : bits < 2 ^ 64)
    (hex : bits / 4503599627370496 &&& 2047 ≤ 1053) :
    ∃ l, ∀ n, 50 ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.int u64 bits], m, ro⟩ Gen.tobj_core_trunc_bits.body =
      .ok (.ret (some (.int ⟨32, true⟩ (truncBitsM bits))), ⟨l, m, ro⟩) := by
  have hlt := truncBitsM_lt bits hex
  have hm2047 : bits / 4503599627370496 &&& 2047 < 2048 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  by_cases hlo : bits / 4503599627370496 &&& 2047 < 1023
  · have h0 : truncBitsM bits = 0 := by simp [truncBitsM, hlo]
    rw [h0]
    apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
    mc_simp [Gen.tobj_core_trunc_bits, hlo]
    rfl
  · apply Exists.intro; intro n hn
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 50 := ⟨n - 50, by omega⟩
    have hk : 1023 ≤ bits / 4503599627370496 &&& 2047 := by omega
    have hsub : (bits / 4503599627370496 &&& 2047) - 1023 ≤ 52 := by omega
    have h1 : truncBitsM bits = (bits &&& 4503599627370495 ||| 4503599627370496) /
        2 ^ (52 - ((bits / 4503599627370496 &&& 2047) - 1023)) := by simp [truncBitsM, hlo]
    rw [h1] at hlt ⊢
    mc_simp [Gen.tobj_core_trunc_bits, hlo, hk, hsub]
    rfl

set_option maxHeartbeats 2000000 in
/-- **`tobj_core_trunc_int` refines `truncBitsM`** (for a double below 2^31). -/
theorem trunc_int_run (x : Nat) (m : Mem) (hx : x < 2 ^ 64) (hex : x / 4503599627370496 &&& 2047 ≤ 1053)
    (hs : Scr8 m) :
    ∃ K s', (∀ n, K ≤ n →
      execStmt Gen.prog n ⟨frameLocals [0] [.f64 x], m, false⟩ Gen.tobj_core_trunc_int.body =
      .ok (.ret (some (.int ⟨32, true⟩ (truncBitsM x))), s')) ∧
      (∀ b, b ≠ 1001 → b ≠ 1002 → s'.mem b = m b) ∧ Scr8 s'.mem := by
  obtain ⟨⟨D, hD, hDl⟩, ⟨B, hB, hBl⟩⟩ := hs
  have hs1 := store_int_cell m 1001 0 0 ⟨64, false⟩ D hD (by simp [IntTy.bytes]; omega)
  let M1 := m.upd 1001 (splice D 0 (encodeLE 8 0))
  have hM1b : M1 1002 = some B := by simp [M1, Mem.upd, hB]
  have hs2 := store_f64_cell M1 1002 0 x B hM1b (by omega)
  let M2 := M1.upd 1002 (splice B 0 (encodeLE 8 x))
  have hM2d : M2 1001 = some (splice D 0 (encodeLE 8 0)) := by simp [M2, M1, Mem.upd]
  have hM2b : M2 1002 = some (splice B 0 (encodeLE 8 x)) := by simp [M2, Mem.upd]
  obtain ⟨K, s1, hmc, hd1, hfr⟩ := memcpy8_run M2 1001 1002 _ _ (by decide) hM2d hM2b
    (by rw [splice_length' D 0 8 0 (by omega)]; omega) (by rw [splice_length' B 0 8 _ (by omega)]; omega)
  rw [take8_splice B _ hBl] at hd1
  have hcell := cell_splice_same (splice D 0 (encodeLE 8 0)) 0 8 x
    (by rw [splice_length' D 0 8 0 (by omega)]; omega) (by simpa using hx)
  have hld := load_int_cell s1.mem 1001 0 x ⟨64, false⟩ _ hd1 hcell
  obtain ⟨lt, ht⟩ := trunc_bits_run x s1.mem true hx hex
  refine ⟨K + 400, ⟨(frameLocals [0] [.f64 x]).upd 3 (.int ⟨32, true⟩ (truncBitsM x)), s1.mem, false⟩,
    fun n hn => ?_, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 400 := ⟨n - K - 400, by omega⟩
    simp only [M2, M1, IntTy.bytes] at hs2 hmc
    mc_simp [Gen.tobj_core_trunc_int, hs1, hs2, hmc, hld, ht, IntTy.bytes]
  · intro b h1 h2
    rw [hfr b h1]; simp [M2, M1, Mem.upd, h1, h2]
  · refine ⟨⟨_, hd1, ?_⟩, ⟨splice B 0 (encodeLE 8 x), by rw [hfr 1002 (by decide)]; exact hM2b, ?_⟩⟩
    · rw [splice_length _ _ _ (by rw [splice_length' D 0 8 0 (by omega)]; simp; omega),
        splice_length' D 0 8 0 (by omega)]; exact hDl
    · rw [splice_length' B 0 8 _ (by omega)]; exact hBl

end Obj.Core
