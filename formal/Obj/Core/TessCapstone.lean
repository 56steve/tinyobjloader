import Obj.Core.TessFacesStep
import Obj.C.Proofs.ObjTessCoreF5
/-!
# Capstone: the polygon core discharges the batch loop's oracle

`faces_run` (TessFacesStep.lean) assumes `Hyp.hcore`: for every memory
satisfying `PolyPre`, the call `tobj_tess_polygon_core_f(&desc, &res)` behaves
per `CoreSpec`. Here `core_spec_of` derives `CoreSpec` (plus a valid tessellation in the
per-face triangle buffer) from `core_f_polygon_refines`.

The numeric side conditions of the polygon theorem (non-NaN intermediates,
ε bounds) are genuine preconditions on the face's coordinates; they are
bundled as `PolyNum`.
-/
namespace Obj.Core
open Obj.C Obj.C.Proofs

/-! ## Bytes -/

theorem encodeLE_decodeLE_of_length : ∀ (c : Block) (k : Nat), c.length = k → encodeLE k (decodeLE c) = c
  | [], 0, _ => rfl
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | x :: xs, k + 1, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [encodeLE, decodeLE]
    have hx : x.toNat < 256 := x.toNat_lt
    have e1 : (x.toNat + 256 * decodeLE xs) % 256 = x.toNat := by omega
    have e2 : (x.toNat + 256 * decodeLE xs) / 256 = decodeLE xs := by omega
    rw [e1, e2, encodeLE_decodeLE_of_length xs k h]
    simp

theorem cell4_length (B : Block) (t : Nat) (h : t * 4 + 4 ≤ B.length) : (cell4 B t).length = 4 := by
  simp only [cell4, List.length_take, List.length_drop]; omega

/-- The widened value of the `t`-th f32 cell. -/
def gpOf (B : Block) (t : Nat) : Nat := F32.toF64 (decodeLE (cell4 B t))

theorem load_f32_cell (M : Mem) (b : Nat) (B : Block) (hm : M b = some B) (t : Nat)
    (h : t * 4 + 4 ≤ B.length) : load M .f32 (.ptr b (t * 4)) = .ok (.f64 (gpOf B t)) := by
  unfold load
  simp only [Ty.size, readBytes, hm, if_pos h, Res.bind_eq, Res.bind_ok]
  rfl

theorem ptsLoadF_of (M : Mem) (b : Nat) (B : Block) (hm : M b = some B) :
    PtsLoadF M b B (gpOf B) := fun t ht => load_f32_cell M b B hm t ht

/-! ## Numeric preconditions of the polygon theorem (flags = 0, so the Newell normal is used) -/

section
variable (gp : Nat → Nat) (n : Nat)

def pn1 : Nat := (newellFold gp n (0, 0, 0) n).1
def pn2 : Nat := (newellFold gp n (0, 0, 0) n).2.1
def pn3 : Nat := (newellFold gp n (0, 0, 0) n).2.2
def plen2 : Nat := F64.addBits (F64.addBits (F64.mulBits (pn1 gp n) (pn1 gp n)) (F64.mulBits (pn2 gp n) (pn2 gp n)))
  (F64.mulBits (pn3 gp n) (pn3 gp n))
def pthr : Nat := F64.mulBits (F64.mulBits
    (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))
    (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))) relNBits
def pB : Bool := isFiniteBits (plen2 gp n) && decide (f64Key (plen2 gp n) > f64Key (pthr gp n)) &&
  decide (f64Key (plen2 gp n) > f64Key 0)
def pg : Nat → Nat × Nat := projPt gp (pn1 gp n) (pn2 gp n) (pn3 gp n) n (pB gp n)

/-- The face's coordinates keep every floating-point intermediate of the core well defined. -/
def PolyNum : Prop :=
  f64IsNaN (plen2 gp n) = false ∧ f64IsNaN (pthr gp n) = false ∧
  f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.1
    (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).1) = false ∧
  f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.1
    (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.1) = false ∧
  f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.2
    (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.1) = false ∧
  (n ≤ 4 → ∀ i, (pg gp n i).1 < 2 ^ 64 ∧ (pg gp n i).2 < 2 ^ 64) ∧
  (n ≤ 4 → ∀ i, f64IsNaN (dabsBits (pg gp n i).1) = false) ∧
  (n ≤ 4 → ∀ i, f64IsNaN (dabsBits (pg gp n i).2) = false) ∧
  (n = 4 → f64IsNaN (dabsBits (orient2dGen (pg gp n 0).1 (pg gp n 0).2 (pg gp n 1).1 (pg gp n 1).2
    (pg gp n 2).1 (pg gp n 2).2)) = false) ∧
  (n = 4 → f64IsNaN (dabsBits (orient2dGen (pg gp n 0).1 (pg gp n 0).2 (pg gp n 2).1 (pg gp n 2).2
    (pg gp n 3).1 (pg gp n 3).2)) = false) ∧
  (n = 4 → f64IsNaN (dabsBits (orient2dGen (pg gp n 1).1 (pg gp n 1).2 (pg gp n 2).1 (pg gp n 2).2
    (pg gp n 3).1 (pg gp n 3).2)) = false) ∧
  (n = 4 → f64IsNaN (dabsBits (orient2dGen (pg gp n 1).1 (pg gp n 1).2 (pg gp n 3).1 (pg gp n 3).2
    (pg gp n 0).1 (pg gp n 0).2)) = false) ∧
  (n = 4 → f64IsNaN (n4Eps (pg gp n)) = false) ∧
  (5 ≤ n → ∀ j, j < n → f64IsNaN (dabsBits ((pg gp n j).1 % 2 ^ 64)) = false) ∧
  (5 ≤ n → ∀ j, j < n → f64IsNaN (dabsBits ((pg gp n j).2 % 2 ^ 64)) = false) ∧
  (5 ≤ n → l3ProjectedEpsilonValue (fun i => (pg gp n i).1 % 2 ^ 64) (fun i => (pg gp n i).2 % 2 ^ 64) n < 2 ^ 64) ∧
  (5 ≤ n → ∀ r, r ≤ 2 → F64.mulBits (l3ProjectedEpsilonValue (fun i => (pg gp n i).1 % 2 ^ 64)
    (fun i => (pg gp n i).2 % 2 ^ 64) n) (l3EpsSel r) < 2 ^ 64)
end

theorem gpOf_not_nan (B : Block) (hB : RingFin B) (h4 : B.length % 4 = 0) (i : Nat) :
    f64IsNaN (gpOf B i) = false := by
  by_cases hi : i * 4 + 4 ≤ B.length
  · have := hB i hi
    unfold FinCell isFiniteBits at this
    unfold gpOf
    revert this; cases f64IsNaN (F32.toF64 (decodeLE (cell4 B i))) <;> simp
  · have e : cell4 B i = [] := by
      unfold cell4; rw [List.drop_eq_nil_of_le (by omega)]; rfl
    unfold gpOf; rw [e]; decide

section
variable (M : Mem) (D RB RBK K13 K04 SB OB : Block) (ringb sb ob ss n : Nat)

set_option maxHeartbeats 16000000 in
/-- **The polygon core satisfies `CoreSpec`** (and for n ≥ 5 leaves a valid
tessellation in the per-face triangle buffer `ob`, for every n ≥ 4). -/
theorem core_spec_of (hD : 72 ≤ D.length) (hDc : ∀ c ∈ descCells ringb n ob sb ss, Cell D c.1 c.2.1 c.2.2)
    (hRB : M ringb = some RB) (hRBl : 12 * n ≤ RB.length) (hRB4 : RB.length % 4 = 0) (hRf : RingFin RB)
    (hRBK : M 1011 = some RBK) (hRBKl : 20 ≤ RBK.length)
    (hK13 : M 1013 = some K13) (hK13l : K13.length = 4) (hK04 : M 1004 = some K04) (hK04l : K04.length = 4)
    (hSB : M sb = some SB) (hSBl : scratchRef n ≤ SB.length) (hSBl' : SB.length < 4294967296)
    (hOB : M ob = some OB) (hOBl : 12 * (n - 2) ≤ OB.length)
    (hss : scratchRef n ≤ ss) (hss64 : ss < 2 ^ 64)
    (hn4 : 4 ≤ n) (hn : 3 * n < 2 ^ 31)
    (hrgb : ringb < 4294967295) (hobb : ob < 4294967295) (hsbb : sb < 4294967295)
    (hd : ringb ≠ 1010 ∧ ringb ≠ 1011 ∧ ringb ≠ 1013 ∧ ringb ≠ 1004 ∧ ringb ≠ sb ∧ ringb ≠ ob ∧
      sb ≠ 1010 ∧ sb ≠ 1011 ∧ sb ≠ 1013 ∧ sb ≠ 1004 ∧ ob ≠ 1010 ∧ ob ≠ 1011 ∧ ob ≠ 1013 ∧ ob ≠ 1004 ∧ ob ≠ sb)
    (hnum : PolyNum (gpOf RB) n) :
    ∃ v s', CoreSpec M sb ob n D v s' ∧
      (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts) := by
  have a_dl : 64 ≤ D.length := by omega
  have a_n3 : 3 ≤ n := by omega
  have a_nlt : n < 4294967296 := by omega
  have a_3n : 3 * n < 4294967296 := by omega
  have a_3n2 : 3 * n + 2 < 4294967296 := by omega
  have a_pbl : 4 * (3 * n) ≤ RB.length := by omega
  have a_c : 3 * (n - 2) < 4294967296 := by omega
  have a_cb : (n - 2) * 3 ≤ 3 * (n - 2) := by omega
  have a_ns : n < 2147483648 := by omega
  have a_gl : 24 ≤ RB.length := by omega
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15⟩ := hd
  obtain ⟨hnL, hnT, hsp0, hsp1, hsp2, hbits34, hx34, hy34, hn012, hn023, hn123, hn130, hneps, hx5, hy5, hed5,
    hEps5⟩ := hnum
  have c0 := hDc (0, 8, ptrPack (.ptr ringb 0)) (by simp [descCells])
  have c8 := hDc (8, 4, n) (by simp [descCells])
  have c16 := hDc (16, 8, ptrPack (.ptr ringb 0)) (by simp [descCells])
  have c24 := hDc (24, 4, 0) (by simp [descCells])
  have c32 := hDc (32, 8, ptrPack (.ptr ob 0)) (by simp [descCells])
  have c40 := hDc (40, 4, 3 * (n - 2)) (by simp [descCells])
  have c48 := hDc (48, 8, ptrPack (.ptr sb 0)) (by simp [descCells])
  have c56 := hDc (56, 8, ss) (by simp [descCells])
  simp only at c0 c8 c16 c24 c32 c40 c48 c56
  have u : ∀ b, b ≠ 1010 → (M.upd 1010 D) b = M b := fun b hb => Mem.upd_ne _ _ hb
  have m_rb : (M.upd 1010 D) ringb = some RB := by rw [u _ d1, hRB]
  have m_db : (M.upd 1010 D) 1010 = some D := Mem.upd_same _ _ _
  have m_sb : (M.upd 1010 D) sb = some SB := by rw [u _ d7, hSB]
  have m_rk : (M.upd 1010 D) 1011 = some RBK := by rw [u _ (by decide), hRBK]
  have m_ob : (M.upd 1010 D) ob = some OB := by rw [u _ d11, hOB]
  have m_13 : (M.upd 1010 D) 1013 = some (encodeLE 4 (decodeLE K13)) := by
    rw [u _ (by decide), hK13, encodeLE_decodeLE_of_length K13 4 hK13l]
  have m_04 : (M.upd 1010 D) 1004 = some (encodeLE 4 (decodeLE K04)) := by
    rw [u _ (by decide), hK04, encodeLE_decodeLE_of_length K04 4 hK04l]
  have hpl : PtsLoadF (M.upd 1010 D) ringb RB (gpOf RB) := ptsLoadF_of _ _ _ m_rb
  have a_fin : ∀ i, i < 3 * n → isFiniteBits (gpOf RB i) = true := fun i hi => hRf i (by omega)
  have a_gld : ∀ t, t < 3 → load (M.upd 1010 D) .f32 (.ptr ringb (t * 4)) = .ok (.f64 (gpOf RB t)) :=
    fun t ht => hpl t (by omega)
  have a_n1 : pn1 (gpOf RB) n = if ((0 : Nat) &&& 4) != 0 then gpOf RB 0 else (newellFold (gpOf RB) n (0, 0, 0) n).1 := by
    simp [pn1]
  have a_n2 : pn2 (gpOf RB) n = if ((0 : Nat) &&& 4) != 0 then gpOf RB 1 else (newellFold (gpOf RB) n (0, 0, 0) n).2.1 := by
    simp [pn2]
  have a_n3' : pn3 (gpOf RB) n = if ((0 : Nat) &&& 4) != 0 then gpOf RB 2 else (newellFold (gpOf RB) n (0, 0, 0) n).2.2 := by
    simp [pn3]
  obtain ⟨st, s', hex, hst, -, -, h5, hfr⟩ := core_f_polygon_refines
    (s := ⟨frameLocals [0, 1] [.ptr 1010 0, .ptr 1011 0], M.upd 1010 D, false⟩)
    (db := 1010) (rb := 1011) (pb := ringb) (ob := ob) (oo := 0) (sb := sb) (cs := ss) (n := n)
    (c := 3 * (n - 2)) (f := 0) (kk := decodeLE K13) (dblk := D) (rblk := RBK) (pblk := RB) (sblk := SB)
    (oblk := OB) (gp := gpOf RB) (gn := gpOf RB) (B := pB (gpOf RB) n)
    (l0 := rfl) (l1 := rfl) (hdb := m_db) (hdl := a_dl) (hpts := c0.2.1) (hpbb := hrgb)
    (hnb := c8.2.1) (hn3 := a_n3) (hnlt := a_nlt) (hn3big := a_3n) (hn3big2 := a_3n2)
    (hpb := m_rb) (hpbl := a_pbl)
    (hfin := a_fin)
    (hout := c32.2.1) (hob := hobb) (hoo := by decide) (hcap := c40.2.1) (hclt := a_c) (hcbig := a_cb)
    (hsptr := c48.2.1) (hsb := hsbb) (hscap := c56.2.1) (hcsb := hss64) (hcs := hss) (hsbrb := d8)
    (hsblk := hSBl) (hsblkLt := hSBl') (hs := m_sb) (hrb := m_rk)
    (hrl := hRBKl) (hne := by decide) (hpbrb := d2) (hro := rfl) (hnSigned := a_ns)
    (hobb := m_ob) (hpts_all := hpl)
    (hkb := m_13)
    (hk1004 := ⟨_, m_04⟩)
    (hdb1004 := by decide) (hne1013 := d13) (hdb1013 := by decide) (hpb1013 := d3) (hsb1013 := d9)
    (hrb1013 := by decide) (hrbob := Ne.symm d12) (hrbCnt := by decide) (hobsb := d15) (hdbsb := Ne.symm d7)
    (hpbsb := d5) (hObCounter := d14) (hCounterScratch := Ne.symm d10) (hoo0 := rfl) (hflags := c24.2.1)
    (hflt := by decide) (gb := ringb) (gblk := RB) (n1 := pn1 (gpOf RB) n) (n2 := pn2 (gpOf RB) n)
    (n3 := pn3 (gpOf RB) n) (len2 := plen2 (gpOf RB) n) (thresh := pthr (gpOf RB) n)
    (hnorm := c16.2.1) (hgbb := hrgb) (hn1 := a_n1) (hn2 := a_n2) (hn3' := a_n3')
    (hlen2 := rfl) (hthr := rfl) (hB := rfl) (hmg := m_rb) (hglen := a_gl)
    (hgload := a_gld) (hgbsb := d5) (hgbrb := d2)
    (hfinAll := gpOf_not_nan RB hRf hRB4) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2)
    (hlenob := hOBl) (g := pg (gpOf RB) n) (hg := rfl) (hbits34 := hbits34) (hx34 := hx34) (hy34 := hy34)
    (hn012' := hn012) (hn023' := hn023) (hn123' := hn123) (hn130' := hn130) (hneps' := hneps)
    (hx5 := hx5) (hy5 := hy5) (hed5 := hed5) (hEps5 := hEps5)
  refine ⟨_, s', ⟨hex, ?_, hfr hn4, ?_⟩, h5 hn4⟩
  · split <;> omega
  · obtain ⟨K, hK⟩ := hex
    obtain ⟨F, hF, hFl⟩ := shape_get (Obj.C.exec_shape Gen.prog _ _ _ _ _ (hK K (le_refl _)))
      (show (M.upd 1010 D) ob = some OB by rw [u _ d11, hOB])
    refine ⟨F, hF, ?_⟩
    rw [hFl]
    have hle : ∀ v, faceNtri v n ≤ n - 2 := fun v => by unfold faceNtri; split <;> omega
    exact (Nat.mul_le_mul_left 12 (hle _)).trans hOBl
end



end Obj.Core
