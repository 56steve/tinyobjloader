import Obj.Core.TessBatch
import Obj.Core.TessFacesArms
import Obj.C.Shape
import Obj.Core.ParseTop
import Obj.Core.Env
import Obj.Core.RingFin
/-!
# The batch tessellator loop `tobj_tess_faces_f`

Each arm of the per-face dispatch (`faceTri_f` / `faceFan_f` / `faceP_f`, see
`TessFacesArms.lean`) is proved separately; the loop invariant then records
the per-face results (`FaceRes`) and the output blocks as byte-write chains.
-/
namespace Obj.Core
open Obj.C

/-- u32-cell writes as byte writes. -/
def wB (ws : List (Nat × Nat × Nat)) : List (Nat × Block) := ws.map fun w => (w.1, encodeLE w.2.1 w.2.2)

theorem spliceW_eq_spliceB (B : Block) : ∀ ws, spliceW B ws = spliceB B (wB ws)
  | [] => rfl
  | (o, k, v) :: ws => by simp only [spliceW, wB, List.map_cons, spliceB]; exact spliceW_eq_spliceB _ ws

theorem gatherW_bound' (P : Block) (cv : Nat → Nat) (t : Nat) :
    ∀ w ∈ gatherW P cv t, w.1 + w.2.length ≤ 12 * t := by
  induction t with
  | zero => simp [gatherW]
  | succ t ih =>
    intro w hw
    simp only [gatherW, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · have := ih w hw; omega
    · have := List.length_take_le (3 * 4) (P.drop ((3 * cv t) * 4)); simp only; omega

theorem mem_eq_upd (M : Mem) (b : Nat) (B : Block) (h : M b = some B) : M = M.upd b B := by
  funext x; by_cases hx : x = b
  · subst hx; simp [h]
  · simp [Mem.upd, hx]

section
variable (L : Locals) (M : Mem) (O NT ST : Block) (outb ntb stb k fi : Nat)

set_option maxHeartbeats 16000000 in
/-- The triangle arm: `out[k..k+3) = 0,1,2`, `out_ntri[f] = 1`, `out_status[f] = OK`. -/
theorem tri_run (l12 : L 12 = some (.ptr outb 0)) (l14 : L 14 = some (.ptr ntb 0)) (l15 : L 15 = some (.ptr stb 0))
    (l17 : L 17 = some (.int u64 k)) (l19 : L 19 = some (.int u64 fi))
    (hO : M outb = some O) (hNT : M ntb = some NT) (hST : M stb = some ST)
    (hOl : (k + 3) * 4 ≤ O.length) (hNTl : fi * 4 + 4 ≤ NT.length) (hSTl : fi + 1 ≤ ST.length)
    (hk : k + 3 < 2 ^ 60) (hfi : fi < 2 ^ 60) (hon : outb ≠ ntb) (hos : outb ≠ stb) (hns : ntb ≠ stb) :
    ∃ K, ∀ j, K ≤ j → execStmt Gen.prog j ⟨L, M, false⟩ faceTri_f = .ok (.normal, ⟨L,
      ((M.upd outb (spliceB O (wB [(k * 4, 4, 0), ((k + 1) * 4, 4, 1), ((k + 2) * 4, 4, 2)]))).upd ntb
        (splice NT (fi * 4) (encodeLE 4 1))).upd stb (splice ST fi (encodeLE 1 0)), false⟩) := by
  obtain ⟨X1, hX1, hl1⟩ : ∃ X, X = splice O (k * 4) (encodeLE 4 0) ∧ X.length = O.length :=
    ⟨_, rfl, splice_length' _ _ _ _ (by omega)⟩
  obtain ⟨X2, hX2, hl2⟩ : ∃ X, X = splice X1 ((k + 1) * 4) (encodeLE 4 1) ∧ X.length = O.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega)]; exact hl1⟩
  obtain ⟨X3, hX3, hl3⟩ : ∃ X, X = splice X2 ((k + 2) * 4) (encodeLE 4 2) ∧ X.length = O.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega)]; exact hl2⟩
  have hfin : spliceB O (wB [(k * 4, 4, 0), ((k + 1) * 4, 4, 1), ((k + 2) * 4, 4, 2)]) = X3 := by
    rw [hX3, hX2, hX1]; rfl
  have s1 : store (M.upd outb O) (.int ⟨32, false⟩) (.ptr outb (k * 4)) (.int ⟨32, false⟩ 0) = .ok (M.upd outb X1) := by
    rw [hX1]; exact store_int_upd M outb _ ⟨32, false⟩ 0 O (by simp; omega)
  have s2 : store (M.upd outb X1) (.int ⟨32, false⟩) (.ptr outb ((k + 1) * 4)) (.int ⟨32, false⟩ 1) = .ok (M.upd outb X2) := by
    rw [hX2]; exact store_int_upd M outb _ ⟨32, false⟩ 1 X1 (by simp; omega)
  have s3 : store (M.upd outb X2) (.int ⟨32, false⟩) (.ptr outb ((k + 2) * 4)) (.int ⟨32, false⟩ 2) = .ok (M.upd outb X3) := by
    rw [hX3]; exact store_int_upd M outb _ ⟨32, false⟩ 2 X2 (by simp; omega)
  have p1 : ptrAddN (M.upd outb O) (.ptr outb 0) (k * 4) = .ok (.ptr outb (k * 4)) := by
    rw [ptrAddN_upd M outb 0 _ O (by omega)]; simp
  have p2 : ptrAddN (M.upd outb X1) (.ptr outb 0) ((k + 1) * 4) = .ok (.ptr outb ((k + 1) * 4)) := by
    rw [ptrAddN_upd M outb 0 _ X1 (by omega)]; simp
  have p3 : ptrAddN (M.upd outb X2) (.ptr outb 0) ((k + 2) * 4) = .ok (.ptr outb ((k + 2) * 4)) := by
    rw [ptrAddN_upd M outb 0 _ X2 (by omega)]; simp
  have hN3 : (M.upd outb X3) ntb = some NT := by rw [Mem.upd_ne _ _ (Ne.symm hon), hNT]
  have pN : ptrAddN (M.upd outb X3) (.ptr ntb 0) (fi * 4) = .ok (.ptr ntb (fi * 4)) := by
    rw [ptrAddN_ptr _ ntb 0 _ NT hN3 (by omega)]; simp
  have sN : store (M.upd outb X3) (.int ⟨32, false⟩) (.ptr ntb (fi * 4)) (.int ⟨32, false⟩ 1) =
      .ok ((M.upd outb X3).upd ntb (splice NT (fi * 4) (encodeLE 4 1))) :=
    store_int_cell _ ntb (fi * 4) 1 ⟨32, false⟩ NT hN3 (by simp [IntTy.bytes]; omega)
  have hS4 : ((M.upd outb X3).upd ntb (splice NT (fi * 4) (encodeLE 4 1))) stb = some ST := by
    rw [Mem.upd_ne _ _ (Ne.symm hns), Mem.upd_ne _ _ (Ne.symm hos), hST]
  have pS : ptrAddN ((M.upd outb X3).upd ntb (splice NT (fi * 4) (encodeLE 4 1))) (.ptr stb 0) fi = .ok (.ptr stb fi) := by
    rw [ptrAddN_ptr _ stb 0 _ ST hS4 (by omega)]; simp
  have sS : store ((M.upd outb X3).upd ntb (splice NT (fi * 4) (encodeLE 4 1))) (.int ⟨8, false⟩) (.ptr stb fi)
      (.int ⟨8, false⟩ 0) = .ok (((M.upd outb X3).upd ntb (splice NT (fi * 4) (encodeLE 4 1))).upd stb
        (splice ST fi (encodeLE 1 0))) :=
    store_int_cell _ stb fi 0 ⟨8, false⟩ ST hS4 (by simp [IntTy.bytes]; omega)
  have hk0 : k % 18446744073709551616 = k := Nat.mod_eq_of_lt (by omega)
  have hk1 : (k + 1) % 18446744073709551616 = k + 1 := Nat.mod_eq_of_lt (by omega)
  have hk2 : (k + 2) % 18446744073709551616 = k + 2 := Nat.mod_eq_of_lt (by omega)
  refine ⟨40, fun j hj => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 40 := ⟨j - 40, by omega⟩
  rw [hfin, mem_eq_upd M outb O hO]
  mc_simp [faceTri_f, l12, l14, l15, l17, l19, hk0, hk1, hk2, p1, p2, p3, s1, s2, s3, pN, sN, pS, sS]

set_option maxHeartbeats 16000000 in
/-- The fan arm (`posok == 0`): `fan_fill`, `out_ntri[f] = ntri`, `out_status[f] = FAN`. -/
theorem fan_run (ntri : Nat) (l12 : L 12 = some (.ptr outb 0)) (l14 : L 14 = some (.ptr ntb 0))
    (l15 : L 15 = some (.ptr stb 0)) (l17 : L 17 = some (.int u64 k)) (l19 : L 19 = some (.int u64 fi))
    (l21 : L 21 = some (.int ⟨32, false⟩ ntri))
    (hO : M outb = some O) (hNT : M ntb = some NT) (hST : M stb = some ST)
    (hOl : 4 * (k + 3 * ntri) ≤ O.length) (hNTl : fi * 4 + 4 ≤ NT.length) (hSTl : fi + 1 ≤ ST.length)
    (hn : 3 * ntri + 6 < 2 ^ 32) (hk : k + 3 * ntri < 2 ^ 60) (hfi : fi < 2 ^ 60)
    (hon : outb ≠ ntb) (hos : outb ≠ stb) (hns : ntb ≠ stb) :
    ∃ K, ∀ j, K ≤ j → execStmt Gen.prog j ⟨L, M, false⟩ faceFan_f = .ok (.normal, ⟨L,
      ((M.upd outb (spliceB O (wB (fanW k ntri)))).upd ntb
        (splice NT (fi * 4) (encodeLE 4 ntri))).upd stb (splice ST fi (encodeLE 1 3)), false⟩) := by
  obtain ⟨Kf, sf, hexf, hmf⟩ := fan_fill_run M outb O hO k ntri hOl hn hk
  have hX := spliceW_len O (fanW k ntri) (fun w hw => (fanW_bound k ntri w hw).trans hOl)
  generalize hXd : spliceW O (fanW k ntri) = X at hmf hX
  have hN3 : (M.upd outb X) ntb = some NT := by rw [Mem.upd_ne _ _ (Ne.symm hon), hNT]
  have pN : ptrAddN (M.upd outb X) (.ptr ntb 0) (fi * 4) = .ok (.ptr ntb (fi * 4)) := by
    rw [ptrAddN_ptr _ ntb 0 _ NT hN3 (by omega)]; simp
  have sN : store (M.upd outb X) (.int ⟨32, false⟩) (.ptr ntb (fi * 4)) (.int ⟨32, false⟩ ntri) =
      .ok ((M.upd outb X).upd ntb (splice NT (fi * 4) (encodeLE 4 ntri))) :=
    store_int_cell _ ntb (fi * 4) ntri ⟨32, false⟩ NT hN3 (by simp [IntTy.bytes]; omega)
  have hS4 : ((M.upd outb X).upd ntb (splice NT (fi * 4) (encodeLE 4 ntri))) stb = some ST := by
    rw [Mem.upd_ne _ _ (Ne.symm hns), Mem.upd_ne _ _ (Ne.symm hos), hST]
  have pS : ptrAddN ((M.upd outb X).upd ntb (splice NT (fi * 4) (encodeLE 4 ntri))) (.ptr stb 0) fi = .ok (.ptr stb fi) := by
    rw [ptrAddN_ptr _ stb 0 _ ST hS4 (by omega)]; simp
  have sS : store ((M.upd outb X).upd ntb (splice NT (fi * 4) (encodeLE 4 ntri))) (.int ⟨8, false⟩) (.ptr stb fi)
      (.int ⟨8, false⟩ 3) = .ok (((M.upd outb X).upd ntb (splice NT (fi * 4) (encodeLE 4 ntri))).upd stb
        (splice ST fi (encodeLE 1 3))) :=
    store_int_cell _ stb fi 3 ⟨8, false⟩ ST hS4 (by simp [IntTy.bytes]; omega)
  have hexf' : ∀ j, Kf ≤ j → execStmt Gen.prog j ⟨frameLocals [0, 1, 2] [.ptr outb 0, .int u64 k,
      .int ⟨32, false⟩ ntri], M, false⟩ Gen.tobj_tess_fan_fill_f.body = .ok (.normal, sf) := hexf
  refine ⟨Kf + 40, fun j hj => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + Kf + 40 := ⟨j - (Kf + 40), by omega⟩
  rw [← spliceW_eq_spliceB, hXd]
  mc_simp [faceFan_f, l12, l14, l15, l17, l19, l21, hexf', hmf, pN, sN, pS, sS]
end

theorem ne_neg1_zero : binInt .ne ⟨32, true⟩ (.int ⟨32, true⟩ 4294967295) (.int ⟨32, true⟩ 0) = .ok (boolVal true) := by
  simp [binInt, IntTy.toInt, IntTy.modulus, boolVal, intOf]
theorem ne_zero_zero : binInt .ne ⟨32, true⟩ (.int ⟨32, true⟩ 0) (.int ⟨32, true⟩ 0) = .ok (boolVal false) := by
  simp [binInt, IntTy.toInt, IntTy.modulus, boolVal, intOf]

section
variable (L : Locals) (M : Mem) (pb cb ringb outb sb ob ntb stb : Nat) (P CB R D0 O NT ST : Block)
  (npts cs c n ringcap k ss fi : Nat) (cv : Nat → Nat)

set_option maxHeartbeats 16000000 in
/-- The polygon arm: capacity check, `gather`, `face_poly`. -/
theorem poly_run
    (l0 : L 0 = some (.ptr pb 0)) (l1 : L 1 = some (.int u64 npts)) (l2 : L 2 = some (.ptr cb 0))
    (l3 : L 3 = some (.int u64 cs)) (l7 : L 7 = some (.ptr ringb 0)) (l8 : L 8 = some (.int u64 ringcap))
    (l9 : L 9 = some (.ptr sb 0)) (l10 : L 10 = some (.int u64 ss)) (l11 : L 11 = some (.ptr ob 0))
    (l12 : L 12 = some (.ptr outb 0)) (l14 : L 14 = some (.ptr ntb 0)) (l15 : L 15 = some (.ptr stb 0))
    (l17 : L 17 = some (.int u64 k)) (l18 : L 18 = some (.int u64 c)) (l19 : L 19 = some (.int u64 fi))
    (l20 : L 20 = some (.int ⟨32, false⟩ n))
    (hP : M pb = some P) (hC : M cb = some CB) (hR : M ringb = some R) (hD0 : M 1010 = some D0)
    (hO : M outb = some O) (hNT : M ntb = some NT) (hST : M stb = some ST)
    (hrp : ringb ≠ pb) (hrc : ringb ≠ cb)
    (hcells : ∀ j, j < n → Cell CB (((c + j) * cs) * 4) 4 (cv j))
    (hpts : ∀ j, j < n → CvOk npts (cv j) → (3 * cv j) * 4 + 12 ≤ P.length)
    (hRl : 4 * ringcap ≤ R.length) (hb : (c + n) * cs < 2 ^ 60) (hc64 : c + n < 2 ^ 60) (hnp : npts < 2 ^ 60)
    (hD0l : 72 ≤ D0.length) (hOl : k * 4 + 12 * (n - 2) ≤ O.length) (hNTl : fi * 4 + 4 ≤ NT.length)
    (hSTl : fi + 1 ≤ ST.length)
    (hn4 : 4 ≤ n) (hn : 3 * n < 2 ^ 31) (hk : k < 2 ^ 60) (hfi : fi < 2 ^ 60) (hss : ss < 2 ^ 64)
    (hrc64 : ringcap < 2 ^ 60)
    (hrgb : ringb < 4294967295) (hobb : ob < 4294967295) (hsbb : sb < 4294967295)
    (hdis : ∀ b, b = outb ∨ b = ntb ∨ b = stb → b ≠ 1010 ∧ b ≠ 1011 ∧ b ≠ 1013 ∧ b ≠ 1004 ∧ b ≠ ob ∧ b ≠ sb)
    (hdisr : outb ≠ ringb ∧ ntb ≠ ringb ∧ stb ≠ ringb ∧ ringb ≠ 1010)
    (hrd : ringb ≠ 1011 ∧ ringb ≠ 1013 ∧ ringb ≠ 1004 ∧ ringb ≠ ob ∧ ringb ≠ sb)
    (hon : outb ≠ ntb) (hos : outb ≠ stb) (hns : ntb ≠ stb)
    (vF : Block → Nat) (sF : Block → State)
    (hcore : 3 * n ≤ ringcap → (∀ j, j < n → CvOk npts (cv j)) → ∀ D, D.length = D0.length →
      (∀ c ∈ descCells ringb n ob sb ss, Cell D c.1 c.2.1 c.2.2) →
      CoreSpec (M.upd ringb (spliceB R (gatherW P cv n))) sb ob n D (vF D) (sF D)) :
    ∃ o K s', (∀ j, K ≤ j → execStmt Gen.prog j ⟨L, M, false⟩ faceP_f = .ok (o, s')) ∧
      (o = .ret (some (.int ⟨32, true⟩ 4294967295)) ∨
       (o = .normal ∧ (∀ i, i < 22 → s'.locals i = L i) ∧ s'.ro = false ∧ 3 * n ≤ ringcap ∧
        (∀ j, j < n → CvOk npts (cv j)) ∧ s'.mem ringb = some (spliceB R (gatherW P cv n)) ∧
        ∃ D, D.length = D0.length ∧ (∀ c ∈ descCells ringb n ob sb ss, Cell D c.1 c.2.1 c.2.2) ∧ vF D ≠ 3 ∧
          ∀ F, (sF D).mem ob = some F →
            s'.mem outb = some (splice O (k * 4) (F.take (12 * faceNtri (vF D) n))) ∧
            s'.mem ntb = some (splice NT (fi * 4) (encodeLE 4 (faceNtri (vF D) n))) ∧
            s'.mem stb = some (splice ST fi (encodeLE 1 (faceSt (vF D)))) ∧
            (∀ b, b ≠ outb → b ≠ ntb → b ≠ stb → b ≠ 1010 → b ≠ 1011 → b ≠ 1013 → b ≠ 1004 → b ≠ ob →
              b ≠ sb → b ≠ ringb → s'.mem b = M b))) := by
  have h3n : 3 * n % 18446744073709551616 = 3 * n := Nat.mod_eq_of_lt (by omega)
  have hn64 : n % 18446744073709551616 = n := Nat.mod_eq_of_lt (by omega)
  by_cases hcap : ringcap < 3 * n
  · refine ⟨_, 20, ⟨L, M, false⟩, fun j hj => ?_, Or.inl rfl⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 20 := ⟨j - 20, by omega⟩
    mc_simp [faceP_f, l8, l20, h3n, hn64, hcap]
  have hRl' : 12 * n ≤ R.length := by omega
  obtain ⟨Kg, sg, hexg, hmg⟩ := gather_run M pb cb ringb P CB R npts cs c n cv hP hC hR hrp hrc hcells hpts hRl'
    hb hc64 hn hnp
  by_cases hok : ∀ j, j < n → CvOk npts (cv j)
  · have hexg' : ∀ j, Kg ≤ j → execStmt Gen.prog j ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr pb 0, .int u64 npts,
        .ptr cb 0, .int u64 cs, .int u64 c, .int ⟨32, false⟩ n, .ptr ringb 0], M, false⟩ Gen.tobj_tess_gather_f.body =
        .ok (.ret (some (.int ⟨32, true⟩ 0)), sg) := fun j hj => by rw [hexg j hj, if_pos hok]
    have hsg := hmg hok
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hdisr
    have hM2 : ∀ b, b ≠ ringb → (M.upd ringb (spliceB R (gatherW P cv n))) b = M b := fun b hb => Mem.upd_ne _ _ hb
    obtain ⟨D, Kp, s2, hDl, hDc, hexp, hpost⟩ := face_poly_run (M.upd ringb (spliceB R (gatherW P cv n))) ringb outb sb
      ob ntb stb D0 O NT ST n k ss fi (by rw [hM2 _ (Ne.symm hr4), hD0]) hD0l (by rw [hM2 _ hr1, hO])
      (by rw [hM2 _ hr2, hNT]) (by rw [hM2 _ hr3, hST]) hOl hNTl hSTl hn4 hn hk hfi hss hrgb hobb hsbb hdis hon hos hns
      vF sF (hcore (by omega) hok)
    have hexp' := hexp
    by_cases h3 : vF D = 3
    · simp only [h3, if_true] at hexp'
      refine ⟨_, Kg + Kp + 40, ⟨(L.upd 22 (.int ⟨32, true⟩ 0)).upd 23 (.int ⟨32, true⟩ 4294967295), s2.mem, false⟩,
        fun j hj => ?_, Or.inl rfl⟩
      obtain ⟨j, rfl⟩ : ∃ i, j = i + Kg + Kp + 40 := ⟨j - (Kg + Kp + 40), by omega⟩
      mc_simp [faceP_f, l0, l1, l2, l3, l7, l8, l9, l10, l11, l12, l14, l15, l17, l18, l19, l20, h3n, hn64, hcap,
        hexg', hsg, hexp', ne_neg1_zero, ne_zero_zero]
    · simp only [h3, if_false] at hexp'
      refine ⟨_, Kg + Kp + 40, ⟨(L.upd 22 (.int ⟨32, true⟩ 0)).upd 23 (.int ⟨32, true⟩ 0), s2.mem, false⟩,
        fun j hj => ?_, Or.inr ⟨rfl, fun i hi => ?_, rfl, by omega, hok, ?_, D, hDl, hDc, h3, fun F hF => ?_⟩⟩
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + Kg + Kp + 40 := ⟨j - (Kg + Kp + 40), by omega⟩
        mc_simp [faceP_f, l0, l1, l2, l3, l7, l8, l9, l10, l11, l12, l14, l15, l17, l18, l19, l20, h3n, hn64, hcap,
          hexg', hsg, hexp', ne_neg1_zero, ne_zero_zero]
      · show ((L.upd 22 _).upd 23 _) i = L i
        mc_simp
      · obtain ⟨-, -, -, F, hFm, -⟩ := hcore (by omega) hok D hDl hDc
        obtain ⟨-, -, -, o4⟩ := hpost h3 F hFm
        show s2.mem ringb = _
        rw [o4 ringb (Ne.symm hr1) (Ne.symm hr2) (Ne.symm hr3) hr4 hrd.1 hrd.2.1 hrd.2.2.1 hrd.2.2.2.1 hrd.2.2.2.2,
          Mem.upd_same]
      · obtain ⟨o1, o2, o3, o4⟩ := hpost h3 F hF
        refine ⟨o1, o2, o3, fun b b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 => ?_⟩
        show s2.mem b = M b
        rw [o4 b b1 b2 b3 b4 b5 b6 b7 b8 b9, hM2 b b10]
  · have hexg' : ∀ j, Kg ≤ j → execStmt Gen.prog j ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr pb 0, .int u64 npts,
        .ptr cb 0, .int u64 cs, .int u64 c, .int ⟨32, false⟩ n, .ptr ringb 0], M, false⟩ Gen.tobj_tess_gather_f.body =
        .ok (.ret (some (.int ⟨32, true⟩ 4294967295)), sg) := fun j hj => by rw [hexg j hj, if_neg hok]
    refine ⟨_, Kg + 30, ⟨L.upd 22 (.int ⟨32, true⟩ 4294967295), sg.mem, false⟩, fun j hj => ?_, Or.inl rfl⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + Kg + 30 := ⟨j - (Kg + 30), by omega⟩
    mc_simp [faceP_f, l0, l1, l2, l3, l7, l8, l18, l20, h3n, hn64, hcap, hexg', ne_neg1_zero]
end

/-! ## The batch loop -/

/-- One face's effect: byte writes into `out`, its triangle count and status byte. -/
structure FaceRes where
  ws : List (Nat × Block)
  ntri : Nat
  st : Nat

/-- Words written to `out` by the faces `rs`. -/
def kOf (rs : List FaceRes) : Nat := (rs.map fun r => 3 * r.ntri).sum
/-- First corner of face `j`. -/
def cStart (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => cStart a j + a j
theorem cStart_mono (a : Nat → Nat) {i j : Nat} (h : i ≤ j) : cStart a i ≤ cStart a j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_refl _
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (by omega)).trans (by simp [cStart])
    · rw [h']
def outW (rs : List FaceRes) : List (Nat × Block) := rs.flatMap FaceRes.ws
def ntW : List FaceRes → Nat → List (Nat × Block)
  | [], _ => []
  | r :: rs, j => (j * 4, encodeLE 4 r.ntri) :: ntW rs (j + 1)
def stW : List FaceRes → Nat → List (Nat × Block)
  | [], _ => []
  | r :: rs, j => (j, encodeLE 1 r.st) :: stW rs (j + 1)

theorem kOf_snoc (rs : List FaceRes) (r : FaceRes) : kOf (rs ++ [r]) = kOf rs + 3 * r.ntri := by
  simp [kOf]
theorem outW_snoc (rs : List FaceRes) (r : FaceRes) : outW (rs ++ [r]) = outW rs ++ r.ws := by
  simp [outW]
theorem ntW_snoc (r : FaceRes) : ∀ (rs : List FaceRes) (j : Nat),
    ntW (rs ++ [r]) j = ntW rs j ++ [((j + rs.length) * 4, encodeLE 4 r.ntri)]
  | [], j => by simp [ntW]
  | r' :: rs, j => by
    have h : j + 1 + rs.length = j + (rs.length + 1) := by omega
    simp [ntW, ntW_snoc r rs (j + 1), h]
theorem stW_snoc (r : FaceRes) : ∀ (rs : List FaceRes) (j : Nat),
    stW (rs ++ [r]) j = stW rs j ++ [(j + rs.length, encodeLE 1 r.st)]
  | [], j => by simp [stW]
  | r' :: rs, j => by
    have h : j + 1 + rs.length = j + (rs.length + 1) := by omega
    simp [stW, stW_snoc r rs (j + 1), h]

/-- The batch's blocks, sizes, inputs (as functions) and the polygon-core oracle. -/
structure FCtx where
  m0 : Mem
  pb : Nat
  cb : Nat
  ab : Nat
  qb : Nat
  ringb : Nat
  sb : Nat
  ob : Nat
  outb : Nat
  ntb : Nat
  stb : Nat
  cntb : Nat
  P : Block
  CB : Block
  AB : Block
  QB : Block
  O0 : Block
  NT0 : Block
  ST0 : Block
  npts : Nat
  cs : Nat
  nf : Nat
  ringcap : Nat
  ss : Nat
  outcap : Nat
  ncor : Nat
  D0len : Nat
  a : Nat → Nat
  q : Nat → Nat
  cv : Nat → Nat
  vF : Nat → Mem → Block → Nat
  sF : Nat → Mem → Block → State

namespace FCtx
variable (X : FCtx)

/-- The fixed parameters of `tobj_tess_faces_f` (locals 0‥16). -/
def FLoc (L : Locals) : Prop :=
  L 0 = some (.ptr X.pb 0) ∧ L 1 = some (.int u64 X.npts) ∧ L 2 = some (.ptr X.cb 0) ∧
  L 3 = some (.int u64 X.cs) ∧ L 4 = some (.ptr X.ab 0) ∧ L 5 = some (.ptr X.qb 0) ∧
  L 6 = some (.int u64 X.nf) ∧ L 7 = some (.ptr X.ringb 0) ∧ L 8 = some (.int u64 X.ringcap) ∧
  L 9 = some (.ptr X.sb 0) ∧ L 10 = some (.int u64 X.ss) ∧ L 11 = some (.ptr X.ob 0) ∧
  L 12 = some (.ptr X.outb 0) ∧ L 13 = some (.int u64 X.outcap) ∧ L 14 = some (.ptr X.ntb 0) ∧
  L 15 = some (.ptr X.stb 0) ∧ L 16 = some (.ptr X.cntb 0)

/-- The input blocks are untouched. -/
def Inputs (M : Mem) : Prop := M X.pb = some X.P ∧ M X.cb = some X.CB ∧ M X.ab = some X.AB ∧ M X.qb = some X.QB

/-- Memory right before `face_poly` for face `j`: same shape, inputs intact, ring = face `j`'s points. -/
def PolyPre (j : Nat) (M : Mem) : Prop :=
  Obj.C.Shape X.m0 M ∧ X.Inputs M ∧
    ∃ R, M X.ringb = some (spliceB R (gatherW X.P (fun i => X.cv (cStart X.a j + i)) (X.a j))) ∧
      RingFin (spliceB R (gatherW X.P (fun i => X.cv (cStart X.a j + i)) (X.a j)))

/-- Face `j`, written at word `k`, produced `r`. -/
def FaceOK (j k : Nat) (r : FaceRes) : Prop :=
  (X.a j = 3 ∧ r = ⟨wB [(k * 4, 4, 0), ((k + 1) * 4, 4, 1), ((k + 2) * 4, 4, 2)], 1, 0⟩) ∨
  (4 ≤ X.a j ∧ X.q j = 0 ∧ r = ⟨wB (fanW k (X.a j - 2)), X.a j - 2, 3⟩) ∨
  (4 ≤ X.a j ∧ X.q j ≠ 0 ∧ ∃ M D F, X.PolyPre j M ∧ D.length = X.D0len ∧
    (∀ c ∈ descCells X.ringb (X.a j) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2) ∧ X.vF j M D ≠ 3 ∧
    (X.sF j M D).mem X.ob = some F ∧
    r = ⟨[(k * 4, F.take (12 * faceNtri (X.vF j M D) (X.a j)))], faceNtri (X.vF j M D) (X.a j),
      faceSt (X.vF j M D)⟩)

def FacesOK (rs : List FaceRes) : Prop := ∀ j (h : j < rs.length), X.FaceOK j (kOf (rs.take j)) rs[j]

/-- Loop invariant after the faces `rs`. -/
def InvR (rs : List FaceRes) (s : State) : Prop :=
  X.FLoc s.locals ∧ s.locals 17 = some (.int u64 (kOf rs)) ∧
  s.locals 18 = some (.int u64 (cStart X.a rs.length)) ∧ s.locals 19 = some (.int u64 rs.length) ∧
  rs.length ≤ X.nf ∧ kOf rs ≤ X.outcap ∧ s.ro = false ∧ X.FacesOK rs ∧ Obj.C.Shape X.m0 s.mem ∧ X.Inputs s.mem ∧
  s.mem X.cntb = X.m0 X.cntb ∧ s.mem X.outb = some (spliceB X.O0 (outW rs)) ∧
  s.mem X.ntb = some (spliceB X.NT0 (ntW rs 0)) ∧ s.mem X.stb = some (spliceB X.ST0 (stW rs 0)) ∧
  (∃ R, s.mem X.ringb = some R ∧ RingFin R)

def Inv (s : State) : Prop := ∃ rs, X.InvR rs s
def Post (s : State) : Prop := ∃ rs, X.InvR rs s ∧ rs.length = X.nf
def PostR (v : Option Val) (_s : State) : Prop := v = some (.int ⟨32, true⟩ 4294967295)
def μ (s : State) : Nat :=
  match s.locals 19 with
  | some (.int _ f) => X.nf - f
  | _ => 0

/-- Hypotheses on the batch's inputs (everything but the core oracle). -/
structure BaseHyp : Prop where
  hP : X.m0 X.pb = some X.P
  hC : X.m0 X.cb = some X.CB
  hA : X.m0 X.ab = some X.AB
  hQ : X.m0 X.qb = some X.QB
  hO : X.m0 X.outb = some X.O0
  hNT : X.m0 X.ntb = some X.NT0
  hST : X.m0 X.stb = some X.ST0
  hR : ∃ R, X.m0 X.ringb = some R ∧ 4 * X.ringcap ≤ R.length ∧ RingFin R
  hPfin : RingFin X.P
  hring : X.ringb ≠ 1011 ∧ X.ringb ≠ 1013 ∧ X.ringb ≠ 1004 ∧ X.ringb ≠ X.ob ∧ X.ringb ≠ X.sb
  hD : ∃ D, X.m0 1010 = some D ∧ D.length = X.D0len
  hD72 : 72 ≤ X.D0len
  hAc : ∀ j, j < X.nf → Cell X.AB (j * 4) 4 (X.a j)
  hQc : ∀ j, j < X.nf → Cell X.QB j 1 (X.q j)
  hCc : ∀ i, i < X.ncor → Cell X.CB ((i * X.cs) * 4) 4 (X.cv i)
  hcor : cStart X.a X.nf ≤ X.ncor
  hPl : 12 * X.npts ≤ X.P.length
  hOl : 4 * X.outcap ≤ X.O0.length
  hNTl : 4 * X.nf ≤ X.NT0.length
  hSTl : X.nf ≤ X.ST0.length
  hncs : X.ncor * X.cs < 2 ^ 60
  hncor : X.ncor < 2 ^ 60
  hnf : X.nf < 2 ^ 60
  hnpts : X.npts < 2 ^ 60
  hocap : X.outcap < 2 ^ 60
  hrcap : X.ringcap < 2 ^ 60
  hss : X.ss < 2 ^ 64
  har : ∀ j, j < X.nf → 3 * X.a j < 2 ^ 31
  hrgb : X.ringb < 4294967295
  hobb : X.ob < 4294967295
  hsbb : X.sb < 4294967295
  hdis : ∀ b, b = X.outb ∨ b = X.ntb ∨ b = X.stb →
    b ≠ 1010 ∧ b ≠ 1011 ∧ b ≠ 1013 ∧ b ≠ 1004 ∧ b ≠ X.ob ∧ b ≠ X.sb ∧ b ≠ X.ringb
  hr1010 : X.ringb ≠ 1010
  hon : X.outb ≠ X.ntb
  hos : X.outb ≠ X.stb
  hns : X.ntb ≠ X.stb
  hstat : ∀ b, b = X.pb ∨ b = X.cb ∨ b = X.ab ∨ b = X.qb ∨ b = X.cntb →
    b ≠ X.ringb ∧ b ≠ X.outb ∧ b ≠ X.ntb ∧ b ≠ X.stb ∧ b ≠ 1010 ∧ b ≠ 1011 ∧ b ≠ 1013 ∧ b ≠ 1004 ∧
      b ≠ X.ob ∧ b ≠ X.sb

/-- All hypotheses, including the polygon-core oracle `hcore`. -/
structure Hyp : Prop extends X.BaseHyp where
  hcore : ∀ j M, j < X.nf → 4 ≤ X.a j → X.q j ≠ 0 → X.PolyPre j M → ∀ D, D.length = X.D0len →
    (∀ c ∈ descCells X.ringb (X.a j) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2) →
    CoreSpec M X.sb X.ob (X.a j) D (X.vF j M D) (X.sF j M D)

end FCtx

namespace FCtx
variable (X : FCtx)

theorem facesOK_snoc (rs : List FaceRes) (r : FaceRes) (hok : X.FacesOK rs)
    (hr : X.FaceOK rs.length (kOf rs) r) : X.FacesOK (rs ++ [r]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · have := hok j hj
    rw [List.take_append_of_le_length (by omega), List.getElem_append_left hj]
    exact this
  · rw [List.take_append_of_le_length (le_refl _), List.take_length, List.getElem_append_right (le_refl _)]
    simpa using hr

/-- Re-establishing the invariant after one face. -/
theorem inv_next (rs : List FaceRes) (r : FaceRes) (L : Locals) (M : Mem)
    (hL : X.FLoc L) (l17 : L 17 = some (.int u64 (kOf rs + 3 * r.ntri)))
    (l18 : L 18 = some (.int u64 (cStart X.a rs.length + X.a rs.length)))
    (l19 : L 19 = some (.int u64 (rs.length + 1))) (hlt : rs.length < X.nf)
    (hkc : kOf rs + 3 * r.ntri ≤ X.outcap) (hok : X.FacesOK rs) (hr : X.FaceOK rs.length (kOf rs) r)
    (hsh : Obj.C.Shape X.m0 M) (hin : X.Inputs M) (hcnt : M X.cntb = X.m0 X.cntb)
    (hout : M X.outb = some (spliceB (spliceB X.O0 (outW rs)) r.ws))
    (hnt : M X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 r.ntri)))
    (hst : M X.stb = some (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 r.st)))
    (hrg : ∃ R, M X.ringb = some R ∧ RingFin R) :
    X.InvR (rs ++ [r]) ⟨L, M, false⟩ := by
  have hlen1 : (rs ++ [r]).length = rs.length + 1 := by simp
  refine ⟨hL, by rw [kOf_snoc]; exact l17, by rw [hlen1, cStart]; exact l18, by rw [hlen1]; exact l19,
    by rw [hlen1]; omega, by rw [kOf_snoc]; exact hkc, rfl, X.facesOK_snoc rs r hok hr, hsh, hin, hcnt,
    ?_, ?_, ?_, hrg⟩
  · show M X.outb = _
    rw [outW_snoc, spliceB_append]; exact hout
  · show M X.ntb = _
    rw [ntW_snoc, spliceB_append, hnt]; simp [spliceB]
  · show M X.stb = _
    rw [stW_snoc, spliceB_append, hst]; simp [spliceB]
end FCtx

end Obj.Core
