import Obj.Core.TessFacesStep
import Obj.Core.RingFinD
/-! # The batch loop `tobj_tess_faces_d` (double precision), derived from the `_f` proofs -/
namespace Obj.Core
open Obj.C

theorem gatherWd_bound' (P : Block) (cv : Nat → Nat) (t : Nat) :
    ∀ w ∈ gatherWd P cv t, w.1 + w.2.length ≤ 24 * t := by
  induction t with
  | zero => simp [gatherWd]
  | succ t ih =>
    intro w hw
    simp only [gatherWd, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · have := ih w hw; omega
    · have := List.length_take_le (3 * 8) (P.drop ((3 * cv t) * 8)); simp only; omega

section
variable (L : Locals) (M : Mem) (O NT ST : Block) (outb ntb stb k fi : Nat)
set_option maxHeartbeats 16000000 in
/-- The fan arm (`posok == 0`): `fan_fill`, `out_ntri[f] = ntri`, `out_status[f] = FAN`. -/
theorem fan_run_d (ntri : Nat) (l12 : L 12 = some (.ptr outb 0)) (l14 : L 14 = some (.ptr ntb 0))
    (l15 : L 15 = some (.ptr stb 0)) (l17 : L 17 = some (.int u64 k)) (l19 : L 19 = some (.int u64 fi))
    (l21 : L 21 = some (.int ⟨32, false⟩ ntri))
    (hO : M outb = some O) (hNT : M ntb = some NT) (hST : M stb = some ST)
    (hOl : 4 * (k + 3 * ntri) ≤ O.length) (hNTl : fi * 4 + 4 ≤ NT.length) (hSTl : fi + 1 ≤ ST.length)
    (hn : 3 * ntri + 6 < 2 ^ 32) (hk : k + 3 * ntri < 2 ^ 60) (hfi : fi < 2 ^ 60)
    (hon : outb ≠ ntb) (hos : outb ≠ stb) (hns : ntb ≠ stb) :
    ∃ K, ∀ j, K ≤ j → execStmt Gen.prog j ⟨L, M, false⟩ faceFan_d = .ok (.normal, ⟨L,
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
      .int ⟨32, false⟩ ntri], M, false⟩ Gen.tobj_tess_fan_fill_d.body = .ok (.normal, sf) := hexf
  refine ⟨Kf + 40, fun j hj => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ i, j = i + Kf + 40 := ⟨j - (Kf + 40), by omega⟩
  rw [← spliceW_eq_spliceB, hXd]
  mc_simp [faceFan_d, l12, l14, l15, l17, l19, l21, hexf', hmf, pN, sN, pS, sS]

/-- The triangle arm is the same statement in both precisions. -/
theorem tri_run_d (l12 : L 12 = some (.ptr outb 0)) (l14 : L 14 = some (.ptr ntb 0)) (l15 : L 15 = some (.ptr stb 0))
    (l17 : L 17 = some (.int u64 k)) (l19 : L 19 = some (.int u64 fi))
    (hO : M outb = some O) (hNT : M ntb = some NT) (hST : M stb = some ST)
    (hOl : (k + 3) * 4 ≤ O.length) (hNTl : fi * 4 + 4 ≤ NT.length) (hSTl : fi + 1 ≤ ST.length)
    (hk : k + 3 < 2 ^ 60) (hfi : fi < 2 ^ 60) (hon : outb ≠ ntb) (hos : outb ≠ stb) (hns : ntb ≠ stb) :
    ∃ K, ∀ j, K ≤ j → execStmt Gen.prog j ⟨L, M, false⟩ faceTri_d = .ok (.normal, ⟨L,
      ((M.upd outb (spliceB O (wB [(k * 4, 4, 0), ((k + 1) * 4, 4, 1), ((k + 2) * 4, 4, 2)]))).upd ntb
        (splice NT (fi * 4) (encodeLE 4 1))).upd stb (splice ST fi (encodeLE 1 0)), false⟩) :=
  tri_run L M O NT ST outb ntb stb k fi l12 l14 l15 l17 l19 hO hNT hST hOl hNTl hSTl hk hfi hon hos hns
end

section
variable (L : Locals) (M : Mem) (pb cb ringb outb sb ob ntb stb : Nat) (P CB R D0 O NT ST : Block)
  (npts cs c n ringcap k ss fi : Nat) (cv : Nat → Nat)

set_option maxHeartbeats 16000000 in
/-- The polygon arm: capacity check, `gather`, `face_poly`. -/
theorem poly_run_d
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
    (hpts : ∀ j, j < n → CvOk npts (cv j) → (3 * cv j) * 8 + 24 ≤ P.length)
    (hRl : 8 * ringcap ≤ R.length) (hb : (c + n) * cs < 2 ^ 60) (hc64 : c + n < 2 ^ 60) (hnp : npts < 2 ^ 60)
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
      CoreSpecD (M.upd ringb (spliceB R (gatherWd P cv n))) sb ob n D (vF D) (sF D)) :
    ∃ o K s', (∀ j, K ≤ j → execStmt Gen.prog j ⟨L, M, false⟩ faceP_d = .ok (o, s')) ∧
      (o = .ret (some (.int ⟨32, true⟩ 4294967295)) ∨
       (o = .normal ∧ (∀ i, i < 22 → s'.locals i = L i) ∧ s'.ro = false ∧ 3 * n ≤ ringcap ∧
        (∀ j, j < n → CvOk npts (cv j)) ∧ s'.mem ringb = some (spliceB R (gatherWd P cv n)) ∧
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
    mc_simp [faceP_d, l8, l20, h3n, hn64, hcap]
  have hRl' : 24 * n ≤ R.length := by omega
  obtain ⟨Kg, sg, hexg, hmg⟩ := gather_run_d M pb cb ringb P CB R npts cs c n cv hP hC hR hrp hrc hcells hpts hRl'
    hb hc64 hn hnp
  by_cases hok : ∀ j, j < n → CvOk npts (cv j)
  · have hexg' : ∀ j, Kg ≤ j → execStmt Gen.prog j ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr pb 0, .int u64 npts,
        .ptr cb 0, .int u64 cs, .int u64 c, .int ⟨32, false⟩ n, .ptr ringb 0], M, false⟩ Gen.tobj_tess_gather_d.body =
        .ok (.ret (some (.int ⟨32, true⟩ 0)), sg) := fun j hj => by rw [hexg j hj, if_pos hok]
    have hsg := hmg hok
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hdisr
    have hM2 : ∀ b, b ≠ ringb → (M.upd ringb (spliceB R (gatherWd P cv n))) b = M b := fun b hb => Mem.upd_ne _ _ hb
    obtain ⟨D, Kp, s2, hDl, hDc, hexp, hpost⟩ := face_poly_run_d (M.upd ringb (spliceB R (gatherWd P cv n))) ringb outb sb
      ob ntb stb D0 O NT ST n k ss fi (by rw [hM2 _ (Ne.symm hr4), hD0]) hD0l (by rw [hM2 _ hr1, hO])
      (by rw [hM2 _ hr2, hNT]) (by rw [hM2 _ hr3, hST]) hOl hNTl hSTl hn4 hn hk hfi hss hrgb hobb hsbb hdis hon hos hns
      vF sF (hcore (by omega) hok)
    have hexp' := hexp
    by_cases h3 : vF D = 3
    · simp only [h3, if_true] at hexp'
      refine ⟨_, Kg + Kp + 40, ⟨(L.upd 22 (.int ⟨32, true⟩ 0)).upd 23 (.int ⟨32, true⟩ 4294967295), s2.mem, false⟩,
        fun j hj => ?_, Or.inl rfl⟩
      obtain ⟨j, rfl⟩ : ∃ i, j = i + Kg + Kp + 40 := ⟨j - (Kg + Kp + 40), by omega⟩
      mc_simp [faceP_d, l0, l1, l2, l3, l7, l8, l9, l10, l11, l12, l14, l15, l17, l18, l19, l20, h3n, hn64, hcap,
        hexg', hsg, hexp', ne_neg1_zero, ne_zero_zero]
    · simp only [h3, if_false] at hexp'
      refine ⟨_, Kg + Kp + 40, ⟨(L.upd 22 (.int ⟨32, true⟩ 0)).upd 23 (.int ⟨32, true⟩ 0), s2.mem, false⟩,
        fun j hj => ?_, Or.inr ⟨rfl, fun i hi => ?_, rfl, by omega, hok, ?_, D, hDl, hDc, h3, fun F hF => ?_⟩⟩
      · obtain ⟨j, rfl⟩ : ∃ i, j = i + Kg + Kp + 40 := ⟨j - (Kg + Kp + 40), by omega⟩
        mc_simp [faceP_d, l0, l1, l2, l3, l7, l8, l9, l10, l11, l12, l14, l15, l17, l18, l19, l20, h3n, hn64, hcap,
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
        .ptr cb 0, .int u64 cs, .int u64 c, .int ⟨32, false⟩ n, .ptr ringb 0], M, false⟩ Gen.tobj_tess_gather_d.body =
        .ok (.ret (some (.int ⟨32, true⟩ 4294967295)), sg) := fun j hj => by rw [hexg j hj, if_neg hok]
    refine ⟨_, Kg + 30, ⟨L.upd 22 (.int ⟨32, true⟩ 4294967295), sg.mem, false⟩, fun j hj => ?_, Or.inl rfl⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + Kg + 30 := ⟨j - (Kg + 30), by omega⟩
    mc_simp [faceP_d, l0, l1, l2, l3, l7, l8, l18, l20, h3n, hn64, hcap, hexg', ne_neg1_zero]
end

namespace FCtx
variable (X : FCtx)

/-- Memory right before `face_poly` for face `j`: same shape, inputs intact, ring = face `j`'s points. -/
def PolyPreD (j : Nat) (M : Mem) : Prop :=
  Obj.C.Shape X.m0 M ∧ X.Inputs M ∧
    ∃ R, M X.ringb = some (spliceB R (gatherWd X.P (fun i => X.cv (cStart X.a j + i)) (X.a j))) ∧
      RingFinD (spliceB R (gatherWd X.P (fun i => X.cv (cStart X.a j + i)) (X.a j)))

/-- Face `j`, written at word `k`, produced `r`. -/
def FaceOKD (j k : Nat) (r : FaceRes) : Prop :=
  (X.a j = 3 ∧ r = ⟨wB [(k * 4, 4, 0), ((k + 1) * 4, 4, 1), ((k + 2) * 4, 4, 2)], 1, 0⟩) ∨
  (4 ≤ X.a j ∧ X.q j = 0 ∧ r = ⟨wB (fanW k (X.a j - 2)), X.a j - 2, 3⟩) ∨
  (4 ≤ X.a j ∧ X.q j ≠ 0 ∧ ∃ M D F, X.PolyPreD j M ∧ D.length = X.D0len ∧
    (∀ c ∈ descCells X.ringb (X.a j) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2) ∧ X.vF j M D ≠ 3 ∧
    (X.sF j M D).mem X.ob = some F ∧
    r = ⟨[(k * 4, F.take (12 * faceNtri (X.vF j M D) (X.a j)))], faceNtri (X.vF j M D) (X.a j),
      faceSt (X.vF j M D)⟩)

def FacesOKD (rs : List FaceRes) : Prop := ∀ j (h : j < rs.length), X.FaceOKD j (kOf (rs.take j)) rs[j]

/-- Loop invariant after the faces `rs`. -/
def InvRD (rs : List FaceRes) (s : State) : Prop :=
  X.FLoc s.locals ∧ s.locals 17 = some (.int u64 (kOf rs)) ∧
  s.locals 18 = some (.int u64 (cStart X.a rs.length)) ∧ s.locals 19 = some (.int u64 rs.length) ∧
  rs.length ≤ X.nf ∧ kOf rs ≤ X.outcap ∧ s.ro = false ∧ X.FacesOKD rs ∧ Obj.C.Shape X.m0 s.mem ∧ X.Inputs s.mem ∧
  s.mem X.cntb = X.m0 X.cntb ∧ s.mem X.outb = some (spliceB X.O0 (outW rs)) ∧
  s.mem X.ntb = some (spliceB X.NT0 (ntW rs 0)) ∧ s.mem X.stb = some (spliceB X.ST0 (stW rs 0)) ∧
  (∃ R, s.mem X.ringb = some R ∧ RingFinD R)

def InvD (s : State) : Prop := ∃ rs, X.InvRD rs s
def PostD (s : State) : Prop := ∃ rs, X.InvRD rs s ∧ rs.length = X.nf

/-- Hypotheses on the batch's inputs (everything but the core oracle). -/
structure BaseHypD : Prop where
  hP : X.m0 X.pb = some X.P
  hC : X.m0 X.cb = some X.CB
  hA : X.m0 X.ab = some X.AB
  hQ : X.m0 X.qb = some X.QB
  hO : X.m0 X.outb = some X.O0
  hNT : X.m0 X.ntb = some X.NT0
  hST : X.m0 X.stb = some X.ST0
  hR : ∃ R, X.m0 X.ringb = some R ∧ 8 * X.ringcap ≤ R.length ∧ RingFinD R
  hPfin : RingFinD X.P
  hring : X.ringb ≠ 1011 ∧ X.ringb ≠ 1013 ∧ X.ringb ≠ 1004 ∧ X.ringb ≠ X.ob ∧ X.ringb ≠ X.sb
  hD : ∃ D, X.m0 1010 = some D ∧ D.length = X.D0len
  hD72 : 72 ≤ X.D0len
  hAc : ∀ j, j < X.nf → Cell X.AB (j * 4) 4 (X.a j)
  hQc : ∀ j, j < X.nf → Cell X.QB j 1 (X.q j)
  hCc : ∀ i, i < X.ncor → Cell X.CB ((i * X.cs) * 4) 4 (X.cv i)
  hcor : cStart X.a X.nf ≤ X.ncor
  hPl : 24 * X.npts ≤ X.P.length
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
structure HypD : Prop extends X.BaseHypD where
  hcore : ∀ j M, j < X.nf → 4 ≤ X.a j → X.q j ≠ 0 → X.PolyPreD j M → ∀ D, D.length = X.D0len →
    (∀ c ∈ descCells X.ringb (X.a j) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2) →
    CoreSpecD M X.sb X.ob (X.a j) D (X.vF j M D) (X.sF j M D)

end FCtx

namespace FCtx
variable (X : FCtx)

theorem facesOK_snoc_d (rs : List FaceRes) (r : FaceRes) (hok : X.FacesOKD rs)
    (hr : X.FaceOKD rs.length (kOf rs) r) : X.FacesOKD (rs ++ [r]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · have := hok j hj
    rw [List.take_append_of_le_length (by omega), List.getElem_append_left hj]
    exact this
  · rw [List.take_append_of_le_length (le_refl _), List.take_length, List.getElem_append_right (le_refl _)]
    simpa using hr

/-- Re-establishing the invariant after one face. -/
theorem inv_next_d (rs : List FaceRes) (r : FaceRes) (L : Locals) (M : Mem)
    (hL : X.FLoc L) (l17 : L 17 = some (.int u64 (kOf rs + 3 * r.ntri)))
    (l18 : L 18 = some (.int u64 (cStart X.a rs.length + X.a rs.length)))
    (l19 : L 19 = some (.int u64 (rs.length + 1))) (hlt : rs.length < X.nf)
    (hkc : kOf rs + 3 * r.ntri ≤ X.outcap) (hok : X.FacesOKD rs) (hr : X.FaceOKD rs.length (kOf rs) r)
    (hsh : Obj.C.Shape X.m0 M) (hin : X.Inputs M) (hcnt : M X.cntb = X.m0 X.cntb)
    (hout : M X.outb = some (spliceB (spliceB X.O0 (outW rs)) r.ws))
    (hnt : M X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 r.ntri)))
    (hst : M X.stb = some (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 r.st)))
    (hrg : ∃ R, M X.ringb = some R ∧ RingFinD R) :
    X.InvRD (rs ++ [r]) ⟨L, M, false⟩ := by
  have hlen1 : (rs ++ [r]).length = rs.length + 1 := by simp
  refine ⟨hL, by rw [kOf_snoc]; exact l17, by rw [hlen1, cStart]; exact l18, by rw [hlen1]; exact l19,
    by rw [hlen1]; omega, by rw [kOf_snoc]; exact hkc, rfl, X.facesOK_snoc_d rs r hok hr, hsh, hin, hcnt,
    ?_, ?_, ?_, hrg⟩
  · show M X.outb = _
    rw [outW_snoc, spliceB_append]; exact hout
  · show M X.ntb = _
    rw [ntW_snoc, spliceB_append, hnt]; simp [spliceB]
  · show M X.stb = _
    rw [stW_snoc, spliceB_append, hst]; simp [spliceB]
end FCtx

namespace FCtx
variable (X : FCtx)

set_option maxHeartbeats 32000000 in
/-- The polygon arm succeeded: finish the iteration (reload `ntri`, advance, re-establish `Inv`). -/
theorem poly_tail_d (h : X.HypD) (rs : List FaceRes) (s : State) (hs : X.InvRD rs s) (hlt : rs.length < X.nf)
    (h3 : ¬ X.a rs.length < 3) (hcap : ¬ X.outcap < kOf rs + 3 * (X.a rs.length - 2)) (hn3 : ¬ X.a rs.length = 3)
    (hq : ¬ X.q rs.length = 0) (M2 : Mem) (D F : Block) (v Kp : Nat) (sP : State)
    (hPx : ∀ j, Kp ≤ j → execStmt Gen.prog j ⟨(s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
      (.int ⟨32, false⟩ (X.a rs.length - 2)), s.mem, false⟩ faceP_d = .ok (.normal, sP))
    (hloc : ∀ i, i < 22 → sP.locals i = ((s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
      (.int ⟨32, false⟩ (X.a rs.length - 2))) i) (hroP : sP.ro = false)
    (hpre : X.PolyPreD rs.length M2) (hDl : D.length = X.D0len)
    (hDc : ∀ c ∈ descCells X.ringb (X.a rs.length) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2)
    (hvF : X.vF rs.length M2 D = v) (hv3 : v ≠ 3) (hFm : (X.sF rs.length M2 D).mem X.ob = some F)
    (o1 : sP.mem X.outb = some (splice (spliceB X.O0 (outW rs)) (kOf rs * 4) (F.take (12 * faceNtri v (X.a rs.length)))))
    (o2 : sP.mem X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 (faceNtri v (X.a rs.length)))))
    (o3 : sP.mem X.stb = some (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 (faceSt v))))
    (o4 : ∀ b, b ≠ X.outb → b ≠ X.ntb → b ≠ X.stb → b ≠ 1010 → b ≠ 1011 → b ≠ 1013 → b ≠ 1004 → b ≠ X.ob →
      b ≠ X.sb → b ≠ X.ringb → sP.mem b = s.mem b)
    (hrgP : ∃ R, sP.mem X.ringb = some R ∧ RingFinD R) :
    ∃ K s', ∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_d) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep facesLoop_d) = .ok (.normal, s')) ∧
        X.InvD s' ∧ X.μ s' < X.μ s := by
  have h4 : 4 ≤ X.a rs.length := by omega
  obtain ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩ := hs
  have hL' := hL
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hL'
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnfb := h.hnf
  have hocb := h.hocap
  have hnf64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  have hAf := h.hAc _ hlt
  have pA : ptrAddN s.mem (.ptr X.ab 0) (rs.length * 4) = .ok (.ptr X.ab (rs.length * 4)) := by
    rw [ptrAddN_ptr s.mem X.ab 0 _ X.AB hin.2.2.1 (by have := hAf.1; omega)]; simp
  have lA : load s.mem (.int ⟨32, false⟩) (.ptr X.ab (rs.length * 4)) = .ok (.int ⟨32, false⟩ (X.a rs.length)) :=
    load_int_cell s.mem X.ab _ _ ⟨32, false⟩ X.AB hin.2.2.1 hAf
  have hn2 : (if 2 ≤ X.a rs.length then X.a rs.length - 2 else 0) = X.a rs.length - 2 := if_pos (by omega)
  have har := h.har _ hlt
  have hm1 : (X.a rs.length - 2) % 18446744073709551616 = X.a rs.length - 2 := Nat.mod_eq_of_lt (by omega)
  have hm2 : 3 * (X.a rs.length - 2) % 18446744073709551616 = 3 * (X.a rs.length - 2) := Nat.mod_eq_of_lt (by omega)
  have hm3 : (kOf rs + 3 * (X.a rs.length - 2)) % 18446744073709551616 = kOf rs + 3 * (X.a rs.length - 2) :=
    Nat.mod_eq_of_lt (by omega)
  have hQf := h.hQc _ hlt
  have pQ : ptrAddN s.mem (.ptr X.qb 0) rs.length = .ok (.ptr X.qb rs.length) := by
    rw [ptrAddN_ptr s.mem X.qb 0 _ X.QB hin.2.2.2 (by have := hQf.1; omega)]; simp
  have lQ : load s.mem (.int ⟨8, false⟩) (.ptr X.qb rs.length) = .ok (.int ⟨8, false⟩ (X.q rs.length)) :=
    load_int_cell s.mem X.qb _ _ ⟨8, false⟩ X.QB hin.2.2.2 hQf
  obtain ⟨NT, hNT', hNTl⟩ := shape_get hsh h.hNT
  rw [hnt] at hNT'; cases hNT'
  have hNL := h.hNTl
  have hcst : cStart X.a rs.length + X.a rs.length ≤ X.ncor := by
    have : cStart X.a (rs.length + 1) ≤ cStart X.a X.nf := cStart_mono X.a (by omega)
    have := h.hcor
    simp only [cStart] at *; omega
  have hncor := h.hncor
  have hc64 : (cStart X.a rs.length + X.a rs.length) % 18446744073709551616 = cStart X.a rs.length + X.a rs.length :=
    Nat.mod_eq_of_lt (by omega)
  have hf1 : (rs.length + 1) % 18446744073709551616 = rs.length + 1 := Nat.mod_eq_of_lt (by omega)
  have hnt3 : faceNtri v (X.a rs.length) ≤ X.a rs.length - 2 := by unfold faceNtri; split <;> omega
  have sl14 : sP.locals 14 = some (.ptr X.ntb 0) := by rw [hloc 14 (by omega)]; mc_simp [l14]
  have sl17 : sP.locals 17 = some (.int u64 (kOf rs)) := by rw [hloc 17 (by omega)]; mc_simp [l17]
  have sl18 : sP.locals 18 = some (.int u64 (cStart X.a rs.length)) := by rw [hloc 18 (by omega)]; mc_simp [l18]
  have sl19 : sP.locals 19 = some (.int u64 rs.length) := by rw [hloc 19 (by omega)]; mc_simp [l19]
  have sl20 : sP.locals 20 = some (.int ⟨32, false⟩ (X.a rs.length)) := by rw [hloc 20 (by omega)]; mc_simp
  have pN : ptrAddN sP.mem (.ptr X.ntb 0) (rs.length * 4) = .ok (.ptr X.ntb (rs.length * 4)) := by
    rw [ptrAddN_ptr _ X.ntb 0 _ _ o2 (by rw [splice_length' _ _ _ _ (by rw [hNTl]; omega), hNTl]; omega)]; simp
  have lN : load sP.mem (.int ⟨32, false⟩) (.ptr X.ntb (rs.length * 4)) =
      .ok (.int ⟨32, false⟩ (faceNtri v (X.a rs.length))) :=
    load_int_cell _ X.ntb _ _ ⟨32, false⟩ _ o2 (cell_splice_same _ _ 4 _ (by rw [hNTl]; omega) (by simp; omega))
  have hkv : (kOf rs + 3 * faceNtri v (X.a rs.length)) % 18446744073709551616 =
      kOf rs + 3 * faceNtri v (X.a rs.length) := Nat.mod_eq_of_lt (by omega)
  have hkv3 : 3 * faceNtri v (X.a rs.length) % 18446744073709551616 = 3 * faceNtri v (X.a rs.length) :=
    Nat.mod_eq_of_lt (by omega)
  have hkv1 : faceNtri v (X.a rs.length) % 18446744073709551616 = faceNtri v (X.a rs.length) :=
    Nat.mod_eq_of_lt (by omega)
  have hsP : sP = ⟨sP.locals, sP.mem, false⟩ := by rw [← hroP]
  rw [hsP] at hPx
  have hshP : Obj.C.Shape s.mem sP.mem := by
    have := Obj.C.exec_shape Gen.prog _ _ _ _ _ (hPx Kp (le_refl _)); exact this
  refine ⟨Kp + 60, ⟨((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18 (.int u64 (cStart X.a rs.length + X.a rs.length))).upd 19 (.int u64 (rs.length + 1)), sP.mem, false⟩,
    ⟨((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18 (.int u64 (cStart X.a rs.length + X.a rs.length))), sP.mem, false⟩, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kp + 60 := ⟨f - (Kp + 60), by omega⟩
    rw [hs0]
    mc_simp [loopBody, facesLoop_d, l4, l5, l6, l13, l17, l19, hnf64, hlt, pA, lA, hn2, hm1, hm2,
      hm3, hcap, hn3, pQ, lQ, hq, hPx, h3, sl14, sl17, sl18, sl19, sl20, pN, lN, hkv, hkv3, hkv1, hc64]
  · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kp + 60 := ⟨f - (Kp + 60), by omega⟩
    mc_simp [loopStep, facesLoop_d, sl19, hf1]
  · have hstat := h.hstat
    have hp := hstat _ (Or.inl rfl)
    have hc' := hstat _ (Or.inr (Or.inl rfl))
    have ha' := hstat _ (Or.inr (Or.inr (Or.inl rfl)))
    have hq' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hk' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    refine ⟨rs ++ [⟨[(kOf rs * 4, F.take (12 * faceNtri v (X.a rs.length)))], faceNtri v (X.a rs.length),
      faceSt v⟩], ?_⟩
    refine X.inv_next_d rs _ (((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18 (.int u64 (cStart X.a rs.length + X.a rs.length))).upd 19 (.int u64 (rs.length + 1))) sP.mem ?_ (by mc_simp) (by mc_simp) (by mc_simp) hlt
      (by simp; omega) hok (Or.inr (Or.inr ⟨h4, hq, M2, D, F, hpre, hDl, hDc, by rw [hvF]; exact hv3, hFm,
        by rw [hvF]⟩)) (shape_trans hsh hshP) ?_ ?_ (by rw [o1]; rfl) o2 o3 hrgP
    · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := hL
      have e : ∀ i, i < 17 → (((sP.locals.upd 17 (.int u64 (kOf rs + 3 * faceNtri v (X.a rs.length)))).upd 18
          (.int u64 (cStart X.a rs.length + X.a rs.length))).upd 19 (.int u64 (rs.length + 1))) i = s.locals i := by
        intro i hi
        rw [Locals.upd_ne _ _ (by omega), Locals.upd_ne _ _ (by omega), Locals.upd_ne _ _ (by omega),
          hloc i (by omega), Locals.upd_ne _ _ (by omega), Locals.upd_ne _ _ (by omega)]
      exact ⟨(e 0 (by omega)).trans q0, (e 1 (by omega)).trans q1, (e 2 (by omega)).trans q2,
        (e 3 (by omega)).trans q3, (e 4 (by omega)).trans q4, (e 5 (by omega)).trans q5, (e 6 (by omega)).trans q6,
        (e 7 (by omega)).trans q7, (e 8 (by omega)).trans q8, (e 9 (by omega)).trans q9,
        (e 10 (by omega)).trans q10, (e 11 (by omega)).trans q11, (e 12 (by omega)).trans q12,
        (e 13 (by omega)).trans q13, (e 14 (by omega)).trans q14, (e 15 (by omega)).trans q15,
        (e 16 (by omega)).trans q16⟩
    · obtain ⟨i1, i2, i3, i4⟩ := hin
      exact ⟨(o4 _ hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2 hp.1).trans i1,
        (o4 _ hc'.2.1 hc'.2.2.1 hc'.2.2.2.1 hc'.2.2.2.2.1 hc'.2.2.2.2.2.1 hc'.2.2.2.2.2.2.1
          hc'.2.2.2.2.2.2.2.1 hc'.2.2.2.2.2.2.2.2.1 hc'.2.2.2.2.2.2.2.2.2 hc'.1).trans i2,
        (o4 _ ha'.2.1 ha'.2.2.1 ha'.2.2.2.1 ha'.2.2.2.2.1 ha'.2.2.2.2.2.1 ha'.2.2.2.2.2.2.1
          ha'.2.2.2.2.2.2.2.1 ha'.2.2.2.2.2.2.2.2.1 ha'.2.2.2.2.2.2.2.2.2 ha'.1).trans i3,
        (o4 _ hq'.2.1 hq'.2.2.1 hq'.2.2.2.1 hq'.2.2.2.2.1 hq'.2.2.2.2.2.1 hq'.2.2.2.2.2.2.1
          hq'.2.2.2.2.2.2.2.1 hq'.2.2.2.2.2.2.2.2.1 hq'.2.2.2.2.2.2.2.2.2 hq'.1).trans i4⟩
    · exact (o4 _ hk'.2.1 hk'.2.2.1 hk'.2.2.2.1 hk'.2.2.2.2.1 hk'.2.2.2.2.2.1 hk'.2.2.2.2.2.2.1
        hk'.2.2.2.2.2.2.2.1 hk'.2.2.2.2.2.2.2.2.1 hk'.2.2.2.2.2.2.2.2.2 hk'.1).trans hcnt
  · mc_simp [μ, l19]
    omega
end FCtx

namespace FCtx
variable (X : FCtx)

set_option maxHeartbeats 32000000 in
theorem faces_step_d (h : X.HypD) (s : State) (hs : X.InvD s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_d) = .ok (.brk, s')) ∧ X.PostD s') ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_d) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep facesLoop_d) = .ok (.normal, s')) ∧
        X.InvD s' ∧ X.μ s' < X.μ s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody facesLoop_d) = .ok (.ret v, s')) ∧ FCtx.PostR v s') := by
  obtain ⟨rs, hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩ := hs
  have hL' := hL
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩ := hL'
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  have hnfb := h.hnf
  have hocb := h.hocap
  have hnf64 : rs.length % 18446744073709551616 = rs.length := Nat.mod_eq_of_lt (by omega)
  by_cases hlt : rs.length < X.nf
  · have hAf := h.hAc _ hlt
    have pA : ptrAddN s.mem (.ptr X.ab 0) (rs.length * 4) = .ok (.ptr X.ab (rs.length * 4)) := by
      rw [ptrAddN_ptr s.mem X.ab 0 _ X.AB hin.2.2.1 (by have := hAf.1; omega)]; simp
    have lA : load s.mem (.int ⟨32, false⟩) (.ptr X.ab (rs.length * 4)) = .ok (.int ⟨32, false⟩ (X.a rs.length)) :=
      load_int_cell s.mem X.ab _ _ ⟨32, false⟩ X.AB hin.2.2.1 hAf
    by_cases h3 : X.a rs.length < 3
    · refine ⟨30, ⟨s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length)), s.mem, false⟩,
        Or.inr (Or.inr ⟨_, fun f hf => ?_, rfl⟩)⟩
      obtain ⟨f, rfl⟩ : ∃ i, f = i + 30 := ⟨f - 30, by omega⟩
      rw [hs0]
      mc_simp [loopBody, facesLoop_d, l4, l6, l19, hnf64, hlt, pA, lA, h3]
    · have hn2 : (if 2 ≤ X.a rs.length then X.a rs.length - 2 else 0) = X.a rs.length - 2 := if_pos (by omega)
      have har := h.har _ hlt
      have hkn : kOf rs + 3 * (X.a rs.length - 2) < 2 ^ 62 := by have := h.hocap; have := h.hnf; omega
      have hm1 : (X.a rs.length - 2) % 18446744073709551616 = X.a rs.length - 2 := Nat.mod_eq_of_lt (by omega)
      have hm2 : 3 * (X.a rs.length - 2) % 18446744073709551616 = 3 * (X.a rs.length - 2) := Nat.mod_eq_of_lt (by omega)
      have hm3 : (kOf rs + 3 * (X.a rs.length - 2)) % 18446744073709551616 = kOf rs + 3 * (X.a rs.length - 2) :=
        Nat.mod_eq_of_lt (by omega)
      by_cases hcap : X.outcap < kOf rs + 3 * (X.a rs.length - 2)
      · refine ⟨40, ⟨(s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
          (.int ⟨32, false⟩ (X.a rs.length - 2)), s.mem, false⟩,
          Or.inr (Or.inr ⟨some (.int ⟨32, true⟩ 4294967295), fun f hf => ?_, rfl⟩)⟩
        obtain ⟨f, rfl⟩ : ∃ i, f = i + 40 := ⟨f - 40, by omega⟩
        rw [hs0]
        mc_simp [loopBody, facesLoop_d, l4, l6, l13, l17, l19, hnf64, hlt, pA, lA, h3, hn2, hm1, hm2, hm3, hcap]
      -- common facts for the three arms
      obtain ⟨O, hO', hOl⟩ := shape_get hsh h.hO
      obtain ⟨NT, hNT', hNTl⟩ := shape_get hsh h.hNT
      obtain ⟨ST, hST', hSTl⟩ := shape_get hsh h.hST
      rw [hout] at hO'; cases hO'
      rw [hnt] at hNT'; cases hNT'
      rw [hst] at hST'; cases hST'
      have hOL := h.hOl
      have hNL := h.hNTl
      have hSL := h.hSTl
      have hcs := h.hcor
      have hcst : cStart X.a rs.length + X.a rs.length ≤ X.ncor := by
        have : cStart X.a (rs.length + 1) ≤ cStart X.a X.nf := cStart_mono X.a (by omega)
        simp only [cStart] at this; omega
      have hncor := h.hncor
      have hc64 : (cStart X.a rs.length + X.a rs.length) % 18446744073709551616 = cStart X.a rs.length + X.a rs.length :=
        Nat.mod_eq_of_lt (by omega)
      have hf1 : (rs.length + 1) % 18446744073709551616 = rs.length + 1 := Nat.mod_eq_of_lt (by have := h.hnf; omega)
      have hstat := h.hstat
      have hdis := h.hdis
      by_cases hn3 : X.a rs.length = 3
      · have hL1 : ∃ L1 : Locals, L1 = (s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
            (.int ⟨32, false⟩ (X.a rs.length - 2)) := ⟨_, rfl⟩
        obtain ⟨L1, hL1⟩ := hL1
        obtain ⟨Kt, hTri⟩ := tri_run_d L1 s.mem _ _ _ X.outb X.ntb X.stb (kOf rs) rs.length
          (by subst hL1; mc_simp [l12]) (by subst hL1; mc_simp [l14]) (by subst hL1; mc_simp [l15])
          (by subst hL1; mc_simp [l17]) (by subst hL1; mc_simp [l19]) hout hnt hst
          (by rw [hOl]; omega) (by rw [hNTl]; omega) (by rw [hSTl]; omega) (by omega) (by have := h.hnf; omega)
          h.hon h.hos h.hns
        subst hL1
        generalize hM' : ((s.mem.upd X.outb (spliceB (spliceB X.O0 (outW rs))
          (wB [(kOf rs * 4, 4, 0), ((kOf rs + 1) * 4, 4, 1), ((kOf rs + 2) * 4, 4, 2)]))).upd X.ntb
          (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 1))).upd X.stb
          (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 0)) = M' at hTri
        have hMn : M' X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 1)) := by
          rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same]
        have pN : ptrAddN M' (.ptr X.ntb 0) (rs.length * 4) = .ok (.ptr X.ntb (rs.length * 4)) := by
          rw [ptrAddN_ptr _ X.ntb 0 _ _ hMn (by rw [splice_length' _ _ _ _ (by rw [hNTl]; omega), hNTl]; omega)]; simp
        have lN : load M' (.int ⟨32, false⟩) (.ptr X.ntb (rs.length * 4)) = .ok (.int ⟨32, false⟩ 1) :=
          load_int_cell M' X.ntb _ 1 ⟨32, false⟩ _ hMn (cell_splice_same _ _ 4 1 (by rw [hNTl]; omega) (by decide))
        simp only [hn3] at hTri hm1 hm2 hm3 hn2 hcap hc64 ⊢
        refine ⟨Kt + 60, ?_, Or.inr (Or.inl ⟨?_, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
        rotate_left 2
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
          rw [hs0]
          have hk3 : (kOf rs + 3) % 18446744073709551616 = kOf rs + 3 := Nat.mod_eq_of_lt (by omega)
          mc_simp [loopBody, facesLoop_d, l4, l6, l13, l14, l17, l18, l19, hnf64, hlt, pA, lA, hn3, hm1, hm2, hm3,
            hcap, hTri, pN, lN, hk3, hc64]
          rfl
        · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
          mc_simp [loopStep, facesLoop_d, l19, hf1]
          rfl
        · refine ⟨rs ++ [⟨wB [(kOf rs * 4, 4, 0), ((kOf rs + 1) * 4, 4, 1), ((kOf rs + 2) * 4, 4, 2)], 1, 0⟩], ?_⟩
          refine X.inv_next_d rs _ _ M' ?_ (by mc_simp) (by mc_simp [hn3]) (by mc_simp) hlt (by simp; omega) hok
            (Or.inl ⟨hn3, rfl⟩) ?_ ?_ ?_ ?_ (by rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same])
            (by rw [← hM', Mem.upd_same])
            (by obtain ⟨R, hR, hRf⟩ := hrg
                exact ⟨R, by rw [← hM', Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inr rfl))).2.2.2.2.2.2.symm,
                  Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inl rfl))).2.2.2.2.2.2.symm,
                  Mem.upd_ne _ _ (hdis _ (Or.inl rfl)).2.2.2.2.2.2.symm]; exact hR, hRf⟩)
          · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := hL
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              mc_simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
          · exact shape_trans hsh (Obj.C.exec_shape Gen.prog _ _ _ _ _ (hTri Kt (le_refl _)))
          · obtain ⟨i1, i2, i3, i4⟩ := hin
            have hs := fun b hb => hstat b hb
            refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hM'] <;> simp only [Mem.upd]
            · rw [if_neg (hs _ (Or.inl rfl)).2.2.2.1, if_neg (hs _ (Or.inl rfl)).2.2.1, if_neg (hs _ (Or.inl rfl)).2.1]; exact i1
            · rw [if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.1,
                if_neg (hs _ (Or.inr (Or.inl rfl))).2.1]; exact i2
            · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1,
                if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.1]; exact i3
            · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2.1,
                if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1,
                if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1]; exact i4
          · have hc := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            rw [← hM', Mem.upd_ne _ _ hc.2.2.2.1, Mem.upd_ne _ _ hc.2.2.1, Mem.upd_ne _ _ hc.2.1, hcnt]
          · rw [← hM', Mem.upd_ne _ _ h.hos, Mem.upd_ne _ _ h.hon, Mem.upd_same]
        · mc_simp [μ, l19]
          omega
      · have hn4 : 4 ≤ X.a rs.length := by omega
        have hQf := h.hQc _ hlt
        have pQ : ptrAddN s.mem (.ptr X.qb 0) rs.length = .ok (.ptr X.qb rs.length) := by
          rw [ptrAddN_ptr s.mem X.qb 0 _ X.QB hin.2.2.2 (by have := hQf.1; omega)]; simp
        have lQ : load s.mem (.int ⟨8, false⟩) (.ptr X.qb rs.length) = .ok (.int ⟨8, false⟩ (X.q rs.length)) :=
          load_int_cell s.mem X.qb _ _ ⟨8, false⟩ X.QB hin.2.2.2 hQf
        have hq256 : X.q rs.length < 256 := by have := hQf.2.2; simpa using this
        have hL1 : ∃ L1 : Locals, L1 = (s.locals.upd 20 (.int ⟨32, false⟩ (X.a rs.length))).upd 21
            (.int ⟨32, false⟩ (X.a rs.length - 2)) := ⟨_, rfl⟩
        obtain ⟨L1, hL1⟩ := hL1
        by_cases hq : X.q rs.length = 0
        · obtain ⟨Kt, hFan⟩ := fan_run_d L1 s.mem _ _ _ X.outb X.ntb X.stb (kOf rs) rs.length (X.a rs.length - 2)
            (by subst hL1; mc_simp [l12]) (by subst hL1; mc_simp [l14]) (by subst hL1; mc_simp [l15])
            (by subst hL1; mc_simp [l17]) (by subst hL1; mc_simp [l19]) (by subst hL1; mc_simp)
            hout hnt hst (by rw [hOl]; omega) (by rw [hNTl]; omega) (by rw [hSTl]; omega) (by omega) (by omega)
            (by omega) h.hon h.hos h.hns
          subst hL1
          generalize hM' : ((s.mem.upd X.outb (spliceB (spliceB X.O0 (outW rs))
            (wB (fanW (kOf rs) (X.a rs.length - 2))))).upd X.ntb
            (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4) (encodeLE 4 (X.a rs.length - 2)))).upd X.stb
            (splice (spliceB X.ST0 (stW rs 0)) rs.length (encodeLE 1 3)) = M' at hFan
          have hMn : M' X.ntb = some (splice (spliceB X.NT0 (ntW rs 0)) (rs.length * 4)
              (encodeLE 4 (X.a rs.length - 2))) := by
            rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same]
          have pN : ptrAddN M' (.ptr X.ntb 0) (rs.length * 4) = .ok (.ptr X.ntb (rs.length * 4)) := by
            rw [ptrAddN_ptr _ X.ntb 0 _ _ hMn (by rw [splice_length' _ _ _ _ (by rw [hNTl]; omega), hNTl]; omega)]; simp
          have lN : load M' (.int ⟨32, false⟩) (.ptr X.ntb (rs.length * 4)) =
              .ok (.int ⟨32, false⟩ (X.a rs.length - 2)) :=
            load_int_cell M' X.ntb _ _ ⟨32, false⟩ _ hMn
              (cell_splice_same _ _ 4 _ (by rw [hNTl]; omega) (by simp; omega))
          have hq0 : X.q rs.length % 4294967296 = 0 := by rw [hq]
          refine ⟨Kt + 60, ?_, Or.inr (Or.inl ⟨?_, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
          rotate_left 2
          · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
            rw [hs0]
            mc_simp [loopBody, facesLoop_d, l4, l5, l6, l13, l14, l17, l18, l19, hnf64, hlt, pA, lA, hn2, hm1, hm2,
              hm3, hcap, hn3, pQ, lQ, hq, hFan, pN, lN, hc64, h3]
            rfl
          · obtain ⟨f, rfl⟩ : ∃ i, f = i + Kt + 60 := ⟨f - (Kt + 60), by omega⟩
            mc_simp [loopStep, facesLoop_d, l19, hf1]
            rfl
          · refine ⟨rs ++ [⟨wB (fanW (kOf rs) (X.a rs.length - 2)), X.a rs.length - 2, 3⟩], ?_⟩
            refine X.inv_next_d rs _ _ M' ?_ (by mc_simp) (by mc_simp) (by mc_simp) hlt (by simp; omega) hok
              (Or.inr (Or.inl ⟨hn4, hq, rfl⟩)) ?_ ?_ ?_ ?_ (by rw [← hM', Mem.upd_ne _ _ h.hns, Mem.upd_same])
              (by rw [← hM', Mem.upd_same])
              (by obtain ⟨R, hR, hRf⟩ := hrg
                  exact ⟨R, by rw [← hM', Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inr rfl))).2.2.2.2.2.2.symm,
                    Mem.upd_ne _ _ (hdis _ (Or.inr (Or.inl rfl))).2.2.2.2.2.2.symm,
                    Mem.upd_ne _ _ (hdis _ (Or.inl rfl)).2.2.2.2.2.2.symm]; exact hR, hRf⟩)
            · obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := hL
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                mc_simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16]
            · exact shape_trans hsh (Obj.C.exec_shape Gen.prog _ _ _ _ _ (hFan Kt (le_refl _)))
            · obtain ⟨i1, i2, i3, i4⟩ := hin
              have hs := fun b hb => hstat b hb
              refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← hM'] <;> simp only [Mem.upd]
              · rw [if_neg (hs _ (Or.inl rfl)).2.2.2.1, if_neg (hs _ (Or.inl rfl)).2.2.1, if_neg (hs _ (Or.inl rfl)).2.1]; exact i1
              · rw [if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inl rfl))).2.2.1,
                  if_neg (hs _ (Or.inr (Or.inl rfl))).2.1]; exact i2
              · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.2.1, if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.2.1,
                  if_neg (hs _ (Or.inr (Or.inr (Or.inl rfl)))).2.1]; exact i3
              · rw [if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.2.1,
                  if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.2.1,
                  if_neg (hs _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2.1]; exact i4
            · have hc := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              rw [← hM', Mem.upd_ne _ _ hc.2.2.2.1, Mem.upd_ne _ _ hc.2.2.1, Mem.upd_ne _ _ hc.2.1, hcnt]
            · rw [← hM', Mem.upd_ne _ _ h.hos, Mem.upd_ne _ _ h.hon, Mem.upd_same]
          · mc_simp [μ, l19]
            omega
        · obtain ⟨R0, hR0m, hR0l, -⟩ := h.hR
          obtain ⟨R, hRm, hRl⟩ := shape_get hsh hR0m
          obtain ⟨D00, hD00m, hD00l⟩ := h.hD
          obtain ⟨D0, hD0m, hD0l⟩ := shape_get hsh hD00m
          have hD72 := h.hD72
          have hPl := h.hPl
          have hncs := h.hncs
          have hrcap := h.hrcap
          have hnpts := h.hnpts
          have hss := h.hss
          have hp := hstat _ (Or.inl rfl)
          have hc' := hstat _ (Or.inr (Or.inl rfl))
          have ha' := hstat _ (Or.inr (Or.inr (Or.inl rfl)))
          have hq' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have hk' := hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          have hdo := hdis _ (Or.inl rfl)
          have hdn := hdis _ (Or.inr (Or.inl rfl))
          have hds := hdis _ (Or.inr (Or.inr rfl))
          have hcm : (cStart X.a rs.length + X.a rs.length) * X.cs ≤ X.ncor * X.cs := Nat.mul_le_mul_right _ hcst
          generalize hM2 : s.mem.upd X.ringb (spliceB R (gatherWd X.P (fun i => X.cv (cStart X.a rs.length + i))
            (X.a rs.length))) = M2
          have hRGF : 3 * X.a rs.length ≤ X.ringcap →
              (∀ j, j < X.a rs.length → CvOk X.npts (X.cv (cStart X.a rs.length + j))) →
              RingFinD (spliceB R (gatherWd X.P (fun i => X.cv (cStart X.a rs.length + i)) (X.a rs.length))) := by
            intro hc3 hv
            obtain ⟨R', hR', hRf'⟩ := hrg
            rw [hRm] at hR'
            have e : R = R' := Option.some.inj hR'
            subst e
            have h12 : 24 * X.a rs.length ≤ R.length := by omega
            exact ringFinD_gather X.P R _ h.hPfin _ (fun j hj => by have := (hv j hj).2; omega) h12 hRf'
          have hpreF : 3 * X.a rs.length ≤ X.ringcap →
              (∀ j, j < X.a rs.length → CvOk X.npts (X.cv (cStart X.a rs.length + j))) →
              X.PolyPreD rs.length M2 := by
            intro hc3 hv
            refine ⟨?_, ?_, R, by rw [← hM2, Mem.upd_same], hRGF hc3 hv⟩
            · rw [← hM2]
              exact shape_trans hsh (shape_upd s.mem X.ringb R _ hRm (spliceB_len R _ (fun w hw => by
                have := gatherWd_bound' X.P _ _ w hw; omega)))
            · obtain ⟨i1, i2, i3, i4⟩ := hin
              rw [← hM2]
              exact ⟨by rw [Mem.upd_ne _ _ hp.1]; exact i1, by rw [Mem.upd_ne _ _ hc'.1]; exact i2,
                by rw [Mem.upd_ne _ _ ha'.1]; exact i3, by rw [Mem.upd_ne _ _ hq'.1]; exact i4⟩
          have hcoreF : 3 * X.a rs.length ≤ X.ringcap →
              (∀ j, j < X.a rs.length → CvOk X.npts (X.cv (cStart X.a rs.length + j))) → ∀ D, D.length = D0.length →
              (∀ c ∈ descCells X.ringb (X.a rs.length) X.ob X.sb X.ss, Cell D c.1 c.2.1 c.2.2) →
              CoreSpecD M2 X.sb X.ob (X.a rs.length) D (X.vF rs.length M2 D) (X.sF rs.length M2 D) := by
            intro hc3 hv D hD hDc
            exact h.hcore rs.length M2 hlt hn4 hq (hpreF hc3 hv) D (by rw [hD, hD0l, hD00l]) hDc
          rw [← hM2] at hcoreF hpreF
          obtain ⟨o, Kp, sP, hPx, hPpost⟩ := poly_run_d (L := L1) (M := s.mem) (pb := X.pb) (cb := X.cb)
            (ringb := X.ringb) (outb := X.outb) (sb := X.sb) (ob := X.ob) (ntb := X.ntb) (stb := X.stb)
            (P := X.P) (CB := X.CB) (R := R) (D0 := D0) (O := spliceB X.O0 (outW rs))
            (NT := spliceB X.NT0 (ntW rs 0)) (ST := spliceB X.ST0 (stW rs 0)) (npts := X.npts) (cs := X.cs)
            (c := cStart X.a rs.length) (n := X.a rs.length) (ringcap := X.ringcap) (k := kOf rs) (ss := X.ss)
            (fi := rs.length) (cv := fun i => X.cv (cStart X.a rs.length + i))
            (by subst hL1; mc_simp [l0]) (by subst hL1; mc_simp [l1]) (by subst hL1; mc_simp [l2])
            (by subst hL1; mc_simp [l3]) (by subst hL1; mc_simp [l7]) (by subst hL1; mc_simp [l8])
            (by subst hL1; mc_simp [l9]) (by subst hL1; mc_simp [l10]) (by subst hL1; mc_simp [l11])
            (by subst hL1; mc_simp [l12]) (by subst hL1; mc_simp [l14]) (by subst hL1; mc_simp [l15])
            (by subst hL1; mc_simp [l17]) (by subst hL1; mc_simp [l18]) (by subst hL1; mc_simp [l19])
            (by subst hL1; mc_simp)
            hin.1 hin.2.1 hRm hD0m hout hnt hst hp.1.symm hc'.1.symm
            (fun j hj => h.hCc _ (by omega))
            (fun j hj hv => by have := hv.2; omega)
            (by omega) (by omega) (by omega) hnpts (by omega) (by rw [hOl]; omega) (by rw [hNTl]; omega)
            (by rw [hSTl]; omega) hn4 (by omega) (by omega) (by omega) hss hrcap h.hrgb h.hobb h.hsbb
            (fun b hb => by obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hdis b hb; exact ⟨a1, a2, a3, a4, a5, a6⟩)
            ⟨hdo.2.2.2.2.2.2, hdn.2.2.2.2.2.2, hds.2.2.2.2.2.2, h.hr1010⟩ h.hring h.hon h.hos h.hns
            (X.vF rs.length (s.mem.upd X.ringb (spliceB R (gatherWd X.P (fun i => X.cv (cStart X.a rs.length + i))
              (X.a rs.length)))))
            (X.sF rs.length (s.mem.upd X.ringb (spliceB R (gatherWd X.P (fun i => X.cv (cStart X.a rs.length + i))
              (X.a rs.length)))))
            hcoreF
          subst hL1
          have hq0 : ¬ X.q rs.length = 0 := hq
          rcases hPpost with rfl | ⟨rfl, hloc, hroP, hcap3, hokc, hring2, D, hDl, hDc, hv3, hF⟩
          · refine ⟨Kp + 60, sP, Or.inr (Or.inr ⟨some (.int ⟨32, true⟩ 4294967295), fun f hf => ?_, rfl⟩)⟩
            obtain ⟨f, rfl⟩ : ∃ i, f = i + Kp + 60 := ⟨f - (Kp + 60), by omega⟩
            rw [hs0]
            mc_simp [loopBody, facesLoop_d, l4, l5, l6, l13, l17, l19, hnf64, hlt, pA, lA, hn2, hm1, hm2,
              hm3, hcap, hn3, pQ, lQ, hq0, hPx, h3]
          · obtain ⟨-, -, -, F, hFm, -⟩ := hcoreF hcap3 hokc D hDl hDc
            obtain ⟨o1, o2, o3, o4⟩ := hF F hFm
            obtain ⟨K, s', s1, e1, e2, e3, e4⟩ := X.poly_tail_d h rs s
              ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩ hlt h3 hcap hn3 hq _ D F _ Kp sP
              hPx hloc hroP (hpreF hcap3 hokc) (by rw [hDl, hD0l, hD00l]) hDc rfl hv3 hFm o1 o2 o3 o4
              ⟨_, hring2, hRGF hcap3 hokc⟩
            exact ⟨K, s', Or.inr (Or.inl ⟨s1, e1, e2, e3, e4⟩)⟩
  · refine ⟨20, s, Or.inl ⟨fun f hf => ?_, rs, ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩,
      by omega⟩⟩
    obtain ⟨f, rfl⟩ : ∃ i, f = i + 20 := ⟨f - 20, by omega⟩
    rw [hs0]
    mc_simp [loopBody, facesLoop_d, l6, l19, hnf64, hlt]
end FCtx

namespace FCtx
variable (X : FCtx)

set_option maxHeartbeats 16000000 in
/-- **`tobj_tess_faces_d`**: returns 0 with every face's triangles/count/status written
(`FacesOKD`) and `*out_count = kOf rs`, or returns −1. -/
theorem faces_run_d (h : X.HypD) (CNT : Block) (hCN : X.m0 X.cntb = some CNT) (hCNl : 8 ≤ CNT.length)
    (hcd : X.cntb ≠ X.pb ∧ X.cntb ≠ X.cb ∧ X.cntb ≠ X.ab ∧ X.cntb ≠ X.qb) :
    ∃ K s' r, (∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] X.args, X.m0, false⟩
        Gen.tobj_tess_faces_d.body = .ok (.ret (some (.int ⟨32, true⟩ r)), s')) ∧
      (r = 0 → ∃ rs, rs.length = X.nf ∧ X.FacesOKD rs ∧ Obj.C.Shape X.m0 s'.mem ∧ X.Inputs s'.mem ∧
        s'.mem X.outb = some (spliceB X.O0 (outW rs)) ∧ s'.mem X.ntb = some (spliceB X.NT0 (ntW rs 0)) ∧
        s'.mem X.stb = some (spliceB X.ST0 (stW rs 0)) ∧
        s'.mem X.cntb = some (splice CNT 0 (encodeLE 8 (kOf rs)))) ∧
      (r ≠ 0 → r = 4294967295) := by
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] X.args :=
    ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : X.InvD ⟨((L0.upd 17 (.int u64 0)).upd 18 (.int u64 0)).upd 19 (.int u64 0), X.m0, false⟩ := by
    refine ⟨[], ?_, ?_, ?_, ?_, by simp, by simp [kOf], rfl, fun j hj => absurd hj (by simp), shape_refl _,
      ⟨h.hP, h.hC, h.hA, h.hQ⟩, rfl, h.hO, h.hNT, h.hST,
      by obtain ⟨R, hRm, -, hRf⟩ := h.hR; exact ⟨R, hRm, hRf⟩⟩
    · subst hL0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> mc_simp [args]
    all_goals (subst hL0; mc_simp [kOf, cStart])
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody facesLoop_d)
    (step := loopStep facesLoop_d) X.InvD X.PostD FCtx.PostR X.μ (fun s hs => X.faces_step_d h s hs) _ hinv
  have hl' : ∀ n, K ≤ n → execStmt Gen.prog n
      ⟨((L0.upd 17 (.int u64 0)).upd 18 (.int u64 0)).upd 19 (.int u64 0), X.m0, false⟩
      Gen.tobj_tess_faces_d_loop0 = .ok (o, s') := by
    intro n hn; rw [facesLoop_d_eq]; exact hl n hn
  rcases hres with ⟨rfl, rs, ⟨hL, l17, l18, l19, hlen, hkc, hro, hok, hsh, hin, hcnt, hout, hnt, hst, hrg⟩, hrl⟩ |
    ⟨v, rfl, rfl⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l16⟩ := hL
    have hc' : s'.mem X.cntb = some CNT := by rw [hcnt, hCN]
    have hs0 : s' = ⟨s'.locals, s'.mem, false⟩ := by rw [← hro]
    have sC : store s'.mem (.int u64) (.ptr X.cntb 0) (.int u64 (kOf rs)) =
        .ok (s'.mem.upd X.cntb (splice CNT 0 (encodeLE 8 (kOf rs)))) :=
      store_int_cell _ X.cntb 0 _ u64 CNT hc' (by simp [IntTy.bytes, u64]; omega)
    refine ⟨K + 20, ⟨s'.locals, s'.mem.upd X.cntb (splice CNT 0 (encodeLE 8 (kOf rs))), false⟩, 0,
      fun j hj => ?_, fun _ => ⟨rs, hrl, hok, ?_, ?_, ?_, ?_, ?_, by simp⟩, fun h0 => absurd rfl h0⟩
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 20 := ⟨j - (K + 20), by omega⟩
      rw [hs0] at hl'
      subst hL0
      mc_simp [Gen.tobj_tess_faces_d, hl', l16, l17, sC]
    · exact shape_trans hsh (shape_upd _ _ _ _ hc' (splice_length' CNT 0 8 (kOf rs) (by omega)))
    · obtain ⟨i1, i2, i3, i4⟩ := hin
      refine ⟨?_, ?_, ?_, ?_⟩
      · show (s'.mem.upd X.cntb _) X.pb = _
        rw [Mem.upd_ne _ _ hcd.1.symm]; exact i1
      · show (s'.mem.upd X.cntb _) X.cb = _
        rw [Mem.upd_ne _ _ hcd.2.1.symm]; exact i2
      · show (s'.mem.upd X.cntb _) X.ab = _
        rw [Mem.upd_ne _ _ hcd.2.2.1.symm]; exact i3
      · show (s'.mem.upd X.cntb _) X.qb = _
        rw [Mem.upd_ne _ _ hcd.2.2.2.symm]; exact i4
    · have hk := h.hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      show (s'.mem.upd X.cntb _) X.outb = _
      rw [Mem.upd_ne _ _ hk.2.1.symm]; exact hout
    · have hk := h.hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      show (s'.mem.upd X.cntb _) X.ntb = _
      rw [Mem.upd_ne _ _ hk.2.2.1.symm]; exact hnt
    · have hk := h.hstat _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      show (s'.mem.upd X.cntb _) X.stb = _
      rw [Mem.upd_ne _ _ hk.2.2.2.1.symm]; exact hst
  · refine ⟨K + 20, s', 4294967295, fun j hj => ?_, fun h0 => absurd h0 (by decide), fun _ => rfl⟩
    obtain ⟨j, rfl⟩ : ∃ i, j = i + K + 20 := ⟨j - (K + 20), by omega⟩
    subst hL0
    mc_simp [Gen.tobj_tess_faces_d, hl']
end FCtx

end Obj.Core
