import Obj.Core.Parse
import Obj.Core.Loop
/-!
# The batch tessellator `tobj_tess_faces_*`: fan / gather helpers
-/
namespace Obj.Core
open Obj.C

/-- The 4-byte writes of the fan `(0, t+1, t+2)`, `t < ntri`, at word `k`. -/
def fanW (k : Nat) : Nat → List (Nat × Nat × Nat)
  | 0 => []
  | t + 1 => fanW k t ++ [((k + 3 * t) * 4, 4, 0), ((k + 3 * t + 1) * 4, 4, t + 1), ((k + 3 * t + 2) * 4, 4, t + 2)]

theorem spliceW_append (B : Block) (ws ws' : List (Nat × Nat × Nat)) :
    spliceW B (ws ++ ws') = spliceW (spliceW B ws) ws' := by
  induction ws generalizing B with
  | nil => rfl
  | cons w ws ih => obtain ⟨o, k, v⟩ := w; simp only [List.cons_append, spliceW]; exact ih _

theorem spliceW_len (B : Block) : ∀ ws : List (Nat × Nat × Nat), (∀ w ∈ ws, w.1 + w.2.1 ≤ B.length) →
    (spliceW B ws).length = B.length
  | [], _ => rfl
  | (o, k, v) :: ws, h => by
    have h1 := h (o, k, v) (by simp)
    have hl : (splice B o (encodeLE k v)).length = B.length := splice_length' _ _ _ _ h1
    simp only [spliceW]
    rw [spliceW_len _ ws (fun w hw => by rw [hl]; exact h w (by simp [hw])), hl]

theorem fanW_bound (k t : Nat) (w : Nat × Nat × Nat) (hw : w ∈ fanW k t) : w.1 + w.2.1 ≤ 4 * (k + 3 * t) := by
  induction t with
  | zero => simp [fanW] at hw
  | succ t ih =>
    simp only [fanW, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl | rfl
    · have := ih hw; omega
    all_goals simp; omega

theorem fanW_succ (k t : Nat) : fanW k (t + 1) =
    fanW k t ++ [((k + 3 * t) * 4, 4, 0), ((k + 3 * t + 1) * 4, 4, t + 1), ((k + 3 * t + 2) * 4, 4, t + 2)] := rfl

section
variable (m : Mem) (ob : Nat) (O : Block) (hO : m ob = some O) (k ntri : Nat)

def FInv (s : State) : Prop := ∃ t, s.locals 0 = some (.ptr ob 0) ∧ s.locals 1 = some (.int u64 k) ∧
  s.locals 2 = some (.int ⟨32, false⟩ ntri) ∧ s.locals 3 = some (.int ⟨32, false⟩ t) ∧ t ≤ ntri ∧ s.ro = false ∧
  s.mem = m.upd ob (spliceW O (fanW k t))

def FPost (s : State) : Prop := s.mem = m.upd ob (spliceW O (fanW k ntri))

def fMeasure (s : State) : Nat :=
  match s.locals 3 with
  | some (.int _ t) => ntri - t
  | _ => 0

set_option maxHeartbeats 8000000 in
include hO in
theorem fan_step (hb : 4 * (k + 3 * ntri) ≤ O.length) (hn : 3 * ntri + 6 < 2 ^ 32) (hk : k + 3 * ntri < 2 ^ 60)
    (s : State) (hs : FInv m ob O k ntri s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_tess_fan_fill_f_loop0) = .ok (.brk, s')) ∧
        FPost m ob O k ntri s') ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_tess_fan_fill_f_loop0) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep Gen.tobj_tess_fan_fill_f_loop0) = .ok (.normal, s')) ∧
        FInv m ob O k ntri s' ∧ fMeasure ntri s' < fMeasure ntri s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_tess_fan_fill_f_loop0) = .ok (.ret v, s')) ∧
        False) := by
  obtain ⟨t, h0, h1, h2, h3, ht, hro, hmem⟩ := hs
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  by_cases hlt : t < ntri
  · have hX := spliceW_len O (fanW k t) (fun w hw => by have := fanW_bound k t w hw; omega)
    generalize hXd : spliceW O (fanW k t) = X at hmem hX
    have gp : ∀ (Y : Block) j, Y.length = O.length → j ≤ O.length →
        ptrAddN (m.upd ob Y) (.ptr ob 0) j = .ok (.ptr ob j) := fun Y j h1 h2 => by
      rw [ptrAddN_upd m ob 0 j Y (by omega)]; simp
    have hm3 : 3 * t % 4294967296 = 3 * t := Nat.mod_eq_of_lt (by omega)
    have s0 := store_int_upd m ob ((k + 3 * t) * 4) ⟨32, false⟩ 0 X (by simp [hX] <;> omega)
    simp only [Nat.reduceDiv] at s0
    have l1 : (splice X ((k + 3 * t) * 4) (encodeLE 4 0)).length = O.length := by
      rw [splice_length' _ _ 4 _ (by omega), hX]
    have s1 := store_int_upd m ob ((k + 3 * t + 1) * 4) ⟨32, false⟩ (t + 1)
      (splice X ((k + 3 * t) * 4) (encodeLE 4 0)) (by simp [l1] <;> omega)
    simp only [Nat.reduceDiv] at s1
    have l2 : (splice (splice X ((k + 3 * t) * 4) (encodeLE 4 0)) ((k + 3 * t + 1) * 4) (encodeLE 4 (t + 1))).length
        = O.length := by rw [splice_length' _ _ 4 _ (by omega), l1]
    have s2 := store_int_upd m ob ((k + 3 * t + 2) * 4) ⟨32, false⟩ (t + 2)
      (splice (splice X ((k + 3 * t) * 4) (encodeLE 4 0)) ((k + 3 * t + 1) * 4) (encodeLE 4 (t + 1))) (by simp [l2] <;> omega)
    simp only [Nat.reduceDiv] at s2
    refine ⟨40, ⟨s.locals.upd 3 (.int ⟨32, false⟩ (t + 1)), m.upd ob (splice (splice (splice X ((k + 3 * t) * 4) (encodeLE 4 0)) ((k + 3 * t + 1) * 4) (encodeLE 4 (t + 1))) ((k + 3 * t + 2) * 4) (encodeLE 4 (t + 2))), false⟩,
      Or.inr (Or.inl ⟨⟨s.locals, m.upd ob (splice (splice (splice X ((k + 3 * t) * 4) (encodeLE 4 0)) ((k + 3 * t + 1) * 4) (encodeLE 4 (t + 1))) ((k + 3 * t + 2) * 4) (encodeLE 4 (t + 2))), false⟩, fun f hf => ?_, ?_, ?_, ?_⟩)⟩
    · obtain ⟨f, rfl⟩ : ∃ j, f = j + 40 := ⟨f - 40, by omega⟩
      rw [hs0, hmem]
      mc_simp [loopBody, Gen.tobj_tess_fan_fill_f_loop0, h0, h1, h2, h3, hlt, gp, hm3, s0, s1, s2]
    · intro f hf
      obtain ⟨f, rfl⟩ : ∃ j, f = j + 40 := ⟨f - 40, by omega⟩
      mc_simp [loopStep, Gen.tobj_tess_fan_fill_f_loop0, h3]
    · refine ⟨t + 1, ?_, ?_, ?_, ?_, by omega, rfl, ?_⟩
      · mc_simp [h0]
      · mc_simp [h1]
      · mc_simp [h2]
      · mc_simp
      · show _ = m.upd ob (spliceW O (fanW k (t + 1)))
        rw [fanW_succ, spliceW_append, hXd]; rfl
    · mc_simp [fMeasure, h3]
      omega
  · have : t = ntri := by omega
    subst this
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, hmem⟩⟩
    obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
    rw [hs0]
    mc_simp [loopBody, Gen.tobj_tess_fan_fill_f_loop0, h2, h3]

set_option maxHeartbeats 8000000 in
include hO in
/-- **`tobj_tess_fan_fill_f`** writes the fan of `ntri` triangles at word `k`. -/
theorem fan_fill_run (hb : 4 * (k + 3 * ntri) ≤ O.length) (hn : 3 * ntri + 6 < 2 ^ 32) (hk : k + 3 * ntri < 2 ^ 60) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2] [.ptr ob 0, .int u64 k, .int ⟨32, false⟩ ntri], m, false⟩ Gen.tobj_tess_fan_fill_f.body =
        .ok (.normal, s')) ∧ s'.mem = m.upd ob (spliceW O (fanW k ntri)) := by
  have hinv : FInv m ob O k ntri ⟨(frameLocals [0, 1, 2] [.ptr ob 0, .int u64 k, .int ⟨32, false⟩ ntri]).upd 3
      (.int ⟨32, false⟩ 0), m, false⟩ := by
    refine ⟨0, ?_, ?_, ?_, ?_, by omega, rfl, ?_⟩
    · mc_simp
    · mc_simp
    · mc_simp
    · mc_simp
    · show m = m.upd ob O
      funext b; by_cases h : b = ob
      · subst h; simp [Mem.upd, hO]
      · simp [Mem.upd, h]
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody Gen.tobj_tess_fan_fill_f_loop0)
    (step := loopStep Gen.tobj_tess_fan_fill_f_loop0) _ _ (fun _ _ => False) (fMeasure ntri)
    (fun s hs => fan_step m ob O hO k ntri hb hn hk s hs) _ hinv
  rcases hres with ⟨rfl, hpost⟩ | ⟨v, _, hf⟩
  · have hl' : ∀ n, K ≤ n → execStmt Gen.prog n ⟨(frameLocals [0, 1, 2] [.ptr ob 0, .int u64 k,
        .int ⟨32, false⟩ ntri]).upd 3 (.int ⟨32, false⟩ 0), m, false⟩ Gen.tobj_tess_fan_fill_f_loop0 =
        .ok (.normal, s') := hl
    refine ⟨K + 10, s', fun n hn => ?_, hpost⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 10 := ⟨n - K - 10, by omega⟩
    mc_simp [Gen.tobj_tess_fan_fill_f, hl']
  · exact hf.elim
end

/-! ## `tobj_tess_gather_f`: copy the corners' coordinates into the ring -/

/-- A chain of byte-list writes. -/
def spliceB (B : Block) : List (Nat × Block) → Block
  | [] => B
  | (o, bs) :: ws => spliceB (splice B o bs) ws

theorem spliceB_append (B : Block) (ws ws' : List (Nat × Block)) :
    spliceB B (ws ++ ws') = spliceB (spliceB B ws) ws' := by
  induction ws generalizing B with
  | nil => rfl
  | cons w ws ih => obtain ⟨o, bs⟩ := w; simp only [List.cons_append, spliceB]; exact ih _

theorem spliceB_len (B : Block) : ∀ ws : List (Nat × Block), (∀ w ∈ ws, w.1 + w.2.length ≤ B.length) →
    (spliceB B ws).length = B.length
  | [], _ => rfl
  | (o, bs) :: ws, h => by
    have h1 := h (o, bs) (by simp)
    have hl : (splice B o bs).length = B.length := splice_length _ _ _ h1
    simp only [spliceB]
    rw [spliceB_len _ ws (fun w hw => by rw [hl]; exact h w (by simp [hw])), hl]

/-- The ring writes for corners `j < t`: 12 bytes of point `cv j` at ring byte `12 j`. -/
def gatherW (P : Block) (cv : Nat → Nat) : Nat → List (Nat × Block)
  | 0 => []
  | t + 1 => gatherW P cv t ++ [((3 * t) * 4, (P.drop ((3 * cv t) * 4)).take (3 * 4))]

theorem gatherW_bound (P : Block) (cv : Nat → Nat) (t : Nat) (hP : ∀ j, j < t → (3 * cv j) * 4 + 12 ≤ P.length) :
    ∀ w ∈ gatherW P cv t, w.1 + w.2.length ≤ 12 * t := by
  induction t with
  | zero => simp [gatherW]
  | succ t ih =>
    intro w hw
    simp only [gatherW, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · have := ih (fun j hj => hP j (by omega)) w hw; omega
    · have := hP t (by omega); simp; omega

/-- A corner's vertex index is valid. -/
def CvOk (npts : Nat) (v : Nat) : Prop := v < 2 ^ 31 ∧ v < npts

instance (npts v : Nat) : Decidable (CvOk npts v) := by unfold CvOk; infer_instance

theorem ptrAddN_upd_ne (m : Mem) (b : Nat) (X : Block) (b' o k : Nat) (h : b' ≠ b) :
    ptrAddN (m.upd b X) (.ptr b' o) k = ptrAddN m (.ptr b' o) k := by simp [ptrAddN, Mem.upd, h]
theorem load_upd_ne (m : Mem) (b : Nat) (X : Block) (b' o : Nat) (ty : Ty) (h : b' ≠ b) :
    load (m.upd b X) ty (.ptr b' o) = load m ty (.ptr b' o) := by simp [load, readBytes, Mem.upd, h]

section
variable (m : Mem) (pb cb rb : Nat) (P CB R : Block) (npts cs c n : Nat) (cv : Nat → Nat)

def GInv (s : State) : Prop := ∃ t, s.locals 0 = some (.ptr pb 0) ∧ s.locals 1 = some (.int u64 npts) ∧
  s.locals 2 = some (.ptr cb 0) ∧ s.locals 3 = some (.int u64 cs) ∧ s.locals 4 = some (.int u64 c) ∧
  s.locals 5 = some (.int ⟨32, false⟩ n) ∧ s.locals 6 = some (.ptr rb 0) ∧ s.locals 7 = some (.int ⟨32, false⟩ t) ∧
  t ≤ n ∧ s.ro = false ∧ (∀ j, j < t → CvOk npts (cv j)) ∧ s.mem = m.upd rb (spliceB R (gatherW P cv t))

def GPost (s : State) : Prop :=
  (∀ j, j < n → CvOk npts (cv j)) ∧ s.mem = m.upd rb (spliceB R (gatherW P cv n))

def GPostR (v : Option Val) (_s : State) : Prop :=
  v = some (.int ⟨32, true⟩ 4294967295) ∧ ¬ (∀ j, j < n → CvOk npts (cv j))

def gMeasure (s : State) : Nat :=
  match s.locals 7 with
  | some (.int _ t) => n - t
  | _ => 0
end

section
variable (m : Mem) (pb cb rb : Nat) (P CB R : Block) (npts cs c n : Nat) (cv : Nat → Nat)

set_option maxHeartbeats 16000000 in
theorem gather_step (hP : m pb = some P) (hC : m cb = some CB) (hR : m rb = some R)
    (hrp : rb ≠ pb) (hrc : rb ≠ cb)
    (hcells : ∀ j, j < n → Cell CB (((c + j) * cs) * 4) 4 (cv j))
    (hpts : ∀ j, j < n → CvOk npts (cv j) → (3 * cv j) * 4 + 12 ≤ P.length)
    (hRl : 12 * n ≤ R.length) (hb : (c + n) * cs < 2 ^ 60) (hc64 : c + n < 2 ^ 60) (hn : 3 * n < 2 ^ 31) (hnp : npts < 2 ^ 60)
    (s : State) (hs : GInv m pb cb rb P R npts cs c n cv s) :
    ∃ K s', ((∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_tess_gather_f_loop0) = .ok (.brk, s')) ∧
        GPost m rb P R npts n cv s') ∨
      (∃ s1, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_tess_gather_f_loop0) = .ok (.normal, s1)) ∧
        (∀ f, K ≤ f → execStmt Gen.prog f s1 (loopStep Gen.tobj_tess_gather_f_loop0) = .ok (.normal, s')) ∧
        GInv m pb cb rb P R npts cs c n cv s' ∧ gMeasure n s' < gMeasure n s) ∨
      (∃ v, (∀ f, K ≤ f → execStmt Gen.prog f s (loopBody Gen.tobj_tess_gather_f_loop0) = .ok (.ret v, s')) ∧
        GPostR npts n cv v s') := by
  obtain ⟨t, h0, h1, h2, h3, h4, h5, h6, h7, ht, hro, hok, hmem⟩ := hs
  have hs0 : s = ⟨s.locals, s.mem, false⟩ := by rw [← hro]
  by_cases hlt : t < n
  · have hX := spliceB_len R (gatherW P cv t) (fun w hw => by
      have := gatherW_bound P cv t (fun j hj => hpts j (by omega) (hok j hj)) w hw; omega)
    generalize hXd : spliceB R (gatherW P cv t) = X at hmem hX
    have hc := hcells t hlt
    have hCBl := hc.1
    have hle : (c + t) * cs ≤ (c + n) * cs := Nat.mul_le_mul_right cs (by omega)
    have hm64 : (c + t) * cs % 18446744073709551616 = (c + t) * cs := Nat.mod_eq_of_lt (by omega)
    have hct : (c + t) % 18446744073709551616 = c + t := Nat.mod_eq_of_lt (by omega)
    have pc : ptrAddN (m.upd rb X) (.ptr cb 0) (((c + t) * cs) * 4) = .ok (.ptr cb (((c + t) * cs) * 4)) := by
      rw [ptrAddN_upd_ne m rb X cb 0 _ (Ne.symm hrc), ptrAddN_ptr m cb 0 _ CB hC (by omega)]; simp
    have lc : load (m.upd rb X) (.int ⟨32, true⟩) (.ptr cb (((c + t) * cs) * 4)) = .ok (.int ⟨32, true⟩ (cv t)) := by
      rw [load_upd_ne m rb X cb _ _ (Ne.symm hrc)]; exact load_int_cell m cb _ (cv t) ⟨32, true⟩ CB hC hc
    have hcv := hc.2.2
    by_cases hneg : 2 ^ 31 ≤ cv t
    · refine ⟨40, ⟨s.locals.upd 8 (.int ⟨32, true⟩ (cv t)), m.upd rb X, false⟩, Or.inr (Or.inr
        ⟨some (.int ⟨32, true⟩ 4294967295), fun f hf => ?_, rfl, fun h => by have := (h t hlt).1; omega⟩)⟩
      obtain ⟨f, rfl⟩ : ∃ j, f = j + 40 := ⟨f - 40, by omega⟩
      rw [hs0, hmem]
      mc_simp [loopBody, Gen.tobj_tess_gather_f_loop0, h0, h1, h2, h3, h4, h5, h6, h7, hlt, pc, lc, hm64, hct,
        bs_lt0_neg (cv t) hneg (by simpa using hcv)]
    by_cases hnp' : npts ≤ cv t
    · refine ⟨40, ⟨s.locals.upd 8 (.int ⟨32, true⟩ (cv t)), m.upd rb X, false⟩, Or.inr (Or.inr
        ⟨some (.int ⟨32, true⟩ 4294967295), fun f hf => ?_, rfl, fun h => by have := (h t hlt).2; omega⟩)⟩
      obtain ⟨f, rfl⟩ : ∃ j, f = j + 40 := ⟨f - 40, by omega⟩
      rw [hs0, hmem]
      mc_simp [loopBody, Gen.tobj_tess_gather_f_loop0, h0, h1, h2, h3, h4, h5, h6, h7, hlt, pc, lc, hm64, hct, hnp']
    · have hv : CvOk npts (cv t) := ⟨by omega, by omega⟩
      have hpl := hpts t hlt hv
      obtain ⟨Km, sm, hexm, hmrb, hmfr⟩ := memcpy_run (m.upd rb X) rb pb X P ((3 * t) * 4) ((3 * cv t) * 4) 12 hrp
        (by simp [Mem.upd]) (by simp [Mem.upd, Ne.symm hrp, hP]) (by omega) hpl (by decide)
      have hm3 : 3 * t % 4294967296 = 3 * t := Nat.mod_eq_of_lt (by omega)
      have hm3v : 3 * cv t % 18446744073709551616 = 3 * cv t := Nat.mod_eq_of_lt (by omega)
      have pr : ptrAddN (m.upd rb X) (.ptr rb 0) ((3 * t) * 4) = .ok (.ptr rb ((3 * t) * 4)) := by
        rw [ptrAddN_upd m rb 0 _ X (by omega)]; simp
      have pp : ptrAddN (m.upd rb X) (.ptr pb 0) ((3 * cv t) * 4) = .ok (.ptr pb ((3 * cv t) * 4)) := by
        rw [ptrAddN_upd_ne m rb X pb 0 _ (Ne.symm hrp), ptrAddN_ptr m pb 0 _ P hP (by omega)]; simp
      have hmem' : sm.mem = m.upd rb (splice X ((3 * t) * 4) ((P.drop ((3 * cv t) * 4)).take 12)) := by
        funext b; by_cases hb' : b = rb
        · subst hb'; rw [hmrb]; simp [Mem.upd]
        · rw [hmfr b hb']; simp [Mem.upd, hb']
      refine ⟨Km + 60, ⟨((s.locals.upd 8 (.int ⟨32, true⟩ (cv t))).upd 9 (.int u64 (3 * cv t))).upd 7
        (.int ⟨32, false⟩ (t + 1)), sm.mem, false⟩, Or.inr (Or.inl ⟨⟨(s.locals.upd 8 (.int ⟨32, true⟩ (cv t))).upd 9
        (.int u64 (3 * cv t)), sm.mem, false⟩, fun f hf => ?_, fun f hf => ?_, ?_, ?_⟩)⟩
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + Km + 60 := ⟨f - (Km + 60), by omega⟩
        rw [hs0, hmem]
        mc_simp [loopBody, Gen.tobj_tess_gather_f_loop0, h0, h1, h2, h3, h4, h5, h6, h7, hlt, pc, lc, hm64, hct,
          hneg, hnp', hm3, hm3v, pr, pp, hexm]
      · obtain ⟨f, rfl⟩ : ∃ j, f = j + Km + 60 := ⟨f - (Km + 60), by omega⟩
        mc_simp [loopStep, Gen.tobj_tess_gather_f_loop0, h7]
      · refine ⟨t + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, rfl, fun j hj => ?_, ?_⟩
        · mc_simp [h0]
        · mc_simp [h1]
        · mc_simp [h2]
        · mc_simp [h3]
        · mc_simp [h4]
        · mc_simp [h5]
        · mc_simp [h6]
        · mc_simp
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hok j hj
          · exact hv
        · show sm.mem = _
          rw [hmem', gatherW, spliceB_append, hXd]; rfl
      · mc_simp [gMeasure, h7]
        omega
  · have : t = n := by omega
    subst this
    refine ⟨20, s, Or.inl ⟨fun f hf => ?_, hok, hmem⟩⟩
    obtain ⟨f, rfl⟩ : ∃ j, f = j + 20 := ⟨f - 20, by omega⟩
    rw [hs0]
    mc_simp [loopBody, Gen.tobj_tess_gather_f_loop0, h5, h7]

set_option maxHeartbeats 16000000 in
/-- **`tobj_tess_gather_f`**: returns 0 and fills the ring iff every corner index is valid. -/
theorem gather_run (hP : m pb = some P) (hC : m cb = some CB) (hR : m rb = some R)
    (hrp : rb ≠ pb) (hrc : rb ≠ cb)
    (hcells : ∀ j, j < n → Cell CB (((c + j) * cs) * 4) 4 (cv j))
    (hpts : ∀ j, j < n → CvOk npts (cv j) → (3 * cv j) * 4 + 12 ≤ P.length)
    (hRl : 12 * n ≤ R.length) (hb : (c + n) * cs < 2 ^ 60) (hc64 : c + n < 2 ^ 60) (hn : 3 * n < 2 ^ 31)
    (hnp : npts < 2 ^ 60) :
    ∃ K s', (∀ k, K ≤ k → execStmt Gen.prog k
      ⟨frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr pb 0, .int u64 npts, .ptr cb 0, .int u64 cs, .int u64 c,
        .int ⟨32, false⟩ n, .ptr rb 0], m, false⟩ Gen.tobj_tess_gather_f.body =
        .ok (.ret (some (.int ⟨32, true⟩ (if ∀ j, j < n → CvOk npts (cv j) then 0 else 4294967295))), s')) ∧
      ((∀ j, j < n → CvOk npts (cv j)) → s'.mem = m.upd rb (spliceB R (gatherW P cv n))) := by
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4, 5, 6] [.ptr pb 0, .int u64 npts, .ptr cb 0, .int u64 cs,
      .int u64 c, .int ⟨32, false⟩ n, .ptr rb 0] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have hinv : GInv m pb cb rb P R npts cs c n cv ⟨L0.upd 7 (.int ⟨32, false⟩ 0), m, false⟩ := by
    refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, rfl, fun j hj => absurd hj (by omega), ?_⟩
    all_goals try (subst hL0; mc_simp)
    show m = m.upd rb R
    funext b; by_cases h : b = rb
    · subst h; simp [Mem.upd, hR]
    · simp [Mem.upd, h]
  obtain ⟨K, s', o, hl, hres⟩ := loop_meas_for (p := Gen.prog) (body := loopBody Gen.tobj_tess_gather_f_loop0)
    (step := loopStep Gen.tobj_tess_gather_f_loop0) _ _ _ (gMeasure n)
    (fun s hs => gather_step m pb cb rb P CB R npts cs c n cv hP hC hR hrp hrc hcells hpts hRl hb hc64 hn hnp s hs) _ hinv
  have hl' : ∀ k, K ≤ k → execStmt Gen.prog k ⟨L0.upd 7 (.int ⟨32, false⟩ 0), m, false⟩ Gen.tobj_tess_gather_f_loop0 =
      .ok (o, s') := hl
  rcases hres with ⟨rfl, hok, hmem⟩ | ⟨v, rfl, rfl, hbad⟩
  · refine ⟨K + 10, s', fun k hk => ?_, fun _ => hmem⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + K + 10 := ⟨k - (K + 10), by omega⟩
    subst hL0
    rw [if_pos hok]
    mc_simp [Gen.tobj_tess_gather_f, hl']
  · refine ⟨K + 10, s', fun k hk => ?_, fun h => absurd h hbad⟩
    obtain ⟨k, rfl⟩ : ∃ j, k = j + K + 10 := ⟨k - (K + 10), by omega⟩
    subst hL0
    rw [if_neg hbad]
    mc_simp [Gen.tobj_tess_gather_f, hl']
end

/-! ## `tobj_tess_face_poly_f`: one polygon through the verified core -/

/-- Per-face status byte from the core's status (OK 0, DEGENERATE 1, INVALID 2). -/
def faceSt (v : Nat) : Nat := if v = 2 then 2 else if v = 1 then 1 else 0
/-- Triangles emitted for an `n`-gon given the core status. -/
def faceNtri (v n : Nat) : Nat := if v = 2 then 0 else n - 2

/-- The descriptor fields `face_poly` writes (offset, width, value). -/
def descCells (ringb n ob sb ss : Nat) : List (Nat × Nat × Nat) :=
  [(0, 8, ptrPack (.ptr ringb 0)), (8, 4, n), (16, 8, ptrPack (.ptr ringb 0)), (24, 4, 0),
   (32, 8, ptrPack (.ptr ob 0)), (40, 4, 3 * (n - 2)), (48, 8, ptrPack (.ptr sb 0)), (56, 8, ss),
   (64, 8, ptrPack .null)]

section
variable (m : Mem) (ringb outb sb ob ntb stb : Nat) (D0 O NT ST : Block) (n k ss fi : Nat)

/-- What the batch needs from the polygon core (discharged from `core_f_polygon_refines`). -/
def CoreSpec (D : Block) (v : Nat) (s' : State) : Prop :=
  (∃ K, ∀ j, K ≤ j → execStmt Gen.prog j ⟨frameLocals [0, 1] [.ptr 1010 0, .ptr 1011 0], m.upd 1010 D, false⟩
      Gen.tobj_tess_polygon_core_f.body = .ok (.ret (some (.int ⟨32, false⟩ v)), s')) ∧
  v < 4294967296 ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ 1011 → b ≠ sb → b ≠ 1004 → s'.mem b = (m.upd 1010 D) b) ∧
  ∃ F, s'.mem ob = some F ∧ 12 * faceNtri v n ≤ F.length

set_option maxHeartbeats 16000000 in
theorem face_poly_run (hD0 : m 1010 = some D0) (hD0l : 72 ≤ D0.length)
    (hO : m outb = some O) (hNT : m ntb = some NT) (hST : m stb = some ST)
    (hOl : k * 4 + 12 * (n - 2) ≤ O.length) (hNTl : fi * 4 + 4 ≤ NT.length) (hSTl : fi + 1 ≤ ST.length)
    (hn4 : 4 ≤ n) (hn : 3 * n < 2 ^ 31) (hk : k < 2 ^ 60) (hfi : fi < 2 ^ 60) (hss : ss < 2 ^ 64)
    (hrgb : ringb < 4294967295) (hobb : ob < 4294967295) (hsbb : sb < 4294967295)
    (hdis : ∀ b, b = outb ∨ b = ntb ∨ b = stb → b ≠ 1010 ∧ b ≠ 1011 ∧ b ≠ 1013 ∧ b ≠ 1004 ∧ b ≠ ob ∧ b ≠ sb)
    (hon : outb ≠ ntb) (hos : outb ≠ stb) (hns : ntb ≠ stb)
    (vF : Block → Nat) (sF : Block → State)
    (hcore : ∀ D, D.length = D0.length → (∀ c ∈ descCells ringb n ob sb ss, Cell D c.1 c.2.1 c.2.2) →
      CoreSpec m sb ob n D (vF D) (sF D)) :
    ∃ D K s'', D.length = D0.length ∧ (∀ c ∈ descCells ringb n ob sb ss, Cell D c.1 c.2.1 c.2.2) ∧
      (∀ j, K ≤ j → execStmt Gen.prog j
        ⟨frameLocals [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [.ptr ringb 0, .int ⟨32, false⟩ n, .ptr outb 0, .int u64 k,
          .ptr sb 0, .int u64 ss, .ptr ob 0, .ptr ntb 0, .ptr stb 0, .int u64 fi], m, false⟩
          Gen.tobj_tess_face_poly_f.body =
          .ok (.ret (some (.int ⟨32, true⟩ (if vF D = 3 then 4294967295 else 0))), s'')) ∧
      (vF D ≠ 3 → ∀ F, (sF D).mem ob = some F →
        s''.mem outb = some (splice O (k * 4) (F.take (12 * faceNtri (vF D) n))) ∧
        s''.mem ntb = some (splice NT (fi * 4) (encodeLE 4 (faceNtri (vF D) n))) ∧
        s''.mem stb = some (splice ST fi (encodeLE 1 (faceSt (vF D)))) ∧
        (∀ b, b ≠ outb → b ≠ ntb → b ≠ stb → b ≠ 1010 → b ≠ 1011 → b ≠ 1013 → b ≠ 1004 → b ≠ ob → b ≠ sb →
          s''.mem b = m b)) := by
  have hm0 : m = m.upd 1010 D0 := by
    funext b; by_cases h : b = 1010
    · subst h; simp [Mem.upd, hD0]
    · simp [Mem.upd, h]
  have hpk : ∀ b, b < 4294967295 → ptrPack (.ptr b 0) < 256 ^ 8 := fun b hb => by simp [ptrPack]; omega
  have hn32 : n < 4294967296 := by omega
  have h3n : 3 * (n - 2) < 256 ^ 4 := by omega
  obtain ⟨X1, hX1, hl1⟩ : ∃ X, X = splice D0 0 (encodeLE 8 (ptrPack (.ptr ringb 0))) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by omega)]⟩
  have st1 : store (m.upd 1010 D0) .ptr (.ptr 1010 0) (.ptr ringb 0) = .ok (m.upd 1010 X1) := by
    rw [hX1]; exact store_ptr_upd m 1010 0 _ D0 (by omega)
  have pa1 : ptrAddN (m.upd 1010 D0) (.ptr 1010 0) 0 = .ok (.ptr 1010 0) := by
    rw [ptrAddN_upd m 1010 0 0 D0 (by omega)]
  have c1_1 : Cell X1 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX1]; exact cell_splice_same D0 0 8 _ (by omega) (hpk ringb hrgb)
  obtain ⟨X2, hX2, hl2⟩ : ∃ X, X = splice X1 8 (encodeLE 4 (n)) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl1]; omega)]; exact hl1⟩
  have st2 : store (m.upd 1010 X1) (.int ⟨32, false⟩) (.ptr 1010 8) (.int ⟨32, false⟩ n) = .ok (m.upd 1010 X2) := by
    rw [hX2]; exact store_int_upd m 1010 8 ⟨32, false⟩ (n) X1 (by rw [hl1]; simp; omega)
  have pa2 : ptrAddN (m.upd 1010 X1) (.ptr 1010 0) 8 = .ok (.ptr 1010 8) := by
    rw [ptrAddN_upd m 1010 0 8 X1 (by rw [hl1]; omega)]
  have c2_1 : Cell X2 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX2]; exact cell_splice_other X1 8 0 _ 0 8 _ (by simp; rw [hl1]; omega) c1_1 (by omega)
  have c2_2 : Cell X2 8 4 (n) := by
    rw [hX2]; exact cell_splice_same X1 8 4 _ (by rw [hl1]; omega) (by omega)
  obtain ⟨X3, hX3, hl3⟩ : ∃ X, X = splice X2 16 (encodeLE 8 (ptrPack (.ptr ringb 0))) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl2]; omega)]; exact hl2⟩
  have st3 : store (m.upd 1010 X2) .ptr (.ptr 1010 16) (.ptr ringb 0) = .ok (m.upd 1010 X3) := by
    rw [hX3]; exact store_ptr_upd m 1010 16 _ X2 (by rw [hl2]; omega)
  have pa3 : ptrAddN (m.upd 1010 X2) (.ptr 1010 0) 16 = .ok (.ptr 1010 16) := by
    rw [ptrAddN_upd m 1010 0 16 X2 (by rw [hl2]; omega)]
  have c3_1 : Cell X3 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX3]; exact cell_splice_other X2 16 0 _ 0 8 _ (by simp; rw [hl2]; omega) c2_1 (by omega)
  have c3_2 : Cell X3 8 4 (n) := by
    rw [hX3]; exact cell_splice_other X2 16 0 _ 8 4 _ (by simp; rw [hl2]; omega) c2_2 (by omega)
  have c3_3 : Cell X3 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX3]; exact cell_splice_same X2 16 8 _ (by rw [hl2]; omega) (hpk ringb hrgb)
  obtain ⟨X4, hX4, hl4⟩ : ∃ X, X = splice X3 24 (encodeLE 4 (0)) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl3]; omega)]; exact hl3⟩
  have st4 : store (m.upd 1010 X3) (.int ⟨32, false⟩) (.ptr 1010 24) (.int ⟨32, false⟩ 0) = .ok (m.upd 1010 X4) := by
    rw [hX4]; exact store_int_upd m 1010 24 ⟨32, false⟩ (0) X3 (by rw [hl3]; simp; omega)
  have pa4 : ptrAddN (m.upd 1010 X3) (.ptr 1010 0) 24 = .ok (.ptr 1010 24) := by
    rw [ptrAddN_upd m 1010 0 24 X3 (by rw [hl3]; omega)]
  have c4_1 : Cell X4 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX4]; exact cell_splice_other X3 24 0 _ 0 8 _ (by simp; rw [hl3]; omega) c3_1 (by omega)
  have c4_2 : Cell X4 8 4 (n) := by
    rw [hX4]; exact cell_splice_other X3 24 0 _ 8 4 _ (by simp; rw [hl3]; omega) c3_2 (by omega)
  have c4_3 : Cell X4 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX4]; exact cell_splice_other X3 24 0 _ 16 8 _ (by simp; rw [hl3]; omega) c3_3 (by omega)
  have c4_4 : Cell X4 24 4 (0) := by
    rw [hX4]; exact cell_splice_same X3 24 4 _ (by rw [hl3]; omega) (by omega)
  obtain ⟨X5, hX5, hl5⟩ : ∃ X, X = splice X4 32 (encodeLE 8 (ptrPack (.ptr ob 0))) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl4]; omega)]; exact hl4⟩
  have st5 : store (m.upd 1010 X4) .ptr (.ptr 1010 32) (.ptr ob 0) = .ok (m.upd 1010 X5) := by
    rw [hX5]; exact store_ptr_upd m 1010 32 _ X4 (by rw [hl4]; omega)
  have pa5 : ptrAddN (m.upd 1010 X4) (.ptr 1010 0) 32 = .ok (.ptr 1010 32) := by
    rw [ptrAddN_upd m 1010 0 32 X4 (by rw [hl4]; omega)]
  have c5_1 : Cell X5 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX5]; exact cell_splice_other X4 32 0 _ 0 8 _ (by simp; rw [hl4]; omega) c4_1 (by omega)
  have c5_2 : Cell X5 8 4 (n) := by
    rw [hX5]; exact cell_splice_other X4 32 0 _ 8 4 _ (by simp; rw [hl4]; omega) c4_2 (by omega)
  have c5_3 : Cell X5 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX5]; exact cell_splice_other X4 32 0 _ 16 8 _ (by simp; rw [hl4]; omega) c4_3 (by omega)
  have c5_4 : Cell X5 24 4 (0) := by
    rw [hX5]; exact cell_splice_other X4 32 0 _ 24 4 _ (by simp; rw [hl4]; omega) c4_4 (by omega)
  have c5_5 : Cell X5 32 8 (ptrPack (.ptr ob 0)) := by
    rw [hX5]; exact cell_splice_same X4 32 8 _ (by rw [hl4]; omega) (hpk ob hobb)
  obtain ⟨X6, hX6, hl6⟩ : ∃ X, X = splice X5 40 (encodeLE 4 (3 * (n - 2))) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl5]; omega)]; exact hl5⟩
  have st6 : store (m.upd 1010 X5) (.int ⟨32, false⟩) (.ptr 1010 40) (.int ⟨32, false⟩ (3 * (n - 2))) = .ok (m.upd 1010 X6) := by
    rw [hX6]; exact store_int_upd m 1010 40 ⟨32, false⟩ (3 * (n - 2)) X5 (by rw [hl5]; simp; omega)
  have pa6 : ptrAddN (m.upd 1010 X5) (.ptr 1010 0) 40 = .ok (.ptr 1010 40) := by
    rw [ptrAddN_upd m 1010 0 40 X5 (by rw [hl5]; omega)]
  have c6_1 : Cell X6 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX6]; exact cell_splice_other X5 40 0 _ 0 8 _ (by simp; rw [hl5]; omega) c5_1 (by omega)
  have c6_2 : Cell X6 8 4 (n) := by
    rw [hX6]; exact cell_splice_other X5 40 0 _ 8 4 _ (by simp; rw [hl5]; omega) c5_2 (by omega)
  have c6_3 : Cell X6 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX6]; exact cell_splice_other X5 40 0 _ 16 8 _ (by simp; rw [hl5]; omega) c5_3 (by omega)
  have c6_4 : Cell X6 24 4 (0) := by
    rw [hX6]; exact cell_splice_other X5 40 0 _ 24 4 _ (by simp; rw [hl5]; omega) c5_4 (by omega)
  have c6_5 : Cell X6 32 8 (ptrPack (.ptr ob 0)) := by
    rw [hX6]; exact cell_splice_other X5 40 0 _ 32 8 _ (by simp; rw [hl5]; omega) c5_5 (by omega)
  have c6_6 : Cell X6 40 4 (3 * (n - 2)) := by
    rw [hX6]; exact cell_splice_same X5 40 4 _ (by rw [hl5]; omega) (h3n)
  obtain ⟨X7, hX7, hl7⟩ : ∃ X, X = splice X6 48 (encodeLE 8 (ptrPack (.ptr sb 0))) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl6]; omega)]; exact hl6⟩
  have st7 : store (m.upd 1010 X6) .ptr (.ptr 1010 48) (.ptr sb 0) = .ok (m.upd 1010 X7) := by
    rw [hX7]; exact store_ptr_upd m 1010 48 _ X6 (by rw [hl6]; omega)
  have pa7 : ptrAddN (m.upd 1010 X6) (.ptr 1010 0) 48 = .ok (.ptr 1010 48) := by
    rw [ptrAddN_upd m 1010 0 48 X6 (by rw [hl6]; omega)]
  have c7_1 : Cell X7 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX7]; exact cell_splice_other X6 48 0 _ 0 8 _ (by simp; rw [hl6]; omega) c6_1 (by omega)
  have c7_2 : Cell X7 8 4 (n) := by
    rw [hX7]; exact cell_splice_other X6 48 0 _ 8 4 _ (by simp; rw [hl6]; omega) c6_2 (by omega)
  have c7_3 : Cell X7 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX7]; exact cell_splice_other X6 48 0 _ 16 8 _ (by simp; rw [hl6]; omega) c6_3 (by omega)
  have c7_4 : Cell X7 24 4 (0) := by
    rw [hX7]; exact cell_splice_other X6 48 0 _ 24 4 _ (by simp; rw [hl6]; omega) c6_4 (by omega)
  have c7_5 : Cell X7 32 8 (ptrPack (.ptr ob 0)) := by
    rw [hX7]; exact cell_splice_other X6 48 0 _ 32 8 _ (by simp; rw [hl6]; omega) c6_5 (by omega)
  have c7_6 : Cell X7 40 4 (3 * (n - 2)) := by
    rw [hX7]; exact cell_splice_other X6 48 0 _ 40 4 _ (by simp; rw [hl6]; omega) c6_6 (by omega)
  have c7_7 : Cell X7 48 8 (ptrPack (.ptr sb 0)) := by
    rw [hX7]; exact cell_splice_same X6 48 8 _ (by rw [hl6]; omega) (hpk sb hsbb)
  obtain ⟨X8, hX8, hl8⟩ : ∃ X, X = splice X7 56 (encodeLE 8 (ss)) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl7]; omega)]; exact hl7⟩
  have st8 : store (m.upd 1010 X7) (.int u64) (.ptr 1010 56) (.int u64 ss) = .ok (m.upd 1010 X8) := by
    rw [hX8]; exact store_int_upd m 1010 56 u64 (ss) X7 (by rw [hl7]; simp; omega)
  have pa8 : ptrAddN (m.upd 1010 X7) (.ptr 1010 0) 56 = .ok (.ptr 1010 56) := by
    rw [ptrAddN_upd m 1010 0 56 X7 (by rw [hl7]; omega)]
  have c8_1 : Cell X8 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 0 8 _ (by simp; rw [hl7]; omega) c7_1 (by omega)
  have c8_2 : Cell X8 8 4 (n) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 8 4 _ (by simp; rw [hl7]; omega) c7_2 (by omega)
  have c8_3 : Cell X8 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 16 8 _ (by simp; rw [hl7]; omega) c7_3 (by omega)
  have c8_4 : Cell X8 24 4 (0) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 24 4 _ (by simp; rw [hl7]; omega) c7_4 (by omega)
  have c8_5 : Cell X8 32 8 (ptrPack (.ptr ob 0)) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 32 8 _ (by simp; rw [hl7]; omega) c7_5 (by omega)
  have c8_6 : Cell X8 40 4 (3 * (n - 2)) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 40 4 _ (by simp; rw [hl7]; omega) c7_6 (by omega)
  have c8_7 : Cell X8 48 8 (ptrPack (.ptr sb 0)) := by
    rw [hX8]; exact cell_splice_other X7 56 0 _ 48 8 _ (by simp; rw [hl7]; omega) c7_7 (by omega)
  have c8_8 : Cell X8 56 8 (ss) := by
    rw [hX8]; exact cell_splice_same X7 56 8 _ (by rw [hl7]; omega) (by simpa using hss)
  obtain ⟨X9, hX9, hl9⟩ : ∃ X, X = splice X8 64 (encodeLE 8 (ptrPack .null)) ∧ X.length = D0.length :=
    ⟨_, rfl, by rw [splice_length' _ _ _ _ (by rw [hl8]; omega)]; exact hl8⟩
  have st9 : store (m.upd 1010 X8) .ptr (.ptr 1010 64) (.null) = .ok (m.upd 1010 X9) := by
    rw [hX9]; exact store_ptr_upd m 1010 64 _ X8 (by rw [hl8]; omega)
  have pa9 : ptrAddN (m.upd 1010 X8) (.ptr 1010 0) 64 = .ok (.ptr 1010 64) := by
    rw [ptrAddN_upd m 1010 0 64 X8 (by rw [hl8]; omega)]
  have c9_1 : Cell X9 0 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 0 8 _ (by simp; rw [hl8]; omega) c8_1 (by omega)
  have c9_2 : Cell X9 8 4 (n) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 8 4 _ (by simp; rw [hl8]; omega) c8_2 (by omega)
  have c9_3 : Cell X9 16 8 (ptrPack (.ptr ringb 0)) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 16 8 _ (by simp; rw [hl8]; omega) c8_3 (by omega)
  have c9_4 : Cell X9 24 4 (0) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 24 4 _ (by simp; rw [hl8]; omega) c8_4 (by omega)
  have c9_5 : Cell X9 32 8 (ptrPack (.ptr ob 0)) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 32 8 _ (by simp; rw [hl8]; omega) c8_5 (by omega)
  have c9_6 : Cell X9 40 4 (3 * (n - 2)) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 40 4 _ (by simp; rw [hl8]; omega) c8_6 (by omega)
  have c9_7 : Cell X9 48 8 (ptrPack (.ptr sb 0)) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 48 8 _ (by simp; rw [hl8]; omega) c8_7 (by omega)
  have c9_8 : Cell X9 56 8 (ss) := by
    rw [hX9]; exact cell_splice_other X8 64 0 _ 56 8 _ (by simp; rw [hl8]; omega) c8_8 (by omega)
  have c9_9 : Cell X9 64 8 (ptrPack .null) := by
    rw [hX9]; exact cell_splice_same X8 64 8 _ (by rw [hl8]; omega) (by simp [ptrPack])
  have hcells : ∀ c ∈ descCells ringb n ob sb ss, Cell X9 c.1 c.2.1 c.2.2 := by
    intro c hc
    simp only [descCells, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [c9_1, c9_2, c9_3, c9_4, c9_5, c9_6, c9_7, c9_8, c9_9]
  obtain ⟨⟨Kc, hKc⟩, hv4, hfr, F0, hF0, hF0l⟩ := hcore X9 hl9 hcells
  refine ⟨X9, ?_⟩
  generalize hv : vF X9 = v at hKc hv4 hF0l ⊢
  generalize hsc : sF X9 = sc at hKc hfr hF0 ⊢
  have hM : ∀ b, b = outb ∨ b = ntb ∨ b = stb → sc.mem b = m b := fun b hb => by
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hdis b hb
    rw [hfr b d3 d5 d2 d6 d4]; simp [Mem.upd, d1]
  have hc3 : ∀ x, x < 4294967296 → (x % 4294967296) = x := fun x hx => Nat.mod_eq_of_lt hx
  have hv6 : (if 2 ≤ n then 3 * (n - 2) else 0) % 4294967296 = 3 * (n - 2) := by
    rw [if_pos (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have hn2 : (if 2 ≤ n then n - 2 else 0) = n - 2 := if_pos (by omega)
  have hMO := hM outb (Or.inl rfl)
  have hMN := hM ntb (Or.inr (Or.inl rfl))
  have hMS := hM stb (Or.inr (Or.inr rfl))
  obtain ⟨-, -, -, -, hob_o, -⟩ := hdis outb (Or.inl rfl)
  have pO : ptrAddN sc.mem (.ptr outb 0) (k * 4) = .ok (.ptr outb (k * 4)) := by
    rw [ptrAddN_ptr sc.mem outb 0 _ O (by rw [hMO, hO]) (by omega)]; simp
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ (v ≠ 1 ∧ v ≠ 2 ∧ v ≠ 3) by omega) with
    rfl | rfl | rfl | rfl | ⟨hv1, hv2, hv3'⟩
  · have hlen : 3 * (n - 2) * 4 = 12 * faceNtri 0 n := by simp [faceNtri]; omega
    have hc1 : 3 * (n - 2) % 18446744073709551616 = 3 * (n - 2) := Nat.mod_eq_of_lt (by omega)
    have hc2 : 3 * (n - 2) * 4 % 18446744073709551616 = 3 * (n - 2) * 4 := Nat.mod_eq_of_lt (by omega)
    obtain ⟨Km, sm, hexm, hmo, hmfr⟩ := memcpy_run sc.mem outb ob O F0 (k * 4) 0 (3 * (n - 2) * 4) hob_o
      (by rw [hMO, hO]) hF0 (by omega) (by rw [hlen]; simpa using hF0l) (by omega)
    have hsmN : sm.mem ntb = some NT := by rw [hmfr ntb (Ne.symm hon), hMN, hNT]
    have pN : ptrAddN sm.mem (.ptr ntb 0) (fi * 4) = .ok (.ptr ntb (fi * 4)) := by
      rw [ptrAddN_ptr sm.mem ntb 0 _ NT hsmN (by omega)]; simp
    have sN : store sm.mem (.int ⟨32, false⟩) (.ptr ntb (fi * 4)) (.int ⟨32, false⟩ (n - 2)) =
        .ok (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) :=
      store_int_cell sm.mem ntb (fi * 4) (n - 2) ⟨32, false⟩ NT hsmN (by simp [IntTy.bytes]; omega)
    have hsmS : (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) stb = some ST := by
      rw [Mem.upd_ne _ _ (Ne.symm hns), hmfr stb (Ne.symm hos), hMS, hST]
    have pS : ptrAddN (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) (.ptr stb 0) fi = .ok (.ptr stb fi) := by
      rw [ptrAddN_ptr _ stb 0 _ ST hsmS (by omega)]; simp
    have sS : store (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) (.int ⟨8, false⟩) (.ptr stb fi)
        (.int ⟨8, false⟩ 0) = .ok ((sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))).upd stb
          (splice ST fi (encodeLE 1 0))) :=
      store_int_cell _ stb fi 0 ⟨8, false⟩ ST hsmS (by simp [IntTy.bytes]; omega)
    refine ⟨Kc + Km + 100, ?_, hl9, hcells, fun j hj => ?_, ?_⟩
    rotate_left
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + Kc + Km + 100 := ⟨j - (Kc + Km + 100), by omega⟩
      rw [hm0]
      simp (config := {implicitDefEqProofs := false, maxSteps := 4000000})
        (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply,
        Gen.tobj_tess_face_poly_f, st1, st2, st3, st4, st5, st6, st7, st8, st9,
        pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, pa9, hKc, hn2, hc1, hc2, pO, hexm, pN, sN, pS, sS]
      rfl
    · intro _ F hF
      rw [hF0] at hF; cases hF
      refine ⟨?_, ?_, ?_, fun b b1 b2 b3 b4 b5 b6 b7 b8 b9 => ?_⟩
      · show ((sm.mem.upd ntb _).upd stb _) outb = _
        rw [Mem.upd_ne _ _ hos, Mem.upd_ne _ _ hon, hmo, ← hlen]; simp
      · show ((sm.mem.upd ntb _).upd stb _) ntb = _
        rw [Mem.upd_ne _ _ hns, Mem.upd_same]; simp [faceNtri]
      · show ((sm.mem.upd ntb _).upd stb _) stb = _
        rw [Mem.upd_same]; simp [faceSt]
      · show ((sm.mem.upd ntb _).upd stb _) b = _
        rw [Mem.upd_ne _ _ b3, Mem.upd_ne _ _ b2, hmfr b b1, hfr b b6 b8 b5 b9 b7]; simp [Mem.upd, b4]
  · have hlen : 3 * (n - 2) * 4 = 12 * faceNtri 1 n := by simp [faceNtri]; omega
    have hc1 : 3 * (n - 2) % 18446744073709551616 = 3 * (n - 2) := Nat.mod_eq_of_lt (by omega)
    have hc2 : 3 * (n - 2) * 4 % 18446744073709551616 = 3 * (n - 2) * 4 := Nat.mod_eq_of_lt (by omega)
    obtain ⟨Km, sm, hexm, hmo, hmfr⟩ := memcpy_run sc.mem outb ob O F0 (k * 4) 0 (3 * (n - 2) * 4) hob_o
      (by rw [hMO, hO]) hF0 (by omega) (by rw [hlen]; simpa using hF0l) (by omega)
    have hsmN : sm.mem ntb = some NT := by rw [hmfr ntb (Ne.symm hon), hMN, hNT]
    have pN : ptrAddN sm.mem (.ptr ntb 0) (fi * 4) = .ok (.ptr ntb (fi * 4)) := by
      rw [ptrAddN_ptr sm.mem ntb 0 _ NT hsmN (by omega)]; simp
    have sN : store sm.mem (.int ⟨32, false⟩) (.ptr ntb (fi * 4)) (.int ⟨32, false⟩ (n - 2)) =
        .ok (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) :=
      store_int_cell sm.mem ntb (fi * 4) (n - 2) ⟨32, false⟩ NT hsmN (by simp [IntTy.bytes]; omega)
    have hsmS : (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) stb = some ST := by
      rw [Mem.upd_ne _ _ (Ne.symm hns), hmfr stb (Ne.symm hos), hMS, hST]
    have pS : ptrAddN (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) (.ptr stb 0) fi = .ok (.ptr stb fi) := by
      rw [ptrAddN_ptr _ stb 0 _ ST hsmS (by omega)]; simp
    have sS : store (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) (.int ⟨8, false⟩) (.ptr stb fi)
        (.int ⟨8, false⟩ 1) = .ok ((sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))).upd stb
          (splice ST fi (encodeLE 1 1))) :=
      store_int_cell _ stb fi 1 ⟨8, false⟩ ST hsmS (by simp [IntTy.bytes]; omega)
    refine ⟨Kc + Km + 100, ?_, hl9, hcells, fun j hj => ?_, ?_⟩
    rotate_left
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + Kc + Km + 100 := ⟨j - (Kc + Km + 100), by omega⟩
      rw [hm0]
      simp (config := {implicitDefEqProofs := false, maxSteps := 4000000})
        (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply,
        Gen.tobj_tess_face_poly_f, st1, st2, st3, st4, st5, st6, st7, st8, st9,
        pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, pa9, hKc, hn2, hc1, hc2, pO, hexm, pN, sN, pS, sS]
      rfl
    · intro _ F hF
      rw [hF0] at hF; cases hF
      refine ⟨?_, ?_, ?_, fun b b1 b2 b3 b4 b5 b6 b7 b8 b9 => ?_⟩
      · show ((sm.mem.upd ntb _).upd stb _) outb = _
        rw [Mem.upd_ne _ _ hos, Mem.upd_ne _ _ hon, hmo, ← hlen]; simp
      · show ((sm.mem.upd ntb _).upd stb _) ntb = _
        rw [Mem.upd_ne _ _ hns, Mem.upd_same]; simp [faceNtri]
      · show ((sm.mem.upd ntb _).upd stb _) stb = _
        rw [Mem.upd_same]; simp [faceSt]
      · show ((sm.mem.upd ntb _).upd stb _) b = _
        rw [Mem.upd_ne _ _ b3, Mem.upd_ne _ _ b2, hmfr b b1, hfr b b6 b8 b5 b9 b7]; simp [Mem.upd, b4]
  · have hlen : 0 = 12 * faceNtri 2 n := by simp [faceNtri]
    obtain ⟨Km, sm, hexm, hmo, hmfr⟩ := memcpy_run sc.mem outb ob O F0 (k * 4) 0 (0) hob_o
      (by rw [hMO, hO]) hF0 (by omega) (by simp) (by omega)
    have hsmN : sm.mem ntb = some NT := by rw [hmfr ntb (Ne.symm hon), hMN, hNT]
    have pN : ptrAddN sm.mem (.ptr ntb 0) (fi * 4) = .ok (.ptr ntb (fi * 4)) := by
      rw [ptrAddN_ptr sm.mem ntb 0 _ NT hsmN (by omega)]; simp
    have sN : store sm.mem (.int ⟨32, false⟩) (.ptr ntb (fi * 4)) (.int ⟨32, false⟩ (0)) =
        .ok (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (0)))) :=
      store_int_cell sm.mem ntb (fi * 4) (0) ⟨32, false⟩ NT hsmN (by simp [IntTy.bytes]; omega)
    have hsmS : (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (0)))) stb = some ST := by
      rw [Mem.upd_ne _ _ (Ne.symm hns), hmfr stb (Ne.symm hos), hMS, hST]
    have pS : ptrAddN (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (0)))) (.ptr stb 0) fi = .ok (.ptr stb fi) := by
      rw [ptrAddN_ptr _ stb 0 _ ST hsmS (by omega)]; simp
    have sS : store (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (0)))) (.int ⟨8, false⟩) (.ptr stb fi)
        (.int ⟨8, false⟩ 2) = .ok ((sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (0)))).upd stb
          (splice ST fi (encodeLE 1 2))) :=
      store_int_cell _ stb fi 2 ⟨8, false⟩ ST hsmS (by simp [IntTy.bytes]; omega)
    refine ⟨Kc + Km + 100, ?_, hl9, hcells, fun j hj => ?_, ?_⟩
    rotate_left
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + Kc + Km + 100 := ⟨j - (Kc + Km + 100), by omega⟩
      rw [hm0]
      simp (config := {implicitDefEqProofs := false, maxSteps := 4000000})
        (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply,
        Gen.tobj_tess_face_poly_f, st1, st2, st3, st4, st5, st6, st7, st8, st9,
        pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, pa9, hKc, hn2, pO, hexm, pN, sN, pS, sS]
      rfl
    · intro _ F hF
      rw [hF0] at hF; cases hF
      refine ⟨?_, ?_, ?_, fun b b1 b2 b3 b4 b5 b6 b7 b8 b9 => ?_⟩
      · show ((sm.mem.upd ntb _).upd stb _) outb = _
        rw [Mem.upd_ne _ _ hos, Mem.upd_ne _ _ hon, hmo, ← hlen]; simp
      · show ((sm.mem.upd ntb _).upd stb _) ntb = _
        rw [Mem.upd_ne _ _ hns, Mem.upd_same]; simp [faceNtri]
      · show ((sm.mem.upd ntb _).upd stb _) stb = _
        rw [Mem.upd_same]; simp [faceSt]
      · show ((sm.mem.upd ntb _).upd stb _) b = _
        rw [Mem.upd_ne _ _ b3, Mem.upd_ne _ _ b2, hmfr b b1, hfr b b6 b8 b5 b9 b7]; simp [Mem.upd, b4]
  · refine ⟨Kc + 100, ?_, hl9, hcells, fun j hj => ?_, fun h => absurd rfl h⟩
    swap
    obtain ⟨j, rfl⟩ : ∃ i, j = i + Kc + 100 := ⟨j - (Kc + 100), by omega⟩
    rw [hm0]
    mc_simp [Gen.tobj_tess_face_poly_f, st1, st2, st3, st4, st5, st6, st7, st8, st9,
      pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, pa9, hKc, hv6]
    rfl
  · have hlen : 3 * (n - 2) * 4 = 12 * faceNtri v n := by simp [faceNtri, hv2]; omega
    have hv32 : v % 4294967296 = v := Nat.mod_eq_of_lt hv4
    have hc1 : 3 * (n - 2) % 18446744073709551616 = 3 * (n - 2) := Nat.mod_eq_of_lt (by omega)
    have hc2 : 3 * (n - 2) * 4 % 18446744073709551616 = 3 * (n - 2) * 4 := Nat.mod_eq_of_lt (by omega)
    obtain ⟨Km, sm, hexm, hmo, hmfr⟩ := memcpy_run sc.mem outb ob O F0 (k * 4) 0 (3 * (n - 2) * 4) hob_o
      (by rw [hMO, hO]) hF0 (by omega) (by rw [hlen]; simpa using hF0l) (by omega)
    have hsmN : sm.mem ntb = some NT := by rw [hmfr ntb (Ne.symm hon), hMN, hNT]
    have pN : ptrAddN sm.mem (.ptr ntb 0) (fi * 4) = .ok (.ptr ntb (fi * 4)) := by
      rw [ptrAddN_ptr sm.mem ntb 0 _ NT hsmN (by omega)]; simp
    have sN : store sm.mem (.int ⟨32, false⟩) (.ptr ntb (fi * 4)) (.int ⟨32, false⟩ (n - 2)) =
        .ok (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) :=
      store_int_cell sm.mem ntb (fi * 4) (n - 2) ⟨32, false⟩ NT hsmN (by simp [IntTy.bytes]; omega)
    have hsmS : (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) stb = some ST := by
      rw [Mem.upd_ne _ _ (Ne.symm hns), hmfr stb (Ne.symm hos), hMS, hST]
    have pS : ptrAddN (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) (.ptr stb 0) fi = .ok (.ptr stb fi) := by
      rw [ptrAddN_ptr _ stb 0 _ ST hsmS (by omega)]; simp
    have sS : store (sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))) (.int ⟨8, false⟩) (.ptr stb fi)
        (.int ⟨8, false⟩ 0) = .ok ((sm.mem.upd ntb (splice NT (fi * 4) (encodeLE 4 (n - 2)))).upd stb
          (splice ST fi (encodeLE 1 0))) :=
      store_int_cell _ stb fi 0 ⟨8, false⟩ ST hsmS (by simp [IntTy.bytes]; omega)
    refine ⟨Kc + Km + 100, ?_, hl9, hcells, fun j hj => ?_, ?_⟩
    rotate_left
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + Kc + Km + 100 := ⟨j - (Kc + Km + 100), by omega⟩
      rw [hm0]
      simp (config := {implicitDefEqProofs := false, maxSteps := 4000000})
        (disch := first | omega | (simp; done) | (simp; omega)) [mc, -Obj.C.frameLocals_apply,
        Gen.tobj_tess_face_poly_f, st1, st2, st3, st4, st5, st6, st7, st8, st9,
        pa1, pa2, pa3, pa4, pa5, pa6, pa7, pa8, pa9, hKc, hn2, hc1, hc2, pO, hexm, pN, sN, pS, sS, hv32, hv1, hv2, hv3']
      rfl
    · intro _ F hF
      rw [hF0] at hF; cases hF
      refine ⟨?_, ?_, ?_, fun b b1 b2 b3 b4 b5 b6 b7 b8 b9 => ?_⟩
      · show ((sm.mem.upd ntb _).upd stb _) outb = _
        rw [Mem.upd_ne _ _ hos, Mem.upd_ne _ _ hon, hmo, ← hlen]; simp
      · show ((sm.mem.upd ntb _).upd stb _) ntb = _
        rw [Mem.upd_ne _ _ hns, Mem.upd_same]; simp [faceNtri, hv2]
      · show ((sm.mem.upd ntb _).upd stb _) stb = _
        rw [Mem.upd_same]; simp [faceSt, hv1, hv2]
      · show ((sm.mem.upd ntb _).upd stb _) b = _
        rw [Mem.upd_ne _ _ b3, Mem.upd_ne _ _ b2, hmfr b b1, hfr b b6 b8 b5 b9 b7]; simp [Mem.upd, b4]
end

end Obj.Core
