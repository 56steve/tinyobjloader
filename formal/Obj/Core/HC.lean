import Obj.Core.Env
/-! Face/line/point corners: `tobj_core_corner_rec`, `tobj_core_corners`, `tobj_core_ntok`. -/
namespace Obj.Core
open Obj.C

/-- `(vertex resolved?, vertex, normal, texcoord)` as 32-bit patterns, as `tobj_core_corner` leaves them. -/
def cornerIdx (blk : Block) (q te nv nvt nvn : Nat) : Bool × Nat × Nat × Nat :=
  match scanIdxM blk q te with
  | none => (false, NEG1, NEG1, NEG1)
  | some (q', neg, mag) =>
    ((fixM neg mag nv).1, (fixM neg mag nv).2, ((cornerTailM blk q' te nvt nvn).2.getD NEG1),
      ((cornerTailM blk q' te nvt nvn).1.getD NEG1))

theorem fixM_lt (neg mag n : Nat) : (fixM neg mag n).2 < 2 ^ 32 := by
  unfold fixM; split
  · decide
  · split
    · exact Nat.mod_lt _ (by decide)
    · split
      · decide
      · exact Nat.mod_lt _ (by decide)

theorem cornerPartM_lt (blk : Block) (q e num : Nat) : ∀ x, (cornerPartM blk q e num).2 = some x → x < 2 ^ 32 := by
  intro x hx
  unfold cornerPartM at hx
  split at hx; · simp at hx
  split at hx; · simp at hx
  split at hx
  · simp at hx
  · simp only [Option.some.injEq] at hx; rw [← hx]; exact fixM_lt _ _ _

theorem cornerTailM_lt (blk : Block) (q e nvt nvn : Nat) :
    ((cornerTailM blk q e nvt nvn).1.getD NEG1) < 2 ^ 32 ∧ ((cornerTailM blk q e nvt nvn).2.getD NEG1) < 2 ^ 32 := by
  have g : ∀ o : Option Nat, (∀ x, o = some x → x < 2 ^ 32) → o.getD NEG1 < 2 ^ 32 := by
    intro o h; cases o with
    | none => simp [NEG1]
    | some x => exact h x rfl
  unfold cornerTailM
  split; · simp [NEG1]
  split; · simp [NEG1]
  dsimp only
  split
  · exact ⟨g _ (cornerPartM_lt _ _ _ _), by simp [NEG1]⟩
  split
  · exact ⟨g _ (cornerPartM_lt _ _ _ _), by simp [NEG1]⟩
  · exact ⟨g _ (cornerPartM_lt _ _ _ _), g _ (cornerPartM_lt _ _ _ _)⟩

theorem cornerIdx_lt (blk : Block) (q te nv nvt nvn : Nat) :
    (cornerIdx blk q te nv nvt nvn).2.1 < 2 ^ 32 ∧ (cornerIdx blk q te nv nvt nvn).2.2.1 < 2 ^ 32 ∧
      (cornerIdx blk q te nv nvt nvn).2.2.2 < 2 ^ 32 := by
  unfold cornerIdx; split
  · simp [NEG1]
  · exact ⟨fixM_lt _ _ _, (cornerTailM_lt _ _ _ _ _).2, (cornerTailM_lt _ _ _ _ _).1⟩

theorem applyOpt_cell_same (blk : Block) (o v : Nat) (r : Option Nat) (h : o + 4 ≤ blk.length) (hr : r = some v)
    (hv : v < 2 ^ 32) : Cell (applyOpt blk o r) o 4 v := by
  subst hr; exact cell_splice_same _ _ _ _ h (by simpa using hv)

theorem applyOpt_cell_none (blk : Block) (o : Nat) (c : Cell blk o 4 NEG1) :
    Cell (applyOpt blk o none) o 4 NEG1 := c

theorem applyOpt_cell_other (blk : Block) (o : Nat) (r : Option Nat) (h : o + 4 ≤ blk.length)
    (o' k v : Nat) (c : Cell blk o' k v) (hd : o' + k ≤ o ∨ o + 4 ≤ o') : Cell (applyOpt blk o r) o' k v := by
  cases r with
  | none => exact c
  | some x => exact cell_splice_other blk o 0 _ o' k v (by simp; omega) c (by simpa using hd)

theorem cornerM_cells (blk : Block) (q te nv nvt nvn : Nat) (oblk : Block) (oo : Nat) (h : oo + 12 ≤ oblk.length) :
    (cornerM blk q te nv nvt nvn oblk oo).1 = (cornerIdx blk q te nv nvt nvn).1 ∧
    Cell (cornerM blk q te nv nvt nvn oblk oo).2 oo 4 (cornerIdx blk q te nv nvt nvn).2.1 ∧
    Cell (cornerM blk q te nv nvt nvn oblk oo).2 (oo + 4) 4 (cornerIdx blk q te nv nvt nvn).2.2.1 ∧
    Cell (cornerM blk q te nv nvt nvn oblk oo).2 (oo + 8) 4 (cornerIdx blk q te nv nvt nvn).2.2.2 := by
  have l0 := cornerInit_length oblk oo h
  have hN : NEG1 < 256 ^ 4 := by decide
  have a1 : (splice oblk oo (encodeLE 4 NEG1)).length = oblk.length := splice_length' _ _ 4 _ (by omega)
  have a2 : (splice (splice oblk oo (encodeLE 4 NEG1)) (oo + 4) (encodeLE 4 NEG1)).length = oblk.length := by
    rw [splice_length' _ _ 4 _ (by omega), a1]
  have k0 : Cell (splice oblk oo (encodeLE 4 NEG1)) oo 4 NEG1 := cell_splice_same _ _ _ _ (by omega) hN
  have k0' : Cell (splice (splice oblk oo (encodeLE 4 NEG1)) (oo + 4) (encodeLE 4 NEG1)) oo 4 NEG1 :=
    cell_splice_other _ _ 0 _ _ _ _ (by simp; omega) k0 (by simp)
  have k4 : Cell (splice (splice oblk oo (encodeLE 4 NEG1)) (oo + 4) (encodeLE 4 NEG1)) (oo + 4) 4 NEG1 :=
    cell_splice_same _ _ _ _ (by omega) hN
  have c0 : Cell (cornerInit oblk oo) oo 4 NEG1 :=
    cell_splice_other _ _ 0 _ _ _ _ (by simp; omega) k0' (by simp)
  have c4 : Cell (cornerInit oblk oo) (oo + 4) 4 NEG1 :=
    cell_splice_other _ _ 0 _ _ _ _ (by simp; omega) k4 (by simp)
  have c8 : Cell (cornerInit oblk oo) (oo + 8) 4 NEG1 := cell_splice_same _ _ _ _ (by omega) hN
  cases hs : scanIdxM blk q te with
  | none => simp only [cornerM, cornerIdx, hs]; exact ⟨trivial, c0, c4, c8⟩
  | some x =>
    obtain ⟨q', neg, mag⟩ := x
    simp only [cornerM, cornerIdx, hs]
    have hv := fixM_lt neg mag nv
    obtain ⟨ht1, ht2⟩ := cornerTailM_lt blk q' te nvt nvn
    have g1 : ∀ x, (cornerTailM blk q' te nvt nvn).1 = some x → x < 2 ^ 32 := fun x h => by
      have := ht1; rw [h] at this; simpa using this
    have g2 : ∀ x, (cornerTailM blk q' te nvt nvn).2 = some x → x < 2 ^ 32 := fun x h => by
      have := ht2; rw [h] at this; simpa using this
    generalize (cornerTailM blk q' te nvt nvn).1 = r8 at g1 ⊢
    generalize (cornerTailM blk q' te nvt nvn).2 = r4 at g2 ⊢
    have l1 : (splice (cornerInit oblk oo) oo (encodeLE 4 (fixM neg mag nv).2)).length = oblk.length := by
      rw [splice_length' _ _ 4 _ (by omega), l0]
    have d0 := cell_splice_same (cornerInit oblk oo) oo 4 (fixM neg mag nv).2 (by omega) (by simpa using hv)
    have d4 : Cell (splice (cornerInit oblk oo) oo (encodeLE 4 (fixM neg mag nv).2)) (oo + 4) 4 NEG1 :=
      cell_splice_other _ _ 0 _ _ _ _ (by simp; omega) c4 (by simp)
    have d8 : Cell (splice (cornerInit oblk oo) oo (encodeLE 4 (fixM neg mag nv).2)) (oo + 8) 4 NEG1 :=
      cell_splice_other _ _ 0 _ _ _ _ (by simp; omega) c8 (by simp)
    generalize splice (cornerInit oblk oo) oo (encodeLE 4 (fixM neg mag nv).2) = B1 at l1 d0 d4 d8 ⊢
    have l2 : (applyOpt B1 (oo + 8) r8).length = oblk.length := by rw [applyOpt_length _ _ _ (by omega), l1]
    have e0 : Cell (applyOpt B1 (oo + 8) r8) oo 4 (fixM neg mag nv).2 :=
      applyOpt_cell_other _ _ _ (by omega) _ _ _ d0 (by omega)
    have e4 : Cell (applyOpt B1 (oo + 8) r8) (oo + 4) 4 NEG1 := applyOpt_cell_other _ _ _ (by omega) _ _ _ d4 (by omega)
    have e8 : Cell (applyOpt B1 (oo + 8) r8) (oo + 8) 4 (r8.getD NEG1) := by
      cases r8 with
      | none => exact d8
      | some x => exact applyOpt_cell_same _ _ _ _ (by omega) rfl (g1 x rfl)
    generalize applyOpt B1 (oo + 8) r8 = B2 at l2 e0 e4 e8 ⊢
    refine ⟨trivial, applyOpt_cell_other _ _ _ (by omega) _ _ _ e0 (by omega), ?_,
      applyOpt_cell_other _ _ _ (by omega) _ _ _ e8 (by omega)⟩
    cases r4 with
    | none => exact e4
    | some x => exact applyOpt_cell_same _ _ _ _ (by omega) rfl (g2 x rfl)

theorem bs_ge0_neg (a : Nat) (h1 : 2 ^ 31 ≤ a) (h2 : a < 2 ^ 32) :
    binInt .ge ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 0) = .ok (boolVal false) := by
  simp [binInt, intOf, IntTy.toInt, IntTy.modulus]
  rw [if_pos (by omega)]; congr 1; simp; omega
theorem bs_lt0_neg (a : Nat) (h1 : 2 ^ 31 ≤ a) (h2 : a < 2 ^ 32) :
    binInt .lt ⟨32, true⟩ (.int ⟨32, true⟩ a) (.int ⟨32, true⟩ 0) = .ok (boolVal true) := by
  simp [binInt, intOf, IntTy.toInt, IntTy.modulus]
  rw [if_pos (by omega)]; congr 1; simp; omega

/-! Splitting a generated body `a; b; c; tail`. -/
def seqNth : Nat → Stmt → Stmt
  | 0, .seq a _ => a
  | k + 1, .seq _ b => seqNth k b
  | _, s => s
def seqDrop : Nat → Stmt → Stmt
  | 0, s => s
  | k + 1, .seq _ b => seqDrop k b
  | _, s => s

def crTail : Stmt := seqDrop 3 Gen.tobj_core_corner_rec.body

theorem cr_body : Gen.tobj_core_corner_rec.body = .seq (seqNth 0 Gen.tobj_core_corner_rec.body)
    (.seq (seqNth 1 Gen.tobj_core_corner_rec.body) (.seq (seqNth 2 Gen.tobj_core_corner_rec.body) crTail)) := rfl

theorem cornerIdx_false (blk : Block) (q te nv nvt nvn : Nat) (h : (cornerIdx blk q te nv nvt nvn).1 = false) :
    (cornerIdx blk q te nv nvt nvn).2.1 = NEG1 := by
  unfold cornerIdx at *; split at h
  · rfl
  · rename_i q' neg mag _
    simp only at h ⊢
    unfold fixM at h ⊢; split
    · rfl
    · rename_i h1; rw [if_neg h1] at h; split
      · rename_i h2; rw [if_pos h2] at h; simp at h
      · rename_i h2; rw [if_neg h2] at h; split
        · rfl
        · rename_i h3; rw [if_neg h3] at h; simp at h

def crRec (kind vi ni ti : Nat) : Rec := { { { recInit kind with i0 := vi } with i1 := ni } with i2 := ti }

/-- Model of `tobj_core_corner_rec`: (in-range bit, new state, records). -/
def crM (blk : Block) (q te : Nat) (σ : CSt) (kind : Nat) (keep : Bool) : Nat × CSt × List Rec :=
  let c := cornerIdx blk q te σ.nv σ.nvt σ.nvn
  let w := if c.1 then [] else [warnRec 2 σ.line]
  let em := if keep then [crRec kind c.2.1 c.2.2.1 c.2.2.2] else []
  (if c.2.1 < 2 ^ 31 ∧ c.2.1 < σ.nv then 1 else 0, { σ with nrec := σ.nrec + w.length + em.length }, w ++ em)

section
variable (blk : Block) (vb sb so lb lo : Nat) (LB : Block)

set_option maxHeartbeats 16000000 in
theorem cr_tail (LV LA LL : Nat) (M : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL M σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (L : Locals) (h0 : L 0 = some (.ptr sb so)) (keep : Bool)
    (h4 : L 4 = some (.int ⟨8, false⟩ (if keep then 1 else 0)))
    (kind vi ni ti : Nat) (hvi : vi < 2 ^ 32) (hni : ni < 2 ^ 32) (hti : ti < 2 ^ 32)
    (X1 : Block) (hX1 : M 1105 = some X1) (hra : RecAt X1 0 (recInit kind))
    (B6 : Block) (hB6 : M 1106 = some B6) (c0 : Cell B6 0 4 vi) (c4 : Cell B6 4 4 ni) (c8 : Cell B6 8 4 ti) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n ⟨L, M, false⟩ crTail =
        .ok (.ret (some (.int ⟨32, false⟩ (if vi < 2 ^ 31 ∧ vi < σ.nv then 1 else 0))), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem { σ with nrec := σ.nrec + (if keep then 1 else 0) }
        (recs ++ (if keep then [crRec kind vi ni ti] else [])) := by
  have hl1 := hra.1
  have hB6l := c8.1
  have p1 := fun k (hk : k ≤ 112) => ptrAddN_ptr M 1105 0 k X1 hX1 (by omega)
  have p6 := fun k (hk : k ≤ 12) => ptrAddN_ptr M 1106 0 k B6 hB6 (by omega)
  have l0 := load_int_cell M 1106 0 vi ⟨32, true⟩ B6 hB6 (by simpa [IntTy.bytes] using c0)
  have l4 := load_int_cell M 1106 4 ni ⟨32, true⟩ B6 hB6 (by simpa [IntTy.bytes] using c4)
  have l8 := load_int_cell M 1106 8 ti ⟨32, true⟩ B6 hB6 (by simpa [IntTy.bytes] using c8)
  have q1 : ∀ z : Int, 0 ≤ z → z ≤ 8 → ptrAdd M (.ptr 1105 8) z = .ok (.ptr 1105 (8 + z.toNat)) :=
    fun z a b => by rw [ptrAdd_ptr M 1105 8 z X1 hX1 (by omega) (by omega)]; congr 2; omega
  have st0 := store_int_cell M 1105 8 vi ⟨32, true⟩ X1 hX1 (by simp [IntTy.bytes]; omega)
  simp only [IntTy.bytes] at st0
  have hX2l : (splice X1 8 (encodeLE 4 vi)).length = X1.length := splice_length' _ _ 4 _ (by omega)
  have q2 : ∀ z : Int, 0 ≤ z → z ≤ 8 → ptrAdd (M.upd 1105 (splice X1 8 (encodeLE 4 vi))) (.ptr 1105 8) z =
      .ok (.ptr 1105 (8 + z.toNat)) :=
    fun z a b => by rw [ptrAdd_upd M 1105 8 z _ (by omega) (by omega)]; congr 2; omega
  have st1 := store_int_upd M 1105 12 ⟨32, true⟩ ni (splice X1 8 (encodeLE 4 vi)) (by simp; omega)
  have hX3l : (splice (splice X1 8 (encodeLE 4 vi)) 12 (encodeLE 4 ni)).length = X1.length := by
    rw [splice_length' _ _ 4 _ (by omega), hX2l]
  have q3 : ∀ z : Int, 0 ≤ z → z ≤ 8 → ptrAdd (M.upd 1105 (splice (splice X1 8 (encodeLE 4 vi)) 12 (encodeLE 4 ni)))
      (.ptr 1105 8) z = .ok (.ptr 1105 (8 + z.toNat)) :=
    fun z a b => by rw [ptrAdd_upd M 1105 8 z _ (by omega) (by omega)]; congr 2; omega
  have st2 := store_int_upd M 1105 16 ⟨32, true⟩ ti (splice (splice X1 8 (encodeLE 4 vi)) 12 (encodeLE 4 ni))
    (by simp; omega)
  simp only [Nat.reduceDiv] at st1 st2
  have g6 : ∀ X : Block, (M.upd 1105 X) 1106 = some B6 := fun X => by simp [Mem.upd, hB6]
  have gp6 : ∀ (X : Block) k, k ≤ 12 → ptrAddN (M.upd 1105 X) (.ptr 1106 0) k = .ok (.ptr 1106 k) :=
    fun X k hk => by rw [ptrAddN_ptr _ 1106 0 k B6 (g6 X) (by omega)]; simp
  have gl0 : ∀ X : Block, load (M.upd 1105 X) (.int ⟨32, true⟩) (.ptr 1106 0) = .ok (.int ⟨32, true⟩ vi) :=
    fun X => load_int_cell _ 1106 0 vi ⟨32, true⟩ B6 (g6 X) (by simpa [IntTy.bytes] using c0)
  have gl4 : ∀ X : Block, load (M.upd 1105 X) (.int ⟨32, true⟩) (.ptr 1106 4) = .ok (.int ⟨32, true⟩ ni) :=
    fun X => load_int_cell _ 1106 4 ni ⟨32, true⟩ B6 (g6 X) (by simpa [IntTy.bytes] using c4)
  have gl8 : ∀ X : Block, load (M.upd 1105 X) (.int ⟨32, true⟩) (.ptr 1106 8) = .ok (.int ⟨32, true⟩ ti) :=
    fun X => load_int_cell _ 1106 8 ti ⟨32, true⟩ B6 (g6 X) (by simpa [IntTy.bytes] using c8)
  have gp2 := fun k (hk : k ≤ 112) => ptrAddN_upd M 1105 0 k (splice X1 8 (encodeLE 4 vi)) (by omega)
  have gp3 := fun k (hk : k ≤ 112) => ptrAddN_upd M 1105 0 k
    (splice (splice X1 8 (encodeLE 4 vi)) 12 (encodeLE 4 ni)) (by omega)
  generalize hX4 : splice (splice (splice X1 8 (encodeLE 4 vi)) 12 (encodeLE 4 ni)) 16 (encodeLE 4 ti) = X4 at st2
  have hX4l : X4.length = X1.length := by rw [← hX4, splice_length' _ _ 4 _ (by omega), hX3l]
  have hra4 : RecAt X4 0 (crRec kind vi ni ti) := by
    have a1 := recAt_i0 X1 0 _ hra vi hvi
    have a2 := recAt_i1 _ 0 _ a1 ni hni
    have a3 := recAt_i2 _ 0 _ a2 ti hti
    simp only [Nat.zero_add] at a3
    rw [← hX4]; exact a3
  have hE4 := env_upd_syn blk vb sb so lb lo LB LV LA LL M σ recs h hd 1105 (by simp [synIds, SynSz]) X1 X4 hX1 hX4l
  have hB64 : (M.upd 1105 X4) 1106 = some B6 := by simp [Mem.upd, hB6]
  have p64 := fun k (hk : k ≤ 12) => ptrAddN_ptr (M.upd 1105 X4) 1106 0 k B6 hB64 (by omega)
  have l04 := load_int_cell (M.upd 1105 X4) 1106 0 vi ⟨32, true⟩ B6 hB64 (by simpa [IntTy.bytes] using c0)
  obtain ⟨pa4, _, _, _, _, _, lnv4, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd
  have hnv := hb.2.2.2.1
  cases keep with
  | false =>
    refine ⟨100, ⟨L, M.upd 1105 X4, false⟩, fun n hn => ?_, by simpa using hE4⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + 100 := ⟨n - 100, by omega⟩
    by_cases hneg : vi < 2 ^ 31
    · mc_simp [crTail, seqDrop, Gen.tobj_core_corner_rec, h0, h4, p1, p6, l0, l4, l8, q1, st0, q2, st1, q3, st2, p64,
        l04, pa4, lnv4, hneg, gp6, gl0, gl4, gl8, gp2, gp3]
      split <;> rfl
    · mc_simp [crTail, seqDrop, Gen.tobj_core_corner_rec, h0, h4, p1, p6, l0, l4, l8, q1, st0, q2, st1, q3, st2, p64,
        l04, pa4, lnv4, hneg, gp6, gl0, gl4, gl8, gp2, gp3, bs_ge0_neg vi (by omega) hvi]
  | true =>
    obtain ⟨K, s5, hex, hE5, hfr5⟩ := env_emit blk vb sb so lb lo LB LV LA LL _ σ recs hE4 hd hb 1105
      (by simp [synIds, SynSz]) X4 _ (by simp [Mem.upd]) hra4
    have dav := hd.2.2.2.2.2.2.2.2.2.2.2.2
    have hs6 : s5.mem 1106 = some B6 := by
      rw [hfr5 1106 (synIds_ne sb hd.2.1 1106 (by simp [synIds, SynSz])).symm
        (fun ob o ho => (dav ob o ho 1106 (by simp [synIds, SynSz])).symm)]; exact hB64
    have p65 := fun k (hk : k ≤ 12) => ptrAddN_ptr s5.mem 1106 0 k B6 hs6 (by omega)
    have l05 := load_int_cell s5.mem 1106 0 vi ⟨32, true⟩ B6 hs6 (by simpa [IntTy.bytes] using c0)
    have hd5 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
    obtain ⟨pa5, _, _, _, _, _, lnv5, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ _ _ hE5 hd5
    refine ⟨K + 100, ⟨L, s5.mem, false⟩, fun n hn => ?_, by simpa using hE5⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K + 100 := ⟨n - K - 100, by omega⟩
    by_cases hneg : vi < 2 ^ 31
    · mc_simp [crTail, seqDrop, Gen.tobj_core_corner_rec, h0, h4, p1, p6, l0, l4, l8, q1, st0, q2, st1, q3, st2, p64,
        l04, pa4, lnv4, hneg, gp6, gl0, gl4, gl8, gp2, gp3, hex, p65, l05, pa5, lnv5]
      split <;> rfl
    · mc_simp [crTail, seqDrop, Gen.tobj_core_corner_rec, h0, h4, p1, p6, l0, l4, l8, q1, st0, q2, st1, q3, st2, p64,
        l04, pa4, lnv4, hneg, gp6, gl0, gl4, gl8, gp2, gp3, hex, p65, l05, pa5, lnv5, bs_ge0_neg vi (by omega) hvi]

set_option maxHeartbeats 16000000 in
theorem corner_rec_run (LV LA LL : Nat) (m : Mem) (σ : CSt) (recs : List Rec)
    (h : Env blk vb sb so lb lo LB LV LA LL m σ recs) (hd : EnvDis vb sb so lb lo σ) (hb : Bnd σ)
    (hroom : σ.nrec + 2 < 2 ^ 60) (q te kind : Nat) (keep : Bool) (hq : q ≤ te) (hte : te ≤ blk.length)
    (he64 : te < 2 ^ 60) (hk : kind < 2 ^ 32) :
    ∃ K s', (∀ n, K ≤ n → execStmt Gen.prog n
      ⟨frameLocals [0, 1, 2, 3, 4] [.ptr sb so, .int u64 q, .int u64 te, .int ⟨32, false⟩ kind,
        .int ⟨8, false⟩ (if keep then 1 else 0)], m, false⟩ Gen.tobj_core_corner_rec.body =
        .ok (.ret (some (.int ⟨32, false⟩ (crM blk q te σ kind keep).1)), s')) ∧
      Env blk vb sb so lb lo LB LV LA LL s'.mem (crM blk q te σ kind keep).2.1
        (recs ++ (crM blk q te σ kind keep).2.2) := by
  have hE := h
  obtain ⟨hm, hL, _, _, _, _, _, _, _, hsyn⟩ := h
  have nv := fun x (hx : x ∈ synIds) => synIds_ne vb hd.1 x hx
  have dav := hd.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R5, hR5, hR5l⟩ := scrOK_get _ _ hsyn 1105 112 (by simp [SynSz])
  obtain ⟨B6, hB6, hB6l⟩ := scrOK_get _ _ hsyn 1106 12 (by simp [SynSz])
  obtain ⟨li, hi⟩ := rec_init_run m 1105 0 kind R5 hR5 (by omega) hk (by decide)
  generalize hX1 : splice R5 0 (encRec (recInit kind)) = X1 at hi
  have hra1 : RecAt X1 0 (recInit kind) := hX1 ▸ recAt_splice R5 0 (recInit kind) hR5l (recInit_wf kind hk)
  have hX1l : X1.length = R5.length := by rw [← hX1]; exact splice_length _ _ _ (by rw [encRec_length]; omega)
  have hE1 := env_upd_syn blk vb sb so lb lo LB LV LA LL m σ recs hE hd 1105 (by simp [synIds, SynSz]) R5 X1 hR5 hX1l
  obtain ⟨pa1, _, lbuf1, _, _, _, lnv1, lnvt1, lnvn1, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE1 hd
  have hsyn1 := hE1.2.2.2.2.2.2.2.2.2
  obtain ⟨K1, s2, hex1, hB62, hfr2, _⟩ := corner_run blk (m.upd 1105 X1) vb (by simp [Mem.upd, nv 1105 (by simp [synIds, SynSz]), hm])
    1106 0 B6 (by simp [Mem.upd, hB6]) (by omega)
    (fun x hx => ⟨nv x (by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [synIds, SynSz]),
      by simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩)
    (nv 1106 (by simp [synIds, SynSz])) q te σ.nv σ.nvt σ.nvn
    (scrOK_sub _ _ _ hsyn1 (by intro x hx; simp [cornerScr] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SynSz]))
    hq hte (by omega) (by have := hb.2.2.2.1; omega) (by have := hb.2.2.2.2.1; omega) (by have := hb.2.2.2.2.2.1; omega)
  have hE2 := env_frame blk vb sb so lb lo LB LV LA LL _ s2.mem σ recs hE1 hd (fun b hb' => hfr2 b
    (fun e => hb' (e ▸ by simp [synIds, SynSz]))
    (by simp [cornerScr]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; exact hb' (e ▸ by simp [synIds, SynSz]))))
    (exec_shape_of hex1)
  have hX12 : s2.mem 1105 = some X1 := by
    rw [hfr2 1105 (by decide) (by simp [cornerScr])]; simp [Mem.upd]
  obtain ⟨hok, c0, c4, c8⟩ := cornerM_cells blk q te σ.nv σ.nvt σ.nvn B6 0 (by omega)
  simp only [Nat.zero_add] at c0 c4 c8
  obtain ⟨hvi, hni, hti⟩ := cornerIdx_lt blk q te σ.nv σ.nvt σ.nvn
  generalize hC : cornerIdx blk q te σ.nv σ.nvt σ.nvn = C at hok c0 c4 c8 hvi hni hti
  obtain ⟨ok, vi, ni, ti⟩ := C
  simp only at hok c0 c4 c8 hvi hni hti
  have hcr : crM blk q te σ kind keep = (if vi < 2 ^ 31 ∧ vi < σ.nv then 1 else 0,
      { σ with nrec := σ.nrec + (if ok then 0 else 1) + (if keep then 1 else 0) },
      (if ok then [] else [warnRec 2 σ.line]) ++ (if keep then [crRec kind vi ni ti] else [])) := by
    simp only [crM, hC]; cases ok <;> cases keep <;> simp
  rw [hcr]
  have hL0 : ∃ L : Locals, L = frameLocals [0, 1, 2, 3, 4] [.ptr sb so, .int u64 q, .int u64 te, .int ⟨32, false⟩ kind,
      .int ⟨8, false⟩ (if keep then 1 else 0)] := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ := hL0
  have h0 : (L0.upd 7 (.int ⟨8, false⟩ (if ok then 1 else 0))) 0 = some (.ptr sb so) := by
    subst hL0; simp [-Obj.C.frameLocals_apply, mc]
  have h4 : (L0.upd 7 (.int ⟨8, false⟩ (if ok then 1 else 0))) 4 = some (.int ⟨8, false⟩ (if keep then 1 else 0)) := by
    subst hL0; simp [-Obj.C.frameLocals_apply, mc]
  rw [cr_body]
  cases ok with
  | true =>
    obtain ⟨K2, s3, hex2, hE3⟩ := cr_tail blk vb sb so lb lo LB LV LA LL s2.mem σ recs hE2 hd hb _ h0 keep h4 kind vi ni ti
      hvi hni hti X1 hX12 hra1 _ hB62 c0 c4 c8
    refine ⟨K1 + K2 + 200, s3, fun n hn => ?_, by simpa using hE3⟩
    obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + K2 + 200 := ⟨n - K1 - K2 - 200, by omega⟩
    simp only [hok] at hex1
    subst hL0
    simp only [↓reduceIte, Nat.reducePow] at hex2
    mc_simp [seqNth, Gen.tobj_core_corner_rec, hi, pa1, lbuf1, lnv1, lnvt1, lnvn1, hex1]
    exact hex2 _ (by omega)
  | false =>
    have hv1 : vi = NEG1 := by
      have := cornerIdx_false blk q te σ.nv σ.nvt σ.nvn; rw [hC] at this; exact this rfl
    subst hv1
    have hB6l2 := c8.1
    have p62 := ptrAddN_ptr s2.mem 1106 0 0 _ hB62 (by omega)
    have l02 := load_int_cell s2.mem 1106 0 NEG1 ⟨32, true⟩ _ hB62 (by simpa [IntTy.bytes] using c0)
    obtain ⟨pa2, _⟩ := env_loads blk vb sb so lb lo LB LV LA LL _ σ recs hE2 hd
    obtain ⟨Kw, s3, hexw, hE3, hfr3⟩ := env_warn blk vb sb so lb lo LB LV LA LL s2.mem σ recs hE2 hd hb 2 (by decide)
    have hs1 : sb ≠ 1105 := synIds_ne sb hd.2.1 1105 (by simp [synIds, SynSz])
    have hs2 : sb ≠ 1106 := synIds_ne sb hd.2.1 1106 (by simp [synIds, SynSz])
    have hX13 : s3.mem 1105 = some X1 := by
      rw [hfr3 1105 hs1.symm (by decide) (fun ob o ho => (dav ob o ho 1105 (by simp [synIds, SynSz])).symm)]; exact hX12
    have hB63 : s3.mem 1106 = some (cornerM blk q te σ.nv σ.nvt σ.nvn B6 0).2 := by
      rw [hfr3 1106 hs2.symm (by decide) (fun ob o ho => (dav ob o ho 1106 (by simp [synIds, SynSz])).symm)]; exact hB62
    have hd3 := envDis_congr vb sb so lb lo σ { σ with nrec := σ.nrec + 1 } hd rfl
    have hb3 := bnd_nrec σ hb (by omega)
    obtain ⟨K2, s4, hex2, hE4⟩ := cr_tail blk vb sb so lb lo LB LV LA LL s3.mem _ _ hE3 hd3 hb3 _ h0 keep h4 kind NEG1
      ni ti hvi hni hti X1 hX13 hra1 _ hB63 c0 c4 c8
    refine ⟨K1 + Kw + K2 + 300, s4, fun n hn => ?_, ?_⟩
    · obtain ⟨n, rfl⟩ : ∃ j, n = j + K1 + Kw + K2 + 300 := ⟨n - K1 - Kw - K2 - 300, by omega⟩
      simp only [hok] at hex1
      subst hL0
      simp only [↓reduceIte, Bool.false_eq_true, Nat.reducePow] at hex2
      mc_simp [seqNth, Gen.tobj_core_corner_rec, hi, pa1, lbuf1, lnv1, lnvt1, lnvn1, hex1, pa2, p62, l02,
        bs_lt0_neg NEG1 (by decide) (by decide), hexw]
      simp only [NEG1] at hex2 ⊢
      exact hex2 _ (by omega)
    · simp only [List.append_assoc] at hE4
      simpa using hE4
end

end Obj.Core
