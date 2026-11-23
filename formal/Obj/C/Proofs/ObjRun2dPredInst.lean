import Obj.C.Proofs.ObjRun2dPred
import Obj.C.Proofs.ObjPointInTri
import Obj.C.Proofs.ObjTessReflex
import Obj.C.Proofs.ObjTessPt
namespace Obj.C.Proofs
open Obj.C Obj

/-- The `point_in_tri` test as a Bool (the value `point_in_tri_refines` returns). -/
def triB (wd ep a0 a1 b0 b1 c0 c1 p0 p1 : Nat) : Bool :=
  (!f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1)) && !f64IsNaN ep
      && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 p0 p1)) > f64Key ep))
    && (!f64IsNaN (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1)) && !f64IsNaN ep
      && decide (f64Key (F64.mulBits wd (orient2dGen b0 b1 c0 c1 p0 p1)) > f64Key ep))
    && (!f64IsNaN (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1)) && !f64IsNaN ep
      && decide (f64Key (F64.mulBits wd (orient2dGen c0 c1 a0 a1 p0 p1)) > f64Key ep))

/-- The predecessor test of vertex `v`: its reflex bit (from the bitmap byte) and `point_in_tri`. -/
def predGv (xv CX CY : Nat → Nat) (wd ep a0 a1 b0 b1 c0 c1 : Nat) (v : Nat) : Bool :=
  decide ((xv v / 2 ^ (v &&& 7)) &&& 1 ≠ 0) && triB wd ep a0 a1 b0 b1 c0 c1 (CX v) (CY v)


/-- The predecessor condition at vertex `v` (state `st` with the fixed locals). -/
theorem pred_cond_eval (m : Mem) (L19 : Option Val) (wb pb po rb ro_ nb no oa ob oc : Nat)
    (wblk pblk rblk : Block) (xv CX CY : Nat → Nat) (wd ep a0 a1 b0 b1 c0 c1 v : Nat)
    (hw : m wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro_)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296) (hrb : rb < 4294967295) (hro : ro_ < 4294967296)
    (hpblk : m pb = some pblk) (hrblk : m rb = some rblk)
    (hv : v < 2147483648) (hrv : ro_ + v / 2 ^ 3 + 1 ≤ rblk.length)
    (hbyte : (rblk.drop (ro_ + v / 2 ^ 3)).take 1 = encodeLE 1 (xv v)) (hxv : xv v < 256)
    (hP : (pblk.drop (po + 2 * v * 8)).take 16 = encodeLE 8 (CX v) ++ encodeLE 8 (CY v))
    (hPl : po + 2 * v * 8 + 16 ≤ pblk.length) (hPb0 : CX v < 2 ^ 64) (hPb1 : CY v < 2 ^ 64)
    (hA : (pblk.drop oa).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1) (hoa : oa + 16 ≤ pblk.length)
    (hB : (pblk.drop ob).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1) (hob : ob + 16 ≤ pblk.length)
    (hC : (pblk.drop oc).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1) (hoc : oc + 16 ≤ pblk.length)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hep : ep < 2 ^ 64)
    (st : State)
    (hst : PredFixed m (some (.ptr wb 0)) (some (.f64 wd)) L19 (some (.ptr pb oa))
      (some (.ptr pb ob)) (some (.ptr pb oc)) (some (.f64 ep)) st)
    (h29 : st.locals 29 = some (.int ⟨32, false⟩ v)) :
    EvE Gen.prog st (.land (.call 28 [(.var 0), (.var 29)]) (.call 46 [(.call 47 [(.var 0), (.var 29)]),
        (.var 21), (.var 22), (.var 23), (.var 8), (.var 26)]))
      (boolVal (predGv xv CX CY wd ep a0 a1 b0 b1 c0 c1 v)) := by
  obtain ⟨hm', l0, l8, _, l21, l22, l23, l26⟩ := hst
  have hrbm : st.mem rb = some rblk := by rw [hm']; exact hrblk
  have hpbm : st.mem pb = some pblk := by rw [hm']; exact hpblk
  have hi1 : v < 4294967296 := by omega
  have hh1 := tobj_tess_is_reflex_refines m wb rb ro_ v (xv v) wblk rblk true hw hwl hc24 hrb hro
    hrblk hrv hbyte hxv hi1
  rw [← hm'] at hh1
  have hR : EvE Gen.prog st (.call 28 [(.var 0), (.var 29)])
      (.int ⟨32, true⟩ ((xv v / 2 ^ (v &&& 7)) &&& 1)) :=
    EvE.call (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var h29) EvArgs.nil)) rfl rfl hh1
  have hh2 := tobj_tess_pt_refines m wb pb po v wblk pblk true hw hc0 hpb hpo hv hpblk
    (by omega) (by omega)
  rw [← hm'] at hh2
  have hP47 : EvE Gen.prog st (.call 47 [(.var 0), (.var 29)]) (.ptr pb (po + 2 * v * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var h29) EvArgs.nil)) rfl rfl hh2
  obtain ⟨sf3, hh3⟩ := point_in_tri_refines m pb (po + 2 * v * 8) oa ob oc pblk (CX v) (CY v) a0 a1 b0 b1
    c0 c1 wd ep true hpblk hPl hoa hob hoc hP hA hB hC
    ⟨hPb0, hPb1, hbits.1, hbits.2.1, hbits.2.2.1, hbits.2.2.2.1, hbits.2.2.2.2.1, hbits.2.2.2.2.2⟩ hwd hep
  rw [← hm'] at hh3
  have hT : EvE Gen.prog st (.call 46 [(.call 47 [(.var 0), (.var 29)]), (.var 21), (.var 22),
      (.var 23), (.var 8), (.var 26)]) (boolVal (triB wd ep a0 a1 b0 b1 c0 c1 (CX v) (CY v))) :=
    EvE.call (EvArgs.cons hP47 (EvArgs.cons (EvE.var l21) (EvArgs.cons (EvE.var l22)
      (EvArgs.cons (EvE.var l23) (EvArgs.cons (EvE.var l8) (EvArgs.cons (EvE.var l26) EvArgs.nil)))))) rfl rfl hh3
  unfold predGv
  generalize he : (xv v / 2 ^ (v &&& 7)) &&& 1 = e at hR ⊢
  by_cases he0 : e = 0
  · subst he0
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and]
    exact EvE.land_false hR (by simp [truthy])
  · rw [decide_eq_true he0, Bool.true_and]
    exact EvE.land_true hR (by simp [truthy, he0]) hT (truthy_boolVal_cdx _)

/-- The successor load `nxt[cur]` at vertex `v` (`nxt` is the array at `(nb, no)` in `w`). -/
theorem pred_next_eval (m : Mem) (wb nb no : Nat) (wblk nblk : Block) (nx : Nat → Nat) (v : Nat)
    (hw : m wb = some wblk) (hwl : 16 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : m nb = some nblk) (hnl : no + v * 4 + 4 ≤ nblk.length)
    (hnn : (nblk.drop (no + v * 4)).take 4 = encodeLE 4 (nx v)) (hnx : nx v < 4294967296)
    (st : State) (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (h29 : st.locals 29 = some (.int ⟨32, false⟩ v)) :
    EvE Gen.prog st (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 29) 4))
      (.int ⟨32, false⟩ (nx v)) := by
  have hwst : st.mem wb = some wblk := by rw [hsm]; exact hw
  have hnst : st.mem nb = some nblk := by rw [hsm]; exact hnblk
  have hf8 : EvE Gen.prog st (.field (.var 0) 8) (.ptr wb 8) :=
    fa_at st (.var 0) wb 8 wblk (EvE.var l0) hwst (by omega)
  have hld8 : load st.mem .ptr (.ptr wb 8) = .ok (.ptr nb no) :=
    load_ptr_at_drop st.mem wb 8 wblk nb no hwst hnb hno (by omega) hc8
  have hnp : EvE Gen.prog st (.load .ptr (.field (.var 0) 8)) (.ptr nb no) :=
    EvE.load hf8 hld8
  have hidx : EvE Gen.prog st (.index (.load .ptr (.field (.var 0) 8)) (.var 29) 4)
      (.ptr nb (no + v * 4)) :=
    EvE.index hnp (EvE.var h29) (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      simp only [hnst]
      rw [if_pos (by omega)])
  exact EvE.load hidx (load_u32_at st.mem nb (no + v * 4) nblk (nx v) hnst hnl hnn (by omega))

/-- **Instance of the predecessor search** (`tobj_tess_run2d_loop2`): the condition and the successor
    load are instantiated from `is_reflex`, `tess_pt`, `point_in_tri` and the array reads. `RingInv`
    supplies the finite, first-hit successor chain, so the remaining hypotheses are the per-vertex
    bitmap bytes, points, `nxt` cells, and the active-ring membership of the endpoints. -/
theorem run2d_pred_loop_inst (m : Mem) (wb pb po nb no rb ro_ oa ob oc : Nat)
    (wblk pblk nblk rblk : Block) (xv CX CY nx PV : Nat → Nat)
    (n cur start endv wd ep a0 a1 b0 b1 c0 c1 : Nat) (R : List Nat)
    (s : State) (hn2 : n < 2147483648)
    (hRing : RingInv nx PV n cur R) (hRingLen : 2 ≤ R.length)
    (hstart : start ∈ R) (hend : endv ∈ R)
    (hw : m wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro_)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296) (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hrb : rb < 4294967295) (hro : ro_ < 4294967296)
    (hpblk : m pb = some pblk) (hnblk : m nb = some nblk) (hrblk : m rb = some rblk)
    (hrl : ro_ + (n + 7) / 8 ≤ rblk.length)
    (hbyte : ∀ v < n, (rblk.drop (ro_ + v / 2 ^ 3)).take 1 = encodeLE 1 (xv v))
    (hxv : ∀ v < n, xv v < 256)
    (hP : ∀ v < n, (pblk.drop (po + 2 * v * 8)).take 16 = encodeLE 8 (CX v) ++ encodeLE 8 (CY v)
      ∧ po + 2 * v * 8 + 16 ≤ pblk.length ∧ CX v < 2 ^ 64 ∧ CY v < 2 ^ 64)
    (hA : (pblk.drop oa).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1) (hoa : oa + 16 ≤ pblk.length)
    (hB : (pblk.drop ob).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1) (hob : ob + 16 ≤ pblk.length)
    (hC : (pblk.drop oc).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1) (hoc : oc + 16 ≤ pblk.length)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hep : ep < 2 ^ 64)
    (hnn : ∀ v < n, (nblk.drop (no + v * 4)).take 4 = encodeLE 4 (nx v))
    (hnl : no + 4 * n ≤ nblk.length) (hnx : ∀ v < n, nx v < 4294967296)
    (hfx : PredFixed m (some (.ptr wb 0)) (some (.f64 wd)) (some (.int ⟨32, false⟩ endv))
      (some (.ptr pb oa)) (some (.ptr pb ob)) (some (.ptr pb oc)) (some (.f64 ep)) s)
    (hcur : s.locals 29 = some (.int ⟨32, false⟩ start))
    (h28 : s.locals 28 = some (.int ⟨32, true⟩ 0)) :
    PredSearchResult s R nx start endv (predGv xv CX CY wd ep a0 a1 b0 b1 c0 c1) :=
  by
  obtain ⟨T, hTlen, hT, hmin, hbound⟩ := pred_chain_from_ring hRing hRingLen hstart hend
  obtain ⟨sf, hex, hflag, h27, hmem, hro, h15, h16, h17, h18, h20, h2,
    h0, h6, h8, h19⟩ :=
    run2d_pred_loop m (some (.ptr wb 0)) (some (.f64 wd)) (some (.int ⟨32, false⟩ endv))
    (some (.ptr pb oa)) (some (.ptr pb ob)) (some (.ptr pb oc)) (some (.f64 ep)) n T start endv nx
    (predGv xv CX CY wd ep a0 a1 b0 b1 c0 c1) s hT hmin hbound rfl
    (fun v hv st hst h29 => pred_cond_eval m _ wb pb po rb ro_ nb no oa ob oc wblk pblk rblk xv CX CY
      wd ep a0 a1 b0 b1 c0 c1 v hw hwl hc0 hc24 hpb hpo hrb hro hpblk hrblk (by omega)
      (by omega) (hbyte v hv) (hxv v hv) (hP v hv).1 (hP v hv).2.1 (hP v hv).2.2.1 (hP v hv).2.2.2
      hA hoa hB hob hC hoc hbits hwd hep st hst h29)
    (fun v hv st hst h29 => pred_next_eval m wb nb no wblk nblk nx v hw (by omega) hc8 hnb hno
      hnblk (by omega) (hnn v hv) (hnx v hv) st hst.1 hst.2.1 h29)
      hfx hcur h28
  refine ⟨T, sf, hTlen, hT, hex, ?_, h27, hmem, hro, h15, h16, h17, h18,
    h20, h2, h0, h6, h8, h19⟩
  simpa [boolVal, IntTy.i32] using hflag

end Obj.C.Proofs
