import Obj.C.Proofs.ObjTessCoreFinal5Full
import Obj.C.Proofs.ObjRun2dAnyCounter
namespace Obj.C.Proofs
open Obj.C Obj

/- **`tobj_tess_polygon_core_d` for `n ≥ 5`, all `run2d` dispatch branches.**

    `core_d_n5_path_full` leaves the `run2d` call as a continuation (`hRun`)
    with a status fixed in advance.  Here the continuation is discharged by
    `tobj_tess_run2d_refines` (force-fan, zero-reflex fan and positive-reflex
    ear clipping), whose memory frame (`ob`/`1004`/`sb`) carries the result
    block across the call and whose status is a bounded `u32`.  The status is
    therefore existential in the conclusion.

    To let the status depend on the execution, the prefix is first run to the
    work-bind state with `T := .skip` (`core_d_prefix_to_bind`) and the real
    tail is spliced back in (`corePrefixWith_splice`). -/

theorem ExS.seq_inv_normal {p : Prog} {s : State} {a b : Stmt} {s2 : State}
    (h : ExS p s (.seq a b) .normal s2) :
    ∃ s1, ExS p s a .normal s1 ∧ ExS p s1 b .normal s2 := by
  rcases ExS.seq_inv h with h1 | ⟨_, _, _, hne, hr, _⟩
  · exact h1
  · exact absurd hr.symm hne

theorem ExS.skip_inv {p : Prog} {s s' : State} (h : ExS p s .skip .normal s') :
    s' = s := by
  obtain ⟨K, hK⟩ := h
  have h1 := hK (K + 1) (by omega)
  simp only [execStmt] at h1
  have h2 := Res.ok.inj h1
  exact (Prod.mk.inj h2).2.symm

theorem seq_ctx {p : Prog} {s s16 s' : State} {a b b' : Stmt} {o : Outcome}
    (h : ExS p s (.seq a b) .normal s16)
    (hb : ∀ s1, ExS p s1 b .normal s16 → ExS p s1 b' o s') :
    ExS p s (.seq a b') o s' := by
  obtain ⟨s1, ha, hb1⟩ := ExS.seq_inv_normal h
  exact ExS.seq ha (hb s1 hb1)

/-- Replace the `.skip` hole of the core prefix by an arbitrary tail. -/
theorem corePrefixWith_splice {L T : Stmt} {s s16 s' : State} {o : Outcome}
    (h0 : ExS Gen.prog s (corePrefixWith L .skip) .normal s16)
    (hT : ExS Gen.prog s16 T o s') :
    ExS Gen.prog s (corePrefixWith L T) o s' := by
  unfold corePrefixWith at h0 ⊢
  refine seq_ctx h0 (fun _ h1 => ?_)
  refine seq_ctx h1 (fun _ h2 => ?_)
  refine seq_ctx h2 (fun _ h3 => ?_)
  refine seq_ctx h3 (fun _ h4 => ?_)
  refine seq_ctx h4 (fun _ h5 => ?_)
  refine seq_ctx h5 (fun _ h6 => ?_)
  refine seq_ctx h6 (fun _ h7 => ?_)
  refine seq_ctx h7 (fun _ h8 => ?_)
  refine seq_ctx h8 (fun _ h9 => ?_)
  refine seq_ctx h9 (fun _ h10 => ?_)
  refine seq_ctx h10 (fun _ h11 => ?_)
  refine seq_ctx h11 (fun _ h12 => ?_)
  refine seq_ctx h12 (fun _ h13 => ?_)
  refine seq_ctx h13 (fun _ h14 => ?_)
  refine seq_ctx h14 (fun _ h15 => ?_)
  refine seq_ctx h15 (fun _ h16 => ?_)
  refine seq_ctx h16 (fun _ h17 => ?_)
  refine seq_ctx h17 (fun _ h18 => ?_)
  have hEq := ExS.skip_inv h18
  subst hEq
  exact hT

/-- The reset `*(1013) = 0` of `core_d`'s address-taken counter. -/
theorem reset1013_exs (s : State) (kk : Nat)
    (h : s.mem 1013 = some (encodeLE 4 kk)) (hro : s.ro = false) :
    ∃ s1, ExS Gen.prog s
        (.store (.int u32) (.const (.ptr 1013 0))
          (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1 ∧
      s1.ro = false ∧ s1.locals = s.locals ∧
      (∀ b, b ≠ 1013 → s1.mem b = s.mem b) := by
  have hVal : EvE Gen.prog s (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have hLen : (encodeLE 4 kk).length = 4 := encodeLE_length 4 kk
  have hStore : store s.mem (.int u32) (.ptr 1013 0) (.int u32 0) =
      .ok (s.mem.upd 1013 ((encodeLE 4 kk).take 0 ++ encodeLE 4 0 ++
        (encodeLE 4 kk).drop (0 + (encodeLE 4 0).length))) := by
    have hu : u32.bytes = 4 := rfl
    simp only [store, ite_true, writeBytes, h, hu, encodeLE_length, hLen]
    rfl
  refine ⟨_, ExS.store (EvE.const _) hVal hro hStore, hro, rfl, ?_⟩
  intro b hb
  exact Mem.upd_ne _ _ hb

/-- **`tobj_tess_polygon_core_d`, `n ≥ 5`, with every `run2d` branch proved.**
    Same premises as `core_d_n5_path_full` without the `hRun` continuation,
    plus: the `run2d` counter cell `1004` holds zero, `n < 2^31`, the scratch
    block is below `2^32` bytes, and the numeric side conditions that
    `tobj_tess_run2d_refines` asks of the projected coordinates (`X`, `Y` are
    the low 64 bits of `projPt`). The body returns the `core_d` status computed
    from the `run2d` status `st`, and the output block holds a `TessValid`
    triangulation of the polygon. -/
theorem core_d_n5_refines (s : State) (db rb pb ob oo sb cs n c f kk : Nat)
    (dblk rblk pblk sblk oblk : Block) (gp : Nat → Nat)
    (gn : Nat → Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296) (hn3big2 : 3 * n + 2 < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 8 * (3 * n) ≤ pblk.length)
    (hcell : ∀ i, i < 3 * n → (pblk.drop (i * 8)).take 8 = encodeLE 8 (gp i))
    (hgb : ∀ i, gp i < 2 ^ 64) (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c)
    (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0)))
    (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hsblkLt : sblk.length < 4294967296)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn5 : 5 ≤ n) (hnSigned : n < 2147483648)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (n - 2) ≤ oblk.length)
    (hpts_all : PtsLoad s.mem pb 8 pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hk1004 : ∃ x, s.mem 1004 = some (encodeLE 4 x)) (hdb1004 : db ≠ 1004)
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hrbCnt : rb ≠ 1004)
    (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hObCounter : ob ≠ 1004) (hCounterScratch : 1004 ≠ sb)
    (hoo0 : oo = 0)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f) (hflt : f < 4294967296)
    (gb : Nat) (gblk : Block) (n1 n2 n3 len2 thresh : Nat)
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hgbb : gb < 4294967295)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold gp n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold gp n (0, 0, 0) n).2.1)
    (hn3' : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold gp n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)))
    (hgbsb : gb ≠ sb) (hgbrb : gb ≠ rb)
    (hfinAll : ∀ i, f64IsNaN (gp i) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.2
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.1) = false)
    (hx : ∀ j, j < n →
      f64IsNaN (dabsBits ((projPt gp n1 n2 n3 n B j).1 % 2 ^ 64)) = false)
    (hy : ∀ j, j < n →
      f64IsNaN (dabsBits ((projPt gp n1 n2 n3 n B j).2 % 2 ^ 64)) = false)
    (hed : l3ProjectedEpsilonValue
      (fun i => (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64)
      (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) n < 2 ^ 64)
    (hEps : ∀ r, r ≤ 2 → F64.mulBits (l3ProjectedEpsilonValue
      (fun i => (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64)
      (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) n) (l3EpsSel r) < 2 ^ 64) :
    ∃ st s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) s' ∧
      st < 4294967296 ∧
      ∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → b ≠ 1004 → s'.mem b = s.mem b) := by
  subst hoo0
  have a32 : alignU 32 16 = 32 := by decide
  -- 1. run the generic prefix to the work-bind state
  obtain ⟨s16, hPre, hro16, ⟨blk', hmb', hlenb, hc0, hc8, hc16, hc24⟩, hl0, hl1, hl2,
      hl4, hl6, hl9, hfr, rb1, hrb1, hrb1l⟩ :=
    core_d_prefix_to_bind s db rb pb ob 0 sb cs n c dblk rblk pblk sblk gp l0 l1 hdb hdl
      hpts hpbb hnb hn3 hnlt hn3big hpb hpbl hcell hgb hfin hout hob hoo hcap hclt hcbig
      hsptr hsb hscap hcsb hcs hsbrb hsblk hs hrb hrl hne hpbrb hro .skip .normal
      (fun s16 => s16.ro = false ∧
        (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
          (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
          (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
          (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
          (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) ∧
        s16.locals 0 = some (.ptr db 0) ∧ s16.locals 1 = some (.ptr rb 0) ∧
        s16.locals 2 = some (.int ⟨32, false⟩ n) ∧ s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) ∧
        s16.locals 6 = some (.ptr ob 0) ∧ s16.locals 9 = some (.ptr sb 0) ∧
        (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) ∧
        (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length))
      (fun s16 hro16 hblk hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16 =>
        ⟨s16, ExS.skip, hro16, hblk, hl0, hl1, hl2, hl4, hl6, hl9, hfr, hrb16⟩)
  -- 2. projection call on the scratch block
  have hcell0 : (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)) := by
    have h := hc0
    rw [a32] at h
    simpa using h
  have hblen : 32 + 16 * n + 16 ≤ blk'.length := by
    have hb64 : n * 16 + 15 < 18446744073709551616 := by omega
    have hge : 32 + 16 * n + 16 ≤ scratchRef n := scratchRef_ge n (by omega) hb64
    omega
  obtain ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53, _hc53, hcells, hprojBlock⟩ :=
    proj_call_scratch s s16 db rb pb gb sb dblk pblk gblk blk' gp gn n f n1 n2 n3 len2 thresh B
      hdb (by omega) hpts hnorm hflags hpbb hgbb hsb hflt hn1 hn2 hn3' hlen2 hthr hB
      (by omega : n ≠ 0) hn3big hn3big2 (by omega : 2 * n + 1 < 4294967296)
      (by omega : 24 * n ≤ pblk.length) hblen hpb hpts_all hmg hglen hgload
      (fun t ht => by omega) hdbsb hne hpbsb hpbrb hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1 hsp2
      hro16 hmb' hcell0 hl0 hl2 hl9 hfr
  -- 3. Loop3 inputs: layout and projected point cells
  have hc8' : (blk'.drop 8).take 8 =
      encodeLE 8 (ptrPack (.ptr sb (32 + alignU (n * 2 * 8) 16))) := by
    have h := hc8; rw [a32] at h; simpa using h
  have hc16' : (blk'.drop 16).take 8 = encodeLE 8
      (ptrPack (.ptr sb (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))) := by
    have h := hc16; rw [a32] at h; simpa [Nat.add_assoc] using h
  have hc24' : (blk'.drop 24).take 8 = encodeLE 8
      (ptrPack (.ptr sb (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 +
        alignU (n * 4) 16))) := by
    have h := hc24; rw [a32] at h; simpa [Nat.add_assoc] using h
  obtain ⟨hLay', hPN, hNP, hPB', hPP, hPBm, hNB, _⟩ :=
    l3WorkLayout_of_work_bind blk' sb n (by omega) (by omega) hnSigned (by omega)
      (by omega) hcell0 hc8' hc16' hc24'
  obtain ⟨hLay53, hPts53, hXY⟩ :=
    l3_projected_block_loop_inputs_u64 blk' blk53 sb _ _ _ n gp n1 n2 n3 B hLay'
      hprojBlock hcells
  -- 4. the counter reset
  have hm1013 : s53.mem 1013 = some (encodeLE 4 kk) :=
    (hfr53 1013 (Ne.symm hsb1013)).trans
      ((hfr 1013 (Ne.symm hsb1013) (Ne.symm hrb1013)).trans hkb)
  obtain ⟨s1, hReset, hro1, hloc1, hmem1⟩ := reset1013_exs s53 kk hm1013 hro53
  have fr : ∀ i, i ∈ [0, 1, 2, 4, 6, 9] → s1.locals i = s16.locals i := by
    intro i hi
    rw [hloc1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ExS.frame hex _ (by decide)
  have s1l0 : s1.locals 0 = some (.ptr db 0) := (fr 0 (by simp)).trans hl0
  have s1l1 : s1.locals 1 = some (.ptr rb 0) := (fr 1 (by simp)).trans hl1
  have s1l2 : s1.locals 2 = some (.int u32 n) := (fr 2 (by simp)).trans hl2
  have s1l4 : s1.locals 4 = some (.int u32 (n - 2)) := (fr 4 (by simp)).trans hl4
  have s1l6 : s1.locals 6 = some (.ptr ob 0) := (fr 6 (by simp)).trans hl6
  have s1l9 : s1.locals 9 = some (.ptr sb 0) := (fr 9 (by simp)).trans hl9
  have s1l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)) := by
    rw [hloc1]; exact l11
  have hmS1 : ∀ b, b ≠ 1013 → b ≠ sb → b ≠ rb → s1.mem b = s.mem b := by
    intro b h1 h2 h3
    rw [hmem1 b h1, hfr53 b h2, hfr b h2 h3]
  have hScratch1 : s1.mem sb = some blk53 := by
    rw [hmem1 sb hsb1013]; exact hm53
  -- 5. the run2d call, all three dispatch branches
  obtain ⟨sc, status, ts, out, hRun, hSt, hOut, hCells, hCnt, hTess, hFrameRun,
      m, hmlt, hmEq⟩ :=
    tobj_tess_run2d_refines_any s1 db sb ob n f c 32 _ _ _
      (fun i => (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64)
      (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) dblk blk53 oblk
      hLay53 hPts53 hScratch1
      (by rw [hmS1 ob hne1013 hobsb (Ne.symm hrbob)]; exact hobb) hlenob
      (by obtain ⟨x, hx⟩ := hk1004; exact ⟨x, by rw [hmS1 1004 (by decide) hCounterScratch (Ne.symm hrbCnt)]; exact hx⟩)
      hdb1004
      s1l0 s1l2 s1l6 s1l9
      (by rw [hmS1 db hdb1013 hdbsb hne]; exact hdb) (by omega) hflags hflt hclt
      (by omega) hsb (by omega) hn3 hnSigned hPN hPP hNP hPBm hNB hPB'
      hObCounter hobsb hCounterScratch hro1 hXY hx hy hed hEps
  subst hmEq
  -- 6. the `core_d` epilogue
  have hrbSc : sc.mem rb = some rb1 := by
    rw [hFrameRun rb hrbob hrbCnt (Ne.symm hsbrb), hmem1 rb hrb1013,
      hfr53 rb (Ne.symm hsbrb)]
    exact hrb1
  obtain ⟨sf, htail, hFrameTail⟩ :=
    core_d_run2d_tail_exs s53 s1 sc n3ThenGen rb ob 0 n (n - 2) m B rb1
      hReset s1l1 s1l2 s1l4 s1l6 s1l11 (by omega) (by omega) hRun hSt hrbSc hrb1l hro1
      hmlt (by omega)
  refine ⟨m, sf, ?_, hmlt, ts, out, ?_, hCells, hTess, fun b b1 b2 b3 b4 b5 => ?_⟩
  · rw [← core_d_body_literal_eq]
    exact corePrefixWith_splice hPre (ExS.seq hex htail)
  · rw [hFrameTail ob (Ne.symm hrbob)]
    exact hOut
  · rw [hFrameTail b b3, hFrameRun b b2 b5 b4, hmS1 b b1 b4 b3]

end Obj.C.Proofs
