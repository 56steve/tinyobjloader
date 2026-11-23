import Obj.C.Proofs.ObjTessCoreF3
import Obj.C.Proofs.ObjRun2dAnyCounter
import Obj.C.Proofs.ObjTessCoreN5Run
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_tess_polygon_core_f` for `n ≥ 5`

The run2d ear-clipping tail is shared with `_d`. The `_with` lemmas below are
`core_d_run2d_branch_epilogue`/`core_d_run2d_tail_exs` generalised over the
(unexecuted) n=4 branch `N4`. -/

theorem run2d_branch_epilogue_with
    (s sRun : State) (N3 N4 : Stmt) (rb ob oo n k4 st : Nat) (B : Bool)
    (rblk : Block)
    (l1 : s.locals 1 = some (.ptr rb 0))
    (l2 : s.locals 2 = some (.int u32 n))
    (l4 : s.locals 4 = some (.int u32 k4))
    (l6 : s.locals 6 = some (.ptr ob oo))
    (l11 : s.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hRun : ExS Gen.prog s run54Gen .normal sRun)
    (hStatus : sRun.locals 12 = some (.int u32 st))
    (hRblk : sRun.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hro : s.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ sf, ExS Gen.prog s
      (.seq (.ite (.bin .eq (some u32) (.var 2)
          (.cast u32 (.const (.int IntTy.i32 3))))
          N3
          (.ite (.bin .eq (some u32) (.var 2)
              (.cast u32 (.const (.int IntTy.i32 4))))
            N4 run54Gen))
        coreEpilogue)
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) sf ∧
      (∀ b, b ≠ rb → sf.mem b = sRun.mem b) := by
  have l1Run : sRun.locals 1 = some (.ptr rb 0) :=
    (ExS.frame hRun 1 (by decide)).trans l1
  have l4Run : sRun.locals 4 = some (.int u32 k4) :=
    (ExS.frame hRun 4 (by decide)).trans l4
  have l6Run : sRun.locals 6 = some (.ptr ob oo) :=
    (ExS.frame hRun 6 (by decide)).trans l6
  have l11Run : sRun.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)) :=
    (ExS.frame hRun 11 (by decide)).trans l11
  have hroRun : sRun.ro = false := by rw [ExS.ro_frame hRun, hro]
  obtain ⟨sEpi, hEpi, hEpiFrame⟩ := core_d_epilogue sRun rb ob oo k4 st B rblk
    l1Run l4Run l6Run l11Run hStatus hRblk hrl hroRun hst hk4
  have hc3 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 2) (.cast u32 (.const (.int IntTy.i32 3))))
      (boolVal (decide (n = 3))) :=
    EvE.bin (EvE.var l2) (EvE.cast (EvE.const _)
      (cast_u32_i32_const 3 (by omega))) (eq_u32 n 3)
  have hc4 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 2) (.cast u32 (.const (.int IntTy.i32 4))))
      (boolVal (decide (n = 4))) :=
    EvE.bin (EvE.var l2) (EvE.cast (EvE.const _)
      (cast_u32_i32_const 4 (by omega))) (eq_u32 n 4)
  have hn3False : decide (n = 3) = false := by simp [Nat.ne_of_gt hn3]
  have hn4False : decide (n = 4) = false := by simp [Nat.ne_of_gt hn4]
  have hBranch : ExS Gen.prog s
      (.ite (.bin .eq (some u32) (.var 2)
          (.cast u32 (.const (.int IntTy.i32 3))))
          N3
          (.ite (.bin .eq (some u32) (.var 2)
              (.cast u32 (.const (.int IntTy.i32 4))))
            N4 run54Gen)) .normal sRun := by
    refine ExS.ite hc3 (truthy_boolVal_cdx _) ?_
    rw [hn3False]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ExS.ite hc4 (truthy_boolVal_cdx _) ?_
    rw [hn4False]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hRun
  exact ⟨sEpi, ExS.seq hBranch hEpi, hEpiFrame⟩

theorem run2d_tail_exs_with
    (s0 s1 sRun : State) (N3 N4 : Stmt) (rb ob oo n k4 st : Nat) (B : Bool)
    (rblk : Block)
    (hReset : ExS Gen.prog s0
      (.store (.int u32) (.const (.ptr 1013 0))
        (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1)
    (l1 : s1.locals 1 = some (.ptr rb 0))
    (l2 : s1.locals 2 = some (.int u32 n))
    (l4 : s1.locals 4 = some (.int u32 k4))
    (l6 : s1.locals 6 = some (.ptr ob oo))
    (l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hRun : ExS Gen.prog s1 run54Gen .normal sRun)
    (hStatus : sRun.locals 12 = some (.int u32 st))
    (hRblk : sRun.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hro : s1.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ sf, ExS Gen.prog s0 (coreTailTopWith N3 N4 run54Gen)
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) sf ∧
      (∀ b, b ≠ rb → sf.mem b = sRun.mem b) := by
  have hTail := run2d_branch_epilogue_with s1 sRun N3 N4 rb ob oo n k4 st B rblk
    l1 l2 l4 l6 l11 hn3 hn4 hRun hStatus hRblk hrl hro hst hk4
  obtain ⟨sf, hTailExec, hFrame⟩ := hTail
  exact ⟨sf, ExS.seq hReset hTailExec, hFrame⟩

theorem core_f_n5_refines (s : State) (db rb pb ob oo sb cs n c f kk : Nat)
    (dblk rblk pblk sblk oblk : Block) (gp : Nat → Nat)
    (gn : Nat → Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296) (hn3big2 : 3 * n + 2 < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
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
    (hpts_all : PtsLoadF s.mem pb pblk gp)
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
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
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
    ∃ st s', ExS Gen.prog s Gen.tobj_tess_polygon_core_f.body
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) s' ∧
      st < 4294967296 ∧
      ∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → b ≠ 1004 → s'.mem b = s.mem b) := by
  subst hoo0
  have a32 : alignU 32 16 = 32 := by decide
  -- 1. run the generic prefix to the work-bind state
  obtain ⟨s16, hPre, hro16, ⟨blk', hmb', hlenb, hc0, hc8, hc16, hc24⟩, hl0, hl1, hl2,
      hl4, hl6, hl9, hfr, rb1, hrb1, hrb1l⟩ :=
    core_f_prefix_to_bind s db rb pb ob 0 sb cs n c dblk rblk pblk sblk gp l0 l1 hdb hdl
      hpts hpbb hnb hn3 hnlt hn3big hpb hpbl hpts_all hfin hout hob hoo hcap hclt hcbig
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
    proj_call_scratch_f s s16 db rb pb gb sb dblk pblk gblk blk' gp gn n f n1 n2 n3 len2 thresh B
      hdb (by omega) hpts hnorm hflags hpbb hgbb hsb hflt hn1 hn2 hn3' hlen2 hthr hB
      (by omega : n ≠ 0) hn3big hn3big2 (by omega : 2 * n + 1 < 4294967296)
      (by omega : 12 * n ≤ pblk.length) hblen hpb hpts_all hmg hglen hgload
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
    run2d_tail_exs_with s53 s1 sc n3ThenGen n4ThenF rb ob 0 n (n - 2) m B rb1
      hReset s1l1 s1l2 s1l4 s1l6 s1l11 (by omega) (by omega) hRun hSt hrbSc hrb1l hro1
      hmlt (by omega)
  refine ⟨m, sf, ?_, hmlt, ts, out, ?_, hCells, hTess, fun b b1 b2 b3 b4 b5 => ?_⟩
  · rw [← core_f_body_literal_eq]
    exact corePrefixWith_splice hPre (ExS.seq hex htail)
  · rw [hFrameTail ob (Ne.symm hrbob)]
    exact hOut
  · rw [hFrameTail b b3, hFrameRun b b2 b5 b4, hmS1 b b1 b4 b3]


set_option maxHeartbeats 4000000 in
/-- **Unified `tobj_tess_polygon_core_f` refinement** (n = 3, n = 4, n ≥ 5). Branch-specific
    premises are guarded by the branch condition. For n ≥ 5 the output buffer holds a valid
    triangulation (`TessValid`). -/
theorem core_f_polygon_refines
    (s : State)
    (db : Nat)
    (rb : Nat)
    (pb : Nat)
    (ob : Nat)
    (oo : Nat)
    (sb : Nat)
    (cs : Nat)
    (n : Nat)
    (c : Nat)
    (f : Nat)
    (kk : Nat)
    (dblk : Block)
    (rblk : Block)
    (pblk : Block)
    (sblk : Block)
    (oblk : Block)
    (gp : Nat → Nat)
    (gn : Nat → Nat)
    (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0))
    (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk)
    (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n)
    (hn3 : 3 ≤ n)
    (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hn3big2 : 3 * n + 2 < 4294967296)
    (hpb : s.mem pb = some pblk)
    (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295)
    (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c)
    (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c)
    (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0)))
    (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs)
    (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs)
    (hsbrb : sb ≠ rb)
    (hsblk : scratchRef n ≤ sblk.length)
    (hsblkLt : sblk.length < 4294967296)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk)
    (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb)
    (hpbrb : pb ≠ rb)
    (hro : s.ro = false)
    (hnSigned : n < 2147483648)
    (hobb : s.mem ob = some oblk)
    (hpts_all : PtsLoadF s.mem pb pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hk1004 : ∃ x, s.mem 1004 = some (encodeLE 4 x)) (hdb1004 : db ≠ 1004)
    (hne1013 : ob ≠ 1013)
    (hdb1013 : db ≠ 1013)
    (hpb1013 : pb ≠ 1013)
    (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013)
    (hrbob : rb ≠ ob)
    (hrbCnt : rb ≠ 1004)
    (hobsb : ob ≠ sb)
    (hdbsb : db ≠ sb)
    (hpbsb : pb ≠ sb)
    (hObCounter : ob ≠ 1004)
    (hCounterScratch : 1004 ≠ sb)
    (hoo0 : oo = 0)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hflt : f < 4294967296)
    (gb : Nat)
    (gblk : Block)
    (n1 : Nat)
    (n2 : Nat)
    (n3 : Nat)
    (len2 : Nat)
    (thresh : Nat)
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
    (hmg : s.mem gb = some gblk)
    (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f32 (.ptr gb (t * 4)) = .ok (.f64 (gn t)))
    (hgbsb : gb ≠ sb)
    (hgbrb : gb ≠ rb)
    (hfinAll : ∀ i, f64IsNaN (gp i) = false)
    (hnL : f64IsNaN len2 = false)
    (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.2
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.1) = false)
    (hlenob : 12 * (n - 2) ≤ oblk.length)
    (g : Nat → Nat × Nat)
    (hg : g = projPt gp n1 n2 n3 n B)
    (hbits34 : n ≤ 4 → ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx34 : n ≤ 4 → ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy34 : n ≤ 4 → ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012' : n = 4 → f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023' : n = 4 → f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123' : n = 4 → f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130' : n = 4 → f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps' : n = 4 → f64IsNaN (n4Eps g) = false)
    (hx5 : 5 ≤ n → ∀ j, j < n →
      f64IsNaN (dabsBits ((projPt gp n1 n2 n3 n B j).1 % 2 ^ 64)) = false)
    (hy5 : 5 ≤ n → ∀ j, j < n →
      f64IsNaN (dabsBits ((projPt gp n1 n2 n3 n B j).2 % 2 ^ 64)) = false)
    (hed5 : 5 ≤ n → l3ProjectedEpsilonValue
      (fun i => (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64)
      (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) n < 2 ^ 64)
    (hEps5 : 5 ≤ n → ∀ r, r ≤ 2 → F64.mulBits (l3ProjectedEpsilonValue
      (fun i => (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64)
      (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) n) (l3EpsSel r) < 2 ^ 64) :
    ∃ st s', ExS Gen.prog s Gen.tobj_tess_polygon_core_f.body
        (.ret (some (.int ⟨32, false⟩ (if (!B && decide (st = 0)) then 1 else st)))) s' ∧
      st < 4294967296 ∧ (n = 3 → st = n3Status g) ∧ (n = 4 → st = n4Status g) ∧
      (4 ≤ n → ∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts) ∧
      (4 ≤ n → (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → b ≠ 1004 → s'.mem b = s.mem b)) := by
  rcases Nat.lt_or_ge n 4 with hlt4 | hge4
  · have hn3e : n = 3 := Nat.le_antisymm (Nat.le_of_lt_succ hlt4) hn3
    have hlo3 : 12 * (0 + 1) ≤ oblk.length := by have h := hlenob; rw [hn3e] at h; exact h
    have hle3 : n ≤ 4 := Nat.le_of_lt hlt4
    obtain ⟨s', h⟩ := core_f_n3_path_full (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb) (hpbl := hpbl) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs) (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro) (hn := hn3e) (B := B) (g := g) (kk := kk) (oblk := oblk) (hobb := hobb) (hlenob := hlo3) (hpts_all := hpts_all) (hkb := hkb) (hne1013 := hne1013) (hdb1013 := hdb1013) (hpb1013 := hpb1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hoo0 := hoo0) (hbits := (hbits34 hle3)) (hx := (hx34 hle3)) (hy := (hy34 hle3)) (gb := gb) (gblk := gblk) (gn := gn) (f := f) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hflags := hflags) (hgbb := hgbb) (hflt := hflt) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := hmg) (hglen := hglen) (hgload := hgload) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hg := hg)
    exact ⟨n3Status g, s', h, by unfold n3Status; split <;> omega, fun _ => rfl, fun h4 => absurd (hn3e.symm.trans h4) (by decide),
      fun h4 => absurd h4 (by rw [hn3e]; decide), fun h4 => absurd h4 (by rw [hn3e]; decide)⟩
  · rcases Nat.lt_or_ge n 5 with hlt5 | hge5
    · have hn4e : n = 4 := Nat.le_antisymm (Nat.le_of_lt_succ hlt5) hge4
      have hlo4 : 12 * (0 + 2) ≤ oblk.length := by have h := hlenob; rw [hn4e] at h; exact h
      have hle4 : n ≤ 4 := Nat.le_of_eq hn4e
      obtain ⟨s', h⟩ := core_f_n4_path_full (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb) (hpbl := hpbl) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs) (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro) (hn := hn4e) (B := B) (g := g) (kk := kk) (oblk := oblk) (hobb := hobb) (hlenob := hlo4) (hpts_all := hpts_all) (hkb := hkb) (hne1013 := hne1013) (hdb1013 := hdb1013) (hpb1013 := hpb1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hoo0 := hoo0) (hbits := (hbits34 hle4)) (hx := (hx34 hle4)) (hy := (hy34 hle4)) (hn012 := (hn012' hn4e)) (hn023 := (hn023' hn4e)) (hn123 := (hn123' hn4e)) (hn130 := (hn130' hn4e)) (hneps := (hneps' hn4e)) (gb := gb) (gblk := gblk) (gn := gn) (f := f) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hflags := hflags) (hgbb := hgbb) (hflt := hflt) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := hmg) (hglen := hglen) (hgload := hgload) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hg := hg)
      exact ⟨n4Status g, s', h.1, by unfold n4Status; split <;> omega, fun h3 => absurd (hn4e.symm.trans h3) (by decide), fun _ => rfl,
        fun _ => by rw [hn4e]; exact h.2.2, fun _ b b1 b2 b3 b4 _ => h.2.1 b b1 b2 b3 b4⟩
    · obtain ⟨st, s', h, hstlt, ts0, out0, hts1, hts2, hts3, hfr5⟩ := core_f_n5_refines (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (f := f) (kk := kk) (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (oblk := oblk) (gp := gp) (gn := gn) (B := B) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hn3big2 := hn3big2) (hpb := hpb) (hpbl := hpbl) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hsblkLt := hsblkLt) (hs := hs) (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro) (hn5 := hge5) (hnSigned := hnSigned) (hobb := hobb) (hlenob := hlenob) (hpts_all := hpts_all) (hkb := hkb) (hk1004 := hk1004) (hdb1004 := hdb1004) (hne1013 := hne1013) (hdb1013 := hdb1013) (hpb1013 := hpb1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hrbCnt := hrbCnt) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hObCounter := hObCounter) (hCounterScratch := hCounterScratch) (hoo0 := hoo0) (hflags := hflags) (hflt := hflt) (gb := gb) (gblk := gblk) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hgbb := hgbb) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := hmg) (hglen := hglen) (hgload := hgload) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hx := (hx5 hge5)) (hy := (hy5 hge5)) (hed := (hed5 hge5)) (hEps := (hEps5 hge5))
      exact ⟨st, s', h, hstlt, fun h3 => absurd hge5 (by rw [h3]; decide), fun h4 => absurd hge5 (by rw [h4]; decide),
        fun _ => ⟨ts0, out0, hts1, hts2, hts3⟩, fun _ => hfr5⟩

end Obj.C.Proofs
