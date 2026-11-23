import Obj.C.Proofs.ObjTessCoreFinalFull
import Obj.C.Proofs.ObjTessCoreFinal3Full
import Obj.C.Proofs.ObjTessCoreFinal5Full
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### Unified `tobj_tess_polygon_core_d` refinement (n = 3, n = 4, n >= 5)

The three branch theorems (`core_d_n3_path_full`, `core_d_n4_path_full`,
`core_d_n5_path_full`) share 65 premises verbatim; their differences are
exactly the ones you would expect from the code shape:

* the n = 4 critical-point inputs (`hn012`, `hn023`, `hn123`, `hn130`, `hneps`,
  `hx`, `hy`, `hbits`, `hg`) and the two `desc != 1013` facts (`hdb1013`,
  `hpb1013`) are n = 4 - only;
* `n = 3` and `n = 4` carry the branch-equality hypothesis `hn`;
* `n >= 5` needs the run2d continuation `hRun` and its status bound.

`core_d_polygon_refines` therefore takes the union of those premises plus the
*numeric* size bound `3 <= n`, and dispatches on `n = 3` / `n = 4` / `5 <= n`.
The two critical-point families are only demanded where they are read, so the
n = 3 branch's lack of them is not a problem: it receives them but ignores them.

The three conclusions differ only in the returned status expression —
`n3Status (projPt …)` for n = 3, `n4Status (projPt …)` for n = 4, and the run2d
status `st` for n >= 5. `simpa` reduces each branch's conclusion to the union
form because the branch equality is `rfl` (`subst` on `n`) and the two
`if n = 3 / n = 4` guards are discharged by `hn3ne`/`hn4ne`. -/

set_option maxHeartbeats 4000000 in
theorem core_d_polygon_refines (s : State) (db rb pb ob oo sb cs n c f kk st : Nat)
    (dblk rblk pblk sblk oblk gblk : Block) (gp : Nat → Nat) (g : Nat → Nat × Nat)
    (gn : Nat → Nat) (B : Bool)
    (gp : Nat → Nat)
    (g : Nat → Nat × Nat)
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
    (hpbl : 8 * (3 * n) ≤ pblk.length)
    (hcell : ∀ i, i < 3 * n → (pblk.drop (i * 8)).take 8 = encodeLE 8 (gp i))
    (hgb : ∀ i, gp i < 2 ^ 64)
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
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk)
    (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb)
    (hpbrb : pb ≠ rb)
    (hro : s.ro = false)
    (kk : Nat)
    (oblk : Block)
    (hobb : s.mem ob = some oblk)
    (hlenob : 12 * (n - 2) ≤ oblk.length)
    (hpts_all : PtsLoad s.mem pb 8 pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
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
    (hoo0 : oo = 0)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hflt : f < 4294967296)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
    (hg : g = projPt gp n1 n2 n3 n B)
    (gb : Nat)
    (gblk : Block)
    (f' n1 n2 n3 len2 thresh : Nat)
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
    (hgload : ∀ t, t < 3 → load s.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)))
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
    (hRun : ∀ s53 : State, s53.ro = false →
    s53.locals 1 = some (.ptr rb 0) →
    s53.locals 2 = some (.int u32 n) →
    s53.locals 6 = some (.ptr ob oo) →
    s53.mem 1013 = some (encodeLE 4 kk) →
    ∀ rb1, s53.mem rb = some rb1 → 20 ≤ rb1.length →
    ∃ s1 sRun,
    ExS Gen.prog s53
    (.store (.int u32) (.const (.ptr 1013 0))
    (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1 ∧
    s1.ro = false ∧ s1.locals = s53.locals ∧
    (∀ b, b ≠ 1013 → s1.mem b = s53.mem b) ∧
    ExS Gen.prog s1 run54Gen .normal sRun ∧
    sRun.locals 12 = some (.int u32 st) ∧ st < 4294967296 ∧
    sRun.mem rb = some rb1 ∧
    (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sRun.mem b = s1.mem b))
    (hg : g = projPt gp n1 n2 n3 n B)
    (hn3le : 3 ≤ n) (hnlt : n < 4294967296) (hn3big : 3 * n < 4294967296)
    (hn3big2 : 3 * n + 2 < 4294967296) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
      (.ret (some (.int ⟨32, false⟩
        (if (!B && decide ((if n = 3 then n3Status g else if n = 4 then n4Status g else st) = 0))
          then 1 else (if n = 3 then n3Status g else if n = 4 then n4Status g else st)))))
      s' := by
  rcases Nat.lt_or_ge n 4 with _hlt4 | hge4
  · have hn3e : n = 3 := by omega
    subst hn3e
    have h3 := core_d_n3_path_full
      s db rb pb ob oo sb cs 3 c dblk rblk pblk sblk
        gp l0 l1 hdb hdl hpts hpbb
        hnb hn3 hnlt hn3big hpb hpbl hcell
        hgb hfin hout hob hoo hcap hclt
        hcbig hsptr hsb hscap hcsb hcs hsbrb
        hsblk hs hrb hrl hne hpbrb hro
        rfl B g kk oblk hobb hlenob
        hkb hne1013 hsb1013 hrb1013 hrbob hobsb hdbsb
        hpbsb hoo0 hbits hx hy hpts_all gb
        gblk gn f n1 n2 n3 len2
        thresh hnorm hflags hgbb hflt hn1 hn2
        hn3' hlen2 hthr hB hmg hglen hgload
        hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1
        hsp2 hg
    simpa using h3
  · rcases Nat.lt_or_ge n 5 with _hlt5 | hge5
    · have hn4e : n = 4 := by omega
      subst hn4e
      have h4 := core_d_n4_path_full
        s db rb pb ob oo sb cs 4 c dblk rblk pblk sblk
          gp l0 l1 hdb hdl hpts hpbb
          hnb hn3 hnlt hn3big hpb hpbl hcell
          hgb hfin hout hob hoo hcap hclt
          hcbig hsptr hsb hscap hcsb hcs hsbrb
          hsblk hs hrb hrl hne hpbrb hro
          rfl B g kk oblk hobb hlenob
          hpts_all hkb hne1013 hdb1013 hpb1013 hsb1013 hrb1013
          hrbob hobsb hdbsb hpbsb hoo0 hbits hx
          hy hn012 hn023 hn123 hn130 hneps gb
          gblk gn f n1 n2 n3 len2
          thresh hnorm hflags hgbb hflt hn1 hn2
          hn3' hlen2 hthr hB hmg hglen hgload
          hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1
          hsp2 hg
      obtain ⟨s4, h4a, -⟩ := h4
      refine ⟨s4, ?_⟩
      simpa using h4a
    · have hn5e : 5 ≤ n := hge5
      have hn3ne : ¬ (n = 3) := by omega
      have hn4ne : ¬ (n = 4) := by omega
      have h5 := core_d_n5_path_full s db rb pb ob oo sb cs n c f kk st
        dblk rblk pblk sblk oblk gblk gp
        g gn B l0 l1 hdb hdl
        hpts hpbb hnb hn3 hnlt hn3big hn3big2
        hpb hpbl hcell hgb hfin hout hob
        hoo hcap hclt hcbig hsptr hsb hscap
        hcsb hcs hsbrb hsblk hs hrb hrl
        hne hpbrb hro hn5e kk oblk hobb
        hlenob hpts_all hkb hne1013 hdb1013 hpb1013 hsb1013
        hrb1013 hrbob hrbCnt hobsb hdbsb hpbsb hoo0
        hflags hflt gb gblk f' n1 n2
        n3 len2 thresh hnorm hgbb hn1 hn2
        hn3' hlen2 hthr hB hmg hglen hgload
        hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1
        hsp2 hRun
      have h5' : ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
          (.ret (some (.int ⟨32, false⟩ (if (!B && decide (st = 0)) then 1 else st)))) s' := h5
      simpa only [hn3ne, hn4ne, if_false] using h5'

end Obj.C.Proofs
