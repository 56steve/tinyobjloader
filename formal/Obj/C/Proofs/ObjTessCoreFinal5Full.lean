import Obj.C.Proofs.ObjTessCoreFinal5
import Obj.C.Proofs.ObjProjScratch
import Obj.C.Proofs.ObjRun2dCallerBridge
namespace Obj.C.Proofs
open Obj.C Obj

/- **`tobj_tess_polygon_core_d` for `n ≥ 5`, with the projection proved** (no
    `hP`), for the fan dispatch branches.

    This mirrors `ObjTessCoreFinalFull.lean`'s `core_d_n4_path_full`: it
    discharges `core_d_n5_path`'s projection continuation with
    `proj_call_scratch`, and supplies the `run2d` continuation from the two
    proved fan paths (`l3_force_fan_core_d_tail_exs` /
    `l3_projected_zero_reflex_core_d_tail_exs`). Those are the branches whose
    caller theorems export the memory frame `run2d`'s ring path does not yet
    (see `resume.md`, W1.2), so the ring-clipping dispatch stays an explicit
    premise here (`hRun`), exactly as it does in `core_d_n5_path`. -/

/-- `core_d_n5_path` with the projection discharged. `hRun` is the `run2d`
    continuation; the two fan branches instantiate it (see
    `l3_force_fan_core_d_tail_exs`, `l3_projected_zero_reflex_core_d_tail_exs`). -/
theorem core_d_n5_path_full (s : State) (db rb pb ob oo sb cs n c f kk st : Nat)
    (dblk rblk pblk sblk oblk gblk : Block) (gp : Nat → Nat) (g : Nat → Nat × Nat)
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
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn5 : 5 ≤ n) (kk : Nat) (oblk : Block)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (n - 2) ≤ oblk.length)
    (hpts_all : PtsLoad s.mem pb 8 pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hrbCnt : rb ≠ 1004)
    (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hoo0 : oo = 0)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f) (hflt : f < 4294967296)
    (gb : Nat) (gblk : Block) (f' n1 n2 n3 len2 thresh : Nat)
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
        (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sRun.mem b = s1.mem b)) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (st = 0)) then 1 else st))))
      s' := by
  have a32 : alignU 32 16 = 32 := by decide
  refine core_d_n5_path s db rb pb ob oo sb cs n c f kk st dblk rblk pblk sblk oblk gblk
    gp (projPt gp n1 n2 n3 n B) gn B l0 l1 hdb hdl hpts hpbb hnb hn3 hnlt hn3big hpb hpbl hcell hgb hfin hout hob
    hoo hcap hclt hcbig hsptr hsb hscap hcsb hcs hsbrb hsblk hs hrb hrl hne hpbrb hro hn5
    kk oblk hobb hlenob hpts_all hkb hne1013 hdb1013 hpb1013 hsb1013 hrb1013 hrbob hrbCnt
    hobsb hdbsb hpbsb hoo0 hflags hflt
    (fun s16 hro16 hblk hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16 => ?_) hRun
  obtain ⟨blk', hmb', hlenb, hc0, hc8, hc16, hc24⟩ := hblk
  have hcell0 : (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)) := by
    have h := hc0
    rw [a32] at h
    simpa using h
  have hblen : 32 + 16 * n + 16 ≤ blk'.length := by
    have hb64 : n * 16 + 15 < 18446744073709551616 := by
      have hn32 : n < 4294967296 := hnlt
      omega
    have hge : 32 + 16 * n + 16 ≤ scratchRef n := scratchRef_ge n (by omega) hb64
    have hscratch : scratchRef n ≤ sblk.length := hsblk
    omega
  obtain ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53, hc53, hcells, hprojBlock⟩ :=
    proj_call_scratch s s16 db rb pb gb sb dblk pblk gblk blk' gp gn n f n1 n2 n3 len2 thresh B
      hdb (by omega) hpts hnorm hflags hpbb hgbb hsb hflt hn1 hn2 hn3' hlen2 hthr hB
      (by omega : n ≠ 0) hn3big hn3big2 (by omega : 2 * n + 1 < 4294967296)
      (by omega : 24 * n ≤ pblk.length) hblen hpb hpts_all hmg hglen hgload
      (fun t ht => by
        have h1 : 8 * (3 * n) ≤ pblk.length := hpbl
        omega) hdbsb hne hpbsb hpbrb hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1 hsp2
      hro16 hmb' hcell0 hl0 hl2 hl9 hfr
  refine ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53.trans hlenb, ?_, ?_, ?_⟩
  · rw [a32]; simpa using hc53
  · intro i hi
    rw [a32]; simpa using (hcells i (by omega)).1
  · intro i hi
    rw [a32]; simpa using (hcells i (by omega)).2

end Obj.C.Proofs
