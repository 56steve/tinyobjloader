import Obj.C.Proofs.ObjTessCoreN5Run
import Obj.C.Proofs.ObjTessCoreFinalFull
import Obj.C.Proofs.ObjTessCoreFinal3Full
/-! Combined `_d` polygon refinement (mirror of `core_f_polygon_refines`). -/
namespace Obj.C.Proofs
open Obj.C Obj

theorem core_d_polygon_refines2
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
    (hsblkLt : sblk.length < 4294967296)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk)
    (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb)
    (hpbrb : pb ≠ rb)
    (hro : s.ro = false)
    (hnSigned : n < 2147483648)
    (hobb : s.mem ob = some oblk)
    (hpts_all : PtsLoad s.mem pb 8 pblk gp)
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
    ∃ st s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
        (.ret (some (.int ⟨32, false⟩ (if (!B && decide (st = 0)) then 1 else st)))) s' ∧
      st < 4294967296 ∧ (n = 3 → st = n3Status g) ∧ (n = 4 → st = n4Status g) ∧
      (4 ≤ n → ∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts) ∧
      (4 ≤ n → (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → b ≠ 1004 → s'.mem b = s.mem b)) := by
  rcases Nat.lt_or_ge n 4 with hlt4 | hge4
  · have hn3e : n = 3 := Nat.le_antisymm (Nat.le_of_lt_succ hlt4) hn3
    have hlo3 : 12 * (0 + 1) ≤ oblk.length := by have h := hlenob; rw [hn3e] at h; exact h
    have hle3 : n ≤ 4 := Nat.le_of_lt hlt4
    obtain ⟨s', h⟩ := core_d_n3_path_full (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb) (hpbl := hpbl) (hcell := hcell) (hgb := hgb) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs) (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro) (hn := hn3e) (B := B) (g := g) (kk := kk) (oblk := oblk) (hobb := hobb) (hlenob := hlo3) (hpts_all := hpts_all) (hkb := hkb) (hne1013 := hne1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hoo0 := hoo0) (hbits := (hbits34 hle3)) (hx := (hx34 hle3)) (hy := (hy34 hle3)) (gb := gb) (gblk := gblk) (gn := gn) (f := f) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hflags := hflags) (hgbb := hgbb) (hflt := hflt) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := hmg) (hglen := hglen) (hgload := hgload) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hg := hg)
    exact ⟨n3Status g, s', h, by unfold n3Status; split <;> omega, fun _ => rfl, fun h4 => absurd (hn3e.symm.trans h4) (by decide),
      fun h4 => absurd h4 (by rw [hn3e]; decide), fun h4 => absurd h4 (by rw [hn3e]; decide)⟩
  · rcases Nat.lt_or_ge n 5 with hlt5 | hge5
    · have hn4e : n = 4 := Nat.le_antisymm (Nat.le_of_lt_succ hlt5) hge4
      have hlo4 : 12 * (0 + 2) ≤ oblk.length := by have h := hlenob; rw [hn4e] at h; exact h
      have hle4 : n ≤ 4 := Nat.le_of_eq hn4e
      obtain ⟨s', h⟩ := core_d_n4_path_full (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb) (hpbl := hpbl) (hcell := hcell) (hgb := hgb) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs) (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro) (hn := hn4e) (B := B) (g := g) (kk := kk) (oblk := oblk) (hobb := hobb) (hlenob := hlo4) (hpts_all := hpts_all) (hkb := hkb) (hne1013 := hne1013) (hdb1013 := hdb1013) (hpb1013 := hpb1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hoo0 := hoo0) (hbits := (hbits34 hle4)) (hx := (hx34 hle4)) (hy := (hy34 hle4)) (hn012 := (hn012' hn4e)) (hn023 := (hn023' hn4e)) (hn123 := (hn123' hn4e)) (hn130 := (hn130' hn4e)) (hneps := (hneps' hn4e)) (gb := gb) (gblk := gblk) (gn := gn) (f := f) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hflags := hflags) (hgbb := hgbb) (hflt := hflt) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := hmg) (hglen := hglen) (hgload := hgload) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hg := hg)
      exact ⟨n4Status g, s', h.1, by unfold n4Status; split <;> omega, fun h3 => absurd (hn4e.symm.trans h3) (by decide), fun _ => rfl,
        fun _ => by rw [hn4e]; exact h.2.2, fun _ b b1 b2 b3 b4 _ => h.2.1 b b1 b2 b3 b4⟩
    · obtain ⟨st, s', h, hstlt, ts0, out0, hts1, hts2, hts3, hfr5⟩ := core_d_n5_refines (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (f := f) (kk := kk) (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (oblk := oblk) (gp := gp) (gn := gn) (B := B) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hn3big2 := hn3big2) (hpb := hpb) (hpbl := hpbl) (hcell := hcell) (hgb := hgb) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hsblkLt := hsblkLt) (hs := hs) (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro) (hn5 := hge5) (hnSigned := hnSigned) (hobb := hobb) (hlenob := hlenob) (hpts_all := hpts_all) (hkb := hkb) (hk1004 := hk1004) (hdb1004 := hdb1004) (hne1013 := hne1013) (hdb1013 := hdb1013) (hpb1013 := hpb1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hrbCnt := hrbCnt) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hObCounter := hObCounter) (hCounterScratch := hCounterScratch) (hoo0 := hoo0) (hflags := hflags) (hflt := hflt) (gb := gb) (gblk := gblk) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hgbb := hgbb) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := hmg) (hglen := hglen) (hgload := hgload) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hx := (hx5 hge5)) (hy := (hy5 hge5)) (hed := (hed5 hge5)) (hEps := (hEps5 hge5))
      exact ⟨st, s', h, hstlt, fun h3 => absurd hge5 (by rw [h3]; decide), fun h4 => absurd hge5 (by rw [h4]; decide),
        fun _ => ⟨ts0, out0, hts1, hts2, hts3⟩, fun _ => hfr5⟩

end Obj.C.Proofs
