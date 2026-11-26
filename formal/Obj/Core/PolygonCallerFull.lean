import Obj.Core.PolygonCallerRefine
import Obj.C.Proofs.ObjTessCoreF5
/-!
# Self-contained full `tobj_tess_polygon_f` refinement (caller-buffer path)

Applies `core_f_polygon_refines` to the verified core call reached by
`tobj_tess_polygon_f_caller_refines`.
-/
namespace Obj.Core
open Obj.C Obj Obj.C.Proofs

theorem tobj_tess_polygon_f_refines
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
      (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) n) (l3EpsSel r) < 2 ^ 64)
    (hdl64 : dblk.length = 64) (hrl64 : rblk.length = 64)
    (hneed : (n - 2) * 3 < 4294967296) (hclt : c < 4294967296)
    (hcs64 : cs < 18446744073709551616)
    (hdb32 : db < 4294967295) (hrb32 : rb < 4294967295) :
    let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
    let sCore : State := ⟨frameLocals Gen.tobj_tess_polygon_core_f.params
      [.ptr db 0, .ptr rb 0], s.mem.upd rb (splice rblk 0 bytes), false⟩
    ∃ stF s', ExS Gen.prog
        ⟨frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0], s.mem, false⟩
        Gen.tobj_tess_polygon_f.body (.ret (some (.int IntTy.u32 stF))) s' ∧
      stF < 4294967296 ∧
      (4 ≤ n → ∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid n ts) := by
  dsimp only
  let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
  let sCore : State := ⟨frameLocals Gen.tobj_tess_polygon_core_f.params
    [.ptr db 0, .ptr rb 0], s.mem.upd rb (splice rblk 0 bytes), false⟩
  obtain ⟨st, sc', hcoreEx, hstlt, hn3st, hn4st, hts⟩ :=
    core_f_polygon_refines (s := sCore) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (f := f) (kk := kk) (dblk := dblk) (rblk := splice rblk 0 bytes) (pblk := pblk) (sblk := sblk) (oblk := oblk) (gp := gp) (gn := gn) (B := B) (l0 := by simp [sCore, frameLocals, Gen.tobj_tess_polygon_core_f, List.idxOf?, List.findIdx?, List.findIdx?.go]) (l1 := by simp [sCore, frameLocals, Gen.tobj_tess_polygon_core_f, List.idxOf?, List.findIdx?, List.findIdx?.go]) (hdb := by simpa [sCore, Mem.upd, *] using hdb) (hdl := by omega) (hpts := hpts) (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hn3big2 := hn3big2) (hpb := by simpa [sCore, Mem.upd, *] using hpb) (hpbl := hpbl) (hfin := hfin) (hout := hout) (hob := hob) (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb) (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hsblkLt := hsblkLt) (hs := by simpa [sCore, Mem.upd, hsbrb] using hs) (hrb := by simp [sCore, Mem.upd, bytes]) (hrl := by simp [splice_length, hrl64, bytes]) (hne := hne) (hpbrb := hpbrb) (hro := rfl) (hnSigned := hnSigned) (hobb := by simpa [sCore, Mem.upd, Ne.symm hrbob] using hobb) (hpts_all := by
      intro t ht
      simpa [load, readBytes, sCore, Mem.upd, hpbrb] using hpts_all t ht) (hkb := by simpa [sCore, Mem.upd, Ne.symm hrb1013] using hkb) (hk1004 := by
      obtain ⟨x, hx⟩ := hk1004
      exact ⟨x, by simpa [sCore, Mem.upd, Ne.symm hrbCnt] using hx⟩) (hdb1004 := hdb1004) (hne1013 := hne1013) (hdb1013 := hdb1013) (hpb1013 := hpb1013) (hsb1013 := hsb1013) (hrb1013 := hrb1013) (hrbob := hrbob) (hrbCnt := hrbCnt) (hobsb := hobsb) (hdbsb := hdbsb) (hpbsb := hpbsb) (hObCounter := hObCounter) (hCounterScratch := hCounterScratch) (hoo0 := hoo0) (hflags := hflags) (hflt := hflt) (gb := gb) (gblk := gblk) (n1 := n1) (n2 := n2) (n3 := n3) (len2 := len2) (thresh := thresh) (hnorm := hnorm) (hgbb := hgbb) (hn1 := hn1) (hn2 := hn2) (hn3' := hn3') (hlen2 := hlen2) (hthr := hthr) (hB := hB) (hmg := by simpa [sCore, Mem.upd, hgbrb] using hmg) (hglen := hglen) (hgload := by
      intro t ht
      simpa [load, readBytes, sCore, Mem.upd, hgbrb] using hgload t ht) (hgbsb := hgbsb) (hgbrb := hgbrb) (hfinAll := hfinAll) (hnL := hnL) (hnT := hnT) (hsp0 := hsp0) (hsp1 := hsp1) (hsp2 := hsp2) (hlenob := hlenob) (g := g) (hg := hg) (hbits34 := hbits34) (hx34 := hx34) (hy34 := hy34) (hn012' := hn012') (hn023' := hn023') (hn123' := hn123') (hn130' := hn130') (hneps' := hneps') (hx5 := hx5) (hy5 := hy5) (hed5 := hed5) (hEps5 := hEps5)
  let stF := if (!B && decide (st = 0)) then 1 else st
  have hstFlt : stF < 4294967296 := by
    dsimp [stF]; split <;> omega
  have hcore : ExS Gen.prog sCore Gen.tobj_tess_polygon_core_f.body
      (.ret (some (.int IntTy.u32 stF))) sc' := by simpa [stF, IntTy.u32] using hcoreEx
  let res := tobj_tess_polygon_f_caller_refines
    (m := s.mem) (db := db) (rb := rb) (pb := pb) (ob := ob) (oo := oo) (sb := sb)
    (dblk := dblk) (rblk := rblk) (pblk := pblk) (sblk := sblk) (oblk := oblk)
    (n := n) (c := c) (cs := cs) (st := stF)
    (hdb := by simpa [sCore, Mem.upd, *] using hdb)
    (hrb := hrb)
    (hdl := hdl64) (hrl := hrl64) (hpts := hpts) (hnb := hnb)
    (hout := hout) (hcap := hcap) (hsptr := hsptr) (hscap := hscap)
    (hn3 := hn3) (hnlt := hnlt) (hclt := hclt) (hneed := hneed)
    (hcbig := hcbig) (hcs := hcs) (hcs64 := hcs64)
    (hpbb := hpbb) (hob := hob) (hoo := hoo) (hsb := hsb)
    (hdb32 := hdb32) (hrb32 := hrb32) (hne := hne)
    (hpbrb := hpbrb) (hsbrb := hsbrb) (hobsb := hobsb)
    (hdbsb := hdbsb) (hpbsb := hpbsb) (sc' := sc') (hcore := hcore)
  let sF : State := Classical.choose res
  have hspec := Classical.choose_spec res
  have hfullproof : ExS Gen.prog ⟨frameLocals Gen.tobj_tess_polygon_f.params [.ptr db 0, .ptr rb 0], s.mem, false⟩
      Gen.tobj_tess_polygon_f.body (.ret (some (.int IntTy.u32 stF))) sF := hspec.1
  have hMemF : sF.mem = sc'.mem := hspec.2
  refine ⟨stF, sF, hfullproof, hstFlt, ?_⟩
  intro h4n
  obtain ⟨ts, out, hOb, hCells, hValid⟩ := hts.1 h4n
  exact ⟨ts, out, by rw [hMemF]; exact hOb, hCells, hValid⟩


end Obj.Core
