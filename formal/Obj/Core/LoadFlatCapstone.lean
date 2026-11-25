import Obj.Core.LoadFlat
import Obj.Core.FullSceneProjection
import Obj.Core.TopologyBridge
/-!
# End-to-end capstone for the allocation-free flat loader

`tobj_core_load_flat_{f,d}` writes the complete parser record stream (the
full scene, decoded by `decodeFullScene`) plus the derived flat tessellator
input arrays.  The theorems here package the verified execution into the
projection of `loadObjSpecFull`.
-/
namespace Obj.Core
open Obj.C

set_option maxHeartbeats 2000000 in
theorem tobj_core_load_flat_f_capstone (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 4 * (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_f.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      loadObjSpecFull (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1 true = .ok (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).cw) ∧
        s'.mem ab = some (spliceB A1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).aw) ∧
        s'.mem qb = some (spliceB Q1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).pw) ∧
        s'.mem pb = some (spliceB P1 (fsPts 4 encF (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).2))
:= by
  let rs := (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1
  obtain ⟨K, ⟨s', hrun⟩⟩ :=
    tobj_core_load_flat_f_run m blk LB NB EB RB CB AB QB PB vb lb lo nb eb len cap rb cb ab qb pb LV LA LL hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl hRB hrbl hCB hAB hQB hPB hrbnot hrb32 hdis hbd hcap hcbnd hd2 hCl hAl hQl hPl hrbpb hcpb hncb hn
  obtain ⟨hexec, hrest⟩ := hrun
  obtain ⟨hrecs, hcells⟩ := hrest
  obtain ⟨RB1, hrb, hout⟩ := hrecs
  obtain ⟨C1, A1, Q1, P1, hCl', hAl', hQl', hPl', hcb, hab, hqb, hpb⟩ := hcells
  refine ⟨K, s', hexec, ?_, ?_, ?_⟩
  · exact loadObjSpecFull_ok rs
  · exact ⟨RB1, hrb, hout⟩
  · refine ⟨C1, A1, Q1, P1, hCl', hAl', hQl', hPl', ?_, ?_, ?_, ?_⟩
    · simpa only [gRun_eq_fsGS] using hcb
    · simpa only [gRun_eq_fsGS] using hab
    · simpa only [gRun_eq_fsGS] using hqb
    · simpa only [pRun_eq_fsPts] using hpb


set_option maxHeartbeats 2000000 in
/-- Topology-strengthened float capstone: the verified flat-loader execution
    also yields exactly the `Shape` list of the pure `Obj.parseObj` model over
    the BOM-skipped input bytes. -/
theorem tobj_core_load_flat_f_topology (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (tess : List Idx → List Tri) (mats : List RawBytes) (tri : Bool)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 4 * (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40)
    (hi : bomSkip blk len ≤ len)
    (hnocr : ∀ k, bomSkip blk len ≤ k → k < len → bAt blk k = 13 →
      k + 1 < len ∧ bAt blk (k + 1) = 10)
    (hlines : ∀ p l, (p, l) ∈ Obj.C.Proofs.lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hnum : (Obj.C.Proofs.lineIndexAux blk (bomSkip blk len) len).length < 2147483648)
    (hcode : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1 = 0) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_f.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      loadObjSpecFull (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1 true = .ok (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).toShapes
          blk tess mats tri = parseObj tess mats tri (bytesOf blk (bomSkip blk len) len) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).cw) ∧
        s'.mem ab = some (spliceB A1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).aw) ∧
        s'.mem qb = some (spliceB Q1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).pw) ∧
        s'.mem pb = some (spliceB P1 (fsPts 4 encF (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).2)) := by
  obtain ⟨K, s', hexec, hspec, hout, hcells⟩ :=
    tobj_core_load_flat_f_capstone m blk LB NB EB RB CB AB QB PB vb lb lo nb eb len cap rb cb ab qb pb LV LA LL
      hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl hRB hrbl hCB hAB hQB hPB hrbnot hrb32 hdis hbd hcap
      hcbnd hd2 hCl hAl hQl hPl hrbpb hcpb hncb hn
  refine ⟨K, s', hexec, hspec, hout, ?_, hcells⟩
  exact parseM_topo_eq_parseObj blk len LV LA LL vb lb lo (.ptr rb 0) cap tess mats tri
    hi hbd.2.2.2.1 hnocr hlines hnum
    (parseLoop_ok_of_parseM_zero blk len LV LA LL vb lb lo (.ptr rb 0) cap hcode)

set_option maxHeartbeats 2000000 in
/-- Plan capstone name.  The verified replacement for the arena-backed
`tobj_load_obj_from_memory` is the public allocation-free entry point
`tobj_core_load_flat_f` (declared in `tiny_obj_c.h`); this theorem is its
full-scene refinement. -/
theorem tobj_load_obj_from_memory_refines (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 4 * (pRun 4 encF (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_f.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      loadObjSpecFull (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1 true = .ok (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).cw) ∧
        s'.mem ab = some (spliceB A1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).aw) ∧
        s'.mem qb = some (spliceB Q1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).pw) ∧
        s'.mem pb = some (spliceB P1 (fsPts 4 encF (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).2)) := by
  exact tobj_core_load_flat_f_capstone m blk LB NB EB RB CB AB QB PB vb lb lo nb eb len cap rb cb ab qb pb LV LA LL hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl hRB hrbl hCB hAB hQB hPB hrbnot hrb32 hdis hbd hcap hcbnd hd2 hCl hAl hQl hPl hrbpb hcpb hncb hn

set_option maxHeartbeats 2000000 in
theorem tobj_core_load_flat_d_capstone (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 8 * (pRun 8 encD (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_d.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      loadObjSpecFull (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1 true = .ok (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).cw) ∧
        s'.mem ab = some (spliceB A1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).aw) ∧
        s'.mem qb = some (spliceB Q1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).pw) ∧
        s'.mem pb = some (spliceB P1 (fsPts 8 encD (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).2))
:= by
  let rs := (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1
  obtain ⟨K, ⟨s', hrun⟩⟩ :=
    tobj_core_load_flat_d_run m blk LB NB EB RB CB AB QB PB vb lb lo nb eb len cap rb cb ab qb pb LV LA LL hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl hRB hrbl hCB hAB hQB hPB hrbnot hrb32 hdis hbd hcap hcbnd hd2 hCl hAl hQl hPl hrbpb hcpb hncb hn
  obtain ⟨hexec, hrest⟩ := hrun
  obtain ⟨hrecs, hcells⟩ := hrest
  obtain ⟨RB1, hrb, hout⟩ := hrecs
  obtain ⟨C1, A1, Q1, P1, hCl', hAl', hQl', hPl', hcb, hab, hqb, hpb⟩ := hcells
  refine ⟨K, s', hexec, ?_, ?_, ?_⟩
  · exact loadObjSpecFull_ok rs
  · exact ⟨RB1, hrb, hout⟩
  · refine ⟨C1, A1, Q1, P1, hCl', hAl', hQl', hPl', ?_, ?_, ?_, ?_⟩
    · simpa only [gRun_eq_fsGS] using hcb
    · simpa only [gRun_eq_fsGS] using hab
    · simpa only [gRun_eq_fsGS] using hqb
    · simpa only [pRun_eq_fsPts] using hpb


set_option maxHeartbeats 2000000 in
/-- Topology-strengthened double capstone: the verified flat-loader execution
    also yields exactly the `Shape` list of the pure `Obj.parseObj` model over
    the BOM-skipped input bytes. -/
theorem tobj_core_load_flat_d_topology (m : Mem) (blk LB NB EB RB CB AB QB PB : Block)
    (vb lb lo nb eb len cap rb cb ab qb pb : Nat) (LV LA LL : Nat)
    (tess : List Idx → List Tri) (mats : List RawBytes) (tri : Bool)
    (hvb : m vb = some blk) (hL : m 4096 = some Gen.literals)
    (hLB : m lb = some LB) (hlim : LimAt lo LB LV LA LL)
    (hS : m 1207 = some SB0) (hS96 : 96 ≤ SB0.length) (hsyn : ScrOK SynSz m)
    (hNB : m nb = some NB) (hNBl : 8 ≤ NB.length)
    (hEB : m eb = some EB) (hEBl : 8 ≤ EB.length)
    (hRB : m rb = some RB) (hrbl : 112 * cap ≤ RB.length)
    (hCB : m cb = some CB) (hAB : m ab = some AB) (hQB : m qb = some QB) (hPB : m pb = some PB)
    (hrbnot : rb ∉ vb :: lb :: nb :: eb :: 1207 :: 4096 :: synIds) (hrb32 : rb < 2 ^ 32 - 1)
    (hdis : vb ∉ synIds ∧ lb ∉ synIds ∧ nb ∉ synIds ∧ eb ∉ synIds ∧
      [vb, lb, nb, eb, 1207, 4096].Nodup)
    (hbd : vb < 2 ^ 32 - 1 ∧ lb < 2 ^ 32 - 1 ∧ lo < 2 ^ 32 ∧ len ≤ blk.length ∧ 3 ≤ blk.length ∧
      len < 2 ^ 56 ∧ blk.length < 2 ^ 64 ∧ cap < 2 ^ 57)
    (hcap : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1.length ≤ cap)
    (hcbnd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hCl : 12 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).ic ≤ CB.length)
    (hAl : 4 * (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ AB.length)
    (hQl : (gRun (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).jf ≤ QB.length)
    (hPl : 3 * 8 * (pRun 8 encD (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).1 ≤ PB.length)
    (hrbpb : rb ≠ pb) (hcpb : cb ≠ pb ∧ ab ≠ pb ∧ qb ≠ pb) (hncb : nb ≠ cb ∧ nb ≠ ab ∧ nb ≠ qb)
    (hn : cap < 2 ^ 40)
    (hi : bomSkip blk len ≤ len)
    (hnocr : ∀ k, bomSkip blk len ≤ k → k < len → bAt blk k = 13 →
      k + 1 < len ∧ bAt blk (k + 1) = 10)
    (hlines : ∀ p l, (p, l) ∈ Obj.C.Proofs.lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hnum : (Obj.C.Proofs.lineIndexAux blk (bomSkip blk len) len).length < 2147483648)
    (hcode : (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1 = 0) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0,1,2,3,4,5,6,7,8,9,10]
        [.ptr vb 0, .int u64 len, .ptr lb lo, .ptr rb 0, .int u64 cap,
         .ptr cb 0, .ptr ab 0, .ptr qb 0, .ptr pb 0, .ptr nb 0, .ptr eb 0], m, false⟩
        Gen.tobj_core_load_flat_d.body =
      .ok (.ret (some (.int ⟨32, false⟩ (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).1)), s')) ∧
      loadObjSpecFull (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1 true = .ok (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (∃ RB1, s'.mem rb = some RB1 ∧ OutAt RB1 cap (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1) ∧
      (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1).toShapes
          blk tess mats tri = parseObj tess mats tri (bytesOf blk (bomSkip blk len) len) ∧
      (∃ C1 A1 Q1 P1, C1.length = CB.length ∧ A1.length = AB.length ∧
        Q1.length = QB.length ∧ P1.length = PB.length ∧
        s'.mem cb = some (spliceB C1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).cw) ∧
        s'.mem ab = some (spliceB A1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).aw) ∧
        s'.mem qb = some (spliceB Q1 (fsGS (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).pw) ∧
        s'.mem pb = some (spliceB P1 (fsPts 8 encD (decodeFullScene (parseM blk len LV LA LL vb lb lo (.ptr rb 0) cap).2.1)).2)) := by
  obtain ⟨K, s', hexec, hspec, hout, hcells⟩ :=
    tobj_core_load_flat_d_capstone m blk LB NB EB RB CB AB QB PB vb lb lo nb eb len cap rb cb ab qb pb LV LA LL
      hvb hL hLB hlim hS hS96 hsyn hNB hNBl hEB hEBl hRB hrbl hCB hAB hQB hPB hrbnot hrb32 hdis hbd hcap
      hcbnd hd2 hCl hAl hQl hPl hrbpb hcpb hncb hn
  refine ⟨K, s', hexec, hspec, hout, ?_, hcells⟩
  exact parseM_topo_eq_parseObj blk len LV LA LL vb lb lo (.ptr rb 0) cap tess mats tri
    hi hbd.2.2.2.1 hnocr hlines hnum
    (parseLoop_ok_of_parseM_zero blk len LV LA LL vb lb lo (.ptr rb 0) cap hcode)

end Obj.Core
