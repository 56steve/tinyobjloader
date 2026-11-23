import Obj.C.Proofs.ObjTessCoreFinal
import Obj.C.Proofs.ObjRun2dCallerBridge
namespace Obj.C.Proofs
open Obj.C Obj

/- **`tobj_tess_polygon_core_d` for `n ≥ 5`** (the ear-clipping dispatch):
    the prefix through the projection call is the n-generic one
    (`core_d_prefix_to_bind`, projection execution supplied as the `hP`
    continuation), and the `n ≥ 5` tail is `core_d_run2d_tail_exs` — the
    `*(1013) = 0` reset, the small-polygon dispatch (both guards false), the
    actual `run54Gen` call, and the result epilogue.

    The `run2d` call itself is a continuation premise (`hRun`): from the
    post-projection state it executes the reset and the generated `run54Gen`
    call, returns the status in local 12, and preserves memory outside
    `1013` (reset) and `ob`/`1004` (call). The fan branches satisfy it via
    `l3Run2d_force_fan_call_exs` /
    `l3_projected_point_cells_zero_reflex_to_run2d_call_exs`; the ring branch
    needs the local-14 status-shape lemma (see `resume.md`). -/
set_option maxRecDepth 20000 in
theorem core_d_n5_path (s : State) (db rb pb ob oo sb cs n c f kk st : Nat)
    (dblk rblk pblk sblk oblk gblk : Block) (gp : Nat → Nat) (g : Nat → Nat × Nat)
    (gn : Nat → Nat) (B : Bool)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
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
    (hP : ∀ s16 : State, s16.ro = false →

      (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) →
      s16.locals 0 = some (.ptr db 0) → s16.locals 1 = some (.ptr rb 0) →
      s16.locals 2 = some (.int ⟨32, false⟩ n) → s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) →
      s16.locals 6 = some (.ptr ob oo) → s16.locals 9 = some (.ptr sb 0) →
      (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) →
      (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length) →

      ∃ s53, ExS Gen.prog s16 call53Gen .normal s53 ∧
        s53.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧ s53.ro = false ∧
        (∀ b, b ≠ sb → s53.mem b = s16.mem b) ∧
        ∃ pblk53, s53.mem sb = some pblk53 ∧ pblk53.length = sblk.length ∧
          (pblk53.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ∧
          (∀ i, i < n → (pblk53.drop (0 + alignU 32 16 + 16 * i)).take 8 = encodeLE 8 (g i).1) ∧
          (∀ i, i < n → (pblk53.drop (0 + alignU 32 16 + 16 * i + 8)).take 8 = encodeLE 8 (g i).2))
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
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st))))
      s' := by
  have hn3lt : 3 < n := by omega
  have hn4lt : 4 < n := by omega
  have hk4 : n - 2 < 4294967296 := by omega
  have hT : ∀ s16 : State, s16.ro = false →

      (∃ blk', s16.mem sb = some blk' ∧ blk'.length = sblk.length ∧
        (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + 0))) ∧
        (blk'.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16)))) ∧
        (blk'.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)))) ∧
        (blk'.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16 + (0 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))) →
      s16.locals 0 = some (.ptr db 0) → s16.locals 1 = some (.ptr rb 0) →
      s16.locals 2 = some (.int ⟨32, false⟩ n) → s16.locals 4 = some (.int ⟨32, false⟩ (n - 2)) →
      s16.locals 6 = some (.ptr ob oo) → s16.locals 9 = some (.ptr sb 0) →
      (∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) →
      (∃ rb1, s16.mem rb = some rb1 ∧ 20 ≤ rb1.length) →
 ∃ s', ExS Gen.prog s16 (.seq call53Gen (coreTailTop n3ThenGen run54Gen))
         (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st))))
         s' ∧ True := by
    intro s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    obtain ⟨rb1, hrb1, hrb1l⟩ := hrb16
    obtain ⟨s53, hcall, hl11, hro53, hfr53, pblk53, hpb53, hlen53, hc0, hl53x, hl53y⟩ :=
      hP s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr ⟨rb1, hrb1, hrb1l⟩
    have f1 : s53.locals 1 = s16.locals 1 := ExS.frame hcall 1 (by decide)
    have f2 : s53.locals 2 = s16.locals 2 := ExS.frame hcall 2 (by decide)
    have f4 : s53.locals 4 = s16.locals 4 := ExS.frame hcall 4 (by decide)
    have f6 : s53.locals 6 = s16.locals 6 := ExS.frame hcall 6 (by decide)
    have hm1013 : s53.mem 1013 = some (encodeLE 4 kk) :=
      (hfr53 1013 (Ne.symm hsb1013)).trans
        ((hfr 1013 (Ne.symm hsb1013) (Ne.symm hrb1013)).trans hkb)
    have hmrb53 : s53.mem rb = some rb1 :=
      (hfr53 rb (Ne.symm hsbrb)).trans hrb1
    obtain ⟨s1, sRun, hReset, hro1, hlEq, hfr1, hRun', hStatus, hst', hRblk', hFrame⟩ :=
      hRun s53 hro53 (f1.trans hl1) (f2.trans hl2) (f6.trans hl6) hm1013 rb1 hmrb53 hrb1l
    have l1' : s1.locals 1 = some (.ptr rb 0) := by rw [hlEq]; exact f1.trans hl1
    have l2' : s1.locals 2 = some (.int u32 n) := by rw [hlEq]; exact f2.trans hl2
    have l4' : s1.locals 4 = some (.int u32 (n - 2)) := by rw [hlEq]; exact f4.trans hl4
    have l6' : s1.locals 6 = some (.ptr ob oo) := by rw [hlEq]; exact f6.trans hl6
    have l11' : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)) := by
      rw [hlEq]; exact hl11
    obtain ⟨sf, htail, -⟩ :=
      core_d_run2d_tail_exs s53 s1 sRun n3ThenGen rb ob oo n (n - 2) st B
        rb1 hReset l1' l2' l4' l6' l11' hn3lt hn4lt hRun' hStatus hRblk' hrb1l hro1
        hst' hk4
    exact ⟨sf, ExS.seq (p := Gen.prog) hcall htail, trivial⟩
  obtain ⟨sP, hPex, -⟩ := core_d_prefix_to_bind (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob)
    (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk)
    (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts)
    (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb)
    (hpbl := hpbl) (hcell := hcell) (hgb := hgb) (hfin := hfin) (hout := hout) (hob := hob)
    (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb)
    (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs)
    (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro)
    (T := .seq call53Gen (coreTailTop n3ThenGen run54Gen))
    (o := .ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st))))
    (Q := fun _ => True) hT
  exact ⟨sP, by rw [← core_d_body_literal_eq]; exact hPex⟩

end Obj.C.Proofs
