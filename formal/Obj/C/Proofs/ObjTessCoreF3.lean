import Obj.C.Proofs.ObjTessProjectF
import Obj.C.Proofs.ObjTessCoreTail3
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### `tobj_tess_polygon_core_f` for `n = 3`

The single-precision core shares its n=3 branch (`n3ThenGen`) and the run2d
call with `_d`. Only the prepass loop, the fid-52 projection and the n=4 branch
differ, so the n=3 tail is `core_tail_n3_with … n4ThenF`. -/

theorem core_f_n3_path (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn : n = 3) (B : Bool) (g : Nat → Nat × Nat) (kk : Nat) (oblk : Block)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (0 + 1) ≤ oblk.length)
    (hpts_all : PtsLoadF s.mem pb pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hoo0 : oo = 0)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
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

      ∃ s53, ExS Gen.prog s16 call52Gen .normal s53 ∧
        s53.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧ s53.ro = false ∧
        (∀ b, b ≠ sb → s53.mem b = s16.mem b) ∧
        ∃ pblk53, s53.mem sb = some pblk53 ∧ pblk53.length = sblk.length ∧
          (pblk53.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ∧
          (∀ i, i < 3 → (pblk53.drop (0 + alignU 32 16 + 16 * i)).take 8 = encodeLE 8 (g i).1) ∧
          (∀ i, i < 3 → (pblk53.drop (0 + alignU 32 16 + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_f.body
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n3Status g = 0)) then 1 else n3Status g))))
      s' := by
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
 ∃ s', ExS Gen.prog s16 (.seq call52Gen (coreTailTopWith n3ThenGen n4ThenF run54Gen))
        (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n3Status g = 0)) then 1 else n3Status g))))
        s' ∧ True := by
    intro s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    have hl2_3 := hl2
    have hl4_3 := hl4
    rw [hn] at hl2_3 hl4_3
    obtain ⟨s53, hcall, hl11, hro53, hfr53, pblk53, hpb53, hlen53, hc0, hl53x, hl53y⟩ :=
      hP s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    have f1 : s53.locals 1 = s16.locals 1 := ExS.frame hcall 1 (by decide)
    have f2 : s53.locals 2 = s16.locals 2 := ExS.frame hcall 2 (by decide)
    have f4 : s53.locals 4 = s16.locals 4 := ExS.frame hcall 4 (by decide)
    have f6 : s53.locals 6 = s16.locals 6 := ExS.frame hcall 6 (by decide)
    have f9 : s53.locals 9 = s16.locals 9 := ExS.frame hcall 9 (by decide)
    obtain ⟨rb1, hrb1, hrb1l⟩ := hrb16
    have hmob : s53.mem ob = some oblk :=
      (hfr53 ob hobsb).trans ((hfr ob hobsb (Ne.symm hrbob)).trans hobb)
    have hm1013 : s53.mem 1013 = some (encodeLE 4 kk) :=
      (hfr53 1013 (Ne.symm hsb1013)).trans ((hfr 1013 (Ne.symm hsb1013) (Ne.symm hrb1013)).trans hkb)
    have hmrb : s53.mem rb = some rb1 := (hfr53 rb (Ne.symm hsbrb)).trans hrb1
    have htake : pblk53.take 8 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) := by
      have h0 := hc0
      rw [List.drop_zero] at h0
      exact h0
    have hsplit : pblk53 = encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ++ pblk53.drop 8 := by
      have h8 := (List.take_append_drop 8 pblk53).symm
      rw [htake] at h8
      exact h8
    have hsb53 : s53.mem sb = some (encodeLE 8 (ptrPack (.ptr sb (0 + alignU 32 16))) ++ pblk53.drop 8) := by
      rw [hpb53, ← hsplit]
    have hsblk3 : scratchRef 3 ≤ sblk.length := by rw [← hn]; exact hsblk
    have hsc3 : scratchRef 3 = 128 := by decide
    have a32 : alignU 32 16 = 32 := by decide
    have hlenp : 0 + alignU 32 16 + 16 * 3 ≤ pblk53.length := by
      rw [hlen53, a32]; omega
    have hl2' : s53.locals 2 = some (.int ⟨32, false⟩ 3) := f2.trans hl2_3
    have hl4' : s53.locals 4 = some (.int ⟨32, false⟩ (3 - 2)) := f4.trans hl4_3
    obtain ⟨sT, hTx⟩ := core_tail_n3_with s53 ob sb sb (0 + alignU 32 16) rb oo kk (pblk53.drop 8) oblk
      pblk53 rb1 gp g B n4ThenF (f1.trans hl1) hl2' hl4' (f6.trans hl6) (f9.trans hl9) hl11
      hsb53 hpb53 hsb (by rw [a32]; omega) (Ne.symm hobsb) hsb1013 (Ne.symm hobsb) hsb1013
      hlenp hl53x hl53y hbits hx hy hmob hlenob hmrb hrb1l hm1013 hne1013 hrb1013 hrbob hoo0
      (by omega) hro53
    exact ⟨sT, ExS.seq (p := Gen.prog) hcall hTx, trivial⟩
  obtain ⟨sP, hPex, -⟩ := core_f_prefix_to_bind (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob)
    (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk)
    (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts)
    (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb)
    (hpbl := hpbl) (hloadF := hpts_all) (hfin := hfin) (hout := hout) (hob := hob)
    (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb)
    (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs)
    (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro)
    (T := .seq call52Gen (coreTailTopWith n3ThenGen n4ThenF run54Gen))
    (o := .ret (some (.int ⟨32, false⟩ (if (!B && decide (n3Status g = 0)) then 1 else n3Status g))))
    (Q := fun _ => True) hT
  exact ⟨sP, by rw [← core_f_body_literal_eq]; exact hPex⟩


theorem core_f_n3_path_full (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
    (l0 : s.locals 0 = some (.ptr db 0)) (l1 : s.locals 1 = some (.ptr rb 0))
    (hdb : s.mem db = some dblk) (hdl : 64 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hpbb : pb < 4294967295)
    (hnb : (dblk.drop 8).take 4 = encodeLE 4 n) (hn3 : 3 ≤ n) (hnlt : n < 4294967296)
    (hn3big : 3 * n < 4294967296)
    (hpb : s.mem pb = some pblk) (hpbl : 4 * (3 * n) ≤ pblk.length)
    (hfin : ∀ i, i < 3 * n → isFiniteBits (gp i) = true)
    (hout : (dblk.drop 32).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hob : ob < 4294967295) (hoo : oo < 4294967296)
    (hcap : (dblk.drop 40).take 4 = encodeLE 4 c) (hclt : c < 4294967296)
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn : n = 3) (B : Bool) (g : Nat → Nat × Nat) (kk : Nat) (oblk : Block)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (0 + 1) ≤ oblk.length)
    (hpts_all : PtsLoadF s.mem pb pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hoo0 : oo = 0)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
        (gb : Nat) (gblk : Block) (gn : Nat → Nat) (f n1 n2 n3 len2 thresh : Nat)
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hgbb : gb < 4294967295) (hflt : f < 4294967296)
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
    (hg : g = projPt gp n1 n2 n3 n B)
:
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_f.body
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n3Status g = 0)) then 1 else n3Status g))))
      s' := by
  subst hg
  have a32 : alignU 32 16 = 32 := by decide
  have hsc : scratchRef 3 = 128 := by decide
  refine core_f_n3_path s db rb pb ob oo sb cs n c dblk rblk pblk sblk gp l0 l1 hdb hdl hpts hpbb hnb hn3 hnlt hn3big hpb hpbl hfin hout hob hoo hcap hclt hcbig hsptr hsb hscap hcsb hcs hsbrb hsblk hs hrb hrl hne hpbrb hro hn B (projPt gp n1 n2 n3 n B) kk oblk hobb hlenob hpts_all hkb hne1013 hdb1013 hpb1013 hsb1013 hrb1013 hrbob hobsb hdbsb hpbsb hoo0 hbits hx hy (fun s16 hro16 hblk hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16 => ?_)
  obtain ⟨blk', hmb', hlenb, hc0, hc8, hc16, hc24⟩ := hblk
  have hcell0 : (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)) := by
    have h := hc0
    rw [a32] at h
    simpa using h
  have hblen : 32 + 16 * n + 16 ≤ blk'.length := by
    rw [hlenb]
    have h := hsblk
    rw [hn, hsc] at h
    omega
  obtain ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53, hc53, hcells, hprojBlock⟩ :=
    proj_call_scratch_f s s16 db rb pb gb sb dblk pblk gblk blk' gp gn n f n1 n2 n3 len2 thresh B
      hdb (by omega) hpts hnorm hflags hpbb hgbb hsb hflt hn1 hn2 hn3' hlen2 hthr hB
      (by omega) (by omega) (by omega) (by omega) (by omega) hblen hpb hpts_all hmg hglen hgload
      (fun t ht => by omega) hdbsb hne hpbsb hpbrb hgbsb hgbrb hfinAll hnL hnT hsp0 hsp1 hsp2
      hro16 hmb' hcell0 hl0 hl2 hl9 hfr
  refine ⟨s53, hex, l11, hro53, hfr53, blk53, hm53, hl53.trans hlenb, ?_, ?_, ?_⟩
  · rw [a32]; simpa using hc53
  · intro i hi
    rw [a32]; simpa using (hcells i (by omega)).1
  · intro i hi
    rw [a32]; simpa using (hcells i (by omega)).2

end Obj.C.Proofs
