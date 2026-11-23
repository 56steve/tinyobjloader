import Obj.C.Proofs.ObjTessCoreMain
import Obj.C.Proofs.ObjTessCoreTail
import Obj.C.Proofs.ObjTessCoreBodyCheck
namespace Obj.C.Proofs
open Obj.C Obj

set_option maxRecDepth 20000 in
theorem core_d_n4_path (s : State) (db rb pb ob oo sb cs n c : Nat) (dblk rblk pblk sblk : Block)
    (gp : Nat → Nat)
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
    (hcbig : (n - 2) * 3 ≤ c) (hsptr : (dblk.drop 48).take 8 = encodeLE 8 (ptrPack (.ptr sb 0))) (hsb : sb < 4294967295)
    (hscap : (dblk.drop 56).take 8 = encodeLE 8 cs) (hcsb : cs < 18446744073709551616)
    (hcs : scratchRef n ≤ cs) (hsbrb : sb ≠ rb) (hsblk : scratchRef n ≤ sblk.length)
    (hs : s.mem sb = some sblk)
    (hrb : s.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hne : db ≠ rb) (hpbrb : pb ≠ rb) (hro : s.ro = false)
    (hn : n = 4) (B : Bool) (g : Nat → Nat × Nat) (kk : Nat) (oblk : Block)
    (hobb : s.mem ob = some oblk) (hlenob : 12 * (0 + 2) ≤ oblk.length)
    (hpts_all : PtsLoad s.mem pb 8 pblk gp)
    (hkb : s.mem 1013 = some (encodeLE 4 kk))
    (hne1013 : ob ≠ 1013) (hdb1013 : db ≠ 1013) (hpb1013 : pb ≠ 1013) (hsb1013 : sb ≠ 1013)
    (hrb1013 : rb ≠ 1013) (hrbob : rb ≠ ob) (hobsb : ob ≠ sb) (hdbsb : db ≠ sb) (hpbsb : pb ≠ sb)
    (hoo0 : oo = 0)
    (hbits : ∀ i, (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, f64IsNaN (dabsBits (g i).2) = false)
    (hn012 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 1).1 (g 1).2 (g 2).1 (g 2).2)) = false)
    (hn023 : f64IsNaN (dabsBits (orient2dGen (g 0).1 (g 0).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn123 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 2).1 (g 2).2 (g 3).1 (g 3).2)) = false)
    (hn130 : f64IsNaN (dabsBits (orient2dGen (g 1).1 (g 1).2 (g 3).1 (g 3).2 (g 0).1 (g 0).2)) = false)
    (hneps : f64IsNaN (n4Eps g) = false)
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
          (∀ i, i < 4 → (pblk53.drop (0 + alignU 32 16 + 16 * i)).take 8 = encodeLE 8 (g i).1) ∧
          (∀ i, i < 4 → (pblk53.drop (0 + alignU 32 16 + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)) :
    ∃ s', ExS Gen.prog s Gen.tobj_tess_polygon_core_d.body
      (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
      s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
  have a32 : alignU 32 16 = 32 := by decide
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
        (.ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
        s' ∧ (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts) := by
    intro s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    have hl2_4 := hl2
    have hl4_4 := hl4
    rw [hn] at hl2_4 hl4_4
    obtain ⟨s53, hcall, hl11, hro53, hfr53, pblk53, hpb53, hlen53, hc0, hl53x, hl53y⟩ :=
      hP s16 hro16 hc hl0 hl1 hl2 hl4 hl6 hl9 hfr hrb16
    have f0 : s53.locals 0 = s16.locals 0 := ExS.frame hcall 0 (by decide)
    have f1 : s53.locals 1 = s16.locals 1 := ExS.frame hcall 1 (by decide)
    have f2 : s53.locals 2 = s16.locals 2 := ExS.frame hcall 2 (by decide)
    have f4 : s53.locals 4 = s16.locals 4 := ExS.frame hcall 4 (by decide)
    have f6 : s53.locals 6 = s16.locals 6 := ExS.frame hcall 6 (by decide)
    have f9 : s53.locals 9 = s16.locals 9 := ExS.frame hcall 9 (by decide)
    obtain ⟨rb1, hrb1, hrb1l⟩ := hrb16
    have hmdb : s53.mem db = some dblk :=
      (hfr53 db hdbsb).trans ((hfr db hdbsb hne).trans hdb)
    have hmpb53 : s53.mem pb = some pblk :=
      (hfr53 pb hpbsb).trans ((hfr pb hpbsb hpbrb).trans hpb)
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
    have hload53 : PtsLoad s53.mem pb 8 pblk gp := fun t ht =>
      (load_congr s53.mem s.mem pb (by rw [hmpb53, hpb]) .f64 (t * 8)).trans (hpts_all t ht)
    have hsblk4 : scratchRef 4 ≤ sblk.length := by rw [← hn]; exact hsblk
    have hsc4 : scratchRef 4 = 144 := by decide
    have hlenp : 0 + alignU 32 16 + 16 * 4 ≤ pblk53.length := by
      rw [hlen53, a32]; omega
    have hl2' : s53.locals 2 = some (.int ⟨32, false⟩ 4) := f2.trans hl2_4
    have hl4' : s53.locals 4 = some (.int ⟨32, false⟩ (4 - 2)) := f4.trans hl4_4
    obtain ⟨sT, hTx, hTfr, hTc⟩ := core_d_tail_n4 s53 n3ThenGen run54Gen ob sb sb (0 + alignU 32 16) db pb rb oo
      (4 - 2) kk (pblk53.drop 8) oblk pblk53 dblk pblk rb1 gp g B
      (f0.trans hl0) (f1.trans hl1) hl2' hl4' (f6.trans hl6) (f9.trans hl9) hl11
      hsb53 hpb53 hsb (by rw [a32]; omega) hlenp hl53x hl53y hbits hx hy hn012 hn023 hn123 hn130
      hneps hmdb (by omega) hpts hpbb hmpb53 (by omega) hload53 hmob hlenob hmrb hrb1l hm1013
      hne1013 hdb1013 hpb1013 hsb1013 hsb1013 hrb1013 hrbob hoo0 (by omega) hro53
    exact ⟨sT, ExS.seq (p := Gen.prog) hcall hTx, fun b b1 b2 b3 b4 => by
      rw [hTfr b b1 b2 b3, hfr53 b b4, hfr b b4 b3], hTc⟩
  obtain ⟨sP, hPex, hPfr⟩ := core_d_prefix_to_bind (s := s) (db := db) (rb := rb) (pb := pb) (ob := ob)
    (oo := oo) (sb := sb) (cs := cs) (n := n) (c := c) (dblk := dblk) (rblk := rblk) (pblk := pblk)
    (sblk := sblk) (gp := gp) (l0 := l0) (l1 := l1) (hdb := hdb) (hdl := hdl) (hpts := hpts)
    (hpbb := hpbb) (hnb := hnb) (hn3 := hn3) (hnlt := hnlt) (hn3big := hn3big) (hpb := hpb)
    (hpbl := hpbl) (hcell := hcell) (hgb := hgb) (hfin := hfin) (hout := hout) (hob := hob)
    (hoo := hoo) (hcap := hcap) (hclt := hclt) (hcbig := hcbig) (hsptr := hsptr) (hsb := hsb)
    (hscap := hscap) (hcsb := hcsb) (hcs := hcs) (hsbrb := hsbrb) (hsblk := hsblk) (hs := hs)
    (hrb := hrb) (hrl := hrl) (hne := hne) (hpbrb := hpbrb) (hro := hro)
    (T := .seq call53Gen (coreTailTop n3ThenGen run54Gen))
    (o := .ret (some (.int ⟨32, false⟩ (if (!B && decide (n4Status g = 0)) then 1 else n4Status g))))
    (Q := fun s' => (∀ b, b ≠ 1013 → b ≠ ob → b ≠ rb → b ≠ sb → s'.mem b = s.mem b) ∧ (∃ ts out, s'.mem ob = some out ∧ OutCells out 0 ts ∧ TessValid 4 ts)) hT
  exact ⟨sP, by rw [← core_d_body_literal_eq]; exact hPex, hPfr⟩

end Obj.C.Proofs

