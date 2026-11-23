import Obj.C.Proofs.ObjProjCells
import Obj.C.Proofs.ObjTessCoreTail
import Obj.C.Proofs.ObjTessAlign
import Obj.C.Proofs.ObjTessCoreBodyCheck
namespace Obj.C.Proofs
open Obj.C Obj

/-- **The projection call on the shared scratch block** (`w = sb`, p2d at `sb + 32`).
    Discharges the `hP` hypothesis of the end-to-end `n`-point theorems: `call53Gen` runs, returns
    `B`, leaves every other block untouched, and block `sb` then holds the projected points. -/
theorem proj_call_scratch
    (s s16 : State) (db rb pb gb sb : Nat) (dblk pblk gblk blk' : Block) (gp gn : Nat → Nat)
    (n f n1 n2 n3 len2 thresh : Nat) (B : Bool)
    (hdb : s.mem db = some dblk) (hdl : 28 ≤ dblk.length)
    (hpts : (dblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb 0)))
    (hnorm : (dblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr gb 0)))
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 f)
    (hpbb : pb < 4294967295) (hgbb : gb < 4294967295) (hsb : sb < 4294967295)
    (hflt : f < 4294967296)
    (hn1 : n1 = if (f &&& 4) != 0 then gn 0 else (newellFold gp n (0, 0, 0) n).1)
    (hn2 : n2 = if (f &&& 4) != 0 then gn 1 else (newellFold gp n (0, 0, 0) n).2.1)
    (hn3 : n3 = if (f &&& 4) != 0 then gn 2 else (newellFold gp n (0, 0, 0) n).2.2)
    (hlen2 : len2 = F64.addBits (F64.addBits (F64.mulBits n1 n1) (F64.mulBits n2 n2))
      (F64.mulBits n3 n3))
    (hthr : thresh = F64.mulBits (F64.mulBits
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))
        (F64.mulBits (coordMaxFold gp 0 (3 * n)) (coordMaxFold gp 0 (3 * n)))) relNBits)
    (hB : B = (isFiniteBits len2 && decide (f64Key len2 > f64Key thresh) &&
      decide (f64Key len2 > f64Key 0)))
    (hn : n ≠ 0) (hn3b : 3 * n < 4294967296) (hn32 : 3 * n + 2 < 4294967296)
    (hn2b : 2 * n + 1 < 4294967296)
    (hpbl : 24 * n ≤ pblk.length) (hblen : 32 + 16 * n + 16 ≤ blk'.length)
    (hpb : s.mem pb = some pblk) (hpts_all : PtsLoad s.mem pb 8 pblk gp)
    (hmg : s.mem gb = some gblk) (hglen : 24 ≤ gblk.length)
    (hgload : ∀ t, t < 3 → load s.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)))
    (hbnd : ∀ t, t ≤ 3 * n → t * 8 ≤ pblk.length)
    (hdbsb : db ≠ sb) (hdbrb : db ≠ rb) (hpbsb : pb ≠ sb) (hpbrb : pb ≠ rb)
    (hgbsb : gb ≠ sb) (hgbrb : gb ≠ rb)
    (hfin : ∀ i, f64IsNaN (gp i) = false)
    (hnL : f64IsNaN len2 = false) (hnT : f64IsNaN thresh = false)
    (hsp0 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).1) = false)
    (hsp1 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.1
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.1) = false)
    (hsp2 : f64IsNaN (F64.subBits (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.2
      (bboxFold gp (gp 0, gp 0, gp 1, gp 1, gp 2, gp 2) n).2.2.2.2.1) = false)
    (hro : s16.ro = false) (hmb' : s16.mem sb = some blk')
    (hcell0 : (blk'.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)))
    (l0 : s16.locals 0 = some (.ptr db 0)) (l2 : s16.locals 2 = some (.int ⟨32, false⟩ n))
    (l9 : s16.locals 9 = some (.ptr sb 0))
    (hfr : ∀ b, b ≠ sb → b ≠ rb → s16.mem b = s.mem b) :
    ∃ s53, ExS Gen.prog s16 call53Gen .normal s53 ∧
      s53.locals 11 = some (.int ⟨32, true⟩ (if B then 1 else 0)) ∧ s53.ro = false ∧
      (∀ b, b ≠ sb → s53.mem b = s16.mem b) ∧
      ∃ blk53, s53.mem sb = some blk53 ∧ blk53.length = blk'.length ∧
        (blk53.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)) ∧
        (∀ i, i < n → (blk53.drop (32 + 16 * i)).take 8 = encodeLE 8 (projPt gp n1 n2 n3 n B i).1 ∧
          (blk53.drop (32 + 16 * i + 8)).take 8 = encodeLE 8 (projPt gp n1 n2 n3 n B i).2) ∧
        blk53 = projBlock blk' 32 gp n1 n2 n3 n B := by
  have hmd : s16.mem db = some dblk := (hfr db hdbsb hdbrb).trans hdb
  have hmp : s16.mem pb = some pblk := (hfr pb hpbsb hpbrb).trans hpb
  have hmgg : s16.mem gb = some gblk := (hfr gb hgbsb hgbrb).trans hmg
  have hload16 : PtsLoad s16.mem pb 8 pblk gp := PtsLoad_same_block s.mem s16.mem pb pblk gp 8 hpb hmp hpts_all
  have hgload16 : ∀ t, t < 3 → load s16.mem .f64 (.ptr gb (t * 8)) = .ok (.f64 (gn t)) := by
    intro t ht
    rw [load_congr s16.mem s.mem gb (by rw [hmgg, hmg]) .f64 (t * 8)]
    exact hgload t ht
  have hWC : WCell s16.mem sb sb 32 := ⟨blk'.drop 8, by
    rw [hmb']
    congr 1
    have := List.take_append_drop 8 blk'
    simp only [List.drop_zero] at hcell0
    rw [← hcell0]; exact this.symm⟩
  obtain ⟨s', hex, l11, mpb, mgb, hW, hmsb, hfrm, hro'⟩ :=
    proj_call_d_exs gp gn s16 db pb gb sb sb 32 dblk pblk gblk blk' n f n1 n2 n3 len2 thresh B
      l0 l2 l9 hmd hdl hpts hnorm hflags hpbb hgbb hsb (by decide) hflt hn1 hn2 hn3 hlen2 hthr hB
      hn hn3b hn32 hn2b (by omega) (by omega) hmp hload16 hmgg hglen hgload16 hWC hmb' hbnd
      (fun i hi => hbnd i hi) hpbsb (Or.inr ⟨rfl, by decide⟩) hgbsb hsb (by decide) hfin
      (fun i => dabsBits_finite _ (hfin i)) hnL hnT hsp0 hsp1 hsp2 hro
  have hex' : ExS Gen.prog s16 call53Gen .normal s' := by
    unfold call53Gen
    exact hex
  refine ⟨s', hex', l11, hro', hfrm, projBlock blk' 32 gp n1 n2 n3 n B, hmsb, ?_, ?_, ?_, rfl⟩
  · exact projBlock_length blk' 32 gp n1 n2 n3 n B hblen
  · obtain ⟨t, ht⟩ := hW
    rw [hmsb] at ht
    have h : projBlock blk' 32 gp n1 n2 n3 n B = encodeLE 8 (ptrPack (.ptr sb 32)) ++ t :=
      Option.some.inj ht
    rw [h, List.drop_zero, List.take_left' (by simp)]
  · intro i hi
    exact projBlock_cell blk' 32 gp n1 n2 n3 n B hblen i hi

end Obj.C.Proofs
