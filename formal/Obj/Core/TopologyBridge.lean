import Obj.Core.LineBridge
import Obj.Core.LineCR
import Obj.Core.Parse
import Obj.ParseStream
import Obj.Core.FullSceneTopology
import Mathlib.Tactic.SplitIfs

/-!
# Ordered topology bridge

The flat loader exposes the complete ordered record stream.  `FullScene.stream`
retains that order, and `RecTopo` interprets the topology-relevant records in
exactly the same way as `Obj.fbParseTokens`.  The remaining theorems in this
module align the C line loop with this interpreter.
-/
namespace Obj
open Obj.Core

theorem fsStep_stream (fs : FullScene) (r : Rec) :
    (fsStep fs r).stream = fs.stream ++ [r] := by
  simp [fsStep]

theorem fold_fsStep_stream (rs : List Rec) :
    (rs.foldl fsStep FullScene.empty).stream = rs := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
      simp [List.foldl_append, fsStep_stream, ih]

theorem decodeFullScene_stream (rs : List Rec) :
    (decodeFullScene rs).stream = rs := by
  simp [decodeFullScene, fold_fsStep_stream]

/-- Topology interpreter state.  `pending` is nonempty only between the `fc`
    records of one face and its terminating `f` record. -/
structure RecTopo where
  fb : FB
  pending : List Idx

def RecTopo.init (mats : List RawBytes) (triangulate : Bool) : RecTopo :=
  ⟨FB.init mats triangulate, []⟩

def nameOfBytes (bs : RawBytes) : RawBytes :=
  List.intercalate [32] (tokens bs)

@[simp] theorem foldl_fbAddFace_nv (l : List (List Idx)) (fb : FB) :
    (l.foldl fbAddFace fb).nv = fb.nv := by
  induction l generalizing fb with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, fbAddFace, ih]

@[simp] theorem foldl_fbAddFace_nt (l : List (List Idx)) (fb : FB) :
    (l.foldl fbAddFace fb).nt = fb.nt := by
  induction l generalizing fb with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, fbAddFace, ih]

@[simp] theorem foldl_fbAddFace_nn (l : List (List Idx)) (fb : FB) :
    (l.foldl fbAddFace fb).nn = fb.nn := by
  induction l generalizing fb with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, fbAddFace, ih]

@[simp] theorem foldl_fbAddFace_curSg (l : List (List Idx)) (fb : FB) :
    (l.foldl fbAddFace fb).curSg = fb.curSg := by
  induction l generalizing fb with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, fbAddFace, ih]

@[simp] theorem fbEmitFace_nv (tess : List Idx → List Tri) (fb : FB) (cs : List Idx) :
    (fbEmitFace tess fb cs).nv = fb.nv := by
  unfold fbEmitFace
  split <;> simp [fbAddFace]

@[simp] theorem fbEmitFace_nt (tess : List Idx → List Tri) (fb : FB) (cs : List Idx) :
    (fbEmitFace tess fb cs).nt = fb.nt := by
  unfold fbEmitFace
  split <;> simp [fbAddFace]

@[simp] theorem fbEmitFace_nn (tess : List Idx → List Tri) (fb : FB) (cs : List Idx) :
    (fbEmitFace tess fb cs).nn = fb.nn := by
  unfold fbEmitFace
  split <;> simp [fbAddFace]

@[simp] theorem fbEmitFace_curSg (tess : List Idx → List Tri) (fb : FB) (cs : List Idx) :
    (fbEmitFace tess fb cs).curSg = fb.curSg := by
  unfold fbEmitFace
  split <;> simp [fbAddFace]

/-- Interpret one ordered core record.  Payload records for lines, points,
    weights, diagnostics and material libraries do not affect `Shape`
    topology. -/
def recTopoStep (blk : Obj.C.Block) (tess : List Idx → List Tri)
    (a : RecTopo) (r : Rec) : RecTopo :=
  let k := r.kind % 4294967296
  match k with
  | 1 => { a with fb := { a.fb with nv := a.fb.nv + 1 } }
  | 2 => { a with fb := { a.fb with nt := a.fb.nt + 1 } }
  | 3 => { a with fb := { a.fb with nn := a.fb.nn + 1 } }
  | 4 => { a with pending := a.pending ++
      [cornerToIdx (r.i0 % 4294967296, r.i1 % 4294967296, r.i2 % 4294967296)] }
  | 5 =>
      let cs := a.pending
      let fb' := if cs.length < 3 then a.fb
        else fbEmitFace tess { a.fb with curSg := r.u1 % 4294967296 } cs
      { a with fb := fb', pending := [] }
  | 9 =>
      let nm := nameOfBytes (Obj.Core.bytesOf blk r.u0 (r.u0 + r.u1))
      { a with fb := { (fbFinalize a.fb) with name := nm }, pending := [] }
  | 10 =>
      if r.code % 4294967296 = 2 then
        let nm := nameOfBytes (Obj.Core.bytesOf blk r.u0 (r.u0 + r.u1))
        { a with fb := { a.fb with curMat :=
            ((a.fb.mats.findIdx? (· = nm)).map Int.ofNat).getD (-1) } }
      else a
  | _ => a

def recTopoRun (blk : Obj.C.Block) (tess : List Idx → List Tri)
    (rs : List Rec) (a : RecTopo) : RecTopo :=
  rs.foldl (recTopoStep blk tess) a

def RecTopo.shapes (a : RecTopo) : List Shape :=
  (fbFinalize a.fb).shapes

/-- Ordered topology projection of a decoded full scene. -/
def FullScene.toShapes (blk : Obj.C.Block) (tess : List Idx → List Tri)
    (mats : List RawBytes) (triangulate : Bool) (fs : FullScene) : List Shape :=
  (recTopoRun blk tess fs.stream (RecTopo.init mats triangulate)).shapes

theorem recTopoRun_append (blk : Obj.C.Block) (tess : List Idx → List Tri)
    (rs ss : List Rec) (a : RecTopo) :
    recTopoRun blk tess (rs ++ ss) a =
      recTopoRun blk tess ss (recTopoRun blk tess rs a) := by
  simp [recTopoRun, List.foldl_append]

/-- Simulation relation.  The interpreter need not remember the current
    smoothing group between faces: every `f` record carries it explicitly. -/
def RecTopoRel (σ : Obj.Core.CSt) (a : RecTopo) (fb : FB) : Prop :=
  a.pending = [] ∧
  a.fb.nv = fb.nv ∧ a.fb.nt = fb.nt ∧ a.fb.nn = fb.nn ∧
  a.fb.shapes = fb.shapes ∧ a.fb.idxR = fb.idxR ∧ a.fb.fvR = fb.fvR ∧
  a.fb.midR = fb.midR ∧ a.fb.sgR = fb.sgR ∧ a.fb.name = fb.name ∧
  a.fb.curMat = fb.curMat ∧ a.fb.mats = fb.mats ∧ a.fb.tri = fb.tri ∧
  σ.nv = fb.nv ∧ σ.nvt = fb.nt ∧ σ.nvn = fb.nn ∧ σ.sg = fb.curSg

end Obj

namespace Obj.Core
open Obj Obj.C

/-- Pure dispatch code, in the same order as `kwCodeM`. -/
def tokCode (k : RawBytes) : Nat :=
  if k = kw "v" then 1 else if k = kw "vn" then 2 else if k = kw "vt" then 3
  else if k = kw "f" then 4 else if k = kw "l" then 5 else if k = kw "p" then 6
  else if k = kw "vw" then 7 else if k = kw "g" || k = kw "o" then 8
  else if k = kw "s" then 9 else if k = kw "usemtl" then 10
  else if k = kw "mtllib" then 11 else 0

theorem lit_l : (List.range 1).map (fun i => bAt Obj.C.Gen.literals (31 + i)) = kw "l" := by decide
theorem lit_p : (List.range 1).map (fun i => bAt Obj.C.Gen.literals (33 + i)) = kw "p" := by decide
theorem lit_vw : (List.range 2).map (fun i => bAt Obj.C.Gen.literals (35 + i)) = kw "vw" := by decide

theorem kwM_l_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 31 1 = true ↔ bytesOf blk p e = kw "l" :=
  kwM_lit_bytes_iff blk p e 31 1 (kw "l") hp lit_l (by decide)

theorem kwM_p_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 33 1 = true ↔ bytesOf blk p e = kw "p" :=
  kwM_lit_bytes_iff blk p e 33 1 (kw "p") hp lit_p (by decide)

theorem kwM_vw_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 35 2 = true ↔ bytesOf blk p e = kw "vw" :=
  kwM_lit_bytes_iff blk p e 35 2 (kw "vw") hp lit_vw (by decide)

theorem bool_eq_decide_of_iff {b : Bool} {p : Prop} [Decidable p]
    (h : b = true ↔ p) : b = decide p := by
  cases b <;> by_cases hp : p <;> simp_all

theorem kwCodeM_eq_tokCode (blk : Block) (q te : Nat) (hq : q ≤ te) :
    kwCodeM blk q te = tokCode (bytesOf blk q te) := by
  have hv := bool_eq_decide_of_iff (kwM_v_iff blk q te hq)
  have hvn := bool_eq_decide_of_iff (kwM_vn_iff blk q te hq)
  have hvt := bool_eq_decide_of_iff (kwM_vt_iff blk q te hq)
  have hf := bool_eq_decide_of_iff (kwM_f_iff blk q te hq)
  have hl := bool_eq_decide_of_iff (kwM_l_iff blk q te hq)
  have hp := bool_eq_decide_of_iff (kwM_p_iff blk q te hq)
  have hvw := bool_eq_decide_of_iff (kwM_vw_iff blk q te hq)
  have hg := bool_eq_decide_of_iff (kwM_g_iff blk q te hq)
  have ho := bool_eq_decide_of_iff (kwM_o_iff blk q te hq)
  have hs := bool_eq_decide_of_iff (kwM_s_iff blk q te hq)
  have hum := bool_eq_decide_of_iff (kwM_usemtl_iff blk q te hq)
  have hml := bool_eq_decide_of_iff (kwM_mtllib_iff blk q te hq)
  unfold kwCodeM tokCode
  simp only [hv, hvn, hvt, hf, hl, hp, hvw, hg, ho, hs, hum, hml]
  simp [Bool.or_eq_true, decide_eq_true_eq]

theorem tokens_line_first (blk : Block) (p e : Nat) (hp : p ≤ e)
    (hnotend : e ≤ skipM blk p e → False) :
    tokens (bytesOf blk p e) =
      bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) ::
      tokens (bytesOf blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) := by
  have hq := skipM_le blk p e hp
  have hplt : skipM blk p e < e := Nat.lt_of_not_ge hnotend
  have hns := skipM_ns blk p e hplt
  rw [tokens_dropWhile_space, bytesOf_dropWhile blk p e hp]
  rw [tokens_bytesOf_first blk _ e hplt hns]
  congr 1
  rw [tokens_dropWhile_space, bytesOf_dropWhile blk _ e (tokendM_le blk _ e hq)]

theorem tokens_line_nil (blk : Block) (p e : Nat) (hp : p ≤ e)
    (hend : e ≤ skipM blk p e) : tokens (bytesOf blk p e) = [] := by
  have hle := skipM_le blk p e hp
  have hq : skipM blk p e = e := by omega
  rw [tokens_dropWhile_space, bytesOf_dropWhile blk p e hp, hq]
  simp [bytesOf, tokens, splitBy]

/-- Every C token span is nonempty, in bounds, starts at a token, and has no
    interior blanks. -/
theorem toks_span_ok (blk : Block) (q e : Nat) (hq : q ≤ e) (he : e ≤ blk.length) :
    ∀ t ∈ toks blk q e,
      t.1 < t.2 ∧ t.2 ≤ e ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
      (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false) ∧ q ≤ t.1 := by
  induction hlen : e - q using Nat.strongRecOn generalizing q with
  | _ d ih =>
      by_cases h : q < e ∧ isSp (bAt blk q) = false
      · rw [toks_cons blk q e h.1 h.2]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · have hgt := tokendM_gt blk q e h.1 h.2
          have hle := tokendM_le blk q e hq
          refine ⟨hgt, hle, by omega, ⟨by omega, fun _ => h.2⟩, ?_, le_rfl⟩
          intro k hk1 hk2
          have hall := upTo_all (fun x => !isSp (bAt blk x)) q e k
            (by omega) (by simpa [tokendM] using hk2)
          simpa using hall
        · have hqle := tokendM_le blk q e hq
          have hgt := tokendM_gt blk q e h.1 h.2
          have hge := skipM_ge blk (tokendM blk q e) e
          have hrec := ih (e - skipM blk (tokendM blk q e) e) (by omega)
            (skipM blk (tokendM blk q e) e) (skipM_le blk _ e hqle) rfl t ht
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1,
            hrec.2.2.2.2.1, Nat.le_trans (Nat.le_trans (tokendM_ge blk q e) hge) hrec.2.2.2.2.2⟩
      · rw [toks, dif_neg h]
        simp

end Obj.Core

namespace Obj.Core
open Obj Obj.C

theorem scanIdx_lt_of (tok : RawBytes) (pos n : Nat) (hn : n < 2147483648) :
    (scanIdx tok pos n).1 < 2147483648 := by
  unfold scanIdx
  cases hs : scanInt tok pos with
  | mk g rest =>
      rcases rest with ⟨v, c⟩
      cases g with
      | false => simp [hs]
      | true =>
          have hr := scanInt_success_value_range tok pos hs
          simp only [hs, ↓reduceIte]
          exact storedIndex_lt_of v n (by omega) hn

theorem parseCornerN_lt (tok : RawBytes) (nv nvt nvn : Nat)
    (hnv : nv < 2147483648) (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648) :
    let i := (parseCornerN tok nv nvt nvn).1
    i.v < 2147483648 ∧ i.t < 2147483648 ∧ i.n < 2147483648 := by
  dsimp only
  unfold parseCornerN
  cases hs : scanInt tok 0 with
  | mk g rest =>
      rcases rest with ⟨vi, c⟩
      cases g with
      | false => simp [hs, Idx.none]
      | true =>
          have hr := scanInt_success_value_range tok 0 hs
          simp only [hs, ↓reduceIte]
          by_cases hslash : tok[c]? == some 47
          · simp only [hslash, ↓reduceIte]
            constructor
            · exact storedIndex_lt_of vi nv (by omega) hnv
            · constructor
              · by_cases ht : (decide (c + 1 < tok.length) && tok[c + 1]? != some 47) = true
                · simp only [ht, ↓reduceIte]
                  exact scanIdx_lt_of tok (c + 1) nvt hnvt
                · simp only [ht, Bool.false_eq_true, ↓reduceIte]
                  decide
              · by_cases hn : tok[(if (decide (c + 1 < tok.length) && tok[c + 1]? != some 47)
                    then scanIdx tok (c + 1) nvt else (-1, c + 1)).2]? == some 47
                · simp only [hn, ↓reduceIte]
                  exact scanIdx_lt_of tok
                    ((if (decide (c + 1 < tok.length) && tok[c + 1]? != some 47)
                      then scanIdx tok (c + 1) nvt else (-1, c + 1)).2 + 1) nvn hnvn
                · simp only [hn, Bool.false_eq_true, ↓reduceIte]
                  decide
          · simp only [hslash, Bool.false_eq_true, ↓reduceIte]
            exact ⟨storedIndex_lt_of vi nv (by omega) hnv, by decide, by decide⟩

theorem signed32_eq_signed32' (x : Nat) : signed32 x = signed32' x := rfl

theorem cornerToIdx_i32rep (tok : RawBytes) (nv nvt nvn : Nat)
    (hnv : nv < 2147483648) (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648) :
    let i := (parseCornerN tok nv nvt nvn).1
    cornerToIdx (i32rep i.v, i32rep i.n, i32rep i.t) = i := by
  dsimp only
  have hok := parseCornerN_ok tok nv nvt nvn
  have hlt := parseCornerN_lt tok nv nvt nvn hnv hnvt hnvn
  rcases hok with ⟨hv, ht, hn⟩
  rcases hlt with ⟨hv', ht', hn'⟩
  simp only [cornerToIdx, signed32_eq_signed32']
  rw [signed32_i32rep _ (by omega) hv', signed32_i32rep _ (by omega) hn',
    signed32_i32rep _ (by omega) ht']

theorem cornerToIdx_pcFields (blk : Block) (q te nv nvt nvn : Nat)
    (hq : q < te) (hte : te ≤ blk.length) (hat : AtTok blk q te)
    (hnv : nv < 2147483648) (hnvt : nvt < 2147483648) (hnvn : nvn < 2147483648)
    (hnoblank : ∀ k, q + 1 ≤ k → k < te → isSp (bAt blk k) = false) :
    cornerToIdx (cornerIdx blk q te nv nvt nvn).2 =
      (parseCornerN (bytesOf blk q te) nv nvt nvn).1 := by
  have hf := crM_fields blk q te nv nvt nvn hq hte hat hnv hnvt hnvn hnoblank
  dsimp only [cornerToIdx]
  rw [hf.1, hf.2.1, hf.2.2]
  exact cornerToIdx_i32rep (bytesOf blk q te) nv nvt nvn hnv hnvt hnvn

@[simp] theorem recTopoStep_warn (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (code line : Nat) :
    recTopoStep blk tess a (warnRec code line) = a := by
  simp [recTopoStep, warnRec, recInit]

@[simp] theorem recTopoRun_cons (blk : Block) (tess : List Idx → List Tri)
    (r : Rec) (rs : List Rec) (a : RecTopo) :
    recTopoRun blk tess (r :: rs) a = recTopoRun blk tess rs (recTopoStep blk tess a r) := rfl

@[simp] theorem recTopoRun_nil (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) : recTopoRun blk tess [] a = a := rfl

@[simp] theorem recTopoStep_crRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (vi ni ti : Nat) :
    recTopoStep blk tess a (crRec 4 vi ni ti) =
      { a with pending := a.pending ++
        [cornerToIdx (vi % 4294967296, ni % 4294967296, ti % 4294967296)] } := by
  simp [recTopoStep, crRec, recInit]

@[simp] theorem recTopoStep_crRec6 (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (vi ni ti : Nat) : recTopoStep blk tess a (crRec 6 vi ni ti) = a := by
  simp [recTopoStep, crRec, recInit]

@[simp] theorem recTopoStep_crRec8 (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (vi ni ti : Nat) : recTopoStep blk tess a (crRec 8 vi ni ti) = a := by
  simp [recTopoStep, crRec, recInit]

@[simp] theorem recTopoStep_lRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (n : Nat) : recTopoStep blk tess a (lRec n) = a := by
  simp [recTopoStep, lRec, recInit]

@[simp] theorem recTopoStep_vwRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (ng mag np : Nat) : recTopoStep blk tess a (vwRec ng mag np) = a := by
  simp [recTopoStep, vwRec, recInit]

theorem recTopoRun_warn_cons (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (code line : Nat) (r : Rec) (rs : List Rec) :
    recTopoRun blk tess (warnRec code line :: r :: rs) a =
      recTopoRun blk tess (r :: rs) a := by
  simp only [recTopoRun_cons, recTopoStep_warn]

theorem recTopoRun_cornerRecsOf (blk : Block) (tess : List Idx → List Tri)
    (ts : List (Nat × Nat)) (σ : CSt) (a : RecTopo)
    (hnv : σ.nv < 2147483648) (hnvt : σ.nvt < 2147483648)
    (hnvn : σ.nvn < 2147483648)
    (hcond : ∀ t ∈ ts, t.1 < t.2 ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
      (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false)) :
    let a' := recTopoRun blk tess (cornerRecsOf blk 4 true ts σ) a
    a'.pending = a.pending ++ ts.map (fun t => (parseCornerN (bytesOf blk t.1 t.2) σ.nv σ.nvt σ.nvn).1) ∧
      a'.fb = a.fb := by
  induction ts generalizing σ a with
  | nil => simp [cornerRecsOf, recTopoRun]
  | cons t ts ih =>
      have ht := hcond t (by simp)
      rcases ht with ⟨hlt, hte, hat, hnoblank⟩
      have hst := (crM_nrec blk t.1 t.2 σ 4 true).1
      have hrec := crM_record blk t.1 t.2 σ 4
      dsimp only at hrec
      have hcidx := cornerToIdx_pcFields blk t.1 t.2 σ.nv σ.nvt σ.nvn
        hlt hte hat hnv hnvt hnvn hnoblank
      have hcounts : (crM blk t.1 t.2 σ 4 true).2.1.nv = σ.nv ∧
          (crM blk t.1 t.2 σ 4 true).2.1.nvt = σ.nvt ∧
          (crM blk t.1 t.2 σ 4 true).2.1.nvn = σ.nvn := by
        rw [hst]; simp
      have hrest := ih (crM blk t.1 t.2 σ 4 true).2.1
        { fb := a.fb, pending := a.pending ++
          [(parseCornerN (bytesOf blk t.1 t.2) σ.nv σ.nvt σ.nvn).1] }
        (by rw [hcounts.1]; exact hnv)
        (by rw [hcounts.2.1]; exact hnvt)
        (by rw [hcounts.2.2]; exact hnvn)
        (by
          intro t' ht'
          exact hcond t' (List.mem_cons_of_mem t ht'))
      dsimp only at hrest
      rw [hcounts.1, hcounts.2.1, hcounts.2.2] at hrest
      have hvi := (cornerIdx_lt blk t.1 t.2 σ.nv σ.nvt σ.nvn).1
      have hni := (cornerIdx_lt blk t.1 t.2 σ.nv σ.nvt σ.nvn).2.1
      have hti := (cornerIdx_lt blk t.1 t.2 σ.nv σ.nvt σ.nvn).2.2
      have hcidx' : cornerToIdx ((cornerIdx blk t.1 t.2 σ.nv σ.nvt σ.nvn).2.1 % 4294967296,
          (cornerIdx blk t.1 t.2 σ.nv σ.nvt σ.nvn).2.2.1 % 4294967296,
          (cornerIdx blk t.1 t.2 σ.nv σ.nvt σ.nvn).2.2.2 % 4294967296) =
          (parseCornerN (bytesOf blk t.1 t.2) σ.nv σ.nvt σ.nvn).1 := by
        rw [Nat.mod_eq_of_lt (by simpa using hvi),
          Nat.mod_eq_of_lt (by simpa using hni),
          Nat.mod_eq_of_lt (by simpa using hti)]
        exact hcidx
      rw [cornerRecsOf, hrec.2]
      cases hc : (cornerIdx blk t.1 t.2 σ.nv σ.nvt σ.nvn).1
      · simp only [hc, Bool.false_eq_true, if_false, List.cons_append, List.nil_append]
        rw [recTopoRun_warn_cons, recTopoRun_cons, recTopoStep_crRec, hcidx']
        simpa [List.append_assoc] using hrest
      · simp only [hc, if_true, List.nil_append, List.singleton_append]
        rw [recTopoRun_cons, recTopoStep_crRec, hcidx']
        simpa [List.append_assoc] using hrest

end Obj.Core

namespace Obj

theorem splitF_append_empty (p : Nat → Bool) (c : Nat)
    (pre : List (List Nat)) (hpre : pre ≠ []) (E : List (List Nat))
    (hE : ∀ x ∈ E, x = []) :
    splitF p c (pre ++ E) = splitF p c pre ++ E := by
  by_cases hc : p c = true
  · simp only [splitF, hc, if_true, List.cons_append]
  · have hcf : p c = false := by simpa using hc
    cases pre with
    | nil => exact False.elim (hpre rfl)
    | cons x xs =>
        simp only [splitF, hcf, Bool.false_eq_true, if_false, List.cons_append]

theorem splitF_nonempty (p : Nat → Bool) (c : Nat) (pre : List (List Nat))
    (hpre : pre ≠ []) : splitF p c pre ≠ [] := by
  by_cases hc : p c = true
  · simp [splitF, hc]
  · cases pre with
    | nil => exact False.elim (hpre rfl)
    | cons x xs => simp [splitF, hc]

theorem foldr_splitF_nonempty (p : Nat → Bool) (l : List Nat)
    (pre : List (List Nat)) (hpre : pre ≠ []) : l.foldr (splitF p) pre ≠ [] := by
  induction hlen : l.length using Nat.strongRecOn generalizing l pre with
  | _ n ih =>
      cases l with
      | nil => exact hpre
      | cons c cs =>
          rw [List.foldr_cons]
          apply splitF_nonempty
          apply ih cs.length (by simp only [List.length_cons] at hlen; omega) cs pre hpre rfl

theorem foldr_splitF_append_empty (p : Nat → Bool) (l : List Nat)
    (pre : List (List Nat)) (hpre : pre ≠ []) (E : List (List Nat))
    (hE : ∀ x ∈ E, x = []) :
    l.foldr (splitF p) (pre ++ E) = l.foldr (splitF p) pre ++ E := by
  induction l generalizing pre E with
  | nil => rfl
  | cons c cs ih =>
      rw [List.foldr_cons, List.foldr_cons, ih pre hpre E hE]
      exact splitF_append_empty p c _ (foldr_splitF_nonempty p cs pre hpre) E hE

theorem splitBy_snoc_sep (p : Nat → Bool) (l : List Nat) (c : Nat)
    (hc : p c = true) :
    splitBy p (l ++ [c]) = splitBy p l ++ [[]] := by
  unfold splitBy
  rw [List.foldr_append]
  simp only [List.foldr_cons, List.foldr_nil, splitF, hc, if_true]
  exact foldr_splitF_append_empty p l [[]] (by simp) [[]] (by simp)

theorem splitBy_append_all_sep (p : Nat → Bool) (l s : List Nat)
    (hs : ∀ c ∈ s, p c = true) :
    splitBy p (l ++ s) = splitBy p l ++ List.replicate s.length [] := by
  induction s generalizing l with
  | nil => simp
  | cons c cs ih =>
      have hc : p c = true := hs c (by simp)
      have hcs : ∀ x ∈ cs, p x = true := by
        intro x hx; exact hs x (by simp [hx])
      have happ : l ++ c :: cs = (l ++ [c]) ++ cs := by simp
      rw [happ, ih (l ++ [c]) hcs, splitBy_snoc_sep p l c hc,
        List.length_cons, List.replicate_succ]
      simp [List.append_assoc]

theorem tokens_append_spaces (l s : List Nat)
    (hs : ∀ c ∈ s, scanSpace c = true) : tokens (l ++ s) = tokens l := by
  unfold tokens
  rw [splitBy_append_all_sep scanSpace l s hs]
  simp

end Obj

namespace Obj.Core
open Obj Obj.C

theorem tokens_bytesOf_rtrim (blk : Block) (p e : Nat) (hp : p ≤ e) :
    tokens (bytesOf blk p (rtrimM blk p e)) = tokens (bytesOf blk p e) := by
  let q := rtrimM blk p e
  have hpq : p ≤ q := downTo_ge _ _ _ hp
  have hqe : q ≤ e := downTo_le _ _ _
  have hs : ∀ c ∈ bytesOf blk q e, scanSpace c = true := by
    intro c hc
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hc
    have hklt : k < (bytesOf blk q e).length := by
      by_contra hnot
      have hge : (bytesOf blk q e).length ≤ k := by omega
      rw [List.getElem?_eq_none hge] at hk
      cases hk
    have hqk : q + k < e := by
      have := bytesOf_length blk q e
      omega
    have hb := bytesOf_get blk q e k hqk
    rw [hb] at hk
    have hval : bAt blk (q + k) = c := Option.some.inj hk
    have hlow : rtrimM blk p e ≤ q + k := by
      change rtrimM blk p e ≤ rtrimM blk p e + k
      omega
    have hall := downTo_all (fun x => isSp (bAt blk x)) e p (q + k)
      hlow (by omega)
    rw [← hval]
    simpa [isSp_eq_scanSpace] using hall
  have hsplit := bytesOf_split blk p q e hpq hqe
  change tokens (bytesOf blk p q) = tokens (bytesOf blk p e)
  rw [← hsplit]
  exact (tokens_append_spaces _ _ hs).symm

theorem lit_off : (List.range 3).map (fun i => bAt Obj.C.Gen.literals (17 + i)) = kw "off" := by decide

theorem kwM_off_iff (blk : Obj.C.Block) (p e : Nat) (hp : p ≤ e) :
    kwM blk Obj.C.Gen.literals p e 17 3 = true ↔ bytesOf blk p e = kw "off" :=
  kwM_lit_bytes_iff blk p e 17 3 (kw "off") hp lit_off (by decide)

theorem sSt_eq_parseSg (blk : Block) (p e : Nat) (σ : CSt)
    (hp : p ≤ e) (he : e ≤ blk.length)
    (hnotend : e ≤ skipM blk p e → False)
    (htok : tokens (bytesOf blk p e) = tk :: rest) :
    sSt blk σ p e = { σ with sg := parseSg (tk :: rest) } := by
  let q := skipM blk p e
  let te := tokendM blk q e
  have hq : q ≤ e := skipM_le blk p e hp
  have hqlt : q < e := Nat.lt_of_not_ge hnotend
  have hns := skipM_ns blk p e hqlt
  have hte : te ≤ e := tokendM_le blk q e hq
  have hqt : q ≤ te := tokendM_ge blk q e
  have hqtlt : q < te := tokendM_gt blk q e hqlt hns
  have htok' := tokens_line_first blk p e hp hnotend
  rw [htok] at htok'
  have htk : tk = bytesOf blk q te := by simpa [q, te] using congrArg List.head? htok'
  have hrest : rest = tokens (bytesOf blk (skipM blk te e) e) := by
    simpa [q, te] using congrArg List.tail htok'
  unfold sSt
  rw [if_neg (by omega : ¬ e ≤ skipM blk p e)]
  change (if kwM blk Gen.literals q te 17 3 then { σ with sg := 0 }
    else { σ with sg := match scanIdxM blk q te with | some (_, 0, mag) => mag | _ => 0 }) = _
  rw [htk, hrest]
  by_cases hoff : bytesOf blk q te = kw "off"
  · have hkw : kwM blk Gen.literals q te 17 3 = true := by
      exact (kwM_off_iff blk q te hqt).2 hoff
    simp [hkw, parseSg, hoff]
  · have hkw : kwM blk Gen.literals q te 17 3 = false := by
      cases hk : kwM blk Gen.literals q te 17 3 with
      | false => rfl
      | true =>
          have hb := (kwM_off_iff blk q te hqt).1 hk
          exact False.elim (hoff hb)
    simp only [hkw, Bool.false_eq_true, if_false, parseSg, hoff, Bool.false_eq_true]
    cases hs : scanIdxM blk q te with
    | none =>
        have hsi := scanIdxM_scanInt_none blk q te hqt (by omega) ⟨hqt, fun _ => hns⟩ hs
        simp [hs, hsi]
    | some r =>
        rcases r with ⟨q', neg, mag⟩
        have hsi := scanIdxM_scanInt_some blk q te hqt (by omega) ⟨hqt, fun _ => hns⟩ hs
        cases neg with
        | zero => simp [hs, hsi]
        | succ neg =>
            have hn1 : neg = 0 := by
              have := (scanIdxM_bounds blk q te q' (neg + 1) mag hs hqt).1
              omega
            subst neg
            simp [hs, hsi]

end Obj.Core

namespace Obj.Core
open Obj Obj.C

@[simp] theorem kw_ne_v_vn : kw "v" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_v : kw "vn" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_vt : kw "v" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_v : kw "vt" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_f : kw "v" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_v : kw "f" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_l : kw "v" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_v : kw "l" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_p : kw "v" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_v : kw "p" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_vw : kw "v" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_v : kw "vw" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_g : kw "v" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_v : kw "g" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_o : kw "v" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_v : kw "o" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_s : kw "v" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_v : kw "s" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_usemtl : kw "v" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_v : kw "usemtl" ≠ kw "v" := by decide
@[simp] theorem kw_ne_v_mtllib : kw "v" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_v : kw "mtllib" ≠ kw "v" := by decide
@[simp] theorem kw_ne_vn_vt : kw "vn" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_vn : kw "vt" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_f : kw "vn" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_vn : kw "f" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_l : kw "vn" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_vn : kw "l" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_p : kw "vn" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_vn : kw "p" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_vw : kw "vn" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_vn : kw "vw" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_g : kw "vn" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_vn : kw "g" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_o : kw "vn" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_vn : kw "o" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_s : kw "vn" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_vn : kw "s" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_usemtl : kw "vn" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_vn : kw "usemtl" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vn_mtllib : kw "vn" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_vn : kw "mtllib" ≠ kw "vn" := by decide
@[simp] theorem kw_ne_vt_f : kw "vt" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_vt : kw "f" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_l : kw "vt" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_vt : kw "l" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_p : kw "vt" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_vt : kw "p" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_vw : kw "vt" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_vt : kw "vw" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_g : kw "vt" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_vt : kw "g" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_o : kw "vt" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_vt : kw "o" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_s : kw "vt" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_vt : kw "s" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_usemtl : kw "vt" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_vt : kw "usemtl" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_vt_mtllib : kw "vt" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_vt : kw "mtllib" ≠ kw "vt" := by decide
@[simp] theorem kw_ne_f_l : kw "f" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_f : kw "l" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_p : kw "f" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_f : kw "p" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_vw : kw "f" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_f : kw "vw" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_g : kw "f" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_f : kw "g" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_o : kw "f" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_f : kw "o" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_s : kw "f" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_f : kw "s" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_usemtl : kw "f" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_f : kw "usemtl" ≠ kw "f" := by decide
@[simp] theorem kw_ne_f_mtllib : kw "f" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_f : kw "mtllib" ≠ kw "f" := by decide
@[simp] theorem kw_ne_l_p : kw "l" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_l : kw "p" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_vw : kw "l" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_l : kw "vw" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_g : kw "l" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_l : kw "g" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_o : kw "l" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_l : kw "o" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_s : kw "l" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_l : kw "s" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_usemtl : kw "l" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_l : kw "usemtl" ≠ kw "l" := by decide
@[simp] theorem kw_ne_l_mtllib : kw "l" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_l : kw "mtllib" ≠ kw "l" := by decide
@[simp] theorem kw_ne_p_vw : kw "p" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_p : kw "vw" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_g : kw "p" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_p : kw "g" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_o : kw "p" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_p : kw "o" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_s : kw "p" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_p : kw "s" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_usemtl : kw "p" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_p : kw "usemtl" ≠ kw "p" := by decide
@[simp] theorem kw_ne_p_mtllib : kw "p" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_p : kw "mtllib" ≠ kw "p" := by decide
@[simp] theorem kw_ne_vw_g : kw "vw" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_vw : kw "g" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_o : kw "vw" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_vw : kw "o" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_s : kw "vw" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_vw : kw "s" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_usemtl : kw "vw" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_vw : kw "usemtl" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_vw_mtllib : kw "vw" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_vw : kw "mtllib" ≠ kw "vw" := by decide
@[simp] theorem kw_ne_g_o : kw "g" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_g : kw "o" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_s : kw "g" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_g : kw "s" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_usemtl : kw "g" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_g : kw "usemtl" ≠ kw "g" := by decide
@[simp] theorem kw_ne_g_mtllib : kw "g" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_g : kw "mtllib" ≠ kw "g" := by decide
@[simp] theorem kw_ne_o_s : kw "o" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_o : kw "s" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_usemtl : kw "o" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_o : kw "usemtl" ≠ kw "o" := by decide
@[simp] theorem kw_ne_o_mtllib : kw "o" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_o : kw "mtllib" ≠ kw "o" := by decide
@[simp] theorem kw_ne_s_usemtl : kw "s" ≠ kw "usemtl" := by decide
@[simp] theorem kw_ne_usemtl_s : kw "usemtl" ≠ kw "s" := by decide
@[simp] theorem kw_ne_s_mtllib : kw "s" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_s : kw "mtllib" ≠ kw "s" := by decide
@[simp] theorem kw_ne_usemtl_mtllib : kw "usemtl" ≠ kw "mtllib" := by decide
@[simp] theorem kw_ne_mtllib_usemtl : kw "mtllib" ≠ kw "usemtl" := by decide

theorem tokCode_eq_1 {k : RawBytes} : tokCode k = 1 ↔ k = kw "v" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_2 {k : RawBytes} : tokCode k = 2 ↔ k = kw "vn" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_3 {k : RawBytes} : tokCode k = 3 ↔ k = kw "vt" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_4 {k : RawBytes} : tokCode k = 4 ↔ k = kw "f" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_5 {k : RawBytes} : tokCode k = 5 ↔ k = kw "l" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_6 {k : RawBytes} : tokCode k = 6 ↔ k = kw "p" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_7 {k : RawBytes} : tokCode k = 7 ↔ k = kw "vw" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_8 {k : RawBytes} : tokCode k = 8 ↔ k = kw "g" ∨ k = kw "o" := by
  unfold tokCode; split_ifs <;> simp_all <;> try decide
theorem tokCode_eq_9 {k : RawBytes} : tokCode k = 9 ↔ k = kw "s" := by
  unfold tokCode
  split_ifs <;> simp_all
  all_goals
    first
    | decide
    | rcases ‹k = kw "g" ∨ k = kw "o"› with h | h <;> subst k <;> decide
theorem tokCode_eq_10 {k : RawBytes} : tokCode k = 10 ↔ k = kw "usemtl" := by
  unfold tokCode
  split_ifs <;> simp_all
  all_goals
    first
    | decide
    | rcases ‹k = kw "g" ∨ k = kw "o"› with h | h <;> subst k <;> decide
theorem tokCode_eq_11 {k : RawBytes} : tokCode k = 11 ↔ k = kw "mtllib" := by
  unfold tokCode
  split_ifs <;> simp_all
  all_goals
    first
    | decide
    | rcases ‹k = kw "g" ∨ k = kw "o"› with h | h <;> subst k <;> decide

theorem fbParseTokens_tokCode_zero (tess : List Idx → List Tri) (fb : FB)
    (k : RawBytes) (rest : List RawBytes) (h : tokCode k = 0) :
    fbParseTokens tess fb (k :: rest) = fb := by
  have hv : k ≠ kw "v" := fun he => by have := (tokCode_eq_1).2 he; omega
  have hvn : k ≠ kw "vn" := fun he => by have := (tokCode_eq_2).2 he; omega
  have hvt : k ≠ kw "vt" := fun he => by have := (tokCode_eq_3).2 he; omega
  have hf : k ≠ kw "f" := fun he => by have := (tokCode_eq_4).2 he; omega
  have hg : ¬ (k = kw "g" ∨ k = kw "o") := fun he => by have := (tokCode_eq_8).2 he; omega
  have hs : k ≠ kw "s" := fun he => by have := (tokCode_eq_9).2 he; omega
  have hm : k ≠ kw "usemtl" := fun he => by have := (tokCode_eq_10).2 he; omega
  simp [fbParseTokens, hv, hvn, hvt, hf, hg, hs, hm]

@[simp] theorem recTopoStep_vRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (vs : List Nat) :
    recTopoStep blk tess a (vRec vs) = { a with fb := { a.fb with nv := a.fb.nv + 1 } } := by
  simp [recTopoStep, vRec, recInit, setDs_kind]

@[simp] theorem recTopoStep_vtRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (p e : Nat) :
    recTopoStep blk tess a (vtRec blk p e) = { a with fb := { a.fb with nt := a.fb.nt + 1 } } := by
  simp [recTopoStep, vtRec, recInit, setDs_kind]

@[simp] theorem recTopoStep_vnRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (p e : Nat) :
    recTopoStep blk tess a (vnRec blk p e) = { a with fb := { a.fb with nn := a.fb.nn + 1 } } := by
  simp [recTopoStep, vnRec, recInit, setDs_kind]

theorem recTopoRun_vM (blk : Block) (tess : List Idx → List Tri)
    (p e : Nat) (σ : CSt) (LV : Nat) (a : RecTopo) (hcap : σ.nv < LV) :
    recTopoRun blk tess (vM blk p e σ LV).2.2 a =
      { a with fb := { a.fb with nv := a.fb.nv + 1 } } := by
  have hncap : ¬ LV ≤ σ.nv := by omega
  unfold vM
  simp only [hncap, ↓reduceIte]
  split <;>
    simp [recTopoRun, recTopoStep_warn, recTopoStep_vRec]

theorem recTopoRun_vt (blk : Block) (tess : List Idx → List Tri)
    (p e : Nat) (a : RecTopo) :
    recTopoRun blk tess [vtRec blk p e] a =
      { a with fb := { a.fb with nt := a.fb.nt + 1 } } := by
  simp [recTopoRun, recTopoStep_vtRec]

theorem recTopoRun_vn (blk : Block) (tess : List Idx → List Tri)
    (p e : Nat) (a : RecTopo) :
    recTopoRun blk tess [vnRec blk p e] a =
      { a with fb := { a.fb with nn := a.fb.nn + 1 } } := by
  simp [recTopoRun, recTopoStep_vnRec]

end Obj.Core

namespace Obj.Core
open Obj Obj.C

/-- Lines accepted by the topology bridge.  Payload-only directives are
    excluded; bare `s` is excluded because the C core leaves the old smoothing
    group unchanged while `parseSg []` resets it to zero. -/
def TopoLineOK : List RawBytes → Prop
  | [] => True
  | _ :: _ => True

theorem tokCode_zero_of_comment {k : RawBytes} (h : k.head? = some 35) : tokCode k = 0 := by
  cases k with
  | nil => simp at h
  | cons c cs =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst c
      simp [tokCode, kw]

theorem nameOfBytes_skip_rtrim (blk : Block) (p e : Nat) (hp : p ≤ e) :
    nameOfBytes (bytesOf blk p (rtrimM blk p e)) =
      List.intercalate [32] (tokens (bytesOf blk p e)) := by
  rw [nameOfBytes, tokens_bytesOf_rtrim blk p e hp]

@[simp] theorem recTopoStep_fRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (n all : Nat) (σ : CSt) (hsg : σ.sg < 4294967296) :
    recTopoStep blk tess a (fRec n all σ) =
      { a with
        fb := if a.pending.length < 3 then a.fb
          else fbEmitFace tess { a.fb with curSg := σ.sg } a.pending,
        pending := [] } := by
  simp [recTopoStep, fRec, recInit, Nat.mod_eq_of_lt hsg]

@[simp] theorem recTopoStep_mtllib (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (p e line : Nat) :
    recTopoStep blk tess a (evRec 1 p e line) = a := by
  simp [recTopoStep, evRec, recInit]

theorem recTopoRun_cornerRecsOf_false (blk : Block) (tess : List Idx → List Tri)
    (ts : List (Nat × Nat)) (σ : CSt) (a : RecTopo) :
    recTopoRun blk tess (cornerRecsOf blk 4 false ts σ) a = a := by
  induction ts generalizing σ a with
  | nil => rfl
  | cons t ts ih =>
      rw [cornerRecsOf]
      change recTopoRun blk tess
        ((crM blk t.1 t.2 σ 4 false).2.2 ++
          cornerRecsOf blk 4 false ts (crM blk t.1 t.2 σ 4 false).2.1) a = a
      rw [recTopoRun_append, ih]
      clear ih
      unfold crM
      simp only [Bool.false_eq_true, ↓reduceIte]
      split <;> simp [recTopoRun, recTopoStep_warn]

theorem recTopoRun_cornerRecsOf_kind6 (blk : Block) (tess : List Idx → List Tri)
    (keep : Bool) (ts : List (Nat × Nat)) (σ : CSt) (a : RecTopo) :
    recTopoRun blk tess (cornerRecsOf blk 6 keep ts σ) a = a := by
  induction ts generalizing σ a with
  | nil => rfl
  | cons t ts ih =>
      rw [cornerRecsOf]
      change recTopoRun blk tess
        ((crM blk t.1 t.2 σ 6 keep).2.2 ++
          cornerRecsOf blk 6 keep ts (crM blk t.1 t.2 σ 6 keep).2.1) a = a
      rw [recTopoRun_append, ih]
      unfold crM
      repeat' split <;> simp [recTopoRun, recTopoStep_warn, recTopoStep_crRec6]

theorem recTopoRun_cornerRecsOf_kind8 (blk : Block) (tess : List Idx → List Tri)
    (keep : Bool) (ts : List (Nat × Nat)) (σ : CSt) (a : RecTopo) :
    recTopoRun blk tess (cornerRecsOf blk 8 keep ts σ) a = a := by
  induction ts generalizing σ a with
  | nil => rfl
  | cons t ts ih =>
      rw [cornerRecsOf]
      change recTopoRun blk tess
        ((crM blk t.1 t.2 σ 8 keep).2.2 ++
          cornerRecsOf blk 8 keep ts (crM blk t.1 t.2 σ 8 keep).2.1) a = a
      rw [recTopoRun_append, ih]
      unfold crM
      repeat' split <;> simp [recTopoRun, recTopoStep_warn, recTopoStep_crRec8]

theorem recTopoRun_jwM_records (blk : Block) (tess : List Idx → List Tri)
    (q e : Nat) (σ : CSt) (a : RecTopo) :
    recTopoRun blk tess (jwM blk q e σ).2.2.2 a = a := by
  unfold jwM
  dsimp only
  repeat' split <;>
    simp [recTopoRun, recTopoStep, jwRec0, recInit, setDs, setDs_kind, Rec.setD]

theorem recTopoRun_vwLoop (blk : Block) (tess : List Idx → List Tri)
    (e q np : Nat) (σ : CSt) (a : RecTopo) :
    recTopoRun blk tess (vwLoop blk e q σ np).2.2.1 a = a := by
  induction hd : e - q using Nat.strongRecOn generalizing q σ np a with
  | _ d ih =>
    by_cases hc : q < e ∧ bAt blk q ≠ 35
    · cases hj : (jwM blk q e σ).1
      · rw [vwLoop_fail blk e q σ np hc hj]
        simp
      · rw [vwLoop_go blk e q σ np hc hj, recTopoRun_append,
          recTopoRun_jwM_records]
        apply ih (e - skipM blk (jwM blk q e σ).2.1 e) (by
          have hp := jwM_progress blk q e σ hj
          have hg := skipM_ge blk (jwM blk q e σ).2.1 e
          omega) _ _ _ _ rfl
    · rw [vwLoop_stop blk e q σ np hc]
      simp

theorem recTopoRun_vwM (blk : Block) (tess : List Idx → List Tri)
    (p e : Nat) (σ : CSt) (a : RecTopo)
    (hok : (vwM blk p e σ).1 = true) :
    recTopoRun blk tess (vwM blk p e σ).2.2 a = a := by
  unfold vwM at hok ⊢
  dsimp only
  cases hscan : scanIdxM blk p e with
  | none => simp [hscan] at hok
  | some r =>
      rcases r with ⟨q1, ng, mag⟩
      simp only [hscan]
      split
      · rw [recTopoRun_append, recTopoRun_vwLoop]
        simp
      · rename_i hfalse
        rw [hscan] at hok
        simp [hfalse] at hok

theorem vwM_state_nrec (blk : Block) (p e : Nat) (σ : CSt) (hp : p ≤ e)
    (hok : (vwM blk p e σ).1 = true) :
    (vwM blk p e σ).2.1 = { σ with nrec := (vwM blk p e σ).2.1.nrec } := by
  unfold vwM at hok ⊢
  dsimp only
  cases hscan : scanIdxM blk p e with
  | none => simp [hscan] at hok
  | some r =>
      rcases r with ⟨q1, ng, mag⟩
      simp only [hscan]
      split
      · have hq1 : q1 ≤ e := (scanIdxM_bounds blk p e q1 ng mag hscan hp).2.2
        have hle := skipM_le blk q1 e hq1
        rw [(vwLoop_props blk e (e - skipM blk q1 e) (skipM blk q1 e) σ 0 rfl hle).1]
      · rename_i hfalse
        rw [hscan] at hok
        simp [hfalse] at hok

end Obj.Core

namespace Obj.Core
open Obj Obj.C

/-- Simplify `lineM` once its first token has been classified. -/
theorem lineM_of_tokCode (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (k : RawBytes) (hk : bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = k)
    (hcode : tokCode k = 0) :
    lineM blk p e σ LV LA LL = (true, σ, []) := by
  have hkw : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 0 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hk, hcode]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hkw]
  rfl

theorem lineM_v_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 21 1 = true) :
    lineM blk p e σ LV LA LL = vM blk (tokendM blk (skipM blk p e) e) e σ LV := by
  have hb := (kwM_v_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 1 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_1]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_vt_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 26 2 = true) :
    lineM blk p e σ LV LA LL =
      (true, { { σ with nrec := σ.nrec + 1 } with nvt := σ.nvt + 1 },
        [vtRec blk (tokendM blk (skipM blk p e) e) e]) := by
  have hb := (kwM_vt_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 3 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_3]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_vn_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 23 2 = true) :
    lineM blk p e σ LV LA LL =
      (true, { { σ with nrec := σ.nrec + 1 } with nvn := σ.nvn + 1 },
        [vnRec blk (tokendM blk (skipM blk p e) e) e]) := by
  have hb := (kwM_vn_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 2 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_2]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

end Obj.Core

namespace Obj.Core
open Obj Obj.C

theorem lineM_seg_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 38 1 = true ∨
      kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 40 1 = true) :
    lineM blk p e σ LV LA LL =
      (true, { σ with nrec := σ.nrec + 1 },
        [segRec (skipM blk (tokendM blk (skipM blk p e) e) e)
          (rtrimM blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) σ.line]) := by
  have hb : bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = kw "g" ∨
      bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = kw "o" := by
    rcases hkw with h | h
    · exact Or.inl ((kwM_g_iff blk _ _ (tokendM_ge blk _ _)).1 h)
    · exact Or.inr ((kwM_o_iff blk _ _ (tokendM_ge blk _ _)).1 h)
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 8 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), tokCode_eq_8]
    exact hb
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_l_eq_lM_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 31 1 = true) :
    lineM blk p e σ LV LA LL = lM blk (tokendM blk (skipM blk p e) e) e σ LA := by
  have hb := (kwM_l_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 5 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_5]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_p_eq_pM_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 33 1 = true) :
    lineM blk p e σ LV LA LL =
      (true, (pM blk (tokendM blk (skipM blk p e) e) e σ).1,
        (pM blk (tokendM blk (skipM blk p e) e) e σ).2) := by
  have hb := (kwM_p_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 6 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_6]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_vw_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 35 2 = true) :
    lineM blk p e σ LV LA LL =
      if tokendM blk (skipM blk p e) e < e then
        vwM blk (tokendM blk (skipM blk p e) e) e σ
      else (true, σ, []) := by
  have hb := (kwM_vw_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 7 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_7]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_s_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 42 1 = true) :
    lineM blk p e σ LV LA LL = (true, sSt blk σ (tokendM blk (skipM blk p e) e) e, []) := by
  have hb := (kwM_s_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 9 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_9]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_usemtl_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 44 6 = true) :
    lineM blk p e σ LV LA LL =
      (true, evSt σ 2,
        [evRec 2 (skipM blk (tokendM blk (skipM blk p e) e) e)
          (rtrimM blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) σ.line]) := by
  have hb := (kwM_usemtl_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 10 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_10]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_mtllib_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hp : p ≤ e) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 51 6 = true) :
    lineM blk p e σ LV LA LL =
      (true, evSt σ 1, [evRec 1 (tokendM blk (skipM blk p e) e) e σ.line]) := by
  have hb := (kwM_mtllib_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 11 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_11]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

end Obj.Core

namespace Obj.Core
open Obj Obj.C

theorem RecTopoRel.fb_update_sg {σ : CSt} {a : RecTopo} {fb : FB}
    (h : RecTopoRel σ a fb) (sg : Nat) :
    { a.fb with curSg := sg } = { fb with curSg := sg } := by
  rcases h with ⟨-, hnv, hnt, hnn, hsh, hidx, hfv, hmid, hsgR, hname, hmat, hmats, htri, -, -, -, -⟩
  cases a with
  | mk afb ap =>
      cases afb
      cases fb
      simp_all only [FB.mk.injEq]

theorem tokens_line_parts (blk : Block) (p e : Nat) (hp : p ≤ e)
    (hnotend : e ≤ skipM blk p e → False) :
    tokens (bytesOf blk p e) =
      bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) ::
      tokens (bytesOf blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) := by
  simpa using tokens_line_first blk p e hp hnotend

@[simp] theorem recTopoStep_segRec (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (p e line : Nat) (hp : p ≤ e) :
    recTopoStep blk tess a (segRec p e line) =
      { a with
        fb := { (fbFinalize a.fb) with name := nameOfBytes (bytesOf blk p e) },
        pending := [] } := by
  simp [recTopoStep, segRec, recInit, nameOfBytes, Nat.add_sub_of_le hp]

@[simp] theorem recTopoStep_usemtl (blk : Block) (tess : List Idx → List Tri)
    (a : RecTopo) (p e line : Nat) (hp : p ≤ e) :
    recTopoStep blk tess a (evRec 2 p e line) =
      { a with fb := { a.fb with curMat :=
          ((a.fb.mats.findIdx? (· = nameOfBytes (bytesOf blk p e))).map Int.ofNat).getD (-1) } } := by
  simp [recTopoStep, evRec, recInit, nameOfBytes, Nat.add_sub_of_le hp]
  rfl

theorem RecTopoRel.finalize {σ : CSt} {a : RecTopo} {fb : FB}
    (h : RecTopoRel σ a fb) :
    RecTopoRel σ { a with fb := fbFinalize a.fb, pending := [] } (fbFinalize fb) := by
  rcases h with ⟨-, hnv, hnt, hnn, hsh, hidx, hfv, hmid, hsgR, hname, hmat, hmats, htri, hσnv, hσnt, hσnn, hsg⟩
  simp only [fbFinalize]
  split <;> split <;> simp_all [RecTopoRel, FB.shapeOf]

theorem RecTopoRel.finalize_name {σ : CSt} {a : RecTopo} {fb : FB}
    (h : RecTopoRel σ a fb) (nm : RawBytes) :
    RecTopoRel σ
      { a with fb := { (fbFinalize a.fb) with name := nm }, pending := [] }
      { (fbFinalize fb) with name := nm } := by
  rcases h with ⟨-, hnv, hnt, hnn, hsh, hidx, hfv, hmid, hsgR, hname, hmat, hmats, htri, hσnv, hσnt, hσnn, hsg⟩
  simp only [fbFinalize]
  split <;> split <;> simp_all [RecTopoRel, FB.shapeOf]

theorem tokCode_le (k : RawBytes) : tokCode k ≤ 11 := by
  unfold tokCode
  split_ifs <;> omega

theorem tokCode_cases (k : RawBytes) :
    tokCode k = 0 ∨ tokCode k = 1 ∨ tokCode k = 2 ∨ tokCode k = 3 ∨
    tokCode k = 4 ∨ tokCode k = 5 ∨ tokCode k = 6 ∨ tokCode k = 7 ∨
    tokCode k = 8 ∨ tokCode k = 9 ∨ tokCode k = 10 ∨ tokCode k = 11 := by
  have h := tokCode_le k
  omega

theorem lineM_f_eq_fM_of_kw (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 29 1 = true) :
    lineM blk p e σ LV LA LL = fM blk (tokendM blk (skipM blk p e) e) e σ LA := by
  have hb := (kwM_f_iff blk _ _ (tokendM_ge blk _ _)).1 hkw
  have hc : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = 4 := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hb, tokCode_eq_4]
  unfold lineM
  dsimp only
  rw [if_neg hroom, if_neg hnotend, if_neg hnotcomment, hc]
  rfl

theorem lineM_f_topo_short (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (tess : List Idx → List Tri) (a : RecTopo) (fb : FB) (ts : List RawBytes)
    (hp : p ≤ e) (he : e ≤ blk.length) (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 29 1 = true)
    (hLA : ¬ LA < (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length)
    (hshort : (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length < 3)
    (hrest : tokens (bytesOf blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) = ts)
    (hsg : σ.sg < 4294967296) (hrel : RecTopoRel σ a fb) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ RecTopoRel r.2.1 (recTopoRun blk tess r.2.2 a)
      (fbParseTokens tess fb (kw "f" :: ts)) := by
  let q := skipM blk p e
  let te := tokendM blk q e
  let st := skipM blk te e
  let cts := toks blk st e
  let c := cornersM blk 4 false cts σ 1
  have hkeep : decide (3 ≤ cts.length) = false := by
    have hlt : cts.length < 3 := by simpa [cts, st, te, q] using hshort
    have h : ¬ 3 ≤ cts.length := by omega
    simp [h]
  have hc : cornersM blk 4 (decide (3 ≤ cts.length)) cts σ 1 = c := by
    simp [c, hkeep]
  have hlf := lineM_f_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkw (by
    change ¬ LA < cts.length
    exact hLA)
  rw [if_pos hshort] at hlf
  rw [hc] at hlf
  change lineM blk p e σ LV LA LL =
    (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [warnRec 3 c.2.1.line]) at hlf
  rw [hlf]
  dsimp only
  have hprops := cornersM_props blk 4 false cts σ 1 (by decide)
  have hcrecs : c.2.2 = cornerRecsOf blk 4 false cts σ := by
    change (cornersM blk 4 false cts σ 1).2.2 = cornerRecsOf blk 4 false cts σ
    exact cornersM_recs blk 4 false cts σ 1
  have hrun : recTopoRun blk tess (c.2.2 ++ [warnRec 3 c.2.1.line]) a = a := by
    rw [recTopoRun_append, hcrecs, recTopoRun_cornerRecsOf_false]
    rfl
  rw [hrun]
  have hq : q ≤ e := skipM_le blk p e hp
  have hte : te ≤ e := tokendM_le blk q e hq
  have hst : st ≤ e := skipM_le blk te e hte
  have hbytes := toks_bytes_atTok blk st e hst he (atTok_skip blk te e hte)
  have hlenct := congrArg List.length hbytes
  rw [hrest] at hlenct
  have htslen : ts.length < 3 := by
    have hlen : cts.length = ts.length := by simpa [cts, st, te, q] using hlenct
    have hctslt : cts.length < 3 := by simpa [cts, st, te, q] using hshort
    omega
  simp only [fbParseTokens, fbHandleF, htslen, if_true]
  refine ⟨trivial, ?_⟩
  rw [hprops.1]
  simpa [RecTopoRel, htslen] using hrel

theorem lineM_f_topo (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (tess : List Idx → List Tri) (a : RecTopo) (fb : FB) (rest : List RawBytes)
    (hp : p ≤ e) (he : e ≤ blk.length)
    (hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p))
    (hnotend : e ≤ skipM blk p e → False) (hnotcomment : bAt blk (skipM blk p e) ≠ 35)
    (hkw : kwM blk Gen.literals (skipM blk p e) (tokendM blk (skipM blk p e) e) 29 1 = true)
    (hLA : rest.length ≤ LA) (h3 : 3 ≤ rest.length)
    (hrest : tokens (bytesOf blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) = rest)
    (hcond : ∀ t ∈ toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e,
      t.1 < t.2 ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
      (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false))
    (hnv : σ.nv < 2147483648) (hnvt : σ.nvt < 2147483648) (hnvn : σ.nvn < 2147483648)
    (hsg : σ.sg < 4294967296) (hrel : RecTopoRel σ a fb) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ RecTopoRel r.2.1 (recTopoRun blk tess r.2.2 a)
      (fbParseTokens tess fb (kw "f" :: rest)) := by
  dsimp only
  let q := skipM blk p e
  let te := tokendM blk q e
  let st := skipM blk te e
  let cts := toks blk st e
  let c := cornersM blk 4 true cts σ 1
  have hq : q ≤ e := skipM_le blk p e hp
  have hte : te ≤ e := tokendM_le blk q e hq
  have hst : st ≤ e := skipM_le blk te e hte
  have hbytes := toks_bytes_atTok blk st e hst he (atTok_skip blk te e hte)
  have hlenpre : cts.length = rest.length := by
    change (toks blk st e).length = rest.length
    have hm := congrArg List.length hbytes
    simpa using hm.trans (congrArg List.length hrest)
  have hlf := lineM_f_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkw (by
    change ¬ LA < cts.length
    omega)
  rw [if_neg (by omega : ¬ cts.length < 3)] at hlf
  rw [show decide (3 ≤ cts.length) = true by simp; omega] at hlf
  change lineM blk p e σ LV LA LL =
    (true, { c.2.1 with nrec := c.2.1.nrec + 1 }, c.2.2 ++ [fRec cts.length c.1 c.2.1]) at hlf
  rw [hlf]
  constructor
  · rfl
  · have hprops := cornersM_props blk 4 true cts σ 1 (by decide)
    have hstate := hprops.1
    have hcounts : c.2.1.nv = σ.nv ∧ c.2.1.nvt = σ.nvt ∧ c.2.1.nvn = σ.nvn ∧ c.2.1.sg = σ.sg := by
      rw [hstate]; simp
    have hrun := recTopoRun_cornerRecsOf blk tess cts σ a hnv hnvt hnvn (by
      intro t ht
      simpa only [cts, st, te, q] using
        hcond t (by simpa only [cts, st, te, q] using ht))
    have hcrecs : c.2.2 = cornerRecsOf blk 4 true cts σ := by
      change (cornersM blk 4 true cts σ 1).2.2 = cornerRecsOf blk 4 true cts σ
      exact cornersM_recs blk 4 true cts σ 1
    have hpending : (recTopoRun blk tess c.2.2 a).pending =
        rest.map (fun t => (parseCornerN t σ.nv σ.nvt σ.nvn).1) := by
      rw [hcrecs]
      rw [hrun.1, hrel.1]
      simp only [List.nil_append]
      rw [← hrest, ← hbytes]
      exact (List.map_map (g := fun t : RawBytes => (parseCornerN t σ.nv σ.nvt σ.nvn).1)
        (f := fun t : Nat × Nat => bytesOf blk t.1 t.2)).symm
    rw [show fbParseTokens tess fb (kw "f" :: rest) = fbHandleF tess fb rest by
      simp [fbParseTokens, fbHandleF]]
    rw [recTopoRun_append]
    have hcsg : c.2.1.sg < 4294967296 := by
      rw [hcounts.2.2.2]
      exact hsg
    have hnot3 : ¬ rest.length < 3 := by omega
    rw [show recTopoRun blk tess [fRec cts.length c.1 c.2.1]
        (recTopoRun blk tess c.2.2 a) =
        { (recTopoRun blk tess c.2.2 a) with
          fb := fbEmitFace tess { (recTopoRun blk tess c.2.2 a).fb with curSg := c.2.1.sg }
            (recTopoRun blk tess c.2.2 a).pending,
          pending := [] } by
          rw [recTopoRun_cons,
            recTopoStep_fRec (blk := blk) (tess := tess) (n := cts.length)
              (all := c.1) (σ := c.2.1) (hsg := hcsg)]
          rw [hpending]
          simp [hnot3]]
    have hrunfb : (recTopoRun blk tess c.2.2 a).fb = a.fb := by
      rw [hcrecs]
      exact hrun.2
    rw [hrunfb, hpending]
    have hafb := RecTopoRel.fb_update_sg hrel c.2.1.sg
    rw [hafb]
    have hrel' := hrel
    simp only [RecTopoRel] at hrel'
    simp only [RecTopoRel, List.map_eq_nil_iff, List.nil_append, List.map_nil]
    repeat' constructor <;>
      simp [fbHandleF, hnot3, h3, hcounts.1, hcounts.2.1, hcounts.2.2.1, hcounts.2.2.2, hrel']

def LineHCondAt (blk : Block) (p e : Nat) : Prop :=
  ∀ t ∈ toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e,
    t.1 < t.2 ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
    (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false)

theorem lineM_topo_cons (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (tess : List Idx → List Tri) (a : RecTopo) (fb : FB) (k : RawBytes) (ts : List RawBytes)
    (hp : p ≤ e) (he : e ≤ blk.length)
    (htok : tokens (bytesOf blk p e) = k :: ts)
    (hline : TopoLineOK (k :: ts))
    (hcond : k = kw "f" → LineHCondAt blk p e)
    (hnv : σ.nv < 2147483648) (hnvt : σ.nvt < 2147483648) (hnvn : σ.nvn < 2147483648)
    (hsg : σ.sg < 4294967296)
    (hrel : RecTopoRel σ a fb) (hok : (lineM blk p e σ LV LA LL).1 = true) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ RecTopoRel r.2.1 (recTopoRun blk tess r.2.2 a) (fbParseTokens tess fb (k :: ts)) := by
  dsimp only
  have hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p) := by
    intro hr
    have hlm : lineM blk p e σ LV LA LL = (false, { σ with err := 7 }, []) := by
      unfold lineM
      dsimp only
      rw [if_pos hr]
    rw [hlm] at hok
    simp at hok
  have hnotend : e ≤ skipM blk p e → False := by
    intro hle
    have hnil := tokens_line_nil blk p e hp hle
    rw [htok] at hnil
    cases hnil
  have hparts := tokens_line_parts blk p e hp hnotend
  rw [htok] at hparts
  have hk : bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = k := by
    simpa using (congrArg List.head? hparts).symm
  have hrest : tokens (bytesOf blk (skipM blk (tokendM blk (skipM blk p e) e) e) e) = ts := by
    simpa using (congrArg List.tail hparts).symm
  have hkwcode : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = tokCode k := by
    rw [kwCodeM_eq_tokCode blk _ _ (tokendM_ge blk _ _), hk]
  have hOK : TopoLineOK (k :: ts) := hline
  simp only [TopoLineOK] at hOK
  by_cases hcomment : bAt blk (skipM blk p e) = 35
  · have hqlt : skipM blk p e < e := Nat.lt_of_not_ge hnotend
    have hns := skipM_ns blk p e hqlt
    have hqte : skipM blk p e < tokendM blk (skipM blk p e) e :=
      tokendM_gt blk _ e hqlt hns
    have h0 : (bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e))[0]? = some 35 := by
      rw [bytesOf_get blk _ _ 0 (by omega)]
      simpa using hcomment
    have hkhead : (bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e)).head? = some 35 := by
      cases hb : bytesOf blk (skipM blk p e) (tokendM blk (skipM blk p e) e) with
      | nil => simp [hb] at h0
      | cons a as =>
          have ha : a = 35 := by simpa [hb] using h0
          simp [hb, ha]
    have hcode0 : tokCode k = 0 := by
      rw [← hk]
      exact tokCode_zero_of_comment hkhead
    have hlm : lineM blk p e σ LV LA LL = (true, σ, []) := by
      unfold lineM
      dsimp only
      rw [if_neg hroom, if_neg hnotend, if_pos hcomment]
    rw [hlm, fbParseTokens_tokCode_zero tess fb k ts hcode0]
    refine ⟨rfl, ?_⟩
    simpa [recTopoRun] using hrel
  · have hnotcomment : bAt blk (skipM blk p e) ≠ 35 := hcomment
    generalize hcode_def : tokCode k = code at hkwcode ⊢
    have hcodele : code ≤ 11 := by
      rw [← hcode_def]
      exact tokCode_le k
    interval_cases code
    · -- unknown directive
      have hlm := lineM_of_tokCode blk p e σ LV LA LL hp hroom hnotend hnotcomment k hk hcode_def
      rw [hlm, fbParseTokens_tokCode_zero tess fb k ts hcode_def]
      refine ⟨rfl, ?_⟩
      simpa [recTopoRun] using hrel
    · -- v
      have hkv : k = kw "v" := (tokCode_eq_1).1 hcode_def
      have hkwv : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 21 1 = true :=
        (kwM_v_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_v_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkwv
      have hcap : σ.nv < LV := by
        by_contra hge
        have hge' : LV ≤ σ.nv := Nat.le_of_not_gt hge
        have hvfalse : (vM blk (tokendM blk (skipM blk p e) e) e σ LV).1 = false := by
          unfold vM
          simp [hge']
        have hc := hok
        rw [hlm, hvfalse] at hc
        simp at hc
      have hσnv : σ.nv = fb.nv := hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hnotfb : ¬ LV ≤ fb.nv := by omega
      have hnotσ : ¬ LV ≤ σ.nv := by omega
      have hvM_nv : (vM blk (tokendM blk (skipM blk p e) e) e σ LV).2.1.nv = σ.nv + 1 := by
        unfold vM; simp [hnotσ]
      have hvM_nt : (vM blk (tokendM blk (skipM blk p e) e) e σ LV).2.1.nvt = σ.nvt := by
        unfold vM; simp [hnotσ]
      have hvM_nn : (vM blk (tokendM blk (skipM blk p e) e) e σ LV).2.1.nvn = σ.nvn := by
        unfold vM; simp [hnotσ]
      have hvM_sg : (vM blk (tokendM blk (skipM blk p e) e) e σ LV).2.1.sg = σ.sg := by
        unfold vM; simp [hnotσ]
      have hfb : fbParseTokens tess fb (kw "v" :: ts) = { fb with nv := fb.nv + 1 } := by
        simp [fbParseTokens]
      have hrunv : recTopoRun blk tess
          ((if (realsM blk 8 (tokendM blk (skipM blk p e) e) e).1.length < 3
            then [warnRec 1 σ.line] else []) ++
            [vRec (realsM blk 8 (tokendM blk (skipM blk p e) e) e).1]) a =
          { a with fb := { a.fb with nv := a.fb.nv + 1 } } := by
        rw [recTopoRun_append]
        by_cases hw : (realsM blk 8 (tokendM blk (skipM blk p e) e) e).1.length < 3
        · simp [hw, recTopoRun, recTopoStep_warn, recTopoStep_vRec]
        · simp [hw, recTopoRun, recTopoStep_vRec]
      simp only [hlm, recTopoRun_vM blk tess _ e σ LV a hcap, hkv, hfb, hnotσ]
      simp only [RecTopoRel] at hrel ⊢
      rw [hvM_nv, hvM_nt, hvM_nn, hvM_sg]
      repeat' constructor <;> simp_all
    · -- vn
      have hkv : k = kw "vn" := (tokCode_eq_2).1 hcode_def
      have hkwv : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 23 2 = true :=
        (kwM_vn_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_vn_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkwv
      rw [hlm, recTopoRun_vn]
      have hfb : fbParseTokens tess fb (kw "vn" :: ts) = { fb with nn := fb.nn + 1 } := by
        simp [fbParseTokens]
      rw [hkv, hfb]
      refine ⟨rfl, ?_⟩
      simp only [RecTopoRel] at hrel ⊢
      repeat' constructor <;> simp_all
    · -- vt
      have hkv : k = kw "vt" := (tokCode_eq_3).1 hcode_def
      have hkwv : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 26 2 = true :=
        (kwM_vt_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_vt_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkwv
      rw [hlm, recTopoRun_vt]
      have hfb : fbParseTokens tess fb (kw "vt" :: ts) = { fb with nt := fb.nt + 1 } := by
        simp [fbParseTokens]
      rw [hkv, hfb]
      refine ⟨rfl, ?_⟩
      simp only [RecTopoRel] at hrel ⊢
      repeat' constructor <;> simp_all
    · -- f
      have hkv : k = kw "f" := (tokCode_eq_4).1 hcode_def
      have hkwf : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 29 1 = true :=
        (kwM_f_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      let q := skipM blk p e
      let te := tokendM blk q e
      let st := skipM blk te e
      let cts := toks blk st e
      have hq : q ≤ e := skipM_le blk p e hp
      have hte : te ≤ e := tokendM_le blk q e hq
      have hst : st ≤ e := skipM_le blk te e hte
      have hbytes := toks_bytes_atTok blk st e hst he (atTok_skip blk te e hte)
      have hlenct := congrArg List.length hbytes
      rw [hrest] at hlenct
      have hlen : cts.length = ts.length := by simpa [cts, st, te, q] using hlenct
      have hLA : ¬ LA < cts.length := by
        intro hLA
        have hLA' : LA < (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length := by
          simpa [cts, st, te, q] using hLA
        have hfMfalse : (fM blk te e σ LA).1 = false := by
          unfold fM
          rw [if_pos hLA']
        have hlmf := lineM_f_eq_fM_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkwf
        have hc := hok
        rw [hlmf, hfMfalse] at hc
        simp at hc
      have hLAle : ts.length ≤ LA := by omega
      rw [hkv]
      by_cases hshort : cts.length < 3
      · have hshort' : (toks blk (skipM blk (tokendM blk (skipM blk p e) e) e) e).length < 3 := by
          simpa [cts, st, te, q] using hshort
        exact lineM_f_topo_short blk p e σ LV LA LL tess a fb ts hp he hroom hnotend
          hnotcomment hkwf (by simpa [cts, st, te, q] using hLA) hshort' hrest hsg hrel
      · have h3 : 3 ≤ ts.length := by omega
        exact lineM_f_topo blk p e σ LV LA LL tess a fb ts hp he hroom hnotend
          hnotcomment hkwf hLAle h3 hrest
          (hcond hkv) hnv hnvt hnvn hsg hrel
    · -- l
      have hkv : k = kw "l" := (tokCode_eq_5).1 hcode_def
      have hkw : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 31 1 = true :=
        (kwM_l_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_l_eq_lM_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkw
      let q := skipM blk p e
      let te := tokendM blk q e
      let st := skipM blk te e
      let cts := toks blk st e
      let c := cornersM blk 6 (decide (2 ≤ cts.length)) cts σ 1
      have hq : q ≤ e := skipM_le blk p e hp
      have hte : te ≤ e := tokendM_le blk q e hq
      have hst : st ≤ e := skipM_le blk te e hte
      have hLA : ¬ LA < cts.length := by
        intro hLA
        have hf : (lM blk te e σ LA).1 = false := by
          unfold lM
          rw [if_pos (by simpa [cts, st, te, q] using hLA)]
        have hc := hok
        rw [hlm, hf] at hc
        simp at hc
      rw [hlm]
      unfold lM
      dsimp only
      rw [if_neg hLA]
      have hprops := cornersM_props blk 6 (decide (2 ≤ cts.length)) cts σ 1 (by decide)
      have hcrecs : c.2.2 = cornerRecsOf blk 6 (decide (2 ≤ cts.length)) cts σ := by
        change (cornersM blk 6 (decide (2 ≤ cts.length)) cts σ 1).2.2 =
          cornerRecsOf blk 6 (decide (2 ≤ cts.length)) cts σ
        exact cornersM_recs blk 6 (decide (2 ≤ cts.length)) cts σ 1
      have hign := recTopoRun_cornerRecsOf_kind6 blk tess (decide (2 ≤ cts.length)) cts σ a
      have hfb : fbParseTokens tess fb (k :: ts) = fb := by
        simp [fbParseTokens, hkv]
      by_cases hshort : cts.length < 2
      · have hrun : recTopoRun blk tess (c.2.2 ++ [warnRec 4 c.2.1.line]) a = a := by
          rw [recTopoRun_append, hcrecs, hign]
          simp [recTopoStep_warn]
        rw [if_pos hshort, hrun]
        refine ⟨rfl, ?_⟩
        rw [hfb, hprops.1]
        simpa [RecTopoRel] using hrel
      · have hrun : recTopoRun blk tess (c.2.2 ++ [lRec cts.length]) a = a := by
          rw [recTopoRun_append, hcrecs, hign]
          simp [recTopoStep_lRec]
        rw [if_neg hshort, hrun]
        refine ⟨rfl, ?_⟩
        rw [hfb, hprops.1]
        simpa [RecTopoRel] using hrel
    · -- p
      have hkv : k = kw "p" := (tokCode_eq_6).1 hcode_def
      have hkw : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 33 1 = true :=
        (kwM_p_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_p_eq_pM_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkw
      let q := skipM blk p e
      let te := tokendM blk q e
      let st := skipM blk te e
      let cts := toks blk st e
      rw [hlm]
      dsimp only [pM]
      have hprops := cornersM_props blk 8 true cts σ 1 (by decide)
      have hcrecs : (cornersM blk 8 true cts σ 1).2.2 = cornerRecsOf blk 8 true cts σ :=
        cornersM_recs blk 8 true cts σ 1
      have hign := recTopoRun_cornerRecsOf_kind8 blk tess true cts σ a
      have hrun : recTopoRun blk tess (cornersM blk 8 true cts σ 1).2.2 a = a := by
        rw [hcrecs, hign]
      rw [hrun]
      have hfb : fbParseTokens tess fb (k :: ts) = fb := by
        simp [fbParseTokens, hkv]
      refine ⟨rfl, ?_⟩
      rw [hfb, hprops.1]
      simpa [RecTopoRel] using hrel
    · -- vw
      have hkv : k = kw "vw" := (tokCode_eq_7).1 hcode_def
      have hkw : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 35 2 = true :=
        (kwM_vw_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_vw_of_kw blk p e σ LV LA LL hroom hnotend hnotcomment hkw
      let te := tokendM blk (skipM blk p e) e
      have hte : te ≤ e := tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp)
      by_cases hlt : te < e
      · rw [hlm, if_pos hlt]
        have hokvw : (vwM blk te e σ).1 = true := by
          have hc := hok
          rw [hlm, if_pos hlt] at hc
          exact hc
        have hrun := recTopoRun_vwM blk tess te e σ a hokvw
        rw [hrun]
        have hfb : fbParseTokens tess fb (k :: ts) = fb := by
          simp [fbParseTokens, hkv]
        refine ⟨hokvw, ?_⟩
        rw [hfb, vwM_state_nrec blk te e σ hte hokvw]
        simpa [RecTopoRel] using hrel
      · rw [hlm, if_neg hlt]
        have hfb : fbParseTokens tess fb (k :: ts) = fb := by
          simp [fbParseTokens, hkv]
        refine ⟨rfl, ?_⟩
        simpa [recTopoRun, hfb] using hrel
    · -- g / o
      have hkv : k = kw "g" ∨ k = kw "o" := (tokCode_eq_8).1 hcode_def
      have hkw : kwM blk Gen.literals (skipM blk p e)
            (tokendM blk (skipM blk p e) e) 38 1 = true ∨
          kwM blk Gen.literals (skipM blk p e)
            (tokendM blk (skipM blk p e) e) 40 1 = true := by
        rcases hkv with h | h
        · exact Or.inl ((kwM_g_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, h]))
        · exact Or.inr ((kwM_o_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, h]))
      have hlm := lineM_seg_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkw
      let st := skipM blk (tokendM blk (skipM blk p e) e) e
      have hst : st ≤ e := skipM_le blk (tokendM blk (skipM blk p e) e) e
        (tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp))
      have hpst : st ≤ rtrimM blk st e := downTo_ge _ _ _ hst
      rw [hlm, recTopoRun_cons]
      simp only [recTopoRun_nil, recTopoStep_segRec, st, hpst]
      have hfb : fbParseTokens tess fb (k :: ts) =
          { (fbFinalize fb) with
            name := nameOfBytes (bytesOf blk st (rtrimM blk st e)) } := by
        rcases hkv with h | h <;>
          simp [fbParseTokens, h, hrest, st, nameOfBytes_skip_rtrim blk st e hst]
      rw [hfb]
      have hfin := RecTopoRel.finalize_name hrel (nameOfBytes (bytesOf blk st (rtrimM blk st e)))
      simpa [RecTopoRel, st] using hfin
    · -- s
      have hkv : k = kw "s" := (tokCode_eq_9).1 hcode_def
      cases hts : ts with
      | nil =>
          have hkw : kwM blk Gen.literals (skipM blk p e)
              (tokendM blk (skipM blk p e) e) 42 1 = true :=
            (kwM_s_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
          have hlm := lineM_s_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkw
          let st := skipM blk (tokendM blk (skipM blk p e) e) e
          have hte_s : tokendM blk (skipM blk p e) e ≤ e :=
            tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp)
          have hst : st ≤ e := skipM_le blk (tokendM blk (skipM blk p e) e) e hte_s
          have hnil : tokens (bytesOf blk (tokendM blk (skipM blk p e) e) e) = [] := by
            rw [tokens_dropWhile_space,
              bytesOf_dropWhile blk (tokendM blk (skipM blk p e) e) e hte_s]
            exact hrest.trans hts
          have hskip : st = e := by
            by_contra hne
            have hne' : ¬ e ≤ st := by omega
            have hparts := tokens_line_parts blk (tokendM blk (skipM blk p e) e) e hte_s hne'
            rw [hnil] at hparts
            cases hparts
          have hsst : sSt blk σ (tokendM blk (skipM blk p e) e) e = σ := by
            unfold sSt
            dsimp only
            rw [show skipM blk (tokendM blk (skipM blk p e) e) e = e from hskip]
            simp
          rw [hlm, hsst]
          rw [show fbParseTokens tess fb [k] = fb by
            simpa [hkv] using fbParseTokens_s_nil tess fb]
          refine ⟨rfl, ?_⟩
          simpa [recTopoRun] using hrel
      | cons t0 ts0 =>
          have hkw : kwM blk Gen.literals (skipM blk p e)
              (tokendM blk (skipM blk p e) e) 42 1 = true :=
            (kwM_s_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
          have hlm := lineM_s_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkw
          let st := skipM blk (tokendM blk (skipM blk p e) e) e
          have hst : st ≤ e := skipM_le blk (tokendM blk (skipM blk p e) e) e
            (tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp))
          have hte_s : tokendM blk (skipM blk p e) e ≤ e :=
            tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp)
          have htokst : tokens (bytesOf blk (tokendM blk (skipM blk p e) e) e) = t0 :: ts0 := by
            rw [tokens_dropWhile_space,
              bytesOf_dropWhile blk (tokendM blk (skipM blk p e) e) e
                (tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp))]
            exact hrest.trans hts
          have hnotendst : e ≤ skipM blk (tokendM blk (skipM blk p e) e) e → False := by
            intro hle
            have hnil := tokens_line_nil blk (tokendM blk (skipM blk p e) e) e hte_s hle
            rw [htokst] at hnil
            cases hnil
          have hsst := sSt_eq_parseSg blk (tokendM blk (skipM blk p e) e) e σ hte_s he
            hnotendst htokst
          rw [hlm, hsst]
          have hfb : fbParseTokens tess fb (k :: t0 :: ts0) =
              { fb with curSg := parseSg (t0 :: ts0) } := by
            simp [fbParseTokens, hkv]
          rw [hfb]
          simp only [RecTopoRel] at hrel ⊢
          repeat' constructor <;> simp_all
    · -- usemtl
      have hkv : k = kw "usemtl" := (tokCode_eq_10).1 hcode_def
      have hkw : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 44 6 = true :=
        (kwM_usemtl_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_usemtl_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkw
      let st := skipM blk (tokendM blk (skipM blk p e) e) e
      have hst : st ≤ e := skipM_le blk (tokendM blk (skipM blk p e) e) e
        (tokendM_le blk (skipM blk p e) e (skipM_le blk p e hp))
      have hpst : st ≤ rtrimM blk st e := downTo_ge _ _ _ hst
      rw [hlm, recTopoRun_cons]
      simp only [recTopoRun_nil, recTopoStep_usemtl, st, hpst]
      have hfb : fbParseTokens tess fb (k :: ts) =
          { fb with curMat := ((fb.mats.findIdx? (· = nameOfBytes
              (bytesOf blk st (rtrimM blk st e)))).map Int.ofNat).getD (-1) } := by
        simp [fbParseTokens, hkv, hrest, st, nameOfBytes_skip_rtrim blk st e hst]
      rw [hfb]
      simp only [RecTopoRel] at hrel ⊢
      repeat' constructor <;> simp_all [evSt, st]
    · -- mtllib
      have hkv : k = kw "mtllib" := (tokCode_eq_11).1 hcode_def
      have hkw : kwM blk Gen.literals (skipM blk p e)
          (tokendM blk (skipM blk p e) e) 51 6 = true :=
        (kwM_mtllib_iff blk _ _ (tokendM_ge blk _ _)).2 (by rw [hk, hkv])
      have hlm := lineM_mtllib_of_kw blk p e σ LV LA LL hp hroom hnotend hnotcomment hkw
      rw [hlm, recTopoRun_cons, recTopoStep_mtllib]
      have hfb : fbParseTokens tess fb (k :: ts) = fb := by
        simp [fbParseTokens, hkv]
      rw [hfb]
      simp only [RecTopoRel] at hrel ⊢
      repeat' constructor <;> simp_all [evSt]

theorem toks_slash_cond_of_tokens (blk : Block) (q e : Nat)
    (hq : q ≤ e) (he : e ≤ blk.length) (hat : AtTok blk q e)
    (h : ∀ u ∈ tokens (bytesOf blk q e), ∀ j, j + 1 < u.length →
      u[j]? = some 47 → u[j + 1]? ≠ some 47) :
    ∀ t ∈ toks blk q e,
      t.1 < t.2 ∧ t.2 ≤ blk.length ∧ AtTok blk t.1 t.2 ∧
      (∀ k, t.1 + 1 ≤ k → k < t.2 → isSp (bAt blk k) = false) ∧
      (∀ k, t.1 ≤ k → k + 1 < t.2 → bAt blk k = 47 → bAt blk (k + 1) ≠ 47) := by
  have hbytes := toks_bytes_atTok blk q e hq he hat
  intro t ht
  have hs := toks_span_ok blk q e hq he t ht
  rcases hs with ⟨hlt, hte, hbl, hAt, hnoblank, hqt⟩
  refine ⟨hlt, hbl, hAt, hnoblank, ?_⟩
  intro j hj1 hj2 h47
  have hmem : bytesOf blk t.1 t.2 ∈ tokens (bytesOf blk q e) := by
    have hm : bytesOf blk t.1 t.2 ∈ (toks blk q e).map (fun u => bytesOf blk u.1 u.2) :=
      List.mem_map.mpr ⟨t, ht, rfl⟩
    rw [hbytes] at hm
    exact hm
  have hjlt : j < t.2 := by omega
  have hget : (bytesOf blk t.1 t.2)[j - t.1]? = some 47 := by
    rw [bytesOf_get blk t.1 t.2 (j - t.1) (by omega)]
    have hidx : t.1 + (j - t.1) = j := by omega
    rw [hidx, h47]
  have hne := h (bytesOf blk t.1 t.2) hmem (j - t.1) (by
    rw [bytesOf_length]
    omega) hget
  intro hnext
  apply hne
  rw [bytesOf_get blk t.1 t.2 (j - t.1 + 1) (by omega)]
  have hidx : t.1 + (j - t.1 + 1) = j + 1 := by omega
  rw [hidx]
  rw [hnext]

theorem lineM_topo (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (tess : List Idx → List Tri) (a : RecTopo) (fb : FB) (ts : List RawBytes)
    (hp : p ≤ e) (he : e ≤ blk.length)
    (htok : tokens (bytesOf blk p e) = ts)
    (hline : TopoLineOK ts)
    (hcond : ∀ k rest, ts = k :: rest → k = kw "f" → LineHCondAt blk p e)
    (hnv : σ.nv < 2147483648) (hnvt : σ.nvt < 2147483648) (hnvn : σ.nvn < 2147483648)
    (hsg : σ.sg < 4294967296)
    (hrel : RecTopoRel σ a fb) (hok : (lineM blk p e σ LV LA LL).1 = true) :
    let r := lineM blk p e σ LV LA LL
    r.1 = true ∧ RecTopoRel r.2.1 (recTopoRun blk tess r.2.2 a) (fbParseTokens tess fb ts) := by
  have hroom : ¬ (LL < e - p ∨ 2 ^ 30 < e - p) := by
    intro hr
    have hlm : lineM blk p e σ LV LA LL = (false, { σ with err := 7 }, []) := by
      unfold lineM
      dsimp only
      rw [if_pos hr]
    rw [hlm] at hok
    simp at hok
  cases hts : ts with
  | nil =>
      have hend : e ≤ skipM blk p e := by
        by_contra hne
        have hparts := tokens_line_parts blk p e hp hne
        rw [htok, hts] at hparts
        cases hparts
      have hlm : lineM blk p e σ LV LA LL = (true, σ, []) := by
        unfold lineM
        dsimp only
        rw [if_neg hroom, if_pos hend]
      rw [hlm]
      have hfb : fbParseTokens tess fb [] = fb := by
        simp [fbParseTokens]
      rw [hfb]
      exact ⟨rfl, by simpa [recTopoRun] using hrel⟩
  | cons k ts =>
      exact lineM_topo_cons blk p e σ LV LA LL tess a fb k ts hp he
        (by simpa [hts] using htok) (by simpa [hts] using hline)
        (fun hkf => hcond k ts (by simpa [hts] using htok) hkf)
        hnv hnvt hnvn hsg hrel hok

open Obj.C.Proofs in
/-- The complete accepted-line condition used by the parse-loop fold: the
    ordinary `TopoLineOK` predicate plus the per-token slash condition needed by
    face records. -/
def LineTopoOKAt (blk : Block) (p e : Nat) : Prop :=
  TopoLineOK (tokens (bytesOf blk p e))

open Obj.C.Proofs in
set_option maxHeartbeats 2000000 in
theorem parseLoop_topo (blk : Block) (len LV LA LL i : Nat) (σ : CSt)
    (tess : List Idx → List Tri) (a : RecTopo) (fb : FB)
    (hi : i ≤ len) (he : len ≤ blk.length)
    (hrel : RecTopoRel σ a fb)
    (hnumv : σ.nv + (lineIndexAux blk i len).length < 2147483648)
    (hnumvt : σ.nvt + (lineIndexAux blk i len).length < 2147483648)
    (hnumvn : σ.nvn + (lineIndexAux blk i len).length < 2147483648)
    (hsg : σ.sg < 4294967296) (herr : σ.err < 4294967296)
    (hok : (parseLoop blk len LV LA LL i σ).1 = true)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk i len → LineTopoOKAt blk p (p + l)) :
    RecTopoRel (parseLoop blk len LV LA LL i σ).2.1
      (recTopoRun blk tess (parseLoop blk len LV LA LL i σ).2.2 a)
      (((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl (fbParseTokens tess) fb) := by
  induction hd : len - i using Nat.strongRecOn generalizing i σ a fb with
  | _ d ih =>
    by_cases hit : i < len
    · let e := nextEolFrom blk i len
      have hie : i ≤ e := nextEolFrom_ge (by omega)
      have hel : e ≤ len := nextEolFrom_le (by omega)
      let σ1 : CSt := { σ with line := σ.line + 1 }
      have hrel1 : RecTopoRel σ1 a fb := by simpa [RecTopoRel, σ1] using hrel
      have hnumv' : σ1.nv + (lineIndexAux blk i len).length < 2147483648 := by simpa [σ1] using hnumv
      have hnumvt' : σ1.nvt + (lineIndexAux blk i len).length < 2147483648 := by simpa [σ1] using hnumvt
      have hnumvn' : σ1.nvn + (lineIndexAux blk i len).length < 2147483648 := by simpa [σ1] using hnumvn
      have hmemhead : (i, e - i) ∈ lineIndexAux blk i len := by
        rw [lineIndexAux_cons (b := blk) (i := i) (len := len) hit]
        exact List.mem_cons_self
      have hlineHead := hlines i (e - i) hmemhead
      have hei : i + (e - i) = e := by omega
      have hcondHead : ∀ k rest, tokens (bytesOf blk i e) = k :: rest →
          k = kw "f" → LineHCondAt blk i e := by
        intro k rest htokline hkf
        have hte : tokendM blk (skipM blk i e) e ≤ e :=
          tokendM_le blk (skipM blk i e) e (skipM_le blk i e hie)
        have hst : skipM blk (tokendM blk (skipM blk i e) e) e ≤ e :=
          skipM_le blk (tokendM blk (skipM blk i e) e) e hte
        intro t ht
        have hs := toks_span_ok blk (skipM blk (tokendM blk (skipM blk i e) e) e) e hst (by omega) t ht
        rcases hs with ⟨hlt, hte', hbl, hat, hnoblank, hq⟩
        exact ⟨hlt, hbl, hat, hnoblank⟩
      let r := lineM blk i e σ1 LV LA LL
      have hokhead : r.1 = true := by
        by_contra hf
        have hf' : r.1 = false := by simpa using hf
        have hfalse : (lineM blk i (nextEolFrom blk i len)
            { σ with line := σ.line + 1 } LV LA LL).1 = false := by
          simpa [r, e, σ1] using hf'
        have hc := hok
        rw [parseLoop_step blk len LV LA LL i σ hit] at hc
        simp [hfalse] at hc
      have hokhead' : (lineM blk i (nextEolFrom blk i len)
          { σ with line := σ.line + 1 } LV LA LL).1 = true := by
        simpa [r, e, σ1] using hokhead
      have hhead := lineM_topo blk i e σ1 LV LA LL tess a fb
        (tokens (bytesOf blk i e)) hie (by omega) rfl
        (by simpa [LineTopoOKAt, e, hei] using hlineHead)
        hcondHead (by omega) (by omega) (by omega) hsg hrel1 hokhead
      have hoktail : (parseLoop blk len LV LA LL (nextStart blk e len) r.2.1).1 = true := by
        have hc := hok
        rw [parseLoop_step blk len LV LA LL i σ hit] at hc
        rw [if_pos hokhead'] at hc
        simpa [r] using hc
      have hnextle : nextStart blk e len ≤ len := (nextStart_gt blk i len hit).2
      have hnextgt : i < nextStart blk e len := (nextStart_gt blk i len hit).1
      have hns : nextStart blk e len ≤ len := hnextle
      by_cases hge : e ≥ len
      · have heq : e = len := by omega
        have hnslen : nextStart blk e len = len := by
          unfold nextStart
          rw [if_pos hge]
        rw [parseLoop_step blk len LV LA LL i σ hit, if_pos hokhead, hnslen,
          parseLoop_stop blk len LV LA LL len r.2.1 (by omega)]
        have hbreak := lineIndexAux_break_decomp blk hit hge
        rw [hbreak]
        simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          List.append_nil]
        have hhead' : RecTopoRel r.2.1 (recTopoRun blk tess r.2.2 a)
            (fbParseTokens tess fb (tokens (bytesOf blk i e))) := hhead.2
        have htokline : tokens (bytesOf blk i (i + (len - i))) = tokens (bytesOf blk i e) := by
          congr 2
          omega
        simpa [r, e, σ1, htokline, heq] using hhead'
      · have hns_eq : nextStart blk e len = crlfNext blk e len + 1 := by
          unfold nextStart
          rw [if_neg hge]
        have hdecomp := lineIndexAux_step_decomp blk hit hge
        have hdecompNext : lineIndexAux blk i len =
            (i, e - i) :: lineIndexAux blk (nextStart blk e len) len := by
          rw [hns_eq]
          exact hdecomp
        have hlengthTail : (lineIndexAux blk (nextStart blk e len) len).length =
            (lineIndexAux blk i len).length - 1 := by
          rw [hdecompNext]
          simp
        have hlinesTail : ∀ p l, (p, l) ∈ lineIndexAux blk (nextStart blk e len) len →
            LineTopoOKAt blk p (p + l) := by
          intro p l hp
          apply hlines p l
          rw [hdecompNext]
          exact List.mem_cons_of_mem _ hp
        have hgrow := (lineM_grow blk i e σ1 LV LA LL hie hsg herr).1
        have hgnv : r.2.1.nv ≤ σ1.nv + 1 := by simpa [r] using hgrow.2.2.2.2.2.1
        have hgnvt : r.2.1.nvt ≤ σ1.nvt + 1 := by simpa [r] using hgrow.2.2.2.2.2.2.1
        have hgnvn : r.2.1.nvn ≤ σ1.nvn + 1 := by simpa [r] using hgrow.2.2.2.2.2.2.2.1
        have hgsg : r.2.1.sg < 4294967296 := by
          simpa [r] using hgrow.2.2.2.2.2.2.2.2.2.2.2.1
        have hgerr : r.2.1.err < 4294967296 := by
          simpa [r] using hgrow.2.2.2.2.2.2.2.2.2.2.2.2
        have hlen' : (lineIndexAux blk (nextStart blk e len) len).length + 1 =
            (lineIndexAux blk i len).length := by
          have hlen := hlengthTail
          have hLpos : 0 < (lineIndexAux blk i len).length := lineIndexAux_length_pos blk hit
          omega
        have hnumvTail : r.2.1.nv + (lineIndexAux blk (nextStart blk e len) len).length < 2147483648 := by
          have hbase := hnumv'
          omega
        have hnumvtTail : r.2.1.nvt + (lineIndexAux blk (nextStart blk e len) len).length < 2147483648 := by
          have hbase := hnumvt'
          omega
        have hnumvnTail : r.2.1.nvn + (lineIndexAux blk (nextStart blk e len) len).length < 2147483648 := by
          have hbase := hnumvn'
          omega
        have ih' := ih (len - nextStart blk e len) (by omega)
          (nextStart blk e len) r.2.1 (recTopoRun blk tess r.2.2 a)
          (fbParseTokens tess fb (tokens (bytesOf blk i e)))
          hnextle hhead.2 hnumvTail hnumvtTail hnumvnTail hgsg hgerr hoktail hlinesTail rfl
        rw [parseLoop_step blk len LV LA LL i σ hit, if_pos hokhead',
          hdecompNext]
        simp only [List.map_cons, List.foldl_cons]
        have hrunapp : recTopoRun blk tess
            (r.2.2 ++ (parseLoop blk len LV LA LL (nextStart blk e len) r.2.1).2.2) a =
            recTopoRun blk tess (parseLoop blk len LV LA LL (nextStart blk e len) r.2.1).2.2
              (recTopoRun blk tess r.2.2 a) := recTopoRun_append blk tess r.2.2 _ a
        rw [hrunapp]
        simpa [r, e, σ1, hei] using ih'
    · have hstop : len ≤ i := by omega
      rw [parseLoop_stop blk len LV LA LL i σ hstop,
        lineIndexAux_nil (b := blk) (i := i) (len := len) (not_lt.mpr hstop)]
      simpa [recTopoRun] using hrel

end Obj.Core

namespace Obj
open Obj.Core

theorem foldl_tokens_dropTrailingEmpty (f : FB → List RawBytes → FB) (fb : FB)
    (hempty : ∀ fb, f fb [] = fb) (ls : List (List Nat)) :
    ((dropTrailingEmpty ls).map tokens).foldl f fb =
      (ls.map tokens).foldl f fb := by
  induction ls generalizing fb with
  | nil => rfl
  | cons l ls ih =>
      cases ls with
      | nil =>
          by_cases hl : l.isEmpty
          · have hnil : l = [] := by
              cases l with
              | nil => rfl
              | cons a as => simp at hl
            subst l
            simp [dropTrailingEmpty, tokens, splitBy, hempty]
          · simp [dropTrailingEmpty, hl]
      | cons m ms =>
          simp only [dropTrailingEmpty, List.map_cons, List.foldl_cons]
          exact ih (f fb (tokens l))

/-- CR/LF-aware reference parser: the same fold as `parseObj`, but over the
    CR-aware line splitter that matches the C core's line boundaries. -/
def parseObjCR (tess : List Idx → List Tri) (mats : List RawBytes) (triangulate : Bool)
    (input : RawBytes) : List Shape :=
  let b := ((splitLinesCR input).map tokens).foldl (parseTokens tess)
    (Builder.init mats triangulate)
  (finalize b).shapes

/-- Fast-builder version of `parseObjCR`. -/
def parseObjFCR (tess : List Idx → List Tri) (mats : List RawBytes) (triangulate : Bool)
    (input : RawBytes) : List Shape :=
  let fb := ((splitLinesCR input).map tokens).foldl (fbParseTokens tess)
    (FB.init mats triangulate)
  (fbFinalize fb).shapes

theorem parseObjFCR_eq (tess : List Idx → List Tri) (mats : List RawBytes)
    (triangulate : Bool) (input : RawBytes) :
    parseObjFCR tess mats triangulate input = parseObjCR tess mats triangulate input := by
  unfold parseObjFCR parseObjCR
  have h := Sim.foldl_parseTokens_sim tess ((splitLinesCR input).map tokens) _ _
    (Sim.init mats triangulate)
  have hf := Sim.finalize_sim _ _ h
  rcases hf with ⟨-, -, -, -, -, -, -, -, hshapes, -⟩
  exact hshapes

end Obj

namespace Obj.Core
open Obj Obj.C
open Obj.C.Proofs

theorem parseM_topo_eq_parseObj (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (hi : bomSkip blk len ≤ len) (he : len ≤ blk.length)
    (hnocr : ∀ k, bomSkip blk len ≤ k → k < len → bAt blk k = 13 →
      k + 1 < len ∧ bAt blk (k + 1) = 10)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hnum : (lineIndexAux blk (bomSkip blk len) len).length < 2147483648)
    (hok : (parseLoop blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap)).1 = true) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObj tess mats tri (bytesOf blk (bomSkip blk len) len) := by
  let i := bomSkip blk len
  let input := bytesOf blk i len
  let rs := (parseLoop blk len LV LA LL i (coreInit vb lb lo outv cap)).2.2
  let a0 := RecTopo.init mats tri
  let fb0 := FB.init mats tri
  have hrel0 : RecTopoRel (coreInit vb lb lo outv cap) a0 fb0 := by
    simp [a0, fb0, coreInit, RecTopo.init, FB.init, RecTopoRel]
  have hnumv : (coreInit vb lb lo outv cap).nv + (lineIndexAux blk i len).length < 2147483648 := by
    simpa [coreInit, i] using hnum
  have hnumvt : (coreInit vb lb lo outv cap).nvt + (lineIndexAux blk i len).length < 2147483648 := by
    simpa [coreInit, i] using hnum
  have hnumvn : (coreInit vb lb lo outv cap).nvn + (lineIndexAux blk i len).length < 2147483648 := by
    simpa [coreInit, i] using hnum
  have hloop := parseLoop_topo blk len LV LA LL i (coreInit vb lb lo outv cap) tess a0 fb0
    hi he hrel0 hnumv hnumvt hnumvn (by simp [coreInit]) (by simp [coreInit]) (by simpa [i] using hok)
    (by simpa [i] using hlines)
  have hfin := RecTopoRel.finalize hloop
  have hshape := hfin.2.2.2.2.1
  have haux := lineIndexAux_bytes blk i len hi he hnocr
  have hmap := congrArg (List.map tokens) haux
  have hfold := foldl_tokens_dropTrailingEmpty (fbParseTokens tess) fb0
    (by intro fb; simp [fbParseTokens]) (splitLines (bytesOf blk i len))
  calc
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri
        = (recTopoRun blk tess rs a0).shapes := by
          simp [FullScene.toShapes, decodeFullScene_stream, parseM, rs, i, a0]
    _ = (fbFinalize (recTopoRun blk tess rs a0).fb).shapes := by
          simp [RecTopo.shapes, a0]
    _ = (fbFinalize (((lineIndexAux blk i len).map
          (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl
          (fbParseTokens tess) fb0)).shapes := by
          simpa [a0, fb0, rs, i] using hshape
    _ = (fbFinalize ((((lineIndexAux blk i len).map
          (fun p => bytesOf blk p.1 (p.1 + p.2))).map tokens).foldl
          (fbParseTokens tess) fb0)).shapes := by
          rw [List.map_map]
          rfl
    _ = (fbFinalize (((dropTrailingEmpty (splitLines input)).map tokens).foldl
          (fbParseTokens tess) fb0)).shapes := by
          rw [hmap]
    _ = (fbFinalize (((splitLines input).map tokens).foldl
          (fbParseTokens tess) fb0)).shapes := by
          rw [hfold]
    _ = (fbFinalize (((splitLinesTR input).map tokens).foldl
          (fbParseTokens tess) fb0)).shapes := by
          rw [splitLinesTR_eq]
    _ = parseObjF tess mats tri input := by
          rfl
    _ = parseObj tess mats tri input := parseObjF_eq tess mats tri input

/-- CR/LF-aware topology theorem: no CRLF-only assumption on the input.
    The reference parse is `parseObjCR`, whose line boundaries match the C
    line index (CRLF is one separator; a lone CR is a separator). -/
theorem parseM_topo_eq_parseObjCR (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (hi : bomSkip blk len ≤ len) (he : len ≤ blk.length)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hnum : (lineIndexAux blk (bomSkip blk len) len).length < 2147483648)
    (hok : (parseLoop blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap)).1 = true) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObjCR tess mats tri (bytesOf blk (bomSkip blk len) len) := by
  let i := bomSkip blk len
  let input := bytesOf blk i len
  let rs := (parseLoop blk len LV LA LL i (coreInit vb lb lo outv cap)).2.2
  let a0 := RecTopo.init mats tri
  let fb0 := FB.init mats tri
  have hrel0 : RecTopoRel (coreInit vb lb lo outv cap) a0 fb0 := by
    simp [a0, fb0, coreInit, RecTopo.init, FB.init, RecTopoRel]
  have hnumv : (coreInit vb lb lo outv cap).nv + (lineIndexAux blk i len).length < 2147483648 := by
    simpa [coreInit, i] using hnum
  have hnumvt : (coreInit vb lb lo outv cap).nvt + (lineIndexAux blk i len).length < 2147483648 := by
    simpa [coreInit, i] using hnum
  have hnumvn : (coreInit vb lb lo outv cap).nvn + (lineIndexAux blk i len).length < 2147483648 := by
    simpa [coreInit, i] using hnum
  have hloop := parseLoop_topo blk len LV LA LL i (coreInit vb lb lo outv cap) tess a0 fb0
    hi he hrel0 hnumv hnumvt hnumvn (by simp [coreInit]) (by simp [coreInit]) (by simpa [i] using hok)
    (by simpa [i] using hlines)
  have hfin := RecTopoRel.finalize hloop
  have hshape := hfin.2.2.2.2.1
  calc
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri
        = (recTopoRun blk tess rs a0).shapes := by
          simp [FullScene.toShapes, decodeFullScene_stream, parseM, rs, i, a0]
    _ = (fbFinalize (recTopoRun blk tess rs a0).fb).shapes := by
          simp [RecTopo.shapes, a0]
    _ = (fbFinalize (((lineIndexAux blk i len).map
          (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl
          (fbParseTokens tess) fb0)).shapes := by
          simpa [a0, fb0, rs, i] using hshape
    _ = (fbFinalize (((splitLinesCR input).map tokens).foldl
          (fbParseTokens tess) fb0)).shapes := by
          rw [lineIndexAux_fold_cr blk i len hi he (fbParseTokens tess) (by intro fb; rfl) fb0]
    _ = parseObjFCR tess mats tri input := by
          rfl
    _ = parseObjCR tess mats tri input := parseObjFCR_eq tess mats tri input

/-- A failing `lineM` always records a nonzero error. -/
theorem lineM_false_err (blk : Block) (p e : Nat) (σ : CSt) (LV LA LL : Nat)
    (h : (lineM blk p e σ LV LA LL).1 = false) :
    (lineM blk p e σ LV LA LL).2.1.err ≠ 0 := by
  unfold lineM at h ⊢
  dsimp only at h ⊢
  generalize hcode : kwCodeM blk (skipM blk p e) (tokendM blk (skipM blk p e) e) = code at h ⊢
  have hle : code ≤ 11 := by
    rw [← hcode]
    exact kwCodeM_le blk (skipM blk p e) (tokendM blk (skipM blk p e) e)
  interval_cases code <;>
    simp only [vM, fM, lM, vwM] at h ⊢ <;>
    split_ifs at *
  all_goals
    repeat' (first | split at h | fail)
    all_goals simp_all

/-- A failing `parseLoop` always carries a nonzero error. -/
theorem parseLoop_false_err (blk : Block) (len LV LA LL i : Nat) (σ : CSt)
    (h : (parseLoop blk len LV LA LL i σ).1 = false) :
    (parseLoop blk len LV LA LL i σ).2.1.err ≠ 0 := by
  induction hd : len - i using Nat.strongRecOn generalizing i σ with
  | _ d ih =>
    by_cases hi : i < len
    · let r := lineM blk i (nextEolFrom blk i len) { σ with line := σ.line + 1 } LV LA LL
      by_cases hr : r.1 = true
      · have htail : (parseLoop blk len LV LA LL
            (nextStart blk (nextEolFrom blk i len) len) r.2.1).1 = false := by
          have hc := h
          rw [parseLoop_step blk len LV LA LL i σ hi, if_pos hr] at hc
          simpa [r] using hc
        have := ih (len - nextStart blk (nextEolFrom blk i len) len) (by
          have := (nextStart_gt blk i len hi).1
          omega) (nextStart blk (nextEolFrom blk i len) len) r.2.1 htail rfl
        simpa [parseLoop_step, hi, hr, r] using this
      · have hr' : r.1 = false := by simpa using hr
        have hlineerr := lineM_false_err blk i (nextEolFrom blk i len)
          { σ with line := σ.line + 1 } LV LA LL (by simpa [r] using hr')
        simpa [parseLoop_step, hi, hr, r] using hlineerr
    · have hstop : len ≤ i := by omega
      rw [parseLoop_stop blk len LV LA LL i σ hstop] at h
      cases h

/-- `parseM` success code zero implies `parseLoop` success. -/
theorem parseLoop_ok_of_parseM_zero (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat)
    (h : (parseM blk len LV LA LL vb lb lo outv cap).1 = 0) :
    (parseLoop blk len LV LA LL (bomSkip blk len) (coreInit vb lb lo outv cap)).1 = true := by
  unfold parseM at h
  dsimp only at h
  split at h
  · assumption
  · rename_i hnot
    have herr := parseLoop_false_err blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap) (by simpa using hnot)
    omega

/-- The BOM skip never advances past the input. -/
theorem bomSkip_le (blk : Block) (len : Nat) : bomSkip blk len ≤ len := by
  unfold bomSkip skipBomVal isBom
  split <;> simp_all <;> omega

/-- Variant of `parseM_topo_eq_parseObj` that bounds the input length instead of
    the derived line count.  The line count bound follows from
    `lineIndexAux_length_le`. -/
theorem parseM_topo_eq_parseObj_of_len (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (hi : bomSkip blk len ≤ len) (he : len ≤ blk.length)
    (hlen31 : len < 2147483648)
    (hnocr : ∀ k, bomSkip blk len ≤ k → k < len → bAt blk k = 13 →
      k + 1 < len ∧ bAt blk (k + 1) = 10)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hok : (parseLoop blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap)).1 = true) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObj tess mats tri (bytesOf blk (bomSkip blk len) len) := by
  apply parseM_topo_eq_parseObj blk len LV LA LL vb lb lo outv cap tess mats tri
    hi he hnocr hlines ?_ hok
  have hle := lineIndexAux_length_le (b := blk) (i := bomSkip blk len) (len := len) hi
  omega

/-- Input-length version with the BOM bound discharged automatically. -/
theorem parseM_topo_eq_parseObj_all (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (he : len ≤ blk.length) (hlen31 : len < 2147483648)
    (hnocr : ∀ k, bomSkip blk len ≤ k → k < len → bAt blk k = 13 →
      k + 1 < len ∧ bAt blk (k + 1) = 10)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hok : (parseLoop blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap)).1 = true) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObj tess mats tri (bytesOf blk (bomSkip blk len) len) :=
  parseM_topo_eq_parseObj_of_len blk len LV LA LL vb lb lo outv cap tess mats tri
    (bomSkip_le blk len) he hlen31 hnocr hlines hok

/-- Topology theorem taking the public `parseM` success code (`0`) instead of
    exposing `parseLoop`'s Boolean. -/
theorem parseM_topo_eq_parseObj_of_code (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (he : len ≤ blk.length) (hlen31 : len < 2147483648)
    (hnocr : ∀ k, bomSkip blk len ≤ k → k < len → bAt blk k = 13 →
      k + 1 < len ∧ bAt blk (k + 1) = 10)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hcode : (parseM blk len LV LA LL vb lb lo outv cap).1 = 0) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObj tess mats tri (bytesOf blk (bomSkip blk len) len) :=
  parseM_topo_eq_parseObj_of_len blk len LV LA LL vb lb lo outv cap tess mats tri
    (bomSkip_le blk len) he hlen31 hnocr hlines
    (parseLoop_ok_of_parseM_zero blk len LV LA LL vb lb lo outv cap hcode)

/-- CR/LF-aware variant of `parseM_topo_eq_parseObj_of_len`. -/
theorem parseM_topo_eq_parseObjCR_of_len (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (hi : bomSkip blk len ≤ len) (he : len ≤ blk.length)
    (hlen31 : len < 2147483648)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hok : (parseLoop blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap)).1 = true) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObjCR tess mats tri (bytesOf blk (bomSkip blk len) len) := by
  apply parseM_topo_eq_parseObjCR blk len LV LA LL vb lb lo outv cap tess mats tri
    hi he hlines ?_ hok
  have hle := lineIndexAux_length_le (b := blk) (i := bomSkip blk len) (len := len) hi
  omega

/-- CR/LF-aware variant with the BOM bound discharged automatically. -/
theorem parseM_topo_eq_parseObjCR_all (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (he : len ≤ blk.length) (hlen31 : len < 2147483648)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hok : (parseLoop blk len LV LA LL (bomSkip blk len)
      (coreInit vb lb lo outv cap)).1 = true) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObjCR tess mats tri (bytesOf blk (bomSkip blk len) len) :=
  parseM_topo_eq_parseObjCR_of_len blk len LV LA LL vb lb lo outv cap tess mats tri
    (bomSkip_le blk len) he hlen31 hlines hok

/-- CR/LF-aware variant taking the public `parseM` success code. -/
theorem parseM_topo_eq_parseObjCR_of_code (blk : Block) (len LV LA LL vb lb lo : Nat)
    (outv : Val) (cap : Nat) (tess : List Idx → List Tri)
    (mats : List RawBytes) (tri : Bool)
    (he : len ≤ blk.length) (hlen31 : len < 2147483648)
    (hlines : ∀ p l, (p, l) ∈ lineIndexAux blk (bomSkip blk len) len →
      LineTopoOKAt blk p (p + l))
    (hcode : (parseM blk len LV LA LL vb lb lo outv cap).1 = 0) :
    (decodeFullScene (parseM blk len LV LA LL vb lb lo outv cap).2.1).toShapes
        blk tess mats tri =
      parseObjCR tess mats tri (bytesOf blk (bomSkip blk len) len) :=
  parseM_topo_eq_parseObjCR_of_len blk len LV LA LL vb lb lo outv cap tess mats tri
    (bomSkip_le blk len) he hlen31 hlines
    (parseLoop_ok_of_parseM_zero blk len LV LA LL vb lb lo outv cap hcode)

end Obj.Core
