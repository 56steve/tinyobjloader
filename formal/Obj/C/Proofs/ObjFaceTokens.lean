import Obj.C.Proofs.ObjNextToken
import Obj.HandleFModel
namespace Obj.C.Proofs
open Obj.C Obj

/-- If `skipStop` stops before the slice end, the following token is non-empty:
    the non-space `takeWhile` at `stop` starts with a non-space byte. -/
theorem tokEnd_gt_skipStop (bytes : Block) (pos e : Nat)
    (hpos : pos ≤ e) (he : e ≤ bytes.length)
    (hlt : skipStop (bytes.take e) pos < e) :
    skipStop (bytes.take e) pos < tokEnd (bytes.take e) (skipStop (bytes.take e) pos) := by
  let bs := bytes.take e
  let sp := (bs.drop pos).takeWhile (fun b => scanSpace b.toNat)
  have hbslen : bs.length = e := by simp [bs, List.length_take, he]
  have hsp : skipStop bs pos = pos + sp.length := rfl
  have hsl : sp.length < (bs.drop pos).length := by
    have := hlt
    rw [hsp] at this
    simp only [List.length_drop, hbslen] at this ⊢
    omega
  obtain ⟨b, hb, hsb⟩ := tw_boundary (fun b : UInt8 => scanSpace b.toNat) (bs.drop pos) hsl
  let stop := skipStop bs pos
  have hstop : stop = pos + sp.length := rfl
  have hdrop : bs.drop stop = (bs.drop pos).drop sp.length := by
    rw [hstop, List.drop_drop]
  have hhead : (bs.drop stop).head? = some b := by
    rw [hdrop, List.head?_drop]; exact hb
  have hns : (!scanSpace b.toNat) = true := by simpa using hsb
  cases htail : bs.drop stop with
  | nil => simp [htail] at hhead
  | cons c cs =>
    have hc : c = b := by simpa [htail] using hhead
    subst hc
    have hlen : 1 ≤ ((bs.drop stop).takeWhile (fun x : UInt8 => !scanSpace x.toNat)).length := by
      rw [htail]
      simp [List.takeWhile_cons, hns]
    have hltlen : stop < tokEnd bs stop := by
      unfold tokEnd
      omega
    simpa [bs, stop] using hltlen


theorem skipStop_ge (bytes : Block) (pos : Nat) : pos ≤ skipStop bytes pos := by
  unfold skipStop; omega

theorem tokEnd_ge_stop (bytes : Block) (stop : Nat) : stop ≤ tokEnd bytes stop := by
  unfold tokEnd; omega

/-- Fuel-based token-start stream: at most `k` tokens from `pos` in
    `bytes.take e`. -/
def tokenStartsFuel : Nat → Block → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | k + 1, bytes, pos, e =>
      if h : skipStop (bytes.take e) pos < e then
        let stop := skipStop (bytes.take e) pos
        stop :: tokenStartsFuel k bytes (tokEnd (bytes.take e) stop) e
      else []

theorem tokenStartsFuel_ge (k : Nat) (bytes : Block) (pos e : Nat) :
    ∀ s ∈ tokenStartsFuel k bytes pos e, pos ≤ s := by
  induction k generalizing pos with
  | zero => intro s hs; simp [tokenStartsFuel] at hs
  | succ k ih =>
    intro s hs
    simp only [tokenStartsFuel] at hs
    by_cases h : skipStop (bytes.take e) pos < e
    · simp only [h, dif_pos] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact skipStop_ge (bytes.take e) pos
      · have hge := ih (tokEnd (bytes.take e) (skipStop (bytes.take e) pos)) s hs
        have h1 : pos ≤ skipStop (bytes.take e) pos := skipStop_ge _ _
        have h2 : skipStop (bytes.take e) pos ≤ tokEnd (bytes.take e) (skipStop (bytes.take e) pos) :=
          tokEnd_ge_stop _ _
        omega
    · simp [h] at hs

theorem tokenStartsFuel_lt (k : Nat) (bytes : Block) (pos e : Nat) :
    ∀ s ∈ tokenStartsFuel k bytes pos e, s < e := by
  induction k generalizing pos with
  | zero => intro s hs; simp [tokenStartsFuel] at hs
  | succ k ih =>
    intro s hs
    simp only [tokenStartsFuel] at hs
    by_cases h : skipStop (bytes.take e) pos < e
    · simp only [h, dif_pos] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h
      · exact ih (tokEnd (bytes.take e) (skipStop (bytes.take e) pos)) s hs
    · simp [h] at hs

theorem tokenStartsFuel_length_le (k : Nat) (bytes : Block) (pos e : Nat) :
    (tokenStartsFuel k bytes pos e).length ≤ k := by
  induction k generalizing pos with
  | zero => simp [tokenStartsFuel]
  | succ k ih =>
    simp only [tokenStartsFuel]
    by_cases h : skipStop (bytes.take e) pos < e
    · simp only [h, dif_pos, List.length_cons]
      have := ih (tokEnd (bytes.take e) (skipStop (bytes.take e) pos))
      omega
    · simp [h]

theorem tokenStartsFuel_pairwise (k : Nat) (bytes : Block) (e : Nat) :
    ∀ pos, pos ≤ e → e ≤ bytes.length →
      List.Pairwise (· < ·) (tokenStartsFuel k bytes pos e) := by
  induction k with
  | zero => intro pos _ _; simp [tokenStartsFuel]
  | succ k ih =>
    intro pos hpos he
    simp only [tokenStartsFuel]
    by_cases h : skipStop (bytes.take e) pos < e
    · simp only [h, dif_pos]
      have hle : tokEnd (bytes.take e) (skipStop (bytes.take e) pos) ≤ e := by
        have hs : skipStop (bytes.take e) pos ≤ (bytes.take e).length :=
          skipStop_le (bytes.take e) pos (by simp [List.length_take, he]; omega)
        have := tokEnd_le (bytes.take e) (skipStop (bytes.take e) pos) hs
        simpa [List.length_take, he] using this
      refine List.pairwise_cons.mpr ⟨?_, ih _ hle he⟩
      intro s hs
      have hge := tokenStartsFuel_ge k bytes
        (tokEnd (bytes.take e) (skipStop (bytes.take e) pos)) e s hs
      have hgt := tokEnd_gt_skipStop bytes pos e hpos he h
      have h2 : skipStop (bytes.take e) pos ≤
          tokEnd (bytes.take e) (skipStop (bytes.take e) pos) := tokEnd_ge_stop _ _
      omega
    · simp [h]


theorem tokenStartsFuel_succ_nil (k : Nat) (bytes : Block) (pos e : Nat)
    (h : ¬ skipStop (bytes.take e) pos < e) :
    tokenStartsFuel (k + 1) bytes pos e = [] := by
  simp [tokenStartsFuel, h]

theorem tokenStartsFuel_succ_cons (k : Nat) (bytes : Block) (pos e : Nat)
    (h : skipStop (bytes.take e) pos < e) :
    tokenStartsFuel (k + 1) bytes pos e =
      skipStop (bytes.take e) pos ::
        tokenStartsFuel k bytes (tokEnd (bytes.take e) (skipStop (bytes.take e) pos)) e := by
  simp [tokenStartsFuel, h]

/-- Token byte slices corresponding to the fuel start stream. -/
def tokenSlicesFuel (k : Nat) (bytes : Block) (pos e : Nat) : List RawBytes :=
  (tokenStartsFuel k bytes pos e).map fun s =>
    (((bytes.take e).drop s).take (tokEnd (bytes.take e) s - s)).map UInt8.toNat

theorem tokenSlicesFuel_length (k : Nat) (bytes : Block) (pos e : Nat) :
    (tokenSlicesFuel k bytes pos e).length = (tokenStartsFuel k bytes pos e).length := by
  simp [tokenSlicesFuel]

theorem faceArityFuel_length (k : Nat) (bytes : Block) (pos e numv numvt numvn : Nat) :
    (handleFArity (tokenSlicesFuel k bytes pos e) numv numvt numvn).length =
      (tokenStartsFuel k bytes pos e).length := by
  simp [handleFArity, tokenSlicesFuel]

theorem faceArityFuel_ok (k : Nat) (bytes : Block) (pos e numv numvt numvn : Nat) :
    ∀ i ∈ handleFArity (tokenSlicesFuel k bytes pos e) numv numvt numvn, i.Ok :=
  handleFArity_ok (tokenSlicesFuel k bytes pos e) numv numvt numvn


/-- One `next_token` iteration for the face loop (token found). -/
theorem face_next_token_some (s : State) (cc bb tb lb e pos : Nat)
    (bytes tokblk lenblk : Block)
    (h1 : s.locals 1 = some (.ptr cc 0))
    (hne : cc ≠ bb) (hnt : tb ≠ cc) (hnt2 : tb ≠ bb)
    (hnl : lb ≠ cc) (hnl2 : lb ≠ bb) (hntl : lb ≠ tb)
    (hbb : s.mem bb = some bytes) (hcc : s.mem cc = some (curCell bb e pos))
    (htb : s.mem tb = some tokblk) (hlb : s.mem lb = some lenblk)
    (htl : tokblk.length = 8) (hll : lenblk.length = 8)
    (hpos : pos ≤ e) (he : e ≤ bytes.length)
    (hb32 : bb < 4294967295) (hlen32 : e < 4294967296)
    (hlt : skipStop (bytes.take e) pos < e) (hro : s.ro = false) :
    ∃ sc, ExS Gen.prog s
        (.call (some 5) 43 [(.var 1), (.const (.ptr tb 0)), (.const (.ptr lb 0))]) .normal sc ∧
      sc.locals 5 = some (.int ⟨8, false⟩ 1) ∧
      sc.mem cc = some (curCell bb e (tokEnd (bytes.take e) (skipStop (bytes.take e) pos))) ∧
      sc.mem tb = some (encodeLE 8 (ptrPack (.ptr bb (skipStop (bytes.take e) pos)))) ∧
      sc.mem lb = some (encodeLE 8 (tokEnd (bytes.take e) (skipStop (bytes.take e) pos) -
        skipStop (bytes.take e) pos)) ∧
      (∀ b, b ≠ cc → b ≠ tb → b ≠ lb → sc.mem b = s.mem b) := by
  have hargs : EvArgs Gen.prog s
      [(.var 1), (.const (.ptr tb 0)), (.const (.ptr lb 0))]
      [.ptr cc 0, .ptr tb 0, .ptr lb 0] :=
    EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil))
  obtain ⟨sc, hb, hmem⟩ := next_token_some s.mem cc bb tb lb bytes pos e tokblk lenblk
    hne hnt hnt2 hnl hnl2 hntl hbb hcc htb hlb htl hll hpos he hb32 hlen32 hlt
  have hb' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_next_token.params [.ptr cc 0, .ptr tb 0, .ptr lb 0],
        s.mem, s.ro⟩ Gen.tobj_next_token.body (.ret (some (.int ⟨8, false⟩ 1))) sc := by
    simpa [hro] using hb
  have hcall := ExS.call_dst (d := 5) (f := 43) (fn := Gen.tobj_next_token)
    hargs rfl (by simp [Gen.tobj_next_token]) hb'
  refine ⟨_, hcall, ?_, ?_, ?_, ?_, ?_⟩
  · -- local 5
    show ({ s with mem := sc.mem, locals := s.locals.upd 5 (.int ⟨8, false⟩ 1) } : State).locals 5 = _
    simp [Locals.upd]
  · show ({ s with mem := sc.mem, locals := s.locals.upd 5 (.int ⟨8, false⟩ 1) } : State).mem cc = _
    rw [hmem]; simp [Mem.upd, Ne.symm hnl, Ne.symm hnt]
  · show ({ s with mem := sc.mem, locals := s.locals.upd 5 (.int ⟨8, false⟩ 1) } : State).mem tb = _
    rw [hmem]; simp [Mem.upd, Ne.symm hntl]
  · show ({ s with mem := sc.mem, locals := s.locals.upd 5 (.int ⟨8, false⟩ 1) } : State).mem lb = _
    rw [hmem]; simp [Mem.upd]
  · intro b hbc hbt hbl
    rw [hmem]; simp [Mem.upd, hbc, hbt, hbl]


/-- One `next_token` iteration for the face loop (end of line). -/
theorem face_next_token_none (s : State) (cc bb tb lb e pos : Nat)
    (bytes : Block)
    (h1 : s.locals 1 = some (.ptr cc 0))
    (hne : cc ≠ bb)
    (hbb : s.mem bb = some bytes) (hcc : s.mem cc = some (curCell bb e pos))
    (hpos : pos ≤ e) (he : e ≤ bytes.length)
    (hb32 : bb < 4294967295) (hlen32 : e < 4294967296)
    (hend : skipStop (bytes.take e) pos = e) (hro : s.ro = false) :
    ∃ sc, ExS Gen.prog s
        (.call (some 5) 43 [(.var 1), (.const (.ptr tb 0)), (.const (.ptr lb 0))]) .normal sc ∧
      sc.locals 5 = some (.int ⟨8, false⟩ 0) ∧
      sc.mem cc = some (curCell bb e e) ∧
      (∀ b, b ≠ cc → sc.mem b = s.mem b) := by
  have hargs : EvArgs Gen.prog s
      [(.var 1), (.const (.ptr tb 0)), (.const (.ptr lb 0))]
      [.ptr cc 0, .ptr tb 0, .ptr lb 0] :=
    EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.const _) (EvArgs.cons (EvE.const _) EvArgs.nil))
  obtain ⟨sc, hb, hmem⟩ := next_token_none s.mem cc bb tb lb bytes pos e
    hne hbb hcc hpos he hb32 hlen32 hend
  have hb' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_next_token.params [.ptr cc 0, .ptr tb 0, .ptr lb 0],
        s.mem, s.ro⟩ Gen.tobj_next_token.body (.ret (some (.int ⟨8, false⟩ 0))) sc := by
    simpa [hro] using hb
  have hcall := ExS.call_dst (d := 5) (f := 43) (fn := Gen.tobj_next_token)
    hargs rfl (by simp [Gen.tobj_next_token]) hb'
  refine ⟨_, hcall, ?_, ?_, ?_⟩
  · show ({ s with mem := sc.mem, locals := s.locals.upd 5 (.int ⟨8, false⟩ 0) } : State).locals 5 = _
    simp [Locals.upd]
  · show ({ s with mem := sc.mem, locals := s.locals.upd 5 (.int ⟨8, false⟩ 0) } : State).mem cc = _
    rw [hmem]; simp [Mem.upd]
  · intro b hbc
    rw [hmem]; simp [Mem.upd, hbc]


end Obj.C.Proofs
