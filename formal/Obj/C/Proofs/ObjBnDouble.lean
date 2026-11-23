import Mathlib.Tactic
import Obj.C.Proofs.ObjBnDecExp
namespace Obj.C.Proofs
open Obj.C Obj

/-! ### The in-place doubling loop of `tobj_bn_divmod`

```
for (j = 0; j < x->n; j++) { nv = (x->d[j] << 1) | c; c = x->d[j] >> 31; x->d[j] = nv; }
```
With initial carry `c0 ≤ 1` this computes `2·x + c0`: the cells are the schoolbook
carry chain `dbCells`, the leftover carry `dbCarry … n` is at most 1. The loop
appears twice (for `rem`, a static block, and for `q`, a parameter), so it is
proved once over an arbitrary base-pointer expression and local slots. -/

def dbCarry (L : Nat → Nat) (c0 : Nat) : Nat → Nat
  | 0 => c0
  | i + 1 => (2 * L i + dbCarry L c0 i) / 4294967296

def dbCells (L : Nat → Nat) (c0 i : Nat) (x : Nat) : Nat :=
  if x < i then (2 * L x + dbCarry L c0 x) % 4294967296 else L x

theorem dbCarry_le (L : Nat → Nat) (c0 : Nat) (hc0 : c0 ≤ 1)
    (hL : ∀ x, x < 64 → L x < 4294967296) : ∀ i, i ≤ 64 → dbCarry L c0 i ≤ 1
  | 0 => by intro _; simpa [dbCarry] using hc0
  | i + 1 => by
    intro hi
    have := dbCarry_le L c0 hc0 hL i (by omega)
    have := hL i (by omega)
    simp only [dbCarry]; omega

theorem dbCarry_value (L : Nat → Nat) (c0 : Nat) : ∀ n,
    bnValF (dbCells L c0 n) n + dbCarry L c0 n * bnB ^ n = 2 * bnValF L n + c0
  | 0 => by simp [bnValF, dbCarry]
  | n + 1 => by
    have ih := dbCarry_value L c0 n
    have hc : bnValF (dbCells L c0 (n + 1)) n = bnValF (dbCells L c0 n) n :=
      bnValF_congr _ _ n (fun i hi => by simp [dbCells, hi, show i < n + 1 from by omega])
    have hcell : dbCells L c0 (n + 1) n = (2 * L n + dbCarry L c0 n) % 4294967296 := by
      simp [dbCells]
    simp only [bnValF, hc, hcell, dbCarry]
    have hdm := Nat.mod_add_div (2 * L n + dbCarry L c0 n) 4294967296
    have hB : bnB = 4294967296 := rfl
    rw [pow_succ, ← hB]
    rw [← hB] at hdm
    have hx : (2 * L n + dbCarry L c0 n) % bnB * bnB ^ n +
        (2 * L n + dbCarry L c0 n) / bnB * (bnB ^ n * bnB) =
        bnB ^ n * (2 * L n + dbCarry L c0 n) := by
      conv_rhs => rw [← hdm]
      ring
    rw [add_assoc, hx]
    nlinarith [ih]

/-- `&x->d[j]` for a base pointer expression. -/
theorem bn_limb_index_p (s : State) (pe : Expr) (ab : Nat) (blk : Block) (i : Nat) (ie : Expr)
    (hpe : EvE Gen.prog s pe (.ptr ab 0)) (hm : s.mem ab = some blk)
    (hlen : 260 ≤ blk.length) (hi : i < 64) (hie : EvE Gen.prog s ie (.int ⟨32, true⟩ i)) :
    EvE Gen.prog s (.index (.field pe 0) ie 4) (.ptr ab (4 * i)) := by
  have hf : EvE Gen.prog s (.field pe 0) (.ptr ab 0) := fa_at s pe ab 0 blk hpe hm (by omega)
  refine EvE.index hf hie ?_
  have htoInt : IntTy.toInt ⟨32, true⟩ i = (i : Int) := by
    simp [IntTy.toInt]; omega
  simp only [ite_true]
  rw [htoInt]
  simp only [ptrAdd, hm]
  have h1 : (0 : Int) ≤ ((0 : Nat) : Int) + (i : Int) * ((4 : Nat) : Int) := by omega
  have h2 : ((0 : Nat) : Int) + (i : Int) * ((4 : Nat) : Int) ≤ (blk.length : Int) := by omega
  rw [if_pos ⟨h1, h2⟩]
  congr 2
  omega

/-- The doubling-loop body for base `pe` and locals `jj` (index), `nv`, `cc` (carry). -/
def dbBody (pe : Expr) (jj nv cc : Nat) : Stmt :=
  .ite (.bin .lt (some ⟨32, true⟩) (.var jj) (.load (.int ⟨32, true⟩) (.field pe 256)))
    (.seq (.set nv (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4)) (.const (.int ⟨32, true⟩ 1)))
        (.var cc)))
      (.seq (.set cc (.bin .shr (some ⟨32, false⟩)
          (.load (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4)) (.const (.int ⟨32, true⟩ 31))))
        (.store (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4) (.var nv)))) .brk

def dbStep (jj : Nat) : Stmt :=
  .set jj (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var jj))
    (.const (.int ⟨32, true⟩ 1))))

theorem divmod_loop1_ast : Gen.tobj_bn_divmod_loop1 = .loop (dbBody (.const (.ptr 1004 0)) 9 10 8) (dbStep 9) := rfl
theorem divmod_loop2_ast : Gen.tobj_bn_divmod_loop2 = .loop (dbBody (.var 0) 12 13 11) (dbStep 12) := rfl

/-- The base expression is fixed by the state (a constant or an unchanged local). -/
def PeOK (pe : Expr) (ab : Nat) (jj nv cc : Nat) : Prop :=
  pe = .const (.ptr ab 0) ∨ ∃ v, pe = .var v ∧ v ≠ jj ∧ v ≠ nv ∧ v ≠ cc

theorem peOK_eval (pe : Expr) (ab jj nv cc : Nat) (hpe : PeOK pe ab jj nv cc) (s s' : State)
    (h : EvE Gen.prog s pe (.ptr ab 0))
    (hl : ∀ i, i ≠ jj → i ≠ nv → i ≠ cc → s'.locals i = s.locals i) :
    EvE Gen.prog s' pe (.ptr ab 0) := by
  rcases hpe with rfl | ⟨v, rfl, h1, h2, h3⟩
  · exact EvE.const _
  · obtain ⟨K, hK⟩ := h
    have hv : s.locals v = some (.ptr ab 0) := by
      have := hK (K + 1) (by omega)
      simp only [evalExpr] at this
      cases hs : s.locals v with
      | none => simp [hs] at this
      | some x => simp [hs] at this; rw [this]
    exact EvE.var ((hl v h1 h2 h3).trans hv)

def DbInv (pe : Expr) (jj nv cc : Nat) (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat)
    (c0 n : Nat) (s0 : State) (k : Nat) (s : State) : Prop :=
  k ≤ n ∧ EvE Gen.prog s pe (.ptr ab 0) ∧
  s.locals jj = some (.int ⟨32, true⟩ (n - k)) ∧
  s.locals cc = some (.int ⟨32, false⟩ (dbCarry L c0 (n - k))) ∧ s.ro = false ∧
  (∀ i, i ≠ jj → i ≠ nv → i ≠ cc → s.locals i = s0.locals i) ∧
  (∃ b', s.mem ab = some b' ∧ b'.length = blk.length ∧
    BnCells b' (dbCells L c0 (n - k)) 64 ∧ BnCount b' n) ∧
  ∀ x, x ≠ ab → s.mem x = mm x

theorem db_loop (pe : Expr) (jj nv cc : Nat) (hjn : jj ≠ nv) (hjc : jj ≠ cc) (hnc : nv ≠ cc)
    (mm : Mem) (ab : Nat) (blk : Block) (L : Nat → Nat) (c0 n : Nat)
    (hpe : PeOK pe ab jj nv cc) (hlen : 260 ≤ blk.length) (hn64 : n ≤ 64) (hc0 : c0 ≤ 1)
    (hLb : ∀ x, x < 64 → L x < 4294967296)
    (s0 s1 : State) (hinv : DbInv pe jj nv cc mm ab blk L c0 n s0 n s1) :
    ∃ sf, ExS Gen.prog s1 (.loop (dbBody pe jj nv cc) (dbStep jj)) .normal sf ∧
      DbInv pe jj nv cc mm ab blk L c0 n s0 0 sf := by
  have hstep : ∀ k s, DbInv pe jj nv cc mm ab blk L c0 n s0 (k + 1) s → ∃ t1 t2,
      ExS Gen.prog s (dbBody pe jj nv cc) .normal t1 ∧ ExS Gen.prog t1 (dbStep jj) .normal t2 ∧
      DbInv pe jj nv cc mm ab blk L c0 n s0 k t2 := by
    intro k s hs
    obtain ⟨hk, hpeE, lj, lc, hro, hlo, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
    generalize hid : n - (k + 1) = i at lj lc hcells
    have hi : i < n := by omega
    have hi64 : i < 64 := by omega
    have hbl' : 260 ≤ b'.length := by omega
    have hc := dbCarry_le L c0 hc0 hLb i (by omega)
    have hLi := hLb i hi64
    have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field pe 256)) (.int ⟨32, true⟩ n) :=
      EvE.load (fa_at s pe ab 256 b' hpeE hmb (by omega))
        (load_i32_at s.mem ab 256 b' n hmb (by omega) hcnt (by omega))
    have hg := EvE.bin (p := Gen.prog) (EvE.var lj) hnE (i32_lt_val i n (by omega) (by omega))
    rw [show decide (i < n) = true from by simpa using hi] at hg
    have hcell_i : dbCells L c0 i i = L i := by simp [dbCells]
    have hld : ∀ t : State, EvE Gen.prog t pe (.ptr ab 0) → t.mem ab = some b' →
        t.locals jj = some (.int ⟨32, true⟩ i) →
        EvE Gen.prog t (.load (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4)) (.int ⟨32, false⟩ (L i)) := by
      intro t hpt hmt hjt
      have := EvE.load (bn_limb_index_p t pe ab b' i _ hpt hmt hbl' hi64 (EvE.var hjt))
        (load_u32_at t.mem ab (4 * i) b' (dbCells L c0 i i) hmt (by omega) (hcells i hi64)
          (by rw [hcell_i]; exact hLi))
      rwa [hcell_i] at this
    obtain ⟨hor, hdv⟩ := shl_split (L i) (dbCarry L c0 i) 1 (by omega) hLi (by simp; omega)
    let w := (2 * L i + dbCarry L c0 i) % 4294967296
    have hw : (L i * 2 ^ 1 + dbCarry L c0 i) % 4294967296 = w := by
      show _ = (2 * L i + dbCarry L c0 i) % 4294967296; ring_nf
    have hvE : EvE Gen.prog s (.bin .bor (some ⟨32, false⟩) (.bin .shl (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4)) (.const (.int ⟨32, true⟩ 1)))
        (.var cc)) (.int ⟨32, false⟩ w) := by
      have := EvE.bin (p := Gen.prog) (EvE.bin (hld s hpeE hmb lj) (EvE.const _) (u32_shl_val (L i) 1 (by omega)))
        (EvE.var lc) (u32_bor_val _ _)
      rwa [hor, hw] at this
    let t1 : State := { s with locals := s.locals.upd nv (.int ⟨32, false⟩ w) }
    have hloc1 : ∀ x, x ≠ jj → x ≠ nv → x ≠ cc → t1.locals x = s.locals x := by
      intro x _ h2 _; simp [t1, Locals.upd, h2]
    have hpe1 := peOK_eval pe ab jj nv cc hpe s t1 hpeE hloc1
    have lj1 : t1.locals jj = some (.int ⟨32, true⟩ i) := by simp [t1, Locals.upd, hjn, lj]
    let nc := (2 * L i + dbCarry L c0 i) / 4294967296
    have hcE : EvE Gen.prog t1 (.bin .shr (some ⟨32, false⟩)
        (.load (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4)) (.const (.int ⟨32, true⟩ 31)))
        (.int ⟨32, false⟩ nc) := by
      have := EvE.bin (p := Gen.prog) (hld t1 hpe1 hmb lj1) (EvE.const _) (evalBin_shr_u32 (L i) 31 (by omega) hLi)
      have hdv' : L i / 2 ^ 31 = nc := by
        rw [show (31 : Nat) = 32 - 1 from rfl, hdv]; show _ = (2 * L i + dbCarry L c0 i) / 4294967296
        ring_nf
      rwa [hdv'] at this
    let t2 : State := { t1 with locals := t1.locals.upd cc (.int ⟨32, false⟩ nc) }
    have hloc2 : ∀ x, x ≠ jj → x ≠ nv → x ≠ cc → t2.locals x = s.locals x := by
      intro x h1 h2 h3; simp [t2, Locals.upd, h3]; exact hloc1 x h1 h2 h3
    have hpe2 := peOK_eval pe ab jj nv cc hpe s t2 hpeE hloc2
    have lj2 : t2.locals jj = some (.int ⟨32, true⟩ i) := by simp [t2, Locals.upd, hjc, lj1]
    have lnv2 : t2.locals nv = some (.int ⟨32, false⟩ w) := by simp [t2, t1, Locals.upd, hnc]
    have hidx := bn_limb_index_p t2 pe ab b' i _ hpe2 hmb hbl' hi64 (EvE.var lj2)
    have hst := store_int t2.mem ab (4 * i) b' hmb ⟨32, false⟩ w (by simp [IntTy.bytes]; omega)
    let b3 := splice b' (4 * i) (encodeLE 4 w)
    let t3 : State := { t2 with mem := t2.mem.upd ab b3 }
    have hS3 : ExS Gen.prog t2 (.store (.int ⟨32, false⟩) (.index (.field pe 0) (.var jj) 4) (.var nv))
        .normal t3 := ExS.store hidx (EvE.var lnv2) hro (by simpa [IntTy.bytes] using hst)
    have hbody : ExS Gen.prog s (dbBody pe jj nv cc) .normal t3 := by
      unfold dbBody
      exact ExS.ite hg (bc := true) (truthy_boolVal true) (ExS.seq (ExS.set hvE) (ExS.seq (ExS.set hcE) hS3))
    have lj3 : t3.locals jj = some (.int ⟨32, true⟩ i) := lj2
    have hadd : EvE Gen.prog t3 (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var jj))
        (.const (.int ⟨32, true⟩ 1))) (.int ⟨32, true⟩ (i + 1)) :=
      EvE.bin (EvE.cast (EvE.var lj3) (bnCast_i32_i32 i (by omega))) (EvE.const _)
        (i32_add1_val i (by omega))
    let t4 : State := { t3 with locals := t3.locals.upd jj (.int ⟨32, true⟩ (i + 1)) }
    have hstepS : ExS Gen.prog t3 (dbStep jj) .normal t4 := by
      unfold dbStep; exact ExS.set (EvE.cast hadd (bnCast_i32_i32 (i + 1) (by omega)))
    have hloc4 : ∀ x, x ≠ jj → x ≠ nv → x ≠ cc → t4.locals x = s.locals x := by
      intro x h1 h2 h3; simp [t4, Locals.upd, h1]; exact hloc2 x h1 h2 h3
    refine ⟨t3, t4, hbody, hstepS, ?_⟩
    have e : n - k = i + 1 := by omega
    refine ⟨by omega, peOK_eval pe ab jj nv cc hpe s t4 hpeE hloc4, ?_, ?_, hro, ?_,
      ⟨b3, Mem.upd_same _ _ _, ?_, ?_, ?_⟩, ?_⟩
    · simp [t4, Locals.upd, e]
    · simp [t4, t3, t2, Locals.upd, Ne.symm hjc, e, dbCarry, nc]
    · intro x h1 h2 h3; rw [hloc4 x h1 h2 h3]; exact hlo x h1 h2 h3
    · show (splice b' (4 * i) (encodeLE 4 w)).length = _
      rw [splice_length _ _ _ (by rw [encodeLE_length]; omega)]; exact hbl
    · intro x hx
      rw [e]
      show bnLimbBytes (splice b' (4 * i) (encodeLE 4 w)) x = _
      by_cases hxi : x = i
      · subst hxi
        rw [bnLimb_write_same b' x _ (by omega)]
        simp [dbCells, w]
      · rw [bnLimb_write_other b' i x _ (by omega) hxi, hcells x hx]
        simp only [dbCells]
        by_cases hxl : x < i
        · simp [hxl, show x < i + 1 from by omega]
        · simp [hxl, show ¬ x < i + 1 from by omega]
    · show ((splice b' (4 * i) (encodeLE 4 w)).drop 256).take 4 = _
      rw [bnCount_write_limb b' i _ hi64 hbl']; exact hcnt
    · intro x hx
      show (t2.mem.upd ab b3) x = _
      rw [Mem.upd_ne _ _ hx]; exact hrest x hx
  obtain ⟨sf, hl, hq⟩ := ExS.loop_decreasing_post (p := Gen.prog)
    (P := DbInv pe jj nv cc mm ab blk L c0 n s0) (Q := DbInv pe jj nv cc mm ab blk L c0 n s0 0)
    (n := n) (s := s1) hinv hstep (by
      intro s hs
      obtain ⟨hk, hpeE, lj, lc, hro, hlo, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩ := hs
      have hnE : EvE Gen.prog s (.load (.int ⟨32, true⟩) (.field pe 256)) (.int ⟨32, true⟩ n) :=
        EvE.load (fa_at s pe ab 256 b' hpeE hmb (by omega))
          (load_i32_at s.mem ab 256 b' n hmb (by omega) hcnt (by omega))
      have hg := EvE.bin (p := Gen.prog) (EvE.var lj) hnE (i32_lt_val (n - 0) n (by omega) (by omega))
      rw [show decide (n - 0 < n) = false from by simp] at hg
      refine ⟨s, ?_, ⟨hk, hpeE, lj, lc, hro, hlo, ⟨b', hmb, hbl, hcells, hcnt⟩, hrest⟩⟩
      unfold dbBody
      exact ExS.ite hg (bc := false) (truthy_boolVal false) ExS.brk)
  exact ⟨sf, hl, hq⟩

end Obj.C.Proofs
