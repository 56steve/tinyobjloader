import Obj.C.Proofs.ObjRun2dLoop3
import Obj.C.Proofs.ObjProjScratch
import Obj.C.Proofs.ObjTessCoreTail
import Obj.C.Proofs.ObjTessFan

namespace Obj.C.Proofs
open Obj.C Obj

/-- Turn the scratch block returned by `proj_call_scratch` into the exact
    layout and point-cell facts required by shared Loop0/Loop1. The projection
    result supplies its concrete `projBlock` identity and the two coordinate
    cells for every vertex. -/
theorem l3_projected_scratch_to_setup
    (blk blkProj : Block) (sb po no vo ro n : Nat)
    (gp : Nat → Nat) (n1 n2 n3 : Nat) (B : Bool)
    (X Y : Nat → Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hHeader : 32 ≤ po)
    (hProjBlock : blkProj = projBlock blk po gp n1 n2 n3 n B)
    (hX : ∀ i, i < n →
      (blkProj.drop (po + 16 * i)).take 8 = encodeLE 8 (X i))
    (hY : ∀ i, i < n →
      (blkProj.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (Y i)) :
    L3WorkLayout blkProj sb po no vo ro n ∧ PointCells blkProj po n X Y := by
  constructor
  · rw [hProjBlock]
    exact l3WorkLayout_projBlock_frame blk sb po no vo ro n gp n1 n2 n3 B
      hLayout hHeader
  · exact pointCells_of_coordinate_cells blkProj po n X Y hX hY

/-- Specialization of the projection bridge to the exact coordinates returned
    by the generated scratch projection call. -/
theorem l3_projected_scratch_to_setup_projPt
    (blk blkProj : Block) (sb po no vo ro n : Nat)
    (gp : Nat → Nat) (n1 n2 n3 : Nat) (B : Bool)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hHeader : 32 ≤ po)
    (hProjBlock : blkProj = projBlock blk po gp n1 n2 n3 n B)
    (hCells : ∀ i, i < n →
      (blkProj.drop (po + 16 * i)).take 8 =
        encodeLE 8 (projPt gp n1 n2 n3 n B i).1 ∧
      (blkProj.drop (po + 16 * i + 8)).take 8 =
        encodeLE 8 (projPt gp n1 n2 n3 n B i).2) :
    L3WorkLayout blkProj sb po no vo ro n ∧
      PointCells blkProj po n
        (fun i => (projPt gp n1 n2 n3 n B i).1)
        (fun i => (projPt gp n1 n2 n3 n B i).2) := by
  apply l3_projected_scratch_to_setup blk blkProj sb po no vo ro n gp
    n1 n2 n3 B _ _ hLayout hHeader hProjBlock
  · intro i hi
    exact (hCells i hi).1
  · intro i hi
    exact (hCells i hi).2

/-- The scale scan's read-only refinement lifts through an expression call,
    whose evaluator runs the callee with `ro = true`. -/
theorem scale2d_call_value (s : State) (args : List Expr)
    (b o n : Nat) (m : Mem) (blk : Block) (g : Nat → Nat × Nat)
    (hn : n < 2147483648) (hblk : m b = some blk)
    (hlen : o + 16 * n ≤ blk.length)
    (hloadx : ∀ i, i < n →
      (blk.drop (o + 16 * i)).take 8 = encodeLE 8 (g i).1)
    (hloady : ∀ i, i < n →
      (blk.drop (o + 16 * i + 8)).take 8 = encodeLE 8 (g i).2)
    (hbits : ∀ i, i < n → (g i).1 < 2 ^ 64 ∧ (g i).2 < 2 ^ 64)
    (hx : ∀ i, i < n → f64IsNaN (dabsBits (g i).1) = false)
    (hy : ∀ i, i < n → f64IsNaN (dabsBits (g i).2) = false)
    (hArgs : EvArgs Gen.prog s args [.ptr b o, .int u32 n])
    (hMem : s.mem = m) :
    EvE Gen.prog s (.call 50 args) (.f64 (scaleFold g 0 n)) := by
  obtain ⟨sf, hBody, _⟩ := tobj_tess_scale2d_refines_off m b o blk g n hn true
    hblk hlen hloadx hloady hbits
    hx hy rfl
  exact EvE.call hArgs (f := 50) (fn := Gen.tobj_tess_scale2d) rfl
    (by simp [Gen.tobj_tess_scale2d]) (by simpa [hMem, u32] using hBody)

/-- The signed-area scan also refines under expression-call evaluation, which
    supplies a read-only callee frame. -/
theorem signedArea_call_value (s : State) (args : List Expr)
    (b o n : Nat) (m : Mem) (blk : Block) (g : Nat → Nat × Nat)
    (hn : 0 < n) (hn2 : n < 2147483648) (hblk : m b = some blk)
    (hlen : o + 16 * n ≤ blk.length)
    (hload : ∀ i, i < n →
      load m .f64 (.ptr b (o + 16 * i)) = .ok (.f64 (g i).1) ∧
      load m .f64 (.ptr b (o + 16 * i + 8)) = .ok (.f64 (g i).2))
    (hArgs : EvArgs Gen.prog s args [.ptr b o, .int u32 n])
    (hMem : s.mem = m) :
    EvE Gen.prog s (.call 44 args)
      (.f64 (F64.mulBits 4602678819172646912 (saFold g n 0 n))) := by
  obtain ⟨sf, hBody⟩ := tobj_tess_signed_area_refines m b o blk g n hn hn2
    true hblk hlen hload
  exact EvE.call hArgs (f := 44) (fn := Gen.tobj_tess_signed_area) rfl
    (by simp [Gen.tobj_tess_signed_area])
    (by simpa [hMem, u32] using hBody)

def l3Run2dP2dArg : Expr := .load .ptr (.field (.var 0) 0)
def l3Run2dPointArgs : List Expr := [l3Run2dP2dArg, .var 1]

def l3Run2dScaleEpsLocals (locals : Locals) (scaleBits epsBits : Nat) : Locals :=
  (locals.upd 5 (.f64 scaleBits)).upd 6 (.f64 epsBits)

/-- Evaluate the actual scale and signed-area expressions from the projected
    work block. `PointCells` supplies the double windows, while `pointsPtr`
    supplies `w->p2d`; the area expression is evaluated after locals 5 and 6
    have been initialized by the generated prelude. -/
theorem l3Run2d_projected_numeric_calls
    (s : State) (sb po no vo ro n : Nat) (X Y : Nat → Nat)
    (blk : Block) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hblk : s.mem sb = some blk)
    (h0 : s.locals 0 = some (.ptr sb 0))
    (h1 : s.locals 1 = some (.int u32 n))
    (hsb : sb < 4294967295) (hn : n < 2147483648) (hnpos : 0 < n)
    (hXY : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hx : ∀ i, i < n → f64IsNaN (dabsBits (X i)) = false)
    (hy : ∀ i, i < n → f64IsNaN (dabsBits (Y i)) = false) :
    EvE Gen.prog s (.call 50 l3Run2dPointArgs) (.f64 (scaleFold (fun i => (X i, Y i)) 0 n)) ∧
    EvE Gen.prog
      { s with locals := (l3Run2dScaleEpsLocals s.locals
        (scaleFold (fun i => (X i, Y i)) 0 n)
        (F64.mulBits
          (F64.mulBits (scaleFold (fun i => (X i, Y i)) 0 n)
            (scaleFold (fun i => (X i, Y i)) 0 n)) 4472406533629990549)) }
      (.call 44 l3Run2dPointArgs)
      (.f64 (F64.mulBits 4602678819172646912
        (saFold (fun i => (X i, Y i)) n 0 n))) := by
  have hfield : EvE Gen.prog s (.field (.var 0) 0) (.ptr sb 0) :=
    EvE.field (EvE.var h0)
      (ptrAddN_ok s sb blk 0 hblk (by simp))
  have hP2d : EvE Gen.prog s l3Run2dP2dArg (.ptr sb po) := by
    exact EvE.load hfield (load_ptr_at_drop s.mem sb 0 blk sb po hblk hsb
      hLayout.pointsOffset (by have := hLayout.workLength; omega) hLayout.pointsPtr)
  have hArgs : EvArgs Gen.prog s l3Run2dPointArgs
      [.ptr sb po, .int u32 n] :=
    EvArgs.cons hP2d (EvArgs.cons (EvE.var h1) EvArgs.nil)
  have hCellsX : ∀ i, i < n →
      (blk.drop (po + 16 * i)).take 8 = encodeLE 8 (X i) := by
    intro i hi
    have h := hPoints i hi
    have hXlen : (encodeLE 8 (X i)).length = 8 := encodeLE_length 8 (X i)
    simpa [List.take_take] using congrArg (List.take 8) h
  have hCellsY : ∀ i, i < n →
      (blk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (Y i) := by
    intro i hi
    have h := hPoints i hi
    have hXlen : (encodeLE 8 (X i)).length = 8 := encodeLE_length 8 (X i)
    have hdrop : (List.drop 8 (List.take 16 (blk.drop (po + 16 * i)))) =
        encodeLE 8 (Y i) := by
      rw [h, List.drop_append, hXlen]
      simp
    rw [List.drop_take] at hdrop
    have hsplit : blk.drop (po + 16 * i + 8) =
        List.drop 8 (blk.drop (po + 16 * i)) := by
      rw [← List.drop_drop]
    rw [hsplit]
    simpa using hdrop
  have hByteX : ∀ i, i < n →
      (blk.drop (po + 16 * i)).take 8 = encodeLE 8 (X i) := hCellsX
  have hByteY : ∀ i, i < n →
      (blk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (Y i) := hCellsY
  have hbits : ∀ i, i < n → (X i) < 2 ^ 64 ∧ (Y i) < 2 ^ 64 := hXY
  have hScale := scale2d_call_value s l3Run2dPointArgs sb po n s.mem blk
    (fun i => (X i, Y i)) hn hblk hLayout.pointsExtent hByteX hByteY hbits
    hx hy hArgs rfl
  let scaleBits := scaleFold (fun i => (X i, Y i)) 0 n
  let epsBits := F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549
  let s6 : State := { s with locals := l3Run2dScaleEpsLocals s.locals scaleBits epsBits }
  have h0s6 : s6.locals 0 = some (.ptr sb 0) := by
    simp [s6, l3Run2dScaleEpsLocals, Locals.upd, h0]
  have h1s6 : s6.locals 1 = some (.int u32 n) := by
    simp [s6, l3Run2dScaleEpsLocals, Locals.upd, h1]
  have hfield6 : EvE Gen.prog s6 (.field (.var 0) 0) (.ptr sb 0) :=
    EvE.field (EvE.var h0s6)
      (ptrAddN_ok s6 sb blk 0 hblk (by simp))
  have hP2d6 : EvE Gen.prog s6 l3Run2dP2dArg (.ptr sb po) := by
    exact EvE.load hfield6 (load_ptr_at_drop s6.mem sb 0 blk sb po hblk hsb
      hLayout.pointsOffset (by have := hLayout.workLength; omega) hLayout.pointsPtr)
  have hArgs6 : EvArgs Gen.prog s6 l3Run2dPointArgs
      [.ptr sb po, .int u32 n] :=
    EvArgs.cons hP2d6 (EvArgs.cons (EvE.var h1s6) EvArgs.nil)
  have hload : ∀ i, i < n →
      load s.mem .f64 (.ptr sb (po + 16 * i)) = .ok (.f64 (X i)) ∧
      load s.mem .f64 (.ptr sb (po + 16 * i + 8)) = .ok (.f64 (Y i)) := by
    intro i hi
    constructor
    · exact load_f64_bits s.mem sb blk (po + 16 * i) (X i) hblk
        (hXY i hi).1 (hByteX i hi)
    · exact load_f64_bits s.mem sb blk (po + 16 * i + 8) (Y i) hblk
        (hXY i hi).2 (hByteY i hi)
  have hArea := signedArea_call_value s6 l3Run2dPointArgs sb po n s.mem blk
    (fun i => (X i, Y i)) hnpos hn hblk hLayout.pointsExtent hload hArgs6 rfl
  exact ⟨hScale, by simpa [s6, scaleBits, epsBits] using hArea⟩

def l3Run2dScaleAreaAssignments (scaleArgs areaArgs : List Expr) : Stmt :=
  .seq (.set 5 (.call 50 scaleArgs))
    (.seq
      (.set 6 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.const (.f64 4472406533629990549))))
      (.set 7 (.call 44 areaArgs)))

def l3Run2dScaleAreaLocals (locals : Locals) (scaleBits epsBits areaBits : Nat) : Locals :=
  (l3Run2dScaleEpsLocals locals scaleBits epsBits).upd 7 (.f64 areaBits)

/-- Execute the first three generated numeric assignments in `run2d` using
    the proved scale and signed-area call values. The signed-area call is
    evaluated after locals 5 and 6 have been assigned, matching function
    execution order. -/
theorem l3Run2d_scale_area_assignments_exs
    (s : State) (scaleArgs areaArgs : List Expr) (scaleBits areaBits : Nat)
    (hScale : EvE Gen.prog s (.call 50 scaleArgs) (.f64 scaleBits))
    (hArea : EvE Gen.prog
      { s with locals := (l3Run2dScaleEpsLocals s.locals scaleBits
        (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549)) }
      (.call 44 areaArgs) (.f64 areaBits)) :
    ∃ s5 s6 s7,
      s5 = { s with locals := s.locals.upd 5 (.f64 scaleBits) } ∧
      s6 = { s with locals := (l3Run2dScaleEpsLocals s.locals scaleBits
        (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549)) } ∧
      s7 = { s with locals := (l3Run2dScaleAreaLocals s.locals scaleBits
        (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549) areaBits) } ∧
      ExS Gen.prog s (.set 5 (.call 50 scaleArgs)) .normal s5 ∧
      ExS Gen.prog s5 (.set 6 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.const (.f64 4472406533629990549)))) .normal s6 ∧
      ExS Gen.prog s6 (.set 7 (.call 44 areaArgs)) .normal s7 ∧
      s7.locals = (l3Run2dScaleAreaLocals s.locals scaleBits
        (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549) areaBits) := by
  let epsBits := F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549
  let s5 : State := { s with locals := s.locals.upd 5 (.f64 scaleBits) }
  let s6 : State := { s5 with locals := s5.locals.upd 6 (.f64 epsBits) }
  let s7 : State := { s6 with locals := s6.locals.upd 7 (.f64 areaBits) }
  have hArea6 : EvE Gen.prog s6 (.call 44 areaArgs) (.f64 areaBits) := by
    simpa [s6, s5, epsBits, l3Run2dScaleEpsLocals] using hArea
  have hSet5 : ExS Gen.prog s (.set 5 (.call 50 scaleArgs)) .normal s5 := by
    simpa [s5] using ExS.set hScale
  have hScale5 : s5.locals 5 = some (.f64 scaleBits) := by simp [s5, Locals.upd]
  have hSet6 : ExS Gen.prog s5
      (.set 6 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.const (.f64 4472406533629990549)))) .normal s6 := by
    have hSquare : EvE Gen.prog s5
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.f64 (F64.mulBits scaleBits scaleBits)) :=
      EvE.bin (EvE.var hScale5) (EvE.var hScale5)
        (evalBin_f64_mul scaleBits scaleBits)
    have hEps : EvE Gen.prog s5
        (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
          (.const (.f64 4472406533629990549)))
        (.f64 epsBits) :=
      EvE.bin hSquare (EvE.const _) (evalBin_f64_mul
        (F64.mulBits scaleBits scaleBits) 4472406533629990549)
    simpa [s6] using ExS.set hEps
  have hSet7 : ExS Gen.prog s6 (.set 7 (.call 44 areaArgs)) .normal s7 := by
    simpa [s7] using ExS.set hArea6
  refine ⟨s5, s6, s7, rfl, rfl, rfl, hSet5, hSet6, hSet7, ?_⟩
  simp [s7, s6, s5, epsBits, l3Run2dScaleAreaLocals,
    l3Run2dScaleEpsLocals, Locals.upd]

def l3Run2dWindExpr : Expr :=
  .cond (.bin .lt none (.var 7) (.const (.f64 0)))
    (.un .neg ⟨64, false⟩ (.const (.f64 4607182418800017408)))
    (.const (.f64 4607182418800017408))

def l3Run2dWindBits (areaBits : Nat) : Nat :=
  if !f64IsNaN areaBits && decide (f64Key areaBits < f64Key 0)
  then F64.negBits 4607182418800017408 else 4607182418800017408

def l3Run2dNumericPrelude (scaleArgs areaArgs : List Expr) : Stmt :=
  .seq (.set 5 (.call 50 scaleArgs))
    (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
      (.const (.f64 4472406533629990549))))
      (.seq (.set 7 (.call 44 areaArgs))
        (.set 8 l3Run2dWindExpr)))

/-- The generated winding assignment follows the proven scale and area
    assignments. It chooses `-1.0` exactly when the signed-area result is
    negative under the MiniC binary64 comparison. -/
theorem l3Run2d_wind_assignment_exs
    (s : State) (scaleArgs areaArgs : List Expr) (scaleBits areaBits : Nat)
    (hScale : EvE Gen.prog s (.call 50 scaleArgs) (.f64 scaleBits))
    (hArea : EvE Gen.prog
      { s with locals := (l3Run2dScaleEpsLocals s.locals scaleBits
        (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549)) }
      (.call 44 areaArgs) (.f64 areaBits)) :
    let epsBits := F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549
    let s7 : State := { s with locals := l3Run2dScaleAreaLocals s.locals scaleBits epsBits areaBits }
    ∃ s5 s6 s7' s8,
      ExS Gen.prog s (.set 5 (.call 50 scaleArgs)) .normal s5 ∧
      ExS Gen.prog s5 (.set 6 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.const (.f64 4472406533629990549)))) .normal s6 ∧
      ExS Gen.prog s6 (.set 7 (.call 44 areaArgs)) .normal s7' ∧
      ExS Gen.prog s7' (.set 8 l3Run2dWindExpr) .normal s8 ∧
      s8 = { s7 with locals := s7.locals.upd 8 (.f64 (l3Run2dWindBits areaBits)) } := by
  intro epsBits s7
  obtain ⟨s5x, s6x, s7x, hs5, hs6, hs7, hSet5, hSet6, hSet7, hLocals7⟩ :=
    l3Run2d_scale_area_assignments_exs s scaleArgs areaArgs scaleBits areaBits
      hScale hArea
  subst s5x
  subst s6x
  subst s7x
  have hArea6 : EvE Gen.prog
      { s with locals := l3Run2dScaleEpsLocals s.locals scaleBits epsBits }
      (.call 44 areaArgs) (.f64 areaBits) := by
    simpa [l3Run2dScaleEpsLocals, Locals.upd] using hArea
  have hAreaLocal : s7.locals 7 = some (.f64 areaBits) := by
    simp [s7, l3Run2dScaleAreaLocals, Locals.upd]
  let neg := !f64IsNaN areaBits && decide (f64Key areaBits < f64Key 0)
  have hCmp : EvE Gen.prog s7 (.bin .lt none (.var 7) (.const (.f64 0))) (boolVal neg) := by
    simpa [neg, f64IsNaN] using
      (EvE.bin (EvE.var hAreaLocal) (EvE.const _) (evalBin_f64_lt_t areaBits 0))
  have hWind : EvE Gen.prog s7 l3Run2dWindExpr
      (.f64 (l3Run2dWindBits areaBits)) := by
    have hv : EvE Gen.prog s7
        (if neg then .un .neg ⟨64, false⟩ (.const (.f64 4607182418800017408))
          else .const (.f64 4607182418800017408))
        (.f64 (if neg then F64.negBits 4607182418800017408
          else 4607182418800017408)) := by
      cases neg
      · exact EvE.const _
      · exact EvE.un (EvE.const _) (evalUn_f64_neg _)
    have hv' : EvE Gen.prog s7
        (if neg then .un .neg ⟨64, false⟩ (.const (.f64 4607182418800017408))
          else .const (.f64 4607182418800017408))
        (.f64 (l3Run2dWindBits areaBits)) := by
      simpa [l3Run2dWindBits, neg] using hv
    unfold l3Run2dWindExpr
    exact EvE.cond hCmp (bc := neg) (truthy_boolVal neg) hv'
  have hSet8 : ExS Gen.prog s7 (.set 8 l3Run2dWindExpr) .normal
      { s7 with locals := s7.locals.upd 8 (.f64 (l3Run2dWindBits areaBits)) } :=
    ExS.set hWind
  let s8 : State := { s7 with locals := s7.locals.upd 8 (.f64 (l3Run2dWindBits areaBits)) }
  refine ⟨_, _, s7, s8, hSet5, hSet6, hSet7, ?_, ?_⟩
  · simpa [s8] using hSet8
  · rfl

def l3Run2dPostGuardTail : Stmt :=
  .seq (.set 14 (.cast u32 (.const (.int IntTy.i32 0))))
    (.seq (.set 15 (.var 1))
      (.seq (.set 16 (.cast u32 (.const (.int IntTy.i32 0))))
        (.seq (.set 17 (.cast u32 (.const (.int IntTy.i32 0))))
          (.seq (.set 18 (.const (.int IntTy.i32 0)))
            (.seq Gen.tobj_tess_run2d_loop3 l3Run2dFinalEmitRet)))))

/-- The generated Loop0/Loop1 setup, dispatch, Loop3 run, and final
    emit/return suffix of `tobj_tess_run2d`, after numeric assignments. -/
def l3Run2dPostPrelude : Stmt :=
  .seq (.set 9 (.cast u32 (.const (.int IntTy.i32 0))))
    (.seq
      (.seq (.set 10 (.cast u32 (.const (.int IntTy.i32 0))))
        Gen.tobj_tess_run2d_loop0)
      (.seq
        (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop1)
        (.seq l3Run2dReflexCountGuard l3Run2dPostGuardTail)))

def l3Run2dCounterInit : Stmt :=
  .store (.int u32) (.const (.ptr 1004 0))
    (.cast u32 (.const (.int IntTy.i32 0)))

def l3Run2dFlagGuard : Expr :=
  .bin .band (some u32) (.var 3)
    (.cast u32 (.bin .bor (some IntTy.i32)
      (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))))

def l3Run2dFlagBranch : Stmt :=
  .seq (.call none 48 [.var 1, .var 2, .const (.ptr 1004 0)])
    (.ret (some (.cast u32
      (.cond (.bin .band (some u32) (.var 3)
        (.cast u32 (.const (.int IntTy.i32 2))))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))))

/-- Execute a void generated function call whose body falls through normally. -/
theorem ExS.call_normal_none {p : Prog} {s : State} {f args vs fn s'}
    (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩
      fn.body .normal s') :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, h1⟩ := hargs
  obtain ⟨K2, h2⟩ := hbody
  refine ⟨max K1 K2 + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [execStmt, h1 m (by omega), Res.bind_eq, Res.bind_ok,
    hf, hlen, ite_true, h2 m (by omega)]
  rfl

/-- Execute the generated force-fan branch in function 54. This connects its
    call to function 48 with the existing fan refinement, including the
    emitted output bytes and final triangle counter. -/
theorem l3Run2d_fan_branch_exs
    (s : State) (ob n flags : Nat) (oblk : Block)
    (h1 : s.locals 1 = some (.int u32 n))
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h3 : s.locals 3 = some (.int u32 flags))
    (hob : s.mem ob = some oblk)
    (hcounter : s.mem 1004 = some (encodeLE 4 0))
    (hobCounter : ob ≠ 1004)
    (hn3 : 3 ≤ n) (hn : n < 4294967296)
    (hIndex : 3 * (n - 2) < 4294967296)
    (hCapacity : 12 * (n - 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ sf, ExS Gen.prog s l3Run2dFlagBranch
        (.ret (some (.int u32 (if flags &&& 2 = 0 then 0 else 1)))) sf ∧
      sf.mem ob = some
        (oblk.take 0 ++ (fanTris n).flatMap triBytes ++ oblk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → sf.mem b = s.mem b) := by
  have hFan := tess_fan_refines_spec s.mem ob 1004 oblk 0 n hobCounter hob
    hcounter hn3 hn (by omega) (by simpa using hCapacity)
  rcases hFan with ⟨sf, hBody, hOut, hCount, hFrame⟩
  have hArgs : EvArgs Gen.prog s
      [.var 1, .var 2, .const (.ptr 1004 0)]
      [.int u32 n, .ptr ob 0, .ptr 1004 0] := by
    exact EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2)
      (EvArgs.cons (EvE.const _) EvArgs.nil))
  have hCall : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_fan
        [.var 1, .var 2, .const (.ptr 1004 0)]) .normal
      { s with mem := sf.mem } := by
    apply ExS.call_normal_none hArgs (by rfl)
      (by simp [Gen.tobj_tess_fan])
    simpa [Gen.tobj_tess_fan, hro] using hBody
  let sc : State := { s with mem := sf.mem }
  have h3c : sc.locals 3 = some (.int u32 flags) := by
    simp [sc]
    exact h3
  let r := flags &&& 2
  have hBand : EvE Gen.prog sc
      (.bin .band (some u32) (.var 3)
        (.cast u32 (.const (.int IntTy.i32 2)))) (.int u32 r) := by
    have hCast : EvE Gen.prog sc
        (.cast u32 (.const (.int IntTy.i32 2))) (.int u32 2) :=
      EvE.cast (EvE.const _) (evalCast_i32_to_u32 2 (by decide))
    exact EvE.bin (EvE.var h3c) hCast (evalBin_band_u32 flags 2)
  have hCond : EvE Gen.prog sc
      (.cond (.bin .band (some u32) (.var 3)
        (.cast u32 (.const (.int IntTy.i32 2))))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 (if r = 0 then 0 else 1)) := by
    by_cases hr : r = 0
    · simpa [hr] using EvE.cond (bc := false) hBand
        (by simp [truthy, hr]) (EvE.const (.int IntTy.i32 0))
    · simpa [hr] using EvE.cond (bc := true) hBand
        (by simp [truthy, hr]) (EvE.const (.int IntTy.i32 1))
  have hRet : EvE Gen.prog sc
      (.cast u32 (.cond (.bin .band (some u32) (.var 3)
        (.cast u32 (.const (.int IntTy.i32 2))))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))
      (.int u32 (if flags &&& 2 = 0 then 0 else 1)) := by
    have hCast := EvE.cast hCond (evalCast_i32_to_u32
      (if r = 0 then 0 else 1) (by split <;> omega))
    change EvE Gen.prog sc
      (.cast ⟨32, false⟩ (.cond (.bin .band (some ⟨32, false⟩) (.var 3)
        (.cast ⟨32, false⟩ (.const (.int IntTy.i32 2))))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))
      (.int ⟨32, false⟩ (if flags &&& 2 = 0 then 0 else 1))
    change EvE Gen.prog sc
      (.cast ⟨32, false⟩ (.cond (.bin .band (some ⟨32, false⟩) (.var 3)
        (.cast ⟨32, false⟩ (.const (.int IntTy.i32 2))))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))
      (.int ⟨32, false⟩ (if r = 0 then 0 else 1)) at hCast
    have hStatus : (if r = 0 then 0 else 1) =
        (if flags &&& 2 = 0 then 0 else 1) := by simp [r]
    rw [← hStatus]
    exact hCast
  have hRun : ExS Gen.prog s l3Run2dFlagBranch
      (.ret (some (.int u32 (if flags &&& 2 = 0 then 0 else 1)))) sc := by
    unfold l3Run2dFlagBranch
    exact ExS.seq hCall (ExS.ret hRet)
  exact ⟨sc, hRun, by simpa [sc] using hOut, by simpa [sc] using hCount,
    by intro b hbOb hbCounter; exact hFrame b hbOb hbCounter⟩

/-- When Loop1 finds no reflex vertices, the generated run2d guard calls the
    fan triangulator and returns the signed-area status. This is the zero side
    of the dispatch that complements the Loop3 ring-clipping path. -/
theorem l3Run2d_zero_reflex_guard_fan_exs
    (s : State) (ob n area eps : Nat) (oblk : Block)
    (h1 : s.locals 1 = some (.int u32 n))
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h6 : s.locals 6 = some (.f64 eps))
    (h7 : s.locals 7 = some (.f64 area))
    (h9 : s.locals 9 = some (.int u32 0))
    (hob : s.mem ob = some oblk)
    (hcounter : s.mem 1004 = some (encodeLE 4 0))
    (hobCounter : ob ≠ 1004)
    (hn3 : 3 ≤ n) (hn : n < 4294967296)
    (hIndex : 3 * (n - 2) < 4294967296)
    (hCapacity : 12 * (n - 2) ≤ oblk.length)
    (hro : s.ro = false) :
    ∃ sf status,
      ExS Gen.prog s l3Run2dReflexCountGuard
        (.ret (some (.int u32 status))) sf ∧
      status = (if (!(f64IsNaN (dabsBits area) || f64IsNaN eps) &&
        decide (f64Key (dabsBits area) ≤ f64Key eps)) then 1 else 0) ∧
      sf.mem ob = some
        (oblk.take 0 ++ (fanTris n).flatMap triBytes ++
          oblk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → sf.mem b = s.mem b) ∧
      TessValid n (fanTris n) ∧
      OutCells (oblk.take 0 ++ (fanTris n).flatMap triBytes ++
        oblk.drop (12 * (n - 2))) 0 (fanTris n) := by
  have hZero : EvE Gen.prog s (.cast u32 (.const (.int IntTy.i32 0)))
      (.int u32 0) := EvE.cast (EvE.const _) cast_u32_i32_zero
  have hEq : EvE Gen.prog s
      (.bin .eq (some u32) (.var 9)
        (.cast u32 (.const (.int IntTy.i32 0)))) (boolVal true) := by
    exact EvE.bin (EvE.var h9) hZero (eq_u32 0 0)
  have hArgs : EvArgs Gen.prog s
      [.var 1, .var 2, .const (.ptr 1004 0)]
      [.int u32 n, .ptr ob 0, .ptr 1004 0] := by
    exact EvArgs.cons (EvE.var h1) (EvArgs.cons (EvE.var h2)
      (EvArgs.cons (EvE.const _) EvArgs.nil))
  have hFan := tess_fan_refines_spec s.mem ob 1004 oblk 0 n
    hobCounter hob hcounter hn3 hn (by omega) (by simpa using hCapacity)
  rcases hFan with ⟨sFan, hFanBody, hFanOut, hFanCount, hFanFrame⟩
  have hCall : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_fan
        [.var 1, .var 2, .const (.ptr 1004 0)]) .normal
      { s with mem := sFan.mem } := by
    apply ExS.call_normal_none hArgs (by rfl)
      (by simp [Gen.tobj_tess_fan])
    simpa [Gen.tobj_tess_fan, hro] using hFanBody
  let sAfter : State := { s with mem := sFan.mem }
  have h7After : sAfter.locals 7 = some (.f64 area) := by simp [sAfter, h7]
  have h6After : sAfter.locals 6 = some (.f64 eps) := by simp [sAfter, h6]
  have hDabs : EvE Gen.prog sAfter (.call 41 [.var 7])
      (.f64 (dabsBits area)) :=
    EvE.call (EvArgs.cons (EvE.var h7After) EvArgs.nil) rfl rfl
      (tobj_dabs_refines sAfter.mem area true)
  let le :=
    !(f64IsNaN (dabsBits area) || f64IsNaN eps) &&
      decide (f64Key (dabsBits area) ≤ f64Key eps)
  have hLe : EvE Gen.prog sAfter
      (.bin .le none (.call 41 [.var 7]) (.var 6))
      (boolVal le) := by
    have h := EvE.bin hDabs (EvE.var h6After)
      (evalBin_f64_le_none (dabsBits area) eps)
    simpa [le] using h
  let status := if le then 1 else 0
  have hStatusCond : EvE Gen.prog sAfter
      (.cond (.bin .le none (.call 41 [.var 7]) (.var 6))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))
      (.int IntTy.i32 status) := by
    unfold status
    by_cases h : le = true
    · have hTruth : truthy (boolVal le) = .ok true := by
        rw [h]
        exact truthy_boolVal true
      simpa [h] using EvE.cond hLe hTruth (EvE.const _)
    · have hFalse : le = false := Bool.eq_false_iff.mpr h
      have hTruth : truthy (boolVal le) = .ok false := by
        rw [hFalse]
        exact truthy_boolVal false
      simpa [hFalse] using EvE.cond hLe hTruth (EvE.const _)
  have hStatusCast : EvE Gen.prog sAfter
      (.cast u32 (.cond (.bin .le none (.call 41 [.var 7]) (.var 6))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))
      (.int u32 status) :=
    EvE.cast hStatusCond (evalCast_i32_to_u32 status (by
      dsimp [status]
      split <;> omega))
  have hReturn : ExS Gen.prog sAfter
      (.ret (some (.cast u32 (.cond
        (.bin .le none (.call 41 [.var 7]) (.var 6))
        (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0))))))
      (.ret (some (.int u32 status))) sAfter := ExS.ret hStatusCast
  have hBranch : ExS Gen.prog s
      (.seq (.call none Gen.fid_tobj_tess_fan
          [.var 1, .var 2, .const (.ptr 1004 0)])
        (.ret (some (.cast u32 (.cond
          (.bin .le none (.call 41 [.var 7]) (.var 6))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))))))
      (.ret (some (.int u32 status))) sAfter := ExS.seq hCall hReturn
  have hGuard : ExS Gen.prog s l3Run2dReflexCountGuard
      (.ret (some (.int u32 status))) sAfter := by
    unfold l3Run2dReflexCountGuard
    exact ExS.ite hEq (bc := true) (truthy_boolVal true) hBranch
  refine ⟨sAfter, status, hGuard, rfl, ?_, ?_, ?_, fanTris_valid n hn3, ?_⟩
  · simpa [sAfter] using hFanOut
  · simpa [sAfter] using hFanCount
  · intro b hbOb hbCounter
    simpa [sAfter] using hFanFrame b hbOb hbCounter
  · have hFanCells := OutCells_flatMap_triBytes (fanTris n)
    have hFlatLength : ∀ ts : List Tri, (ts.flatMap triBytes).length = 12 * ts.length := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [List.flatMap_cons, triBytes_length, ih]; omega
    have hPrefix : 12 * (fanTris n).length ≤ ((fanTris n).flatMap triBytes).length := by
      rw [hFlatLength, fanTris_length]
      omega
    have hCells := OutCells_append_suffix ((fanTris n).flatMap triBytes)
      (oblk.drop (12 * (n - 2))) 0 (fanTris n) hFanCells (by simpa using hPrefix)
    simpa using hCells

/-- Compose the shared Loop0/Loop1 setup with its zero-reflex fan dispatch.
    The branch now starts from the same measured post-Loop1 state consumed by
    the positive-reflex Loop3 setup theorem. -/
theorem l3Run2d_shared_setup_zero_reflex_fan_exs
    (s : State) (sb po no vo ro n ob : Nat) (X Y : Nat → Nat)
    (F : Nat → Bool) (blk : Block) (wd ed area : Nat) (outBlk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hblk : s.mem sb = some blk)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : s.locals 0 = some (.ptr sb 0))
    (h1 : s.locals 1 = some (.int u32 n))
    (h6 : s.locals 6 = some (.f64 ed))
    (h7 : s.locals 7 = some (.f64 area))
    (h8 : s.locals 8 = some (.f64 wd))
    (hOutput : L3OutputBudgetState s ob n n 0 [])
    (hOutputMem : s.mem ob = some outBlk)
    (hObScratch : ob ≠ sb) (hObCounter : ob ≠ 1004)
    (hCounterScratch : 1004 ≠ sb)
    (hReflexZero : cntN F n = 0)
    (hro : s.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)))
    (hIndexBudget : 3 * (n - 2) < 4294967296) :
    ∃ sf status,
      ExS Gen.prog s l3Run2dPostPrelude
        (.ret (some (.int u32 status))) sf ∧
      status = (if (!(f64IsNaN (dabsBits area) || f64IsNaN ed) &&
        decide (f64Key (dabsBits area) ≤ f64Key ed)) then 1 else 0) ∧
      sf.mem ob = some
        (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
          outBlk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b) ∧
      TessValid n (fanTris n) ∧
      OutCells (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
        outBlk.drop (12 * (n - 2))) 0 (fanTris n) := by
  have hCapacity : ∀ out, s.mem ob = some out → 12 * (n - 2) ≤ out.length := by
    rcases hOutput with ⟨_, _, hCap⟩
    exact hCap
  have hOutLength : 12 * (n - 2) ≤ outBlk.length :=
    hCapacity outBlk hOutputMem
  have hInit := l3Run2d_shared_loops_before_reflex_guard_exs s sb po no vo ro n ob
    X Y F blk wd ed hLayout hPoints hblk hsb hNoHeader hn3 hnSigned
    hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap hPrevBitmap
    h0 h1 h6 h8 hOutput hObScratch hCounterScratch hro hXY hwd hed hF
  rcases hInit with ⟨s9, s0, s1, blkF, hSet9, hLoop0, hLoop1, hblkF,
    hLayoutF, hFullF, hCountF, _hIndex, hOutputF, hLocal0, hLocal1,
    hLocal6, _hLocal8, hLocal7, hroF, hFrameF⟩
  rcases hOutputF with ⟨⟨hLocalOut, hCellsOut, hCounterF, _⟩, _, hCapacityF⟩
  rcases hCellsOut with ⟨outF, hOutF, _hCellsF⟩
  have hOutFLength : 12 * (n - 2) ≤ outF.length := hCapacityF outF hOutF
  have hOutF_eq : outF = outBlk := by
    rw [hFrameF ob hObScratch, hOutputMem] at hOutF
    exact (Option.some.inj hOutF).symm
  have hGuard9 : s1.locals 9 = some (.int u32 0) := by
    simpa [hReflexZero] using hCountF
  have hZero := l3Run2d_zero_reflex_guard_fan_exs s1 ob n area ed outF
    hLocal1 hLocalOut hLocal6 (hLocal7.trans h7) hGuard9 hOutF hCounterF
    hObCounter hn3 (by omega) hIndexBudget hOutFLength hroF
  rcases hZero with ⟨sf, status, hGuard, hStatus, hFanOut, hCount,
    hFanFrame, hTess, hFanCells⟩
  have hAfterGuard : ExS Gen.prog s1
      (.seq l3Run2dReflexCountGuard l3Run2dPostGuardTail)
      (.ret (some (.int u32 status))) sf := ExS.seq_ret hGuard
  have hAll : ExS Gen.prog s l3Run2dPostPrelude
      (.ret (some (.int u32 status))) sf := by
    unfold l3Run2dPostPrelude
    exact ExS.seq hSet9 (ExS.seq hLoop0 (ExS.seq hLoop1 hAfterGuard))
  refine ⟨sf, status, hAll, hStatus, ?_, hCount, ?_, hTess, ?_⟩
  · simpa [hOutF_eq] using hFanOut
  · intro b hbOb hbCounter hbScratch
    rw [hFanFrame b hbOb hbCounter]
    exact hFrameF b hbScratch
  · simpa [hOutF_eq] using hFanCells

/-- Prepend the generated numeric assignments to the shared setup and zero
    reflex fan dispatch. The guard returns from run2d, so the following Loop3
    and final-emission statements are skipped by the generated semantics. -/
theorem l3Run2d_numeric_zero_reflex_dispatch_exs
    (s sNum : State) (scaleArgs areaArgs : List Expr)
    (sb po no vo ro n ob : Nat)
    (X Y : Nat → Nat) (F : Nat → Bool) (blk outBlk : Block)
    (wd ed : Nat)
    (hNumeric : ExS Gen.prog s
      (l3Run2dNumericPrelude scaleArgs areaArgs) .normal sNum)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hblk : sNum.mem sb = some blk)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : sNum.locals 0 = some (.ptr sb 0))
    (h1 : sNum.locals 1 = some (.int u32 n))
    (h6 : sNum.locals 6 = some (.f64 ed))
    (h7 : sNum.locals 7 = some (.f64 area))
    (h8 : sNum.locals 8 = some (.f64 wd))
    (hOutput : L3OutputBudgetState sNum ob n n 0 [])
    (hOutputMem : sNum.mem ob = some outBlk)
    (hObScratch : ob ≠ sb) (hObCounter : ob ≠ 1004)
    (hCounterScratch : 1004 ≠ sb) (hReflexZero : cntN F n = 0)
    (hro : sNum.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)))
    (hIndexBudget : 3 * (n - 2) < 4294967296) :
    ∃ sf status,
      ExS Gen.prog s
        (.seq (l3Run2dNumericPrelude scaleArgs areaArgs) l3Run2dPostPrelude)
        (.ret (some (.int u32 status))) sf ∧
      status = (if (!(f64IsNaN (dabsBits area) || f64IsNaN ed) &&
        decide (f64Key (dabsBits area) ≤ f64Key ed)) then 1 else 0) ∧
      sf.mem ob = some
        (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
          outBlk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = sNum.mem b) ∧
      TessValid n (fanTris n) ∧
      OutCells (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
        outBlk.drop (12 * (n - 2))) 0 (fanTris n) := by
  obtain ⟨sf, status, hSetup, hStatus, hOut, hCount, hFrame, hTess,
    hCells⟩ :=
    l3Run2d_shared_setup_zero_reflex_fan_exs sNum sb po no vo ro n ob X Y F
      blk wd ed area outBlk hLayout hPoints hblk hsb hNoHeader hn3 hnSigned
      hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap hPrevBitmap
      h0 h1 h6 h7 h8 hOutput hOutputMem hObScratch hObCounter hCounterScratch
      hReflexZero hro hXY hwd hed hF hIndexBudget
  refine ⟨sf, status, ExS.seq hNumeric hSetup, hStatus, hOut, hCount,
    hFrame, hTess, hCells⟩

/-- The full generated `run2d` body is the counter/flag prefix followed by
    the individual right-associated numeric assignments and Loop3 suffix. -/
theorem l3Run2d_body_parts :
    Gen.tobj_tess_run2d.body =
      .seq l3Run2dCounterInit
        (.seq (.ite l3Run2dFlagGuard l3Run2dFlagBranch .skip)
          (.seq (.set 5 (.call 50 l3Run2dPointArgs))
            (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
              (.const (.f64 4472406533629990549))))
              (.seq (.set 7 (.call 44 l3Run2dPointArgs))
                (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude))))) := by
  simp only [Gen.tobj_tess_run2d, l3Run2dCounterInit, l3Run2dFlagGuard,
    l3Run2dFlagBranch, l3Run2dPointArgs, l3Run2dP2dArg,
    l3Run2dPostPrelude, l3Run2dFinalEmit, l3Run2dLoop3EntryInit,
    l3Run2dFinalEmitRet, l3Run2dReflexCountGuard, l3Run2dWindExpr,
    Gen.fid_tobj_tess_emit]
  congr 1

/-- Right-associated numeric assignments followed by the postlude, matching
    the generated body's sequencing at the return-capable reflex guard. -/
def l3Run2dNumericDispatch (scaleArgs areaArgs : List Expr) : Stmt :=
  .seq (.set 5 (.call 50 scaleArgs))
    (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
      (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
      (.const (.f64 4472406533629990549))))
      (.seq (.set 7 (.call 44 areaArgs))
        (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude)))

/-- Compose the four numeric assignments individually with a verified
    postlude. Keeping the assignments separate preserves the exact right-
    associated sequencing of the generated C body. -/
theorem l3Run2d_numeric_assignments_then_dispatch_exs
    (s s5 s6 s7 s8 sf : State) (scaleArgs areaArgs : List Expr)
    (status : Val)
    (hSet5 : ExS Gen.prog s (.set 5 (.call 50 scaleArgs)) .normal s5)
    (hSet6 : ExS Gen.prog s5
      (.set 6 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.const (.f64 4472406533629990549)))) .normal s6)
    (hSet7 : ExS Gen.prog s6 (.set 7 (.call 44 areaArgs)) .normal s7)
    (hSet8 : ExS Gen.prog s7 (.set 8 l3Run2dWindExpr) .normal s8)
    (hDispatch : ExS Gen.prog s8 l3Run2dPostPrelude
      (.ret (some status)) sf) :
    ExS Gen.prog s (l3Run2dNumericDispatch scaleArgs areaArgs)
      (.ret (some status)) sf := by
  exact ExS.seq hSet5 (ExS.seq hSet6 (ExS.seq hSet7 (ExS.seq hSet8 hDispatch)))

/-- Add the counter initialization and false flag branch to a fully composed
    zero-reflex postlude, obtaining execution of the exact generated body. -/
theorem l3Run2d_generated_body_from_dispatch_exs
    (s sf : State) (status : Val)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (hro : s.ro = false)
    (hFlag : EvE Gen.prog s l3Run2dFlagGuard (.int u32 0))
    (hDispatch : ExS Gen.prog s
      (l3Run2dNumericDispatch l3Run2dPointArgs l3Run2dPointArgs)
      (.ret (some status)) sf) :
    ExS Gen.prog s Gen.tobj_tess_run2d.body (.ret (some status)) sf := by
  have hStoreVal : EvE Gen.prog s
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have hCounterUpd : s.mem.upd 1004 (encodeLE 4 0) = s.mem := by
    funext b
    by_cases hb : b = 1004
    · subst b
      simp [Mem.upd, hCounter0]
    · simp [Mem.upd, hb]
  have hWrite : encodeLE 4 0 ++ (encodeLE 4 0).drop 4 = encodeLE 4 0 := by simp
  have hStore : store s.mem (.int u32) (.ptr 1004 0) (.int u32 0) = .ok s.mem := by
    have hEncoded : encodeLE u32.bytes 0 = encodeLE 4 0 := by rfl
    rw [store, hEncoded]
    simp only [writeBytes, hCounter0]
    rw [if_pos (by simp [encodeLE_length])]
    simp [hWrite, hCounterUpd]
  have hCounter : ExS Gen.prog s l3Run2dCounterInit .normal s :=
    ExS.store (EvE.const _) hStoreVal hro hStore
  have hFlagStmt : ExS Gen.prog s
      (.ite l3Run2dFlagGuard l3Run2dFlagBranch .skip) .normal s :=
    ExS.ite (p := Gen.prog) hFlag (bc := false) (by rfl)
      (ExS.skip (p := Gen.prog))
  rw [l3Run2d_body_parts]
  simpa [l3Run2dNumericDispatch, l3Run2dPointArgs] using
    (ExS.seq hCounter (ExS.seq hFlagStmt hDispatch))

/-- Full generated-body composition for the zero-reflex fan path. The caller
    supplies the four individually verified numeric assignments and the
    shared setup theorem's postlude result; all fan output and validity facts
    pass through the exact function body execution. -/
theorem l3Run2d_zero_reflex_fan_body_from_steps_exs
    (s s5 s6 s7 s8 sf : State) (ob n : Nat) (out : Block)
    (status : Nat) (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (hro : s.ro = false)
    (hFlag : EvE Gen.prog s l3Run2dFlagGuard (.int u32 0))
    (hSet5 : ExS Gen.prog s (.set 5 (.call 50 l3Run2dPointArgs)) .normal s5)
    (hSet6 : ExS Gen.prog s5
      (.set 6 (.bin .mul (some ⟨64, false⟩)
        (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
        (.const (.f64 4472406533629990549)))) .normal s6)
    (hSet7 : ExS Gen.prog s6 (.set 7 (.call 44 l3Run2dPointArgs)) .normal s7)
    (hSet8 : ExS Gen.prog s7 (.set 8 l3Run2dWindExpr) .normal s8)
    (hSetup : ExS Gen.prog s8 l3Run2dPostPrelude
      (.ret (some (.int u32 status))) sf)
    (hOut : sf.mem ob = some out)
    (hFanCount : sf.mem 1004 = some (encodeLE 4 (n - 2)))
    (hTess : TessValid n (fanTris n))
    (hCells : OutCells out 0 (fanTris n)) :
    ExS Gen.prog s Gen.tobj_tess_run2d.body
      (.ret (some (.int u32 status))) sf ∧
    sf.mem ob = some out ∧ sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
    TessValid n (fanTris n) ∧ OutCells out 0 (fanTris n) := by
  have hDispatch := l3Run2d_numeric_assignments_then_dispatch_exs s s5 s6 s7 s8 sf
    l3Run2dPointArgs l3Run2dPointArgs (.int u32 status)
    hSet5 hSet6 hSet7 hSet8 hSetup
  have hBody := l3Run2d_generated_body_from_dispatch_exs s sf (.int u32 status)
    hCounter0 hro hFlag hDispatch
  exact ⟨hBody, hOut, hFanCount, hTess, hCells⟩

/-! ### Composition through Loop3 and the generated final emit -/

/-- Starting from the caller-ready projected state, execute the generated
    Loop0/Loop1 setup, terminate Loop3, and run the actual final emit/return
    tail. The conclusion exposes the output cells written by the caller. -/
theorem l3_projected_setup_to_run2d_output
    (st : State) (sb po no vo ro n ob : Nat) (X Y : Nat → Nat)
    (F : Nat → Bool) (blk : Block) (wd ed : Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hblk : st.mem sb = some blk)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h1 : st.locals 1 = some (.int u32 n))
    (h6 : st.locals 6 = some (.f64 ed)) (h8 : st.locals 8 = some (.f64 wd))
    (hOutput : L3OutputBudgetState st ob n n 0 [])
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb)
    (hReflexNonzero : 0 < cntN F n) (hro : st.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)))
    (hEps : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64)
    (hIndexBudget : 3 * (n - 2) < 4294967296) :
    ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
      ExS Gen.prog st l3Run2dPostPrelude
        (.ret (some status)) sf ∧
      sf.locals 2 = some (.ptr ob 0) ∧ sf.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  obtain ⟨s9, s0, s1, s14, s15, s16, s17, s18, hSet9, h10Loop0, h11Loop1,
    hGuardExec, h14, h15, h16, h17, h18, hOuter, hSetupFrame, h14v⟩ :=
    l3Run2d_shared_setup_entry_exs st
    sb po no vo ro n ob X Y F blk wd ed hLayout hPoints hblk hsb hNoHeader
    hn3 hnSigned hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap
    hPrevBitmap h0 h1 h6 h8 hOutput hObScratch hCounterScratch hReflexNonzero
    hro hXY hwd hed hF hEps
  have hCoordinateBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64 := hXY
  have hTerm := l3Loop3_terminate_from_outer_invariant_frame sb po no vo ro n ob
    X Y (nxtVal n) (prvVal n) s18 hOuter ⟨0, by decide, h14v⟩ hsb hnSigned hCoordinateBound
    hIndexBudget hObCounter hObScratch hCounterScratch
    (by omega) hPointNext hPointPrev hNextBitmap hPrevBitmap hNoHeader
    hPointBitmap hNextBitmap hPrevBitmap
  obtain ⟨sLoop, hLoop, hExit, hLoopFrame, hLoopStatus⟩ := hTerm
  have hLoopBundle : ∃ sl, ExS Gen.prog s18 Gen.tobj_tess_run2d_loop3
      .normal sl ∧ (∃ NX PV : Nat → Nat,
        L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV 0 sl) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sl.mem b = s18.mem b) ∧
      (∃ m, m < 4294967296 ∧ sl.locals 14 = some (.int u32 m)) :=
    ⟨sLoop, hLoop, hExit, hLoopFrame, hLoopStatus⟩
  obtain ⟨sf, status, k, ts, cur, out, NX, hTail, hOutLocal, hOutMem,
    hOutCells, hCounter, hTess, hTailFrame, hStatusShape⟩ := l3Loop3_terminate_and_run2d_tail_out_cells
      sb po no vo ro n ob X Y s18 hLoopBundle hsb hnSigned hIndexBudget
      hObCounter hObScratch hCounterScratch
  have hEntryTail := ExS.seq h14
      (ExS.seq h15 (ExS.seq h16 (ExS.seq h17 (ExS.seq h18 hTail))))
  have hAfterGuard := ExS.seq hGuardExec hEntryTail
  have hAfterLoop1 := ExS.seq h11Loop1 hAfterGuard
  have hAfterLoop0 := ExS.seq h10Loop0 hAfterLoop1
  have hWhole := ExS.seq hSet9 hAfterLoop0
  exact ⟨sf, status, k, ts, cur, out, NX,
    (by simpa [l3Run2dPostPrelude, l3Run2dPostGuardTail] using hWhole),
    hOutLocal, hOutMem,
    hOutCells, hCounter, hTess,
    fun b hbo hbc hbs => (hTailFrame b hbo hbc hbs).trans (hSetupFrame b hbs),
    hStatusShape⟩

/-- Compose the generated scale, epsilon, signed-area, and winding prelude
    with the projected setup and Loop3 output proof. The caller supplies the
    geometric relation and numeric side conditions required by the Loop3
    invariant; the two scan results themselves are obtained from `PointCells`.
    `hEd` and `hWd` identify the caller's epsilon and winding values with the
    values computed by the generated prelude. -/
theorem l3_projected_numeric_to_run2d_output
    (s : State) (sb po no vo ro n ob : Nat) (X Y : Nat → Nat)
    (F : Nat → Bool) (blk : Block) (wd ed : Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hblk : s.mem sb = some blk)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : s.locals 0 = some (.ptr sb 0))
    (h1 : s.locals 1 = some (.int u32 n))
    (hOutput : L3OutputBudgetState s ob n n 0 [])
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) (hReflexNonzero : 0 < cntN F n)
    (hro : s.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hx : ∀ j, j < n → f64IsNaN (dabsBits (X j)) = false)
    (hy : ∀ j, j < n → f64IsNaN (dabsBits (Y j)) = false)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)))
    (hEps : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hEd : ed = F64.mulBits
      (F64.mulBits (scaleFold (fun i => (X i, Y i)) 0 n)
        (scaleFold (fun i => (X i, Y i)) 0 n)) 4472406533629990549)
    (hWd : wd = l3Run2dWindBits
      (F64.mulBits 4602678819172646912
        (saFold (fun i => (X i, Y i)) n 0 n))) :
    ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
        (cur : Nat) (out : Block) (NX : Nat → Nat),
        ExS Gen.prog s
          (.seq (.set 5 (.call 50 l3Run2dPointArgs))
            (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
              (.const (.f64 4472406533629990549))))
              (.seq (.set 7 (.call 44 l3Run2dPointArgs))
                (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude))))
          (.ret (some status)) sf ∧
        sf.locals 2 = some (.ptr ob 0) ∧ sf.mem ob = some out ∧
        (∀ i, i < n - 2 →
          (out.drop (12 * i)).take 4 =
            encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
          (out.drop (12 * i + 4)).take 4 =
            encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
          (out.drop (12 * i + 8)).take 4 =
            encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
        sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
        TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
        (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b) ∧
        (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  have hCalls := l3Run2d_projected_numeric_calls s sb po no vo ro n X Y blk
    hLayout hPoints hblk h0 h1 hsb hnSigned (by omega) hXY hx hy
  have hPrelude := l3Run2d_wind_assignment_exs s l3Run2dPointArgs
    l3Run2dPointArgs
    (scaleFold (fun i => (X i, Y i)) 0 n)
    (F64.mulBits 4602678819172646912
      (saFold (fun i => (X i, Y i)) n 0 n)) hCalls.1 hCalls.2
  rcases hPrelude with ⟨s5, s6, s7, s8, hSet5, hSet6, hSet7, hSet8, hFinalState⟩
  let scaleBits := scaleFold (fun i => (X i, Y i)) 0 n
  let epsBits := F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549
  let areaBits := F64.mulBits 4602678819172646912
    (saFold (fun i => (X i, Y i)) n 0 n)
  let wdBits := l3Run2dWindBits areaBits
  let sNum : State := { s with locals :=
    (l3Run2dScaleAreaLocals s.locals scaleBits epsBits areaBits).upd 8 (.f64 wdBits) }
  have hs8 : s8 = sNum := by
    simpa [sNum, scaleBits, epsBits, areaBits, wdBits,
      l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals, Locals.upd] using hFinalState
  have hRunPrelude : ExS Gen.prog s
      (l3Run2dNumericPrelude l3Run2dPointArgs l3Run2dPointArgs) .normal sNum := by
    simpa [hs8, sNum, scaleBits, epsBits, areaBits, wdBits,
      l3Run2dNumericPrelude, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals] using
      (ExS.seq hSet5 (ExS.seq hSet6 (ExS.seq hSet7 hSet8)))
  have h0Num : sNum.locals 0 = some (.ptr sb 0) := by
    simpa [sNum, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals] using h0
  have h1Num : sNum.locals 1 = some (.int u32 n) := by
    simpa [sNum, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals] using h1
  have h6Num : sNum.locals 6 = some (.f64 ed) := by
    simp [sNum, scaleBits, epsBits, areaBits, wdBits,
      l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals, hEd]
  have h8Num : sNum.locals 8 = some (.f64 wd) := by
    simp [sNum, scaleBits, epsBits, areaBits, wdBits,
      l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals, hWd]
  have hOutputNum : L3OutputBudgetState sNum ob n n 0 [] := by
    rcases hOutput with ⟨⟨hLoc2, hCells, hCounter, hLen⟩, hCount, hCap⟩
    refine ⟨⟨?_, ?_, ?_, hLen⟩, hCount, ?_⟩
    · simpa [sNum, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals] using hLoc2
    · rcases hCells with ⟨out, hMem, hOutCells⟩
      exact ⟨out, by simpa [sNum] using hMem, hOutCells⟩
    · simpa [sNum] using hCounter
    · intro out hMem
      apply hCap out
      simpa [sNum] using hMem
  have hOutput := l3_projected_setup_to_run2d_output sNum sb po no vo ro n ob
    X Y F blk wd ed hLayout hPoints (by simpa [sNum] using hblk) hsb hNoHeader
    hn3 hnSigned hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap
    hPrevBitmap h0Num h1Num h6Num h8Num hOutputNum hObCounter hObScratch
    hCounterScratch hReflexNonzero (by simpa [sNum] using hro) hXY hwd hed hF
    hEps hIndexBudget
  rcases hOutput with ⟨sf, status, k, ts, cur, out, NX,
    hRest, hOutLocal, hOutMem, hOutCells, hCounter, hTess, hFrameOut, hSU⟩
  have hRest8 : ExS Gen.prog s8 l3Run2dPostPrelude
      (.ret (some status)) sf := by
    simpa [hs8] using hRest
  have hNumericTail : ExS Gen.prog s
      (.seq (.set 5 (.call 50 l3Run2dPointArgs))
        (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
          (.const (.f64 4472406533629990549))))
          (.seq (.set 7 (.call 44 l3Run2dPointArgs))
            (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude))))
      (.ret (some status)) sf := by
    simpa [hs8] using
      (ExS.seq hSet5 (ExS.seq hSet6 (ExS.seq hSet7 (ExS.seq hSet8 hRest8))))
  exact ⟨sf, status, k, ts, cur, out, NX,
    hNumericTail, hOutLocal, hOutMem, hOutCells, hCounter, hTess, hFrameOut, hSU⟩

/-- Add the counter initialization and run2d flag dispatch around the
    numeric and Loop3 suffix. The counter already contains zero and the guard
    evaluates to unsigned zero, so execution follows the generated
    triangulation path. The result is execution of the exact generated body. -/
theorem l3Run2d_counter_flag_numeric_tail_exs
    (s : State) (ob n sb : Nat)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (hro : s.ro = false)
    (hFlag : EvE Gen.prog s l3Run2dFlagGuard (.int u32 0))
    (hOutput : ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
        (cur : Nat) (out : Block) (NX : Nat → Nat),
        ExS Gen.prog s
          (.seq (.set 5 (.call 50 l3Run2dPointArgs))
            (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
              (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
              (.const (.f64 4472406533629990549))))
              (.seq (.set 7 (.call 44 l3Run2dPointArgs))
                (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude))))
          (.ret (some status)) sf ∧
        sf.locals 2 = some (.ptr ob 0) ∧ sf.mem ob = some out ∧
        (∀ i, i < n - 2 →
          (out.drop (12 * i)).take 4 =
            encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
          (out.drop (12 * i + 4)).take 4 =
            encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
          (out.drop (12 * i + 8)).take 4 =
            encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
        sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
        TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
        (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b) ∧
        (∃ m, m < 4294967296 ∧ status = .int u32 m)) :
    ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
      ExS Gen.prog s Gen.tobj_tess_run2d.body
        (.ret (some status)) sf ∧
      sf.locals 2 = some (.ptr ob 0) ∧ sf.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  rcases hOutput with ⟨sf, status, k, ts, cur, out, NX,
    hTail, hLocal, hMem, hCells, hCount, hTess, hFrame, hSU⟩
  have hStoreVal : EvE Gen.prog s
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have hCounterUpd : s.mem.upd 1004 (encodeLE 4 0) = s.mem := by
    funext b
    by_cases hb : b = 1004
    · subst b
      simp [Mem.upd, hCounter0]
    · simp [Mem.upd, hb]
  have hEncoded : encodeLE u32.bytes 0 = encodeLE 4 0 := by rfl
  have hWrite : encodeLE 4 0 ++ (encodeLE 4 0).drop 4 = encodeLE 4 0 := by
    simp
  have hStoredLength : (encodeLE 4 0).length = 4 := encodeLE_length 4 0
  have hStore : store s.mem (.int u32) (.ptr 1004 0) (.int u32 0) = .ok s.mem := by
    rw [store, hEncoded]
    simp only [writeBytes, hCounter0]
    rw [if_pos (by simp [hStoredLength])]
    simp [hWrite, hCounterUpd]
  have hCounterStmt : ExS Gen.prog s l3Run2dCounterInit .normal s := by
    exact ExS.store (EvE.const _) hStoreVal hro hStore
  have hFlagStmt : ExS Gen.prog s
      (.ite l3Run2dFlagGuard l3Run2dFlagBranch .skip) .normal s :=
    ExS.ite (p := Gen.prog) hFlag (bc := false) (by rfl)
      (ExS.skip (p := Gen.prog))
  have hRest : ExS Gen.prog s
      (.seq (.ite l3Run2dFlagGuard l3Run2dFlagBranch .skip)
        (.seq (.set 5 (.call 50 l3Run2dPointArgs))
          (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
            (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
            (.const (.f64 4472406533629990549))))
            (.seq (.set 7 (.call 44 l3Run2dPointArgs))
              (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude)))))
      (.ret (some status)) sf :=
    ExS.seq hFlagStmt hTail
  have hWhole : ExS Gen.prog s Gen.tobj_tess_run2d.body
      (.ret (some status)) sf := by
    rw [l3Run2d_body_parts]
    exact ExS.seq hCounterStmt hRest
  exact ⟨sf, status, k, ts, cur, out, NX,
    hWhole, hLocal, hMem, hCells, hCount, hTess, hFrame, hSU⟩

/-- Result of the numeric assignments and projected Loop3 suffix, before the
    counter/flag prefix is composed. -/
def L3Run2dNumericOutput (s : State) (ob n sb : Nat) : Prop :=
  ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
    ExS Gen.prog s
      (.seq (.set 5 (.call 50 l3Run2dPointArgs))
        (.seq (.set 6 (.bin .mul (some ⟨64, false⟩)
          (.bin .mul (some ⟨64, false⟩) (.var 5) (.var 5))
          (.const (.f64 4472406533629990549))))
          (.seq (.set 7 (.call 44 l3Run2dPointArgs))
            (.seq (.set 8 l3Run2dWindExpr) l3Run2dPostPrelude))))
      (.ret (some status)) sf ∧
    sf.locals 2 = some (.ptr ob 0) ∧ sf.mem ob = some out ∧
    (∀ i, i < n - 2 →
      (out.drop (12 * i)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
      (out.drop (12 * i + 4)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
      (out.drop (12 * i + 8)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
    sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
    TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
    (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b) ∧
    (∃ m, m < 4294967296 ∧ status = .int u32 m)

/-- Complete `run2d` body result, including its output cells. -/
def L3Run2dBodyOutput (s : State) (ob n sb : Nat) : Prop :=
  ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
    ExS Gen.prog s Gen.tobj_tess_run2d.body (.ret (some status)) sf ∧
    sf.locals 2 = some (.ptr ob 0) ∧ sf.mem ob = some out ∧
    (∀ i, i < n - 2 →
      (out.drop (12 * i)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
      (out.drop (12 * i + 4)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
      (out.drop (12 * i + 8)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
    sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
    TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
    (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b) ∧
    (∃ m, m < 4294967296 ∧ status = .int u32 m)

/-- With the concrete low-bit condition, the projected numeric suffix is an
    execution of the complete generated run2d body. -/
theorem l3Run2d_numeric_to_body_exs
    (s : State) (ob n f sb : Nat)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (hro : s.ro = false)
    (h3 : s.locals 3 = some (.int u32 f)) (hmask : f &&& 3 = 0)
    (hOutput : L3Run2dNumericOutput s ob n sb) :
    L3Run2dBodyOutput s ob n sb := by
  unfold L3Run2dBodyOutput
  unfold L3Run2dNumericOutput at hOutput
  have hOr : EvE Gen.prog s
      (.bin .bor (some IntTy.i32) (.const (.int IntTy.i32 2))
        (.const (.int IntTy.i32 1))) (.int IntTy.i32 3) :=
    EvE.bin (EvE.const _) (EvE.const _) (evalBin_bor_i32 2 1)
  have hCast : EvE Gen.prog s
      (.cast u32 (.bin .bor (some IntTy.i32)
        (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))))
      (.int u32 3) :=
    EvE.cast hOr (evalCast_i32_to_u32 3 (by decide))
  have hFlagEval := EvE.bin (EvE.var h3) hCast (evalBin_band_u32 f 3)
  have hFlag : EvE Gen.prog s l3Run2dFlagGuard (.int u32 0) := by
    simpa [l3Run2dFlagGuard, hmask, u32] using hFlagEval
  exact l3Run2d_counter_flag_numeric_tail_exs s ob n sb hCounter0 hro
    hFlag hOutput

/-- The exact parameter frame used by generated function 54. -/
def l3Run2dFunctionFrame (m : Mem) (wb n ob flags : Nat) : State :=
  ⟨frameLocals Gen.tobj_tess_run2d.params
      [.ptr wb 0, .int u32 n, .ptr ob 0, .int u32 flags],
    m, false⟩

/-- Instantiate the unsigned flag proof directly in function 54's parameter
    frame. The numeric-output witness is the result of the projected Loop3
    theorem at this exact state. -/
theorem l3Run2d_function_frame_body_exs
    (m : Mem) (wb ob n flags : Nat)
    (hCounter0 : m 1004 = some (encodeLE 4 0))
    (hmask : flags &&& 3 = 0)
    (hOutput : L3Run2dNumericOutput (l3Run2dFunctionFrame m wb n ob flags) ob n wb) :
    L3Run2dBodyOutput (l3Run2dFunctionFrame m wb n ob flags) ob n wb := by
  have h3 : (l3Run2dFunctionFrame m wb n ob flags).locals 3 =
      some (.int u32 flags) := by
    simp [l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  exact l3Run2d_numeric_to_body_exs _ ob n flags wb hCounter0 rfl h3 hmask hOutput

theorem l3Run2d_generated_call_args
    (s : State) (db wb ob n c : Nat) (dblk : Block)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr wb 0))
    (hdb : s.mem db = some dblk) (hlen : 28 ≤ dblk.length)
    (hcap : (dblk.drop 24).take 4 = encodeLE 4 c)
    (hc : c < 4294967296) :
    EvArgs Gen.prog s
      [.var 9, .var 2, .var 6,
        .load (.int u32) (.field (.var 0) 24)]
      [.ptr wb 0, .int u32 n, .ptr ob 0, .int u32 c] := by
  have hField : EvE Gen.prog s (.field (.var 0) 24) (.ptr db 24) :=
    EvE.field (EvE.var h0) (by simp [ptrAddN, hdb]; omega)
  have hCapLoad : EvE Gen.prog s
      (.load (.int u32) (.field (.var 0) 24)) (.int u32 c) :=
    EvE.load hField (load_u32_at s.mem db 24 dblk c hdb (by omega) hcap hc)
  exact EvArgs.cons (EvE.var h9) (EvArgs.cons (EvE.var h2)
    (EvArgs.cons (EvE.var h6) (EvArgs.cons hCapLoad EvArgs.nil)))

/-- The generated mask test is false whenever the low two flag bits are
    clear. Its value is an unsigned result of the bitwise expression. -/
theorem l3Run2d_flag_guard_false
    (s : State) (f : Nat)
    (h3 : s.locals 3 = some (.int u32 f))
    (hmask : f &&& 3 = 0) :
    EvE Gen.prog s l3Run2dFlagGuard (.int u32 0) := by
  have hOr : EvE Gen.prog s
      (.bin .bor (some IntTy.i32) (.const (.int IntTy.i32 2))
        (.const (.int IntTy.i32 1))) (.int IntTy.i32 3) := by
    exact EvE.bin (EvE.const _) (EvE.const _) (evalBin_bor_i32 2 1)
  have hCast : EvE Gen.prog s
      (.cast u32 (.bin .bor (some IntTy.i32)
        (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))))
      (.int u32 3) :=
    EvE.cast hOr (evalCast_i32_to_u32 3 (by decide))
  have hBand := EvE.bin (EvE.var h3) hCast (evalBin_band_u32 f 3)
  simpa [l3Run2dFlagGuard, hmask, u32] using hBand

/-- Evaluate the same generated flag guard for its nonzero branch. This is
    the dispatch fact needed to compose `l3Run2d_fan_branch_exs` with the
    actual run2d body. -/
theorem l3Run2d_flag_guard_true
    (s : State) (f : Nat)
    (h3 : s.locals 3 = some (.int u32 f))
    (hmask : f &&& 3 ≠ 0) :
    EvE Gen.prog s l3Run2dFlagGuard (.int u32 (f % 4)) ∧ f % 4 ≠ 0 := by
  have hOr : EvE Gen.prog s
      (.bin .bor (some IntTy.i32) (.const (.int IntTy.i32 2))
        (.const (.int IntTy.i32 1))) (.int IntTy.i32 3) := by
    exact EvE.bin (EvE.const _) (EvE.const _) (evalBin_bor_i32 2 1)
  have hCast : EvE Gen.prog s
      (.cast u32 (.bin .bor (some IntTy.i32)
        (.const (.int IntTy.i32 2)) (.const (.int IntTy.i32 1))))
      (.int u32 3) :=
    EvE.cast hOr (evalCast_i32_to_u32 3 (by decide))
  have hBand := EvE.bin (EvE.var h3) hCast (evalBin_band_u32 f 3)
  have hGuard : EvE Gen.prog s l3Run2dFlagGuard (.int u32 (f % 4)) := by
    simpa [l3Run2dFlagGuard, u32] using hBand
  have hMask : f &&& 3 = f % 4 := by
    have h := Nat.and_two_pow_sub_one_eq_mod f 2
    have hp : 2 ^ 2 = 4 := by decide
    have hm : 2 ^ 2 - 1 = 3 := by decide
    rw [hp, hm] at h
    simpa using h
  exact ⟨hGuard, by rw [← hMask]; exact hmask⟩

/-- Full generated function-54 body on the nonzero low-flag path. The initial
    counter store is a no-op when the counter already contains zero; the flag
    dispatch then executes function 48 and returns its generated status. -/
theorem l3Run2d_fan_body_exs
    (s : State) (ob n flags : Nat) (oblk : Block)
    (h1 : s.locals 1 = some (.int u32 n))
    (h2 : s.locals 2 = some (.ptr ob 0))
    (h3 : s.locals 3 = some (.int u32 flags))
    (hob : s.mem ob = some oblk)
    (hcounter : s.mem 1004 = some (encodeLE 4 0))
    (hobCounter : ob ≠ 1004)
    (hn3 : 3 ≤ n) (hn : n < 4294967296)
    (hIndex : 3 * (n - 2) < 4294967296)
    (hCapacity : 12 * (n - 2) ≤ oblk.length)
    (hro : s.ro = false) (hmask : flags &&& 3 ≠ 0) :
    ∃ sf, ExS Gen.prog s Gen.tobj_tess_run2d.body
        (.ret (some (.int u32 (if flags &&& 2 = 0 then 0 else 1)))) sf ∧
      sf.mem ob = some
        (oblk.take 0 ++ (fanTris n).flatMap triBytes ++ oblk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → sf.mem b = s.mem b) := by
  have hStoreVal : EvE Gen.prog s
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have hCounterUpd : s.mem.upd 1004 (encodeLE 4 0) = s.mem := by
    funext b
    by_cases hb : b = 1004
    · subst b
      simp [Mem.upd, hcounter]
    · simp [Mem.upd, hb]
  have hEncoded : encodeLE u32.bytes 0 = encodeLE 4 0 := by rfl
  have hWrite : encodeLE 4 0 ++ (encodeLE 4 0).drop 4 = encodeLE 4 0 := by simp
  have hStoredLength : (encodeLE 4 0).length = 4 := encodeLE_length 4 0
  have hStore : store s.mem (.int u32) (.ptr 1004 0) (.int u32 0) = .ok s.mem := by
    rw [store, hEncoded]
    simp only [writeBytes, hcounter]
    rw [if_pos (by simp [hStoredLength])]
    simp [hWrite, hCounterUpd]
  have hCounterStmt : ExS Gen.prog s l3Run2dCounterInit .normal s :=
    ExS.store (EvE.const _) hStoreVal hro hStore
  obtain ⟨hGuard, hGuardNZ⟩ := l3Run2d_flag_guard_true s flags h3 hmask
  have hGuardTruth : truthy (.int u32 (flags % 4)) = .ok true := by
    simp [truthy, hGuardNZ]
  obtain ⟨sf, hFan, hOut, hCount, hFrame⟩ :=
    l3Run2d_fan_branch_exs s ob n flags oblk
    h1 h2 h3 hob hcounter hobCounter hn3 hn hIndex hCapacity hro
  have hDispatch : ExS Gen.prog s
      (.ite l3Run2dFlagGuard l3Run2dFlagBranch .skip)
      (.ret (some (.int u32 (if flags &&& 2 = 0 then 0 else 1)))) sf :=
    ExS.ite hGuard (bc := true) hGuardTruth hFan
  have hBody : ExS Gen.prog s Gen.tobj_tess_run2d.body
      (.ret (some (.int u32 (if flags &&& 2 = 0 then 0 else 1)))) sf := by
    rw [l3Run2d_body_parts]
    exact ExS.seq hCounterStmt (ExS.seq_ret hDispatch)
  exact ⟨sf, hBody, by simpa using hOut, by simpa using hCount, hFrame⟩

/-- The generated call with its concrete four parameter values. This removes
    the abstract argument list and function descriptor from the call bridge:
    a body proof in the frame formed from the actual caller locals composes
    directly with `run54Gen`. -/
theorem l3Run2d_actual_call_exs
    (s : State) (db wb ob n c : Nat) (dblk : Block)
    (status : Val) (sf : State)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr wb 0))
    (hdb : s.mem db = some dblk) (hlen : 28 ≤ dblk.length)
    (hcap : (dblk.drop 24).take 4 = encodeLE 4 c)
    (hc : c < 4294967296)
    (hBody : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_run2d.params
        [.ptr wb 0, .int u32 n, .ptr ob 0, .int u32 c], s.mem, s.ro⟩
      Gen.tobj_tess_run2d.body (.ret (some status)) sf)
    (hCounter : sf.mem 1004 = some (encodeLE 4 (n - 2))) :
    ∃ sc, ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧ sc.mem = sf.mem ∧
      sc.mem ob = sf.mem ob ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) := by
  have hArgs := l3Run2d_generated_call_args s db wb ob n c dblk
    h0 h2 h6 h9 hdb hlen hcap hc
  have hCall := ExS.call_dst (p := Gen.prog) (d := 12) (f := 54)
    (args := [.var 9, .var 2, .var 6,
      .load (.int u32) (.field (.var 0) 24)])
    (vs := [.ptr wb 0, .int u32 n, .ptr ob 0, .int u32 c])
    (fn := Gen.tobj_tess_run2d) (v := status) (s' := sf)
    hArgs (by rfl) (by simp [Gen.tobj_tess_run2d]) hBody
  refine ⟨{ s with mem := sf.mem, locals := s.locals.upd 12 status }, hCall,
    ?_, rfl, ?_, ?_⟩
  · simp [Locals.upd]
  · rfl
  · exact hCounter

/-- Lift the generated force-fan body through `core_d`'s actual run2d call.
    This branch needs only the caller's output allocation and flag field; it
    does not depend on projected coordinates or the Loop3 geometric proof. -/
theorem l3Run2d_force_fan_call_exs
    (s : State) (db wb ob n flags : Nat) (dblk outBlk : Block)
    (hro : s.ro = false)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr wb 0))
    (hdb : s.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hOutputMem : s.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (hObCounter : ob ≠ 1004)
    (hn3 : 3 ≤ n) (hnBound : n < 4294967296)
    (hIndex : 3 * (n - 2) < 4294967296)
    (hFlagsFan : flags &&& 3 ≠ 0) :
    ∃ (sc : State) (status : Nat),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some (.int u32 status) ∧
      status = (if flags &&& 2 = 0 then 0 else 1) ∧
      sc.mem ob = some
        (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++ outBlk.drop (12 * (n - 2))) ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → sc.mem b = s.mem b) := by
  let frame := l3Run2dFunctionFrame s.mem wb n ob flags
  have h1Frame : frame.locals 1 = some (.int u32 n) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h2Frame : frame.locals 2 = some (.ptr ob 0) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h3Frame : frame.locals 3 = some (.int u32 flags) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hFan := l3Run2d_fan_body_exs frame ob n flags outBlk
    h1Frame h2Frame h3Frame
    (by simpa [frame, l3Run2dFunctionFrame] using hOutputMem)
    (by simpa [frame, l3Run2dFunctionFrame] using hCounter0) hObCounter hn3 hnBound hIndex
    (by simpa [frame] using hOutputLength)
    (by simp [frame, l3Run2dFunctionFrame, hro]) hFlagsFan
  rcases hFan with ⟨sf, hBody, hOut, hCount, hFrame⟩
  let status := if flags &&& 2 = 0 then 0 else 1
  have hBodyFrame : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_run2d.params
        [.ptr wb 0, .int u32 n, .ptr ob 0, .int u32 flags], s.mem, s.ro⟩
      Gen.tobj_tess_run2d.body (.ret (some (.int u32 status))) sf := by
    simpa [frame, l3Run2dFunctionFrame, status, hro, Gen.tobj_tess_run2d] using hBody
  obtain ⟨sc, hCall, hStatus, hMemAll, _hMem, hCounter⟩ :=
    l3Run2d_actual_call_exs s db wb ob n flags dblk (.int u32 status) sf
      h0 h2 h6 h9 hdb hdbLength hflags hflagsBound hBodyFrame hCount
  refine ⟨sc, status, hCall, hStatus, rfl, ?_, hCounter, ?_⟩
  · rw [hMemAll]
    simpa [status] using hOut
  · intro b hbOb hbCounter
    rw [hMemAll]
    simpa [frame, l3Run2dFunctionFrame] using hFrame b hbOb hbCounter

/-- Compose a completed proof in function 54's parameter frame with the
    concrete generated call from a `core_d` state. This transfers the final
    output cells and counter through `call_dst` to caller memory. -/
theorem l3Run2d_function_frame_call_exs
    (s : State) (db wb ob n flags : Nat) (dblk : Block)
    (hro : s.ro = false)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr wb 0))
    (hdb : s.mem db = some dblk) (hlen : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hOutput : L3Run2dBodyOutput
      (l3Run2dFunctionFrame s.mem wb n ob flags) ob n wb) :
    ∃ (sc sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧ sc.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ wb → sc.mem b = s.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  rcases hOutput with ⟨sf, status, k, ts, cur, out, NX,
    hBody, _hLocal, hMem, hCells, hCount, hTess, hFrame, hSU⟩
  have hBodyFrame : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_run2d.params
        [.ptr wb 0, .int u32 n, .ptr ob 0, .int u32 flags], s.mem, s.ro⟩
      Gen.tobj_tess_run2d.body (.ret (some status)) sf := by
    simpa [l3Run2dFunctionFrame, hro, Gen.tobj_tess_run2d] using hBody
  obtain ⟨sc, hCall, hStatus, hMemEq, _hMemOb, hCounter⟩ :=
    l3Run2d_actual_call_exs s db wb ob n flags dblk status sf
      h0 h2 h6 h9 hdb hlen hflags hflagsBound hBodyFrame hCount
  refine ⟨sc, sf, status, k, ts, cur, out, NX,
    hCall, hStatus, ?_, ?_, hCounter, hTess, ?_, hSU⟩
  · rw [hMemEq]
    exact hMem
  · intro i hi
    exact hCells i hi
  · intro b hbo hbc hbs
    rw [hMemEq]
    exact hFrame b hbo hbc hbs

/-- Direct composition from the projected numeric witness in the real
    function-54 parameter frame through `core_d`'s generated run2d call. -/
theorem l3Run2d_projected_numeric_call_exs
    (s : State) (db wb ob n flags : Nat) (dblk : Block)
    (hro : s.ro = false)
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr wb 0))
    (hdb : s.mem db = some dblk) (hlen : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (hmask : flags &&& 3 = 0)
    (hOutput : L3Run2dNumericOutput
      (l3Run2dFunctionFrame s.mem wb n ob flags) ob n wb) :
    ∃ (sc sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧ sc.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ wb → sc.mem b = s.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  have hBody := l3Run2d_function_frame_body_exs s.mem wb ob n flags
    hCounter0 hmask hOutput
  exact l3Run2d_function_frame_call_exs s db wb ob n flags dblk hro
    h0 h2 h6 h9 hdb hlen hflags hflagsBound hBody

/-- Derive the function-54 numeric witness from the caller's projected work
    block, output allocation, and geometric premises, then execute the actual
    generated `run54Gen` call. -/
def l3ProjectedScaleValue (X Y : Nat → Nat) (n : Nat) : Nat :=
  scaleFold (fun i => (X i, Y i)) 0 n

def l3ProjectedEpsilonValue (X Y : Nat → Nat) (n : Nat) : Nat :=
  F64.mulBits
    (F64.mulBits (l3ProjectedScaleValue X Y n)
      (l3ProjectedScaleValue X Y n))
    4472406533629990549

def l3ProjectedWindValue (X Y : Nat → Nat) (n : Nat) : Nat :=
  l3Run2dWindBits
    (F64.mulBits 4602678819172646912
      (saFold (fun i => (X i, Y i)) n 0 n))

theorem l3ProjectedWindValue_lt_two64 (X Y : Nat → Nat) (n : Nat) :
    l3ProjectedWindValue X Y n < 2 ^ 64 := by
  unfold l3ProjectedWindValue l3Run2dWindBits F64.negBits F64.p2
  split <;> decide

def l3ProjectedReflexFlags (X Y : Nat → Nat) (n : Nat) (wd ed : Nat) : Nat → Bool :=
  fun j => reflexFlag wd ed
    (X (prvVal n j)) (Y (prvVal n j)) (X j) (Y j)
    (X (nxtVal n j)) (Y (nxtVal n j))

theorem l3_projected_point_cells_to_run2d_call_exs
    (s : State) (db sb ob n flags cap po no vo ro : Nat)
    (X Y : Nat → Nat) (dblk blk outBlk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y)
    (hScratch : s.mem sb = some blk)
    (hOutputMem : s.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr sb 0))
    (hdb : s.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hCapacityBound : cap < 4294967296)
    (hCapacityEnough : 3 * (n - 2) ≤ cap)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb)
    (hReflexNonzero : 0 < cntN
      (l3ProjectedReflexFlags X Y n
        (l3ProjectedWindValue X Y n) (l3ProjectedEpsilonValue X Y n)) n)
    (hro : s.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hx : ∀ j, j < n → f64IsNaN (dabsBits (X j)) = false)
    (hy : ∀ j, j < n → f64IsNaN (dabsBits (Y j)) = false)
    (hed : l3ProjectedEpsilonValue X Y n < 2 ^ 64)
    (hEps : ∀ r, r ≤ 2 →
      F64.mulBits (l3ProjectedEpsilonValue X Y n) (l3EpsSel r) < 2 ^ 64)
    (hflagsClear : flags &&& 3 = 0) :
    ∃ (sc : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧ sc.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sc.mem b = s.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  let wd := l3ProjectedWindValue X Y n
  let ed := l3ProjectedEpsilonValue X Y n
  let F := l3ProjectedReflexFlags X Y n wd ed
  have hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)) := by
    intro j hj
    rfl
  have hReflexNonzero' : 0 < cntN F n := by
    simpa [F, wd, ed, l3ProjectedReflexFlags] using hReflexNonzero
  have hwd' : wd < 2 ^ 64 := by
    simpa [wd] using l3ProjectedWindValue_lt_two64 X Y n
  have hed' : ed < 2 ^ 64 := by simpa [ed] using hed
  have hEps' : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64 := by
    simpa [ed] using hEps
  have hEd : ed = F64.mulBits
      (F64.mulBits (scaleFold (fun i => (X i, Y i)) 0 n)
        (scaleFold (fun i => (X i, Y i)) 0 n)) 4472406533629990549 := by
    rfl
  have hWd : wd = l3Run2dWindBits
      (F64.mulBits 4602678819172646912
        (saFold (fun i => (X i, Y i)) n 0 n)) := by
    rfl
  let frame := l3Run2dFunctionFrame s.mem sb n ob flags
  have hFrame0 : frame.locals 0 = some (.ptr sb 0) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hFrame1 : frame.locals 1 = some (.int u32 n) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hOutputFrame : L3OutputBudgetState frame ob n n 0 [] := by
    refine ⟨⟨?_, ⟨outBlk, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
        List.idxOf?, List.findIdx?, List.findIdx?.go]
    · simpa [frame, l3Run2dFunctionFrame] using hOutputMem
    · simp [OutCells]
    · simpa [frame, l3Run2dFunctionFrame] using hCounter0
    · rfl
    · omega
    · intro out hMem
      have hout : out = outBlk := Option.some.inj (hMem.symm.trans hOutputMem)
      simpa [hout] using hOutputLength
  have hIndexBudget : 3 * (n - 2) < 4294967296 := by omega
  have hOutput := l3_projected_numeric_to_run2d_output frame sb po no vo ro n ob
    X Y F blk wd ed hLayout hPoints (by simpa [frame, l3Run2dFunctionFrame] using hScratch)
    hsb hNoHeader hn3 hnSigned hPointNext hPointPrev hNextPrev hPointBitmap
    hNextBitmap hPrevBitmap hFrame0 hFrame1 hOutputFrame hObCounter hObScratch
    hCounterScratch hReflexNonzero' (by simp [frame, l3Run2dFunctionFrame, hro])
    hXY hx hy hwd' hed' hF hEps' hIndexBudget hEd hWd
  have hNumeric : L3Run2dNumericOutput frame ob n sb := by
    unfold L3Run2dNumericOutput
    exact hOutput
  have hCall := l3Run2d_projected_numeric_call_exs s db sb ob n flags dblk
    hro h0 h2 h6 h9 hdb hdbLength hflags hflagsBound hCounter0
    hflagsClear hNumeric
  rcases hCall with ⟨sc, sf, status, k, ts, cur, out, NX,
    hRun, hStatus, hMem, hCells, hCount, hTess, hFrame, hSU⟩
  exact ⟨sc, status, k, ts, cur, out, NX,
    hRun, hStatus, hMem, hCells, hCount, hTess, hFrame, hSU⟩

/-- Projected-coordinate caller theorem for the zero-reflex dispatch. It
    computes scale, epsilon, area, and winding from the actual point cells,
    executes the generated fan-return path, and lifts its bytes and validity
    through the real function-54 call. -/
theorem l3_projected_point_cells_zero_reflex_to_run2d_call_exs
    (s : State) (db sb ob n flags cap po no vo ro : Nat)
    (X Y : Nat → Nat) (dblk blk outBlk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y)
    (hScratch : s.mem sb = some blk)
    (hOutputMem : s.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr sb 0))
    (hdb : s.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hCapacityBound : cap < 4294967296)
    (hCapacityEnough : 3 * (n - 2) ≤ cap)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb)
    (hReflexZero : cntN
      (l3ProjectedReflexFlags X Y n
        (l3ProjectedWindValue X Y n) (l3ProjectedEpsilonValue X Y n)) n = 0)
    (hro : s.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hx : ∀ j, j < n → f64IsNaN (dabsBits (X j)) = false)
    (hy : ∀ j, j < n → f64IsNaN (dabsBits (Y j)) = false)
    (hed : l3ProjectedEpsilonValue X Y n < 2 ^ 64)
    (hflagsClear : flags &&& 3 = 0) :
    ∃ (sc : State) (status : Nat),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some (.int u32 status) ∧
      status = (if (!(f64IsNaN (dabsBits
        (F64.mulBits 4602678819172646912 (saFold (fun i => (X i, Y i)) n 0 n))) ||
        f64IsNaN (l3ProjectedEpsilonValue X Y n)) &&
        decide (f64Key (dabsBits
          (F64.mulBits 4602678819172646912 (saFold (fun i => (X i, Y i)) n 0 n))) ≤
          f64Key (l3ProjectedEpsilonValue X Y n))) then 1 else 0) ∧
      sc.mem ob = some
        (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
          outBlk.drop (12 * (n - 2))) ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sc.mem b = s.mem b) ∧
      TessValid n (fanTris n) ∧
      OutCells (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
        outBlk.drop (12 * (n - 2))) 0 (fanTris n) := by
  let wd := l3ProjectedWindValue X Y n
  let ed := l3ProjectedEpsilonValue X Y n
  let F := l3ProjectedReflexFlags X Y n wd ed
  let scaleBits := scaleFold (fun i => (X i, Y i)) 0 n
  let epsBits := l3ProjectedEpsilonValue X Y n
  let areaBits := F64.mulBits 4602678819172646912
    (saFold (fun i => (X i, Y i)) n 0 n)
  have hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)) := by
    intro j hj
    rfl
  have hReflexZero' : cntN F n = 0 := by
    simpa [F, wd, ed, l3ProjectedReflexFlags] using hReflexZero
  have hwd' : wd < 2 ^ 64 := by
    simpa [wd] using l3ProjectedWindValue_lt_two64 X Y n
  have hed' : ed < 2 ^ 64 := by simpa [ed] using hed
  let frame := l3Run2dFunctionFrame s.mem sb n ob flags
  have hFrame0 : frame.locals 0 = some (.ptr sb 0) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hFrame1 : frame.locals 1 = some (.int u32 n) := by
    simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
      List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hOutputFrame : L3OutputBudgetState frame ob n n 0 [] := by
    refine ⟨⟨?_, ⟨outBlk, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
        List.idxOf?, List.findIdx?, List.findIdx?.go]
    · simpa [frame, l3Run2dFunctionFrame] using hOutputMem
    · simp [OutCells]
    · simpa [frame, l3Run2dFunctionFrame] using hCounter0
    · rfl
    · omega
    · intro out hMem
      have hout : out = outBlk := Option.some.inj (hMem.symm.trans hOutputMem)
      simpa [hout] using hOutputLength
  have hCalls := l3Run2d_projected_numeric_calls frame sb po no vo ro n X Y blk
    hLayout hPoints (by simpa [frame, l3Run2dFunctionFrame] using hScratch)
    hFrame0 hFrame1 hsb hnSigned (by omega)
    (by simpa [hXY]) (by simpa [hx]) (by simpa [hy])
  obtain ⟨s5, s6, s7, s8, hSet5, hSet6, hSet7, hSet8, hState8⟩ :=
    l3Run2d_wind_assignment_exs frame l3Run2dPointArgs l3Run2dPointArgs
      scaleBits areaBits hCalls.1 hCalls.2
  have hState8' : s8 = { frame with locals :=
      ((l3Run2dScaleAreaLocals frame.locals scaleBits
        (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549)
        areaBits).upd 8 (.f64 wd)) } := by
    simpa [scaleBits, areaBits, wd, l3ProjectedWindValue, l3Run2dWindBits,
      F64.mulBits] using hState8
  subst s8
  let sNum := { frame with locals :=
    ((l3Run2dScaleAreaLocals frame.locals scaleBits
      (F64.mulBits (F64.mulBits scaleBits scaleBits) 4472406533629990549)
      areaBits).upd 8 (.f64 wd)) }
  have h0Num : sNum.locals 0 = some (.ptr sb 0) := by
    simp [sNum, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals,
      Locals.upd, frame, l3Run2dFunctionFrame, frameLocals,
      Gen.tobj_tess_run2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h1Num : sNum.locals 1 = some (.int u32 n) := by
    simp [sNum, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals,
      Locals.upd, frame, l3Run2dFunctionFrame, frameLocals,
      Gen.tobj_tess_run2d, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have h6Num : sNum.locals 6 = some (.f64 ed) := by
    simp [sNum, scaleBits, ed, epsBits, l3ProjectedEpsilonValue,
      l3ProjectedScaleValue, l3Run2dScaleAreaLocals,
      l3Run2dScaleEpsLocals, Locals.upd]
  have h7Num : sNum.locals 7 = some (.f64 areaBits) := by
    simp [sNum, l3Run2dScaleAreaLocals, Locals.upd]
  have h8Num : sNum.locals 8 = some (.f64 wd) := by
    simp [sNum, wd, l3ProjectedWindValue, l3Run2dScaleAreaLocals, Locals.upd]
  have hOutputNum : L3OutputBudgetState sNum ob n n 0 [] := by
    rcases hOutputFrame with ⟨⟨hLocalOut, hCellsOut, hCounterOut, hLen⟩,
      hCountOut, hCapacityOut⟩
    refine ⟨⟨?_, ?_, ?_, hLen⟩, hCountOut, ?_⟩
    · simpa [sNum, l3Run2dScaleAreaLocals, l3Run2dScaleEpsLocals] using hLocalOut
    · rcases hCellsOut with ⟨out, hMem, hOutCells⟩
      exact ⟨out, by simpa [sNum] using hMem, hOutCells⟩
    · simpa [sNum] using hCounterOut
    · intro out hMem
      apply hCapacityOut out
      simpa [sNum] using hMem
  have hOutNum : sNum.mem ob = some outBlk := by
    simpa [sNum, frame, l3Run2dFunctionFrame] using hOutputMem
  have hZeroSetup := l3Run2d_shared_setup_zero_reflex_fan_exs sNum
    sb po no vo ro n ob X Y F blk wd ed areaBits outBlk hLayout hPoints
    (by simpa [sNum, frame, l3Run2dFunctionFrame] using hScratch)
    hsb hNoHeader hn3 hnSigned hPointNext hPointPrev hNextPrev
    hPointBitmap hNextBitmap hPrevBitmap h0Num h1Num h6Num h7Num h8Num
    hOutputNum hOutNum hObScratch hObCounter hCounterScratch hReflexZero'
    (by simp [sNum, frame, l3Run2dFunctionFrame, hro]) hXY hwd' hed' hF
    (by omega)
  rcases hZeroSetup with ⟨sf, status, hPost, hStatus, hOut, hCount,
    hFrameOut, hTess, hCells⟩
  have hBodyResult := l3Run2d_zero_reflex_fan_body_from_steps_exs
    frame s5 s6 s7 sNum sf ob n
    (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++ outBlk.drop (12 * (n - 2)))
    status
    hCounter0 (by simp [frame, l3Run2dFunctionFrame, hro])
    (l3Run2d_flag_guard_false frame flags (by
      simp [frame, l3Run2dFunctionFrame, frameLocals, Gen.tobj_tess_run2d,
        List.idxOf?, List.findIdx?, List.findIdx?.go]) hflagsClear)
    hSet5 hSet6 hSet7 hSet8 hPost hOut hCount hTess hCells
  rcases hBodyResult with ⟨hBody, hOutBody, hCountBody, hTessBody, hCellsBody⟩
  let statusVal : Val := .int u32 status
  have hBodyFrame : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_run2d.params
        [.ptr sb 0, .int u32 n, .ptr ob 0, .int u32 flags], s.mem, s.ro⟩
      Gen.tobj_tess_run2d.body (.ret (some statusVal)) sf := by
    simpa [frame, l3Run2dFunctionFrame, statusVal, hro, Gen.tobj_tess_run2d] using hBody
  obtain ⟨sc, hCall, hStatusCall, hMemEq, _hMemOb, hCounterCall⟩ :=
    l3Run2d_actual_call_exs s db sb ob n flags dblk statusVal sf
      h0 h2 h6 h9 hdb hdbLength hflags hflagsBound hBodyFrame hCountBody
  let expectedStatus := if (!(f64IsNaN (dabsBits areaBits) || f64IsNaN ed) &&
      decide (f64Key (dabsBits areaBits) ≤ f64Key ed)) then 1 else 0
  have hStatusEq : status = expectedStatus := by
    dsimp [expectedStatus]
    simpa only [ed, wd, areaBits, l3ProjectedEpsilonValue,
      l3ProjectedWindValue, l3ProjectedScaleValue] using hStatus
  have hCallerStatus : sc.locals 12 = some (.int u32 status) := by
    simpa [statusVal] using hStatusCall
  refine ⟨sc, status, hCall, hCallerStatus, ?_, ?_, hCounterCall, ?_,
    hTessBody, ?_⟩
  · exact hStatusEq
  · rw [hMemEq]
    exact hOutBody
  · intro b hbOb hbCounter hbScratch
    rw [hMemEq]
    rw [hFrameOut b hbOb hbCounter hbScratch]
    exact rfl
  · exact hCellsBody

/-- Package the actual projection call's coordinate cells as Loop3 inputs.
    Projection writes only the point region, so the work layout survives, and
    the two `projPt` coordinate arrays reassemble into the 16-byte records
    consumed by `PointCells`. -/
theorem l3_projected_block_loop_inputs
    (blk blkP : Block) (sb no vo ro n : Nat) (gp : Nat → Nat)
    (n1 n2 n3 : Nat) (B : Bool)
    (hLayout : L3WorkLayout blk sb 32 no vo ro n)
    (hProjected : blkP = projBlock blk 32 gp n1 n2 n3 n B)
    (hCells : ∀ i, i < n →
      (blkP.drop (32 + 16 * i)).take 8 =
        encodeLE 8 (projPt gp n1 n2 n3 n B i).1 ∧
      (blkP.drop (32 + 16 * i + 8)).take 8 =
        encodeLE 8 (projPt gp n1 n2 n3 n B i).2) :
    L3WorkLayout blkP sb 32 no vo ro n ∧
      PointCells blkP 32 n
        (fun i => (projPt gp n1 n2 n3 n B i).1)
        (fun i => (projPt gp n1 n2 n3 n B i).2) := by
  have hLayoutP := l3WorkLayout_projBlock_frame blk sb 32 no vo ro n gp
    n1 n2 n3 B hLayout (by omega)
  rw [← hProjected] at hLayoutP
  refine ⟨hLayoutP, ?_⟩
  · apply pointCells_of_coordinate_cells
    · intro i hi
      exact (hCells i hi).1
    · intro i hi
      exact (hCells i hi).2

/-- Package projection bytes using the binary64 values the generated caller
    actually reloads. The eight-byte store truncates to the low 64 bits, so
    these coordinates are bounded without assumptions on the untruncated
    intermediate expression. -/
theorem l3_projected_block_loop_inputs_u64
    (blk blkP : Block) (sb no vo ro n : Nat) (gp : Nat → Nat)
    (n1 n2 n3 : Nat) (B : Bool)
    (hLayout : L3WorkLayout blk sb 32 no vo ro n)
    (hProjected : blkP = projBlock blk 32 gp n1 n2 n3 n B)
    (hCells : ∀ i, i < n →
      (blkP.drop (32 + 16 * i)).take 8 =
        encodeLE 8 (projPt gp n1 n2 n3 n B i).1 ∧
      (blkP.drop (32 + 16 * i + 8)).take 8 =
        encodeLE 8 (projPt gp n1 n2 n3 n B i).2) :
    L3WorkLayout blkP sb 32 no vo ro n ∧
      PointCells blkP 32 n
        (fun i => (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64)
        (fun i => (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64) ∧
      (∀ i, i < n →
        (projPt gp n1 n2 n3 n B i).1 % 2 ^ 64 < 2 ^ 64 ∧
        (projPt gp n1 n2 n3 n B i).2 % 2 ^ 64 < 2 ^ 64) := by
  have hLayoutP := l3WorkLayout_projBlock_frame blk sb 32 no vo ro n gp
    n1 n2 n3 B hLayout (by omega)
  rw [← hProjected] at hLayoutP
  have hPow : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  refine ⟨hLayoutP, ?_, ?_⟩
  · apply pointCells_of_coordinate_cells
    · intro i hi
      rw [← hPow, encodeLE_mod_pow]
      exact (hCells i hi).1
    · intro i hi
      rw [← hPow, encodeLE_mod_pow]
      exact (hCells i hi).2
  · intro i hi
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

/-- Execute the `n ≥ 5` core tail after the initial scratch reset: both small
    polygon branches skip, the actual run2d call executes, and the generated
    core epilogue stores and returns its status. -/
theorem core_d_run2d_branch_epilogue
    (s sRun : State) (N3 : Stmt) (rb ob oo n k4 st : Nat) (B : Bool)
    (rblk : Block)
    (l1 : s.locals 1 = some (.ptr rb 0))
    (l2 : s.locals 2 = some (.int u32 n))
    (l4 : s.locals 4 = some (.int u32 k4))
    (l6 : s.locals 6 = some (.ptr ob oo))
    (l11 : s.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hRun : ExS Gen.prog s run54Gen .normal sRun)
    (hStatus : sRun.locals 12 = some (.int u32 st))
    (hRblk : sRun.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hro : s.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ sf, ExS Gen.prog s
      (.seq (.ite (.bin .eq (some u32) (.var 2)
          (.cast u32 (.const (.int IntTy.i32 3))))
          N3
          (.ite (.bin .eq (some u32) (.var 2)
              (.cast u32 (.const (.int IntTy.i32 4))))
            n4ThenStmt run54Gen))
        coreEpilogue)
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) sf ∧
      (∀ b, b ≠ rb → sf.mem b = sRun.mem b) := by
  have l1Run : sRun.locals 1 = some (.ptr rb 0) :=
    (ExS.frame hRun 1 (by decide)).trans l1
  have l4Run : sRun.locals 4 = some (.int u32 k4) :=
    (ExS.frame hRun 4 (by decide)).trans l4
  have l6Run : sRun.locals 6 = some (.ptr ob oo) :=
    (ExS.frame hRun 6 (by decide)).trans l6
  have l11Run : sRun.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)) :=
    (ExS.frame hRun 11 (by decide)).trans l11
  have hroRun : sRun.ro = false := by rw [ExS.ro_frame hRun, hro]
  obtain ⟨sEpi, hEpi, hEpiFrame⟩ := core_d_epilogue sRun rb ob oo k4 st B rblk
    l1Run l4Run l6Run l11Run hStatus hRblk hrl hroRun hst hk4
  have hc3 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 2) (.cast u32 (.const (.int IntTy.i32 3))))
      (boolVal (decide (n = 3))) :=
    EvE.bin (EvE.var l2) (EvE.cast (EvE.const _)
      (cast_u32_i32_const 3 (by omega))) (eq_u32 n 3)
  have hc4 : EvE Gen.prog s
      (.bin .eq (some u32) (.var 2) (.cast u32 (.const (.int IntTy.i32 4))))
      (boolVal (decide (n = 4))) :=
    EvE.bin (EvE.var l2) (EvE.cast (EvE.const _)
      (cast_u32_i32_const 4 (by omega))) (eq_u32 n 4)
  have hn3False : decide (n = 3) = false := by simp [Nat.ne_of_gt hn3]
  have hn4False : decide (n = 4) = false := by simp [Nat.ne_of_gt hn4]
  have hBranch : ExS Gen.prog s
      (.ite (.bin .eq (some u32) (.var 2)
          (.cast u32 (.const (.int IntTy.i32 3))))
          N3
          (.ite (.bin .eq (some u32) (.var 2)
              (.cast u32 (.const (.int IntTy.i32 4))))
            n4ThenStmt run54Gen)) .normal sRun := by
    refine ExS.ite hc3 (truthy_boolVal_cdx _) ?_
    rw [hn3False]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ExS.ite hc4 (truthy_boolVal_cdx _) ?_
    rw [hn4False]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hRun
  exact ⟨sEpi, ExS.seq hBranch hEpi, hEpiFrame⟩

/-- Include the generated `*(1013) = 0` reset and obtain the exact selected
    `coreTailTop` execution for polygons with at least five vertices. The
    run2d call itself is supplied as the output of the projected-call bridge. -/
theorem core_d_run2d_tail_exs
    (s0 s1 sRun : State) (N3 : Stmt) (rb ob oo n k4 st : Nat) (B : Bool)
    (rblk : Block)
    (hReset : ExS Gen.prog s0
      (.store (.int u32) (.const (.ptr 1013 0))
        (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1)
    (l1 : s1.locals 1 = some (.ptr rb 0))
    (l2 : s1.locals 2 = some (.int u32 n))
    (l4 : s1.locals 4 = some (.int u32 k4))
    (l6 : s1.locals 6 = some (.ptr ob oo))
    (l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hRun : ExS Gen.prog s1 run54Gen .normal sRun)
    (hStatus : sRun.locals 12 = some (.int u32 st))
    (hRblk : sRun.mem rb = some rblk) (hrl : 20 ≤ rblk.length)
    (hro : s1.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ sf, ExS Gen.prog s0 (coreTailTop N3 run54Gen)
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) sf ∧
      (∀ b, b ≠ rb → sf.mem b = sRun.mem b) := by
  have hTail := core_d_run2d_branch_epilogue s1 sRun N3 rb ob oo n k4 st B rblk
    l1 l2 l4 l6 l11 hn3 hn4 hRun hStatus hRblk hrl hro hst hk4
  obtain ⟨sf, hTailExec, hFrame⟩ := hTail
  exact ⟨sf, ExS.seq hReset hTailExec, hFrame⟩

/-- Compose the generated force-fan run2d call with `core_d`'s result epilogue.
    The fan-call frame theorem proves the result block survives whenever it is
    disjoint from the output and global triangle counter, so no post-call
    result-block premise is needed here. -/
theorem core_d_force_fan_tail_exs
    (s0 s1 sRun : State) (N3 : Stmt)
    (rb ob oo n k4 st : Nat) (B : Bool) (rblk : Block)
    (hReset : ExS Gen.prog s0
      (.store (.int u32) (.const (.ptr 1013 0))
        (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1)
    (l1 : s1.locals 1 = some (.ptr rb 0))
    (l2 : s1.locals 2 = some (.int u32 n))
    (l4 : s1.locals 4 = some (.int u32 k4))
    (l6 : s1.locals 6 = some (.ptr ob oo))
    (l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hRunFan : ExS Gen.prog s1 run54Gen .normal sRun ∧
      sRun.locals 12 = some (.int u32 st) ∧
      sRun.mem rb = s1.mem rb)
    (hResultBlock : s1.mem rb = some rblk)
    (hrbOb : rb ≠ ob) (hrbCounter : rb ≠ 1004)
    (hrl : 20 ≤ rblk.length) (hro : s1.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) :
    ∃ sf, ExS Gen.prog s0 (coreTailTop N3 run54Gen)
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) sf ∧
      sf.mem ob = sRun.mem ob ∧
      (∀ b, b ≠ rb → sf.mem b = sRun.mem b) := by
  rcases hRunFan with ⟨hRun, hStatus, hRbf⟩
  have hResultAfter : sRun.mem rb = some rblk := by
    rw [hRbf]
    exact hResultBlock
  obtain ⟨sf, hTail, hFrame⟩ := core_d_run2d_tail_exs s0 s1 sRun N3 rb ob oo n k4 st B rblk
    hReset l1 l2 l4 l6 l11 hn3 hn4 hRun hStatus hResultAfter hrl hro hst hk4
  exact ⟨sf, hTail, hFrame ob (by exact Ne.symm hrbOb), hFrame⟩

/-- Compose the force-fan call with `core_d`'s result epilogue, for the
    `n ≥ 5` caller. The fan call theorem's frame fact preserves the result
    block, so no post-call result-block premise is needed. The output bytes
    are the fan bytes, the counter is `n - 2`, and the emitted list satisfies
    `TessValid`. -/
theorem l3_force_fan_core_d_tail_exs
    (s0 s1 : State) (N3 : Stmt)
    (db wb sb ob n flags cap po no vo ro rb oo k4 st : Nat)
    (dblk outBlk rblk : Block) (B : Bool)
    (hReset : ExS Gen.prog s0
      (.store (.int u32) (.const (.ptr 1013 0))
        (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1)
    (l1 : s1.locals 1 = some (.ptr rb 0))
    (l2 : s1.locals 2 = some (.int u32 n))
    (l4 : s1.locals 4 = some (.int u32 k4))
    (l6 : s1.locals 6 = some (.ptr ob oo))
    (l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hro : s1.ro = false)
    (h0 : s1.locals 0 = some (.ptr db 0))
    (h2ff : s1.locals 2 = some (.int u32 n))
    (h6ff : s1.locals 6 = some (.ptr ob 0))
    (h9ff : s1.locals 9 = some (.ptr wb 0))
    (hdb : s1.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hOutputMem : s1.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter0 : s1.mem 1004 = some (encodeLE 4 0))
    (hObCounter : ob ≠ 1004)
    (hn3c : 3 ≤ n) (hnBound : n < 4294967296)
    (hIndex : 3 * (n - 2) < 4294967296)
    (hFlagsFan : flags &&& 3 ≠ 0)
    (hResultBlock : s1.mem rb = some rblk)
    (hrbOb : rb ≠ ob) (hrbCounter : rb ≠ 1004)
    (hrl : 20 ≤ rblk.length) (hro' : s1.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296) (hoo0 : oo = 0) :
    ∃ (sf sc : State) (status : Nat),
      ExS Gen.prog s0 (coreTailTop N3 run54Gen)
        (.ret (some (.int u32 (if (!B && decide (status = 0)) then 1 else status)))) sf ∧
      sc.locals 12 = some (.int u32 status) ∧
      status = (if flags &&& 2 = 0 then 0 else 1) ∧
      sf.mem ob = some
        (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++ outBlk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (fanTris n) := by
  subst hoo0
  obtain ⟨sc, status, hRun, hStatus, hStatusEq, hOut, hCount, hFrame⟩ :=
    l3Run2d_force_fan_call_exs s1 db wb ob n flags dblk outBlk
      hro' h0 h2ff h6ff h9ff hdb hdbLength hflags hflagsBound hOutputMem
      hOutputLength hCounter0 hObCounter hn3c hnBound hIndex hFlagsFan
  have hResultAfter : sc.mem rb = some rblk := by
    rw [hFrame rb hrbOb hrbCounter]
    exact hResultBlock
  obtain ⟨sf, hTail, hFrameOb, hFrameTail⟩ :=
    core_d_force_fan_tail_exs s0 s1 sc N3 rb ob 0 n k4 status B rblk
      hReset l1 l2 l4 l6 l11 hn3 hn4
      ⟨hRun, hStatus, hFrame rb hrbOb hrbCounter⟩ hResultBlock hrbOb hrbCounter hrl hro
      (by rw [hStatusEq]; split <;> omega) hk4
  have hFanCount : sf.mem 1004 = some (encodeLE 4 (n - 2)) := by
    rw [hFrameTail 1004 (Ne.symm hrbCounter)]
    exact hCount
  refine ⟨sf, sc, status, hTail, hStatus, hStatusEq, ?_, hFanCount,
    fanTris_valid n hn3c⟩
  · rw [hFrameOb]
    exact hOut

/-- Compose the projected-coordinates run2d call with `core_d`'s result epilogue.
    The callee's memory is the caller's memory except for `ob`, `1004`, and the
    scratch block it receives; the result block `rb` is not among them, so the
    epilogue writes apply onto the caller's result block. -/
theorem core_d_run2d_ring_tail_exs
    (s0 s1 sRun : State) (N3 : Stmt)
    (rb ob oo n k4 st : Nat) (B : Bool) (rblk : Block) (NX : Nat → Nat) (ts : List Tri) (cur : Nat)
    (out : Block)
    (hReset : ExS Gen.prog s0
      (.store (.int u32) (.const (.ptr 1013 0))
        (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1)
    (l1 : s1.locals 1 = some (.ptr rb 0))
    (l2 : s1.locals 2 = some (.int u32 n))
    (l4 : s1.locals 4 = some (.int u32 k4))
    (l6 : s1.locals 6 = some (.ptr ob oo))
    (l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n)
    (hRun : ExS Gen.prog s1 run54Gen .normal sRun ∧
      sRun.locals 12 = some (.int u32 st) ∧
      sRun.mem rb = s1.mem rb)
    (hResultBlock : s1.mem rb = some rblk)
    (hrbOb : rb ≠ ob) (hrbCounter : rb ≠ 1004)
    (hrl : 20 ≤ rblk.length) (hro : s1.ro = false)
    (hst : st < 4294967296) (hk4 : k4 < 4294967296)
    (hout : sRun.mem ob = some out)
    (hIdx : ∀ i, i < n - 2 →
      (out.drop (12 * i)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
      (out.drop (12 * i + 4)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
      (out.drop (12 * i + 8)).take 4 =
        encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2)
    (hCounter : sRun.mem 1004 = some (encodeLE 4 (n - 2)))
    (hTess : TessValid n (ts ++ [(cur, NX cur, NX (NX cur))])) :
    ∃ sf, ExS Gen.prog s0 (coreTailTop N3 run54Gen)
      (.ret (some (.int u32 (if (!B && decide (st = 0)) then 1 else st)))) sf ∧
      sf.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 =
          encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) := by
  rcases hRun with ⟨hRun, hStatus, hRbf⟩
  have hResultAfter : sRun.mem rb = some rblk := by
    rw [hRbf]
    exact hResultBlock
  obtain ⟨sf, hTail, hFrameTail⟩ :=
    core_d_run2d_tail_exs s0 s1 sRun N3 rb ob oo n k4 st B rblk
      hReset l1 l2 l4 l6 l11 hn3 hn4 hRun hStatus hResultAfter hrl hro hst hk4
  refine ⟨sf, hTail, ?_, ?_, ?_, hTess⟩
  · rw [hFrameTail ob (Ne.symm hrbOb)]
    exact hout
  · intro i hi
    exact hIdx i hi
  · rw [hFrameTail 1004 (Ne.symm hrbCounter)]
    exact hCounter

/-- Compose the projected zero-reflex caller theorem
    (`l3_projected_point_cells_zero_reflex_to_run2d_call_exs`) with `core_d`'s
    result epilogue. That theorem exports the callee's memory frame over
    `ob`/`1004`/`sb`, so when the result block is disjoint from those the
    callee preserves it and the epilogue's four stores apply cleanly. -/
theorem l3_projected_zero_reflex_core_d_tail_exs
    (s0 s1 : State) (N3 : Stmt)
    (db sb ob n flags cap po no vo ro rb oo k4 : Nat)
    (X Y : Nat → Nat) (dblk blk outBlk rblk : Block) (B : Bool)
    (hReset : ExS Gen.prog s0
      (.store (.int u32) (.const (.ptr 1013 0))
        (.cast u32 (.const (.int IntTy.i32 0)))) .normal s1)
    (l1 : s1.locals 1 = some (.ptr rb 0))
    (l2 : s1.locals 2 = some (.int u32 n))
    (l4 : s1.locals 4 = some (.int u32 k4))
    (l6 : s1.locals 6 = some (.ptr ob oo))
    (l11 : s1.locals 11 = some (.int IntTy.i32 (if B then 1 else 0)))
    (hn3 : 3 < n) (hn4 : 4 < n) (hn3le : 3 ≤ n)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y)
    (hScratch : s1.mem sb = some blk) (hOutputMem : s1.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter0 : s1.mem 1004 = some (encodeLE 4 0))
    (h0 : s1.locals 0 = some (.ptr db 0))
    (h2 : s1.locals 2 = some (.int u32 n))
    (h6 : s1.locals 6 = some (.ptr ob 0))
    (h9 : s1.locals 9 = some (.ptr sb 0))
    (hdb : s1.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hCapacityBound : cap < 4294967296)
    (hCapacityEnough : 3 * (n - 2) ≤ cap)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo) (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb)
    (hReflexZero : cntN
      (l3ProjectedReflexFlags X Y n
        (l3ProjectedWindValue X Y n) (l3ProjectedEpsilonValue X Y n)) n = 0)
    (hro : s1.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hx : ∀ j, j < n → f64IsNaN (dabsBits (X j)) = false)
    (hy : ∀ j, j < n → f64IsNaN (dabsBits (Y j)) = false)
    (hed : l3ProjectedEpsilonValue X Y n < 2 ^ 64)
    (hflagsClear : flags &&& 3 = 0)
    (hResultBlock : s1.mem rb = some rblk)
    (hrbOb : rb ≠ ob) (hrbCounter : rb ≠ 1004) (hrbScratch : rb ≠ sb)
    (hrl : 20 ≤ rblk.length) (hk4 : k4 < 4294967296) (hoo0 : oo = 0) :
    ∃ (sf : State) (status : Nat),
      ExS Gen.prog s0 (coreTailTop N3 run54Gen)
        (.ret (some (.int u32 (if (!B && decide (status = 0)) then 1 else status)))) sf ∧
      sf.mem ob = some
        (outBlk.take 0 ++ (fanTris n).flatMap triBytes ++
          outBlk.drop (12 * (n - 2))) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (fanTris n) := by
  subst hoo0
  obtain ⟨sc, status, hRun, hStatus, hStatusEq, hOut, hCount, hFrame, hTess, _⟩ :=
    l3_projected_point_cells_zero_reflex_to_run2d_call_exs s1 db sb ob n flags cap
      po no vo ro X Y dblk blk outBlk hLayout hPoints hScratch hOutputMem
      hOutputLength hCounter0 h0 h2 h6 h9 hdb hdbLength hflags hflagsBound
      hCapacityBound hCapacityEnough hsb hNoHeader hn3le hnSigned hPointNext
      hPointPrev hNextPrev hPointBitmap hNextBitmap hPrevBitmap hObCounter
      hObScratch hCounterScratch hReflexZero hro hXY hx hy hed hflagsClear
  have hStatusBound : status < 4294967296 := by
    rw [hStatusEq]; split <;> omega
  have hResultAfter : sc.mem rb = some rblk := by
    rw [hFrame rb hrbOb hrbCounter hrbScratch]
    exact hResultBlock
  obtain ⟨sf, hTail, hFrameTail⟩ :=
    core_d_run2d_tail_exs s0 s1 sc N3 rb ob 0 n k4 status B rblk
      hReset l1 l2 l4 l6 l11 hn3 hn4 hRun hStatus hResultAfter hrl hro
      hStatusBound hk4
  refine ⟨sf, status, hTail, ?_, ?_, hTess⟩
  · rw [hFrameTail ob (Ne.symm hrbOb)]
    exact hOut
  · rw [hFrameTail 1004 (Ne.symm hrbCounter)]
    exact hCount

/-- Lift a complete `run2d` body proof through the exact generated call in
    `core_d`. The caller's argument evaluator supplies the four C parameters;
    `call_dst` then installs the returned status in core local 12 and keeps the
    callee's memory effects. -/
theorem l3Run2d_generated_call_exs
    (s : State) (vs : List Val) (fn : Func) (ob n : Nat)
    (status : Val) (sf : State)
    (hArgs : EvArgs Gen.prog s
      [.var 9, .var 2, .var 6,
        .load (.int u32) (.field (.var 0) 24)] vs)
    (hFunction : fn = Gen.tobj_tess_run2d)
    (hParams : fn.params.length = vs.length)
    (hBody : ExS Gen.prog ⟨frameLocals fn.params vs, s.mem, s.ro⟩
      Gen.tobj_tess_run2d.body (.ret (some status)) sf)
    (hCounter : sf.mem 1004 = some (encodeLE 4 (n - 2))) :
    ∃ sc, ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧ sc.mem ob = sf.mem ob ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) := by
  subst fn
  have hCall := ExS.call_dst (p := Gen.prog) (d := 12) (f := 54)
    (args := [.var 9, .var 2, .var 6,
      .load (.int u32) (.field (.var 0) 24)]) (vs := vs)
    (fn := Gen.tobj_tess_run2d) (v := status) (s' := sf)
    hArgs (by rfl) (by simpa [Gen.tobj_tess_run2d] using hParams) hBody
  refine ⟨{ s with mem := sf.mem, locals := s.locals.upd 12 status }, hCall, ?_, ?_, ?_⟩
  · simp [Locals.upd]
  · rfl
  · exact hCounter

/-- **Top-level `tobj_tess_run2d` refinement.** From a caller state holding the
    projected work block, output allocation, zeroed triangle counter, and the
    descriptor/flags cell, the generated function-54 body terminates, writes a
    `TessValid` triangle list of length `n - 2` into the output block, and
    leaves the counter at `n - 2`. The three generated dispatch cases are
    covered: the force-fan branch (low flag bits nonzero), the zero-reflex fan
    branch, and the positive-reflex ring-clipping branch. -/
theorem tobj_tess_run2d_refines
    (s : State) (db sb ob n flags cap po no vo ro : Nat)
    (X Y : Nat → Nat) (dblk blk outBlk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y)
    (hScratch : s.mem sb = some blk)
    (hOutputMem : s.mem ob = some outBlk)
    (hOutputLength : 12 * (n - 2) ≤ outBlk.length)
    (hCounter0 : s.mem 1004 = some (encodeLE 4 0))
    (h0 : s.locals 0 = some (.ptr db 0))
    (h2 : s.locals 2 = some (.int u32 n))
    (h6 : s.locals 6 = some (.ptr ob 0))
    (h9 : s.locals 9 = some (.ptr sb 0))
    (hdb : s.mem db = some dblk) (hdbLength : 28 ≤ dblk.length)
    (hflags : (dblk.drop 24).take 4 = encodeLE 4 flags)
    (hflagsBound : flags < 4294967296)
    (hCapacityBound : cap < 4294967296)
    (hCapacityEnough : 3 * (n - 2) ≤ cap)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn3 : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb)
    (hro : s.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hx : ∀ j, j < n → f64IsNaN (dabsBits (X j)) = false)
    (hy : ∀ j, j < n → f64IsNaN (dabsBits (Y j)) = false)
    (hed : l3ProjectedEpsilonValue X Y n < 2 ^ 64)
    (hEps : ∀ r, r ≤ 2 →
      F64.mulBits (l3ProjectedEpsilonValue X Y n) (l3EpsSel r) < 2 ^ 64) :
    ∃ (sc : State) (status : Val) (ts : List Tri) (out : Block),
      ExS Gen.prog s run54Gen .normal sc ∧
      sc.locals 12 = some status ∧
      sc.mem ob = some out ∧
      OutCells out 0 ts ∧
      sc.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n ts ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sc.mem b = s.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  by_cases hfan : flags &&& 3 ≠ 0
  · -- Force-fan branch
    have hnBound : n < 4294967296 := by omega
    have hIndex : 3 * (n - 2) < 4294967296 := by omega
    obtain ⟨sc, status, hRun, hStatus, hStatusEq, hOut, hCount, hFrameFan⟩ :=
      l3Run2d_force_fan_call_exs s db sb ob n flags dblk outBlk
        hro h0 h2 h6 h9 hdb hdbLength hflags hflagsBound hOutputMem
        hOutputLength hCounter0 hObCounter hn3 hnBound hIndex hfan
    have hFanCells := OutCells_flatMap_triBytes (fanTris n)
    have hFlatLength : ∀ ts : List Tri, (ts.flatMap triBytes).length = 12 * ts.length := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [List.flatMap_cons, triBytes_length, ih]; omega
    have hPrefix : 12 * (fanTris n).length ≤ ((fanTris n).flatMap triBytes).length := by
      rw [hFlatLength, fanTris_length]; omega
    have hCells := OutCells_append_suffix ((fanTris n).flatMap triBytes)
      (outBlk.drop (12 * (n - 2))) 0 (fanTris n) hFanCells (by simpa using hPrefix)
    exact ⟨sc, .int u32 status, fanTris n,
      outBlk.take 0 ++ (fanTris n).flatMap triBytes ++ outBlk.drop (12 * (n - 2)),
      hRun, hStatus, hOut, by simpa using hCells, hCount, fanTris_valid n hn3,
      fun b hbo hbc _ => hFrameFan b hbo hbc,
      ⟨status, by rw [hStatusEq]; split <;> omega, rfl⟩⟩
  · -- Low flag bits clear: reflex-count dispatch
    have hflagsClear : flags &&& 3 = 0 := by omega
    by_cases hzero : cntN (l3ProjectedReflexFlags X Y n
        (l3ProjectedWindValue X Y n) (l3ProjectedEpsilonValue X Y n)) n = 0
    · -- Zero-reflex fan branch
      obtain ⟨sc, status, hRun, hStatus, hStatusEqZ, hOut, hCount, hFrameZero, hTess, hCells⟩ :=
        l3_projected_point_cells_zero_reflex_to_run2d_call_exs s db sb ob n flags cap
          po no vo ro X Y dblk blk outBlk hLayout hPoints hScratch hOutputMem
          hOutputLength hCounter0 h0 h2 h6 h9 hdb hdbLength hflags hflagsBound
          hCapacityBound hCapacityEnough hsb hNoHeader hn3 hnSigned hPointNext
          hPointPrev hNextPrev hPointBitmap hNextBitmap hPrevBitmap hObCounter
          hObScratch hCounterScratch hzero hro hXY hx hy hed hflagsClear
      exact ⟨sc, .int u32 status, fanTris n,
        outBlk.take 0 ++ (fanTris n).flatMap triBytes ++ outBlk.drop (12 * (n - 2)),
        hRun, hStatus, hOut, hCells, hCount, hTess, hFrameZero,
        ⟨status, by rw [hStatusEqZ]; split <;> omega, rfl⟩⟩
    · -- Positive-reflex ring-clipping branch
      have hReflexNonzero : 0 < cntN (l3ProjectedReflexFlags X Y n
          (l3ProjectedWindValue X Y n) (l3ProjectedEpsilonValue X Y n)) n := by omega
      obtain ⟨sc, status, k, ts, cur, out, NX, hRun, hStatus, hOut,
        hCellsIdx, hCount, hTess, hFrameRing, hSURing⟩ :=
        l3_projected_point_cells_to_run2d_call_exs s db sb ob n flags cap po no vo ro
          X Y dblk blk outBlk hLayout hPoints hScratch hOutputMem hOutputLength
          hCounter0 h0 h2 h6 h9 hdb hdbLength hflags hflagsBound hCapacityBound
          hCapacityEnough hsb hNoHeader hn3 hnSigned hPointNext hPointPrev
          hNextPrev hPointBitmap hNextBitmap hPrevBitmap hObCounter hObScratch
          hCounterScratch hReflexNonzero hro hXY hx hy hed hEps hflagsClear
      have hLen : (ts ++ [(cur, NX cur, NX (NX cur))]).length = n - 2 := hTess.1
      refine ⟨sc, status, ts ++ [(cur, NX cur, NX (NX cur))], out,
        hRun, hStatus, hOut, ?_, hCount, hTess, hFrameRing, hSURing⟩
      intro i hi
      rw [hLen] at hi
      simpa [Nat.zero_add] using hCellsIdx i hi

end Obj.C.Proofs
