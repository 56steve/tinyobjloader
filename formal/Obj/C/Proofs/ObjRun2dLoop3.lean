/-
  Ring-array store algebra for the `tobj_tess_run2d` loop3 proof.

  The loop tracks the ring arrays as *per-cell* facts: for every index `i < n`,
  the `u32` cell at `o + 4i` of the block holds `NX i`.  A single-cell store
  (the `nxt[prev] := next` / `prv[next] := prev` updates) is then a function
  update, proved with the prefix/inside/suffix read lemmas of `Splice.lean`.
-/
import Obj.C.Proofs.ObjRun2dInit
import Obj.C.Proofs.ObjRun2dLoop1
import Obj.C.Proofs.ObjRun2dPred
import Obj.C.Proofs.ObjRun2dPredInst
import Obj.C.Proofs.ObjTessReflexSet
import Obj.C.Proofs.ObjTessWorkBind
import Obj.C.Proofs.ObjFrame
import Obj.C.Proofs.ObjProjCells
import Obj.Ring
import Obj.C.Proofs.ObjOutCells
namespace Obj.C.Proofs
open Obj.C Obj

/-- Writing one `u32` cell of an array block updates exactly that cell. -/
theorem arr_cell_store (blk : Block) (o n j : Nat) (NX : Nat → Nat) (v : Nat)
    (hN : ∀ i, i < n → List.take 4 (List.drop (o + 4 * i) blk) = encodeLE 4 (NX i))
    (hblen : o + 4 * n ≤ blk.length) (hj : j < n) :
    ∀ i, i < n → List.take 4 (List.drop (o + 4 * i)
        (blk.take (o + 4 * j) ++ encodeLE 4 v ++ blk.drop (o + 4 * j + 4)))
      = encodeLE 4 (if i = j then v else NX i) := by
  intro i hi
  have hO : o + 4 * j + (encodeLE 4 v).length ≤ blk.length := by
    rw [encodeLE_length]; omega
  have hsplice : blk.take (o + 4 * j) ++ encodeLE 4 v ++ blk.drop (o + 4 * j + 4)
      = splice blk (o + 4 * j) (encodeLE 4 v) := by
    unfold splice
    rw [encodeLE_length]
  rw [hsplice]
  by_cases hij : i = j
  · rw [hij, if_pos rfl]
    exact splice_inside blk (o + 4 * j) (encodeLE 4 v) hO
  · rw [if_neg hij]
    by_cases hlt : i < j
    · have hle : o + 4 * i + 4 ≤ o + 4 * j := by
        have : i + 1 ≤ j := by omega
        have : 4 * (i + 1) ≤ 4 * j := Nat.mul_le_mul_left 4 this
        omega
      rw [read_prefix blk (o + 4 * j) (encodeLE 4 v) hO (o + 4 * i) 4 hle]
      exact hN i hi
    · have hgt : j < i := by omega
      have hge : o + 4 * j + (encodeLE 4 v).length ≤ o + 4 * i := by
        rw [encodeLE_length]
        have : j + 1 ≤ i := by omega
        have : 4 * (j + 1) ≤ 4 * i := Nat.mul_le_mul_left 4 this
        omega
      rw [read_suffix blk (o + 4 * j) (encodeLE 4 v) hO (o + 4 * i) 4 hge]
      exact hN i hi

/-- A splice in one scratch sub-array leaves a disjoint cell of another
    sub-array unchanged.  This is the frame fact needed because `nxt`, `prv`,
    and the reflex bitmap share one allocation in `tobj_tess_work`. -/
theorem arr_other (blk : Block) (storeO : Nat) (bs : Block)
    (cellO cellSize : Nat) (old : Block)
    (hOld : List.take cellSize (List.drop cellO blk) = old)
    (hStore : storeO + bs.length ≤ blk.length)
    (hDisjoint : cellO + cellSize ≤ storeO ∨ storeO + bs.length ≤ cellO) :
    List.take cellSize (List.drop cellO (splice blk storeO bs)) = old := by
  rcases hDisjoint with hbefore | hafter
  · rw [read_prefix blk storeO bs hStore cellO cellSize hbefore]
    exact hOld
  · rw [read_suffix blk storeO bs hStore cellO cellSize hafter]
    exact hOld

/-- Store-shaped version of `arr_other`, matching the memory update produced
    by `store_intK_exs`. -/
theorem arr_other_store (blk : Block) (storeO : Nat) (bs : Block)
    (cellO cellSize : Nat) (old : Block)
    (hOld : List.take cellSize (List.drop cellO blk) = old)
    (hStore : storeO + bs.length ≤ blk.length)
    (hDisjoint : cellO + cellSize ≤ storeO ∨ storeO + bs.length ≤ cellO) :
    List.take cellSize (List.drop cellO
      (blk.take storeO ++ bs ++ blk.drop (storeO + bs.length))) = old := by
  have hshape : blk.take storeO ++ bs ++ blk.drop (storeO + bs.length) = splice blk storeO bs := by
    rfl
  rw [hshape]
  exact arr_other blk storeO bs cellO cellSize old hOld hStore hDisjoint

/-- A single ring-link store updates its target array and frames every cell of
    a disjoint ring array in the same scratch block. -/
theorem arr_cell_store_frame (blk : Block) (ownO otherO n j : Nat)
    (NX OTH : Nat → Nat) (v : Nat)
    (hOwn : ∀ i, i < n → List.take 4 (List.drop (ownO + 4 * i) blk) = encodeLE 4 (NX i))
    (hOther : ∀ i, i < n → List.take 4 (List.drop (otherO + 4 * i) blk) = encodeLE 4 (OTH i))
    (hLen : ownO + 4 * n ≤ blk.length) (hj : j < n)
    (hOtherLen : otherO + 4 * n ≤ blk.length)
    (hDisjoint : ∀ i, i < n →
      otherO + 4 * i + 4 ≤ ownO + 4 * j ∨ ownO + 4 * j + 4 ≤ otherO + 4 * i) :
    (∀ i, i < n → List.take 4 (List.drop (ownO + 4 * i)
      (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4)))
        = encodeLE 4 (if i = j then v else NX i)) ∧
    (∀ i, i < n → List.take 4 (List.drop (otherO + 4 * i)
      (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4)))
        = encodeLE 4 (OTH i)) := by
  constructor
  · intro i hi
    simpa [splice, encodeLE_length] using
      (arr_cell_store blk ownO n j NX v hOwn hLen hj i hi)
  · intro i hi
    apply arr_other_store blk (ownO + 4 * j) (encodeLE 4 v) (otherO + 4 * i) 4
      (encodeLE 4 (OTH i)) (hOther i hi) ?_ (hDisjoint i hi)
    · rw [encodeLE_length]
      omega

/-- Execute one translated `u32` ring-link store and transport both ring-array
    invariants through the resulting shared-block update.  Callers discharge
    `hAddr` with `l3_idx_arr` for the concrete `nxt`/`prv` expression. -/
def RingCells (blk : Block) (ownO otherO n : Nat)
    (OWN OTHER : Nat → Nat) : Prop :=
  (∀ i, i < n → List.take 4 (List.drop (ownO + 4 * i) blk) = encodeLE 4 (OWN i)) ∧
  (∀ i, i < n → List.take 4 (List.drop (otherO + 4 * i) blk) = encodeLE 4 (OTHER i))

/-- Any one-byte slice of a block decodes to a byte value. -/
theorem l3_decodeLE_one_lt_256 (xs : List UInt8) (hlen : xs.length ≤ 1) :
    decodeLE xs < 256 := by
  cases xs with
  | nil => simp [decodeLE]
  | cons b rest =>
    have hrest : rest = [] := by
      have : rest.length = 0 := by
        simp only [List.length_cons] at hlen
        omega
      exact List.length_eq_zero_iff.mp this
    subst rest
    simp only [decodeLE, List.nil_append]
    exact UInt8.toNat_lt b

theorem l3_bt_lt_256 (blk : Block) (q : Nat) : bt blk q < 256 := by
  exact l3_decodeLE_one_lt_256 ((blk.drop q).take 1) (by
    simp only [List.length_take]
    omega)

/-- After one reflex refresh, the byte read for a second vertex is the newly
    written value when both vertices occupy one bitmap byte, and otherwise is
    unchanged. -/
theorem l3_bt_after_reflex_write (blk : Block) (o v q : Nat)
    (ho : o < blk.length) (hv : v < 256) :
    bt (blk.take o ++ encodeLE 1 v ++ blk.drop (o + 1)) q =
      if q = o then v else bt blk q := by
  by_cases hq : q = o
  · subst q
    simp only [if_pos rfl]
    exact bt_upd_same blk o v ho hv
  · simp only [if_neg hq]
    exact bt_upd_other blk o v q ho hq

/-- A reflex-bitmap byte update in the same allocation preserves both ring
    arrays when its one-byte range is disjoint from all their cells. -/
theorem ringCells_byte_frame (blk : Block) (no vo n byteO byte : Nat)
    (NX PV : Nat → Nat)
    (hCells : RingCells blk no vo n NX PV)
    (hStore : byteO + 1 ≤ blk.length)
    (hNoDisjoint : ∀ i, i < n →
      no + 4 * i + 4 ≤ byteO ∨ byteO + 1 ≤ no + 4 * i)
    (hVoDisjoint : ∀ i, i < n →
      vo + 4 * i + 4 ≤ byteO ∨ byteO + 1 ≤ vo + 4 * i) :
    RingCells
      (blk.take byteO ++ encodeLE 1 byte ++ blk.drop (byteO + 1))
      no vo n NX PV := by
  constructor
  · intro i hi
    exact arr_other_store blk byteO (encodeLE 1 byte) (no + 4 * i) 4
      (encodeLE 4 (NX i)) (hCells.1 i hi) (by rw [encodeLE_length]; exact hStore)
      (hNoDisjoint i hi)
  · intro i hi
    exact arr_other_store blk byteO (encodeLE 1 byte) (vo + 4 * i) 4
      (encodeLE 4 (PV i)) (hCells.2 i hi) (by rw [encodeLE_length]; exact hStore)
      (hVoDisjoint i hi)

/-- All 16-byte 2D point records in the shared scratch block. -/
def PointCells (blk : Block) (po n : Nat) (X Y : Nat → Nat) : Prop :=
  ∀ i, i < n →
    List.take 16 (List.drop (po + 16 * i) blk) =
      encodeLE 8 (X i) ++ encodeLE 8 (Y i)

/-- Reassemble the 16-byte point records from the projection call's two
    coordinate-cell facts. -/
theorem pointCells_of_coordinate_cells (blk : Block) (po n : Nat)
    (X Y : Nat → Nat)
    (hX : ∀ i, i < n →
      (blk.drop (po + 16 * i)).take 8 = encodeLE 8 (X i))
    (hY : ∀ i, i < n →
      (blk.drop (po + 16 * i + 8)).take 8 = encodeLE 8 (Y i)) :
    PointCells blk po n X Y := by
  intro i hi
  let xs := blk.drop (po + 16 * i)
  have hPieces : xs.take 16 = xs.take 8 ++ (xs.drop 8).take 8 := by
    rw [show 16 = 8 + 8 by rfl, List.take_add]
  have hY' : (xs.drop 8).take 8 = encodeLE 8 (Y i) := by
    dsimp [xs]
    simpa [List.drop_drop, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hY i hi
  calc
    (blk.drop (po + 16 * i)).take 16 = xs.take 16 := rfl
    _ = xs.take 8 ++ (xs.drop 8).take 8 := hPieces
    _ = encodeLE 8 (X i) ++ encodeLE 8 (Y i) := by rw [show xs.take 8 = encodeLE 8 (X i) from by simpa [xs] using hX i hi, hY']

/-- Loop3's concrete ring state: the successor/predecessor cells in the work
    block agree with the functions described by the abstract ring invariant. -/
def L3RingState (blk : Block) (no vo n remaining cur : Nat) (R : List Nat)
    (NX PV : Nat → Nat) : Prop :=
  RingCells blk no vo n NX PV ∧ RingCountInv NX PV n remaining cur R

/-- The shared memory portion of the loop3 invariant: immutable projected
    points together with the mutable ring arrays and abstract ring/count. -/
def L3CoreState (blk : Block) (po no vo n remaining cur : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) : Prop :=
  PointCells blk po n X Y ∧ L3RingState blk no vo n remaining cur R NX PV

/-- The reflex bitmap's per-vertex interpretation. -/
def ReflexBits (blk : Block) (ro n : Nat) (F : Nat → Bool) : Prop :=
  ∀ i, i < n → (bt blk (ro + i / 8)).testBit (i &&& 7) = F i

/-- Every in-range vertex bit is covered by the bitmap's rounded-up byte
    extent, including when `n` is exactly divisible by eight. -/
theorem l3ReflexByteExtent (ro n i len : Nat) (hi : i < n)
    (hExtent : ro + (n + 7) / 8 ≤ len) : ro + i / 8 + 1 ≤ len := by
  have hfloor := Nat.div_mul_le_self i 8
  have hbytes : i / 8 + 1 ≤ (n + 7) / 8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2
    omega
  omega

/-- A disjoint byte-range splice preserves every interpreted reflex bit. -/
theorem reflexBits_splice_frame (blk : Block) (storeO : Nat) (bs : Block)
    (ro n : Nat) (F : Nat → Bool) (hBits : ReflexBits blk ro n F)
    (hStore : storeO + bs.length ≤ blk.length)
    (hDisjoint : ∀ i, i < n →
      ro + i / 8 + 1 ≤ storeO ∨ storeO + bs.length ≤ ro + i / 8) :
    ReflexBits (blk.take storeO ++ bs ++ blk.drop (storeO + bs.length)) ro n F := by
  intro i hi
  have hread := arr_other_store blk storeO bs (ro + i / 8) 1
    ((blk.drop (ro + i / 8)).take 1) rfl hStore (hDisjoint i hi)
  calc
    (bt (blk.take storeO ++ bs ++ blk.drop (storeO + bs.length))
        (ro + i / 8)).testBit (i &&& 7) =
      (bt blk (ro + i / 8)).testBit (i &&& 7) := by
        unfold bt
        rw [hread]
    _ = F i := hBits i hi

/-- A `u32` store into either link array preserves a reflex bitmap placed
    after that array in the shared scratch block. -/
theorem reflexBits_u32_array_store_frame (blk : Block) (ownO n j v ro : Nat)
    (F : Nat → Bool) (hBits : ReflexBits blk ro n F)
    (hArray : ownO + 4 * n ≤ blk.length) (hj : j < n)
    (hBefore : ownO + 4 * n ≤ ro) :
    ReflexBits
      (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4))
      ro n F := by
  apply reflexBits_splice_frame blk (ownO + 4 * j) (encodeLE 4 v) ro n F hBits
  · rw [encodeLE_length]
    omega
  · intro i hi
    right
    rw [encodeLE_length]
    omega

/-- Loop3's shared scratch state including the packed reflex bitmap. -/
def L3FullState (blk : Block) (po no vo ro n remaining cur : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) : Prop :=
  L3CoreState blk po no vo n remaining cur R X Y NX PV ∧ ReflexBits blk ro n F

/-- Runtime loop3 invariant: the shared memory package together with the
    generated locals for remaining vertices, cursor, scan guard, and relax
    level. -/
def L3LoopState (st : State) (sb po no vo ro n remaining cur guard relax : Nat)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) : Prop :=
  ∃ blk, st.mem sb = some blk ∧
    L3FullState blk po no vo ro n remaining cur R X Y NX PV F ∧
    st.locals 15 = some (.int u32 remaining) ∧
    st.locals 16 = some (.int u32 cur) ∧
    st.locals 17 = some (.int u32 guard) ∧
    st.locals 18 = some (.int IntTy.i32 relax)

/-- The ring package supplies the in-range predecessor/successor choices used
    by clipping and by the forced clip at the next cursor. -/
theorem l3LoopState_neighbor_bounds (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hActive : 3 < remaining) :
    (if PV cur = NX cur then PV cur else PV (PV cur)) < n ∧
    (if NX cur = PV cur then NX cur else NX (NX cur)) < n := by
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  have hRingData : RingInv NX PV n cur R := hRing
  have hRingLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data hRingData (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hNextMem : NX cur ∈ R := RingInv.succ_mem hRingData hRingLen cur hCurMem
  have hRingForSucc : RingInv NX PV n cur R := hRingData
  rcases hRingData with ⟨_, _, hBound, _, hPmem, _, _⟩
  have hPrevMem : PV cur ∈ R := hPmem cur hCurMem
  have hPrevPrevMem : PV (PV cur) ∈ R := hPmem (PV cur) hPrevMem
  have hNextNextMem : NX (NX cur) ∈ R :=
    RingInv.succ_mem hRingForSucc hRingLen (NX cur) hNextMem
  constructor
  · by_cases heq : PV cur = NX cur
    · simp [heq]
      exact hBound _ hNextMem
    · simp [heq]
      exact hBound _ hPrevPrevMem
  · by_cases heq : NX cur = PV cur
    · simp [heq]
      exact hBound _ hPrevMem
    · simp [heq]
      exact hBound _ hNextNextMem

/-- Both ear candidates considered by Loop3 use only in-range vertices. The
    first is the ordinary ear at `cur`; the second is the forced ear after
    advancing to `NX cur`. This supplies the index-validity step for the
    eventual `TessValid` output refinement. -/
theorem l3LoopState_candidate_ears_in_bounds (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hActive : 3 < remaining) :
    (PV cur < n ∧ cur < n ∧ NX cur < n) ∧
    (PV (NX cur) < n ∧ NX cur < n ∧ NX (NX cur) < n) := by
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  have hRingData : RingInv NX PV n cur R := hRing
  have hRingLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data hRingData (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hNextMem : NX cur ∈ R := RingInv.succ_mem hRingData hRingLen cur hCurMem
  have hNextNextMem : NX (NX cur) ∈ R :=
    RingInv.succ_mem hRingData hRingLen (NX cur) hNextMem
  rcases hRingData with ⟨_, _, hBound, _, hPmem, _, _⟩
  have hPrevMem : PV cur ∈ R := hPmem cur hCurMem
  have hPrevNextMem : PV (NX cur) ∈ R := hPmem (NX cur) hNextMem
  exact ⟨⟨hBound _ hPrevMem, hBound _ hCurMem, hBound _ hNextMem⟩,
    ⟨hBound _ hPrevNextMem, hBound _ hNextMem, hBound _ hNextNextMem⟩⟩

/-- Concrete header and extent facts for the work object stored at the start
    of loop3's shared scratch block. Its three pointer fields name the point,
    successor, and predecessor arrays in that same allocation. -/
structure L3WorkLayout (blk : Block) (sb po no vo ro n : Nat) : Prop where
  workLength : 32 ≤ blk.length
  pointsPtr : (blk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb po))
  nextPtr : (blk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no))
  prevPtr : (blk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo))
  reflexPtr : (blk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb ro))
  pointsExtent : po + 16 * n ≤ blk.length
  nextExtent : no + 4 * n ≤ blk.length
  prevExtent : vo + 4 * n ≤ blk.length
  reflexExtent : ro + (n + 7) / 8 ≤ blk.length
  pointsOffset : po < 4294967296
  nextOffset : no < 4294967296
  prevOffset : vo < 4294967296
  reflexOffset : ro < 4294967296

/-- The offsets written by `tobj_tess_work_bind` fit and are ordered inside
    the scratch allocation. The lower alignment bound is what separates each
    array from the preceding one; the final aligned byte count covers every
    bitmap bit. -/
theorem l3WorkLayout_of_work_bind (blk : Block) (sb n : Nat)
    (hWorkLen : 32 ≤ blk.length) (hScratch : scratchRef n ≤ blk.length)
    (hn : n < 2147483648) (hnPos : 0 < n)
    (hScratchLt : blk.length < 4294967296)
    (h0 : (blk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb 32)))
    (h8 : (blk.drop 8).take 8 =
      encodeLE 8 (ptrPack (.ptr sb (32 + alignU (n * 2 * 8) 16))))
    (h16 : (blk.drop 16).take 8 = encodeLE 8
      (ptrPack (.ptr sb (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16))))
    (h24 : (blk.drop 24).take 8 = encodeLE 8
      (ptrPack (.ptr sb
        (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16))))
    :
    L3WorkLayout blk sb 32 (32 + alignU (n * 2 * 8) 16)
      (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)
      (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16) n ∧
    32 + 16 * n ≤ 32 + alignU (n * 2 * 8) 16 ∧
    32 + alignU (n * 2 * 8) 16 + 4 * n ≤
      32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 ∧
    32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + 4 * n ≤
      32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 ∧
    32 + 16 * n ≤ 32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 ∧
    32 + 16 * n ≤
      32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 ∧
    32 + alignU (n * 2 * 8) 16 + 4 * n ≤
      32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 ∧
    32 ≤ 32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 := by
  let a1 := alignU (n * 2 * 8) 16
  let a2 := alignU (n * 4) 16
  let a3 := alignU ((n + 7) / 8) 16
  have hn64 : n * 16 + 15 < 18446744073709551616 := by omega
  have hn32 : n * 4 + 15 < 18446744073709551616 := by omega
  have halign1 : n * 16 ≤ a1 := by
    dsimp [a1]
    have h := alignU_ge_16 (n * 16) hn64
    simpa [show n * 2 * 8 = n * 16 by omega] using h
  have halign2 : n * 4 ≤ a2 := by
    dsimp [a2]
    exact alignU_ge_16 (n * 4) hn32
  have halign3 : (n + 7) / 8 ≤ a3 := by
    dsimp [a3]
    have h := alignU_ge_16 ((n + 7) / 8) (by omega)
    exact h
  have ha32 : alignU 32 16 = 32 := by decide
  have hScratch' : 32 + a1 + a2 + a2 + a3 ≤ blk.length := by
    change alignU 32 16 + alignU (n * 2 * 8) 16 +
      alignU (n * 4) 16 + alignU (n * 4) 16 +
      alignU ((n + 7) / 8) 16 ≤ blk.length at hScratch
    rw [ha32] at hScratch
    simpa [a1, a2, a3] using hScratch
  have ha2pos : 0 < a2 := by omega
  have ha3pos : 0 < a3 := by
    have hbytes : 0 < (n + 7) / 8 := by omega
    omega
  have hOffsets : 32 < 4294967296 ∧ 32 + a1 < 4294967296 ∧
      32 + a1 + a2 < 4294967296 ∧ 32 + a1 + a2 + a2 < 4294967296 := by
    have hEnd : 32 + a1 + a2 + a2 < blk.length := by omega
    constructor <;> omega
  have hLayout : L3WorkLayout blk sb 32 (32 + a1) (32 + a1 + a2)
      (32 + a1 + a2 + a2) n := by
    refine ⟨hWorkLen, h0, h8, h16, h24, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · omega
    · exact hOffsets.1
    · simpa [a1] using hOffsets.2.1
    · simpa [a1, a2] using hOffsets.2.2.1
    · simpa [a1, a2] using hOffsets.2.2.2
  refine ⟨hLayout, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-- Discard the scalar returned by a generated function call while retaining
    its memory effects. -/
theorem l3_call_discard_value {p : Prog} {s : State} {f args vs fn v s'}
    (hargs : EvArgs p s args vs) (hf : p f = some fn)
    (hlen : fn.params.length = vs.length)
    (hbody : ExS p ⟨frameLocals fn.params vs, s.mem, s.ro⟩ fn.body
      (.ret (some v)) s') :
    ExS p s (.call none f args) .normal { s with mem := s'.mem } := by
  obtain ⟨K1, hK1⟩ := hargs
  obtain ⟨K2, hK2⟩ := hbody
  refine ⟨max K1 K2 + 1, fun fuel hfuel => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  simp only [execStmt, hK1 k (by omega), Res.bind_eq, Res.bind_ok,
    hf, hlen, ite_true, hK2 k (by omega), Res.bind_ok]
  rfl

/-- Execute `tobj_tess_work_bind` with the work object at the shared allocation
    base and its array scratch beginning at byte 32. Its actual generated call
    result supplies the header and layout facts used by the shared Loop0 and
    Loop1 theorems. -/
theorem l3_work_bind_call_layout_exs (st : State) (sb n size : Nat)
    (blk : Block)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h1 : st.locals 1 = some (.ptr sb 32))
    (h2 : st.locals 2 = some (.int u64 size))
    (h3 : st.locals 3 = some (.int u32 n))
    (hblk : st.mem sb = some blk)
    (hn : n < 2147483648) (hnPos : 0 < n)
    (hsb : sb < 4294967295)
    (hscratch : scratchRef n ≤ blk.length)
    (hscratchLt : blk.length < 4294967296)
    (hsz : scratchRef n ≤ size) (hsize : size < 18446744073709551616)
    (hro : st.ro = false) :
    ∃ sf blk',
      ExS Gen.prog st
        (.call none Gen.fid_tobj_tess_work_bind
          [.var 0, .var 1, .var 2, .var 3]) .normal sf ∧
      sf.mem sb = some blk' ∧
      (L3WorkLayout blk' sb 32 (32 + alignU (n * 2 * 8) 16)
        (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16)
        (32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16) n ∧
       32 + 16 * n ≤ 32 + alignU (n * 2 * 8) 16 ∧
       32 + alignU (n * 2 * 8) 16 + 4 * n ≤
         32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 ∧
       32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + 4 * n ≤
         32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 ∧
       32 + 16 * n ≤
         32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 ∧
       32 + 16 * n ≤
         32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 ∧
       32 + alignU (n * 2 * 8) 16 + 4 * n ≤
         32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16 ∧
       32 ≤ 32 + alignU (n * 2 * 8) 16 + alignU (n * 4) 16 + alignU (n * 4) 16) ∧
      (∀ p len, 32 ≤ p → p + len ≤ blk.length →
        (blk'.drop p).take len = (blk.drop p).take len) := by
  have hworkLen : 32 ≤ blk.length := by
    have ha32 : alignU 32 16 = 32 := by decide
    unfold scratchRef at hscratch
    rw [ha32] at hscratch
    omega
  have hsl : 32 + (alignU (n * 2 * 8) 16 +
      alignU (n * 4) 16 + alignU (n * 4) 16) ≤ blk.length := by
    have ha32 : alignU 32 16 = 32 := by decide
    unfold scratchRef at hscratch
    rw [ha32] at hscratch
    omega
  have hsizeBound : n < 4294967296 := by omega
  let sw : State := ⟨frameLocals Gen.tobj_tess_work_bind.params
      [.ptr sb 0, .ptr sb 32, .int u64 size, .int u32 n], st.mem, st.ro⟩
  have l0w : sw.locals 0 = some (.ptr sb 0) := by
    simp [sw, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l1w : sw.locals 1 = some (.ptr sb 32) := by
    simp [sw, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l2w : sw.locals 2 = some (.int u64 size) := by
    simp [sw, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have l3w : sw.locals 3 = some (.int u32 n) := by
    simp [sw, frameLocals, Gen.tobj_tess_work_bind, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hbind := tobj_tess_work_bind_ok sw sb sb 32 blk blk size n
    l0w l1w l2w l3w (by simpa [sw] using hblk) hworkLen
    (by simpa [sw] using hblk) hsl hsizeBound hsz hsize hro
  rcases hbind with ⟨sBind, hBody, blkW, hmemW, hlenW,
    hptr0, hptr8, hptr16, hptr24, hFrame, _hOther⟩
  have hArgs : EvArgs Gen.prog st [.var 0, .var 1, .var 2, .var 3]
      [.ptr sb 0, .ptr sb 32, .int u64 size, .int u32 n] := by
    exact EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h1)
      (EvArgs.cons (EvE.var h2) (EvArgs.cons (EvE.var h3) EvArgs.nil)))
  have hBody' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_work_bind.params
        [.ptr sb 0, .ptr sb 32, .int u64 size, .int u32 n], st.mem, st.ro⟩
      Gen.tobj_tess_work_bind.body (.ret (some (.int ⟨32, true⟩ 1))) sBind := by
    simpa [sw] using hBody
  let sf : State := { st with mem := sBind.mem }
  have hCall : ExS Gen.prog st
      (.call none Gen.fid_tobj_tess_work_bind
        [.var 0, .var 1, .var 2, .var 3]) .normal sf := by
    dsimp [sf]
    exact l3_call_discard_value hArgs rfl rfl hBody'
  have hblkW : sf.mem sb = some blkW := by
    simpa [sf] using hmemW
  have hworkLenW : 32 ≤ blkW.length := by rw [hlenW]; exact hworkLen
  have hscratchW : scratchRef n ≤ blkW.length := by rw [hlenW]; exact hscratch
  have hscratchLtW : blkW.length < 4294967296 := by rw [hlenW]; exact hscratchLt
  have hLayout := l3WorkLayout_of_work_bind blkW sb n hworkLenW
    hscratchW hn hnPos hscratchLtW
    (by simpa using hptr0)
    (by simpa [Nat.add_assoc] using hptr8)
    (by simpa [Nat.add_assoc] using hptr16)
    (by simpa [Nat.add_assoc] using hptr24)
  rcases hLayout with ⟨hLayout, hPointNext, hNextPrev, hPrevBitmap,
    hPointPrev, hPointBitmap, hNextBitmap, hNoHeader⟩
  exact ⟨sf, blkW, hCall, hblkW,
    ⟨⟨hLayout, hPointNext, hNextPrev, hPrevBitmap, hPointPrev, hPointBitmap,
        hNextBitmap, hNoHeader⟩, hFrame⟩⟩

/-- An in-bounds write at or after the 32-byte work header preserves its
    pointer fields, allocation length, extents, and offset bounds. -/
theorem l3WorkLayout_splice_frame (blk : Block)
    (storeO : Nat) (bytes : Block) (sb po no vo ro n : Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hStore : storeO + bytes.length ≤ blk.length)
    (hAfterHeader : 32 ≤ storeO) :
    L3WorkLayout (blk.take storeO ++ bytes ++ blk.drop (storeO + bytes.length))
      sb po no vo ro n := by
  have hNewLength :
      (blk.take storeO ++ bytes ++ blk.drop (storeO + bytes.length)).length = blk.length := by
    rw [show blk.take storeO ++ bytes ++ blk.drop (storeO + bytes.length) =
        splice blk storeO bytes from rfl]
    exact splice_length blk storeO bytes hStore
  constructor
  · rw [hNewLength]
    exact hLayout.workLength
  · exact arr_other_store blk storeO bytes 0 8 _ hLayout.pointsPtr hStore
      (Or.inl (by omega))
  · exact arr_other_store blk storeO bytes 8 8 _ hLayout.nextPtr hStore
      (Or.inl (by omega))
  · exact arr_other_store blk storeO bytes 16 8 _ hLayout.prevPtr hStore
      (Or.inl (by omega))
  · exact arr_other_store blk storeO bytes 24 8 _ hLayout.reflexPtr hStore
      (Or.inl (by omega))
  · rw [hNewLength]
    exact hLayout.pointsExtent
  · rw [hNewLength]
    exact hLayout.nextExtent
  · rw [hNewLength]
    exact hLayout.prevExtent
  · rw [hNewLength]
    exact hLayout.reflexExtent
  · exact hLayout.pointsOffset
  · exact hLayout.nextOffset
  · exact hLayout.prevOffset
  · exact hLayout.reflexOffset

/-- Projecting the point array in place preserves the work layout: every
    projection store starts at or after the 32-byte header and stays inside
    the point-array extent. -/
theorem l3WorkLayout_stepBlock_frame (blk : Block) (sb po no vo ro n t : Nat)
    (v : Nat → Nat × Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hHeader : 32 ≤ po) (hPoints : po + 16 * n ≤ blk.length)
    (ht : t ≤ n) :
    L3WorkLayout (stepBlock blk po v t) sb po no vo ro n := by
  induction t with
  | zero => simpa [stepBlock] using hLayout
  | succ k ih =>
    have hk : k ≤ n := by omega
    have hnpos : 0 < n := by omega
    have hLast : po + 16 * (n - 1) + 16 ≤ blk.length := by omega
    have hLayoutK := ih hk
    have hLenK : (stepBlock blk po v k).length = blk.length := by
      exact stepBlock_length blk po v (n - 1) k hLast (by omega)
    have hFirst := l3WorkLayout_splice_frame (stepBlock blk po v k)
      (po + 16 * k) (encodeLE 8 (v k).1) sb po no vo ro n hLayoutK
      (by rw [hLenK, encodeLE_length]; omega) (by omega)
    have hLenFirst :
        (splice (stepBlock blk po v k) (po + 16 * k) (encodeLE 8 (v k).1)).length
          = blk.length := by
      exact (splice_length _ _ _ (by rw [hLenK, encodeLE_length]; omega)).trans hLenK
    have hSecond := l3WorkLayout_splice_frame
      (splice (stepBlock blk po v k) (po + 16 * k) (encodeLE 8 (v k).1))
      (po + 16 * k + 8) (encodeLE 8 (v k).2) sb po no vo ro n hFirst
      (by rw [hLenFirst, encodeLE_length]; omega) (by omega)
    simpa [stepBlock, splice, Nat.add_assoc] using hSecond

/-- The concrete projection block preserves the work pointers and extents. -/
theorem l3WorkLayout_projBlock_frame (blk : Block) (sb po no vo ro n : Nat)
    (gp : Nat → Nat) (n1 n2 n3 : Nat) (B : Bool)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hHeader : 32 ≤ po) :
    L3WorkLayout (projBlock blk po gp n1 n2 n3 n B) sb po no vo ro n := by
  rw [projBlock_eq_step]
  exact l3WorkLayout_stepBlock_frame blk sb po no vo ro n n
    (projPt gp n1 n2 n3 n B) hLayout hHeader hLayout.pointsExtent (Nat.le_refl n)

/-- Assignments to scratch locals outside 15–18 preserve the loop runtime
    invariant when they leave memory unchanged. -/
theorem l3LoopState_set_frame (st : State)
    (sb po no vo ro n remaining cur guard relax idx : Nat) (value : Val)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (h15 : idx ≠ 15) (h16 : idx ≠ 16) (h17 : idx ≠ 17) (h18 : idx ≠ 18) :
    L3LoopState { st with locals := st.locals.upd idx value }
      sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
  rcases hState with ⟨blk, hblk, hFull, hrem, hcur, hguard, hrelax⟩
  refine ⟨blk, hblk, hFull, ?_, ?_, ?_, ?_⟩
  · simpa [Locals.upd, Ne.symm h15] using hrem
  · simpa [Locals.upd, Ne.symm h16] using hcur
  · simpa [Locals.upd, Ne.symm h17] using hguard
  · simpa [Locals.upd, Ne.symm h18] using hrelax

/-- Updating a reflex byte leaves every disjoint point record available for
    the second `update_reflex` call. -/
theorem pointCells_byte_frame (blk : Block) (po n byteO byte : Nat)
    (X Y : Nat → Nat) (hPoints : PointCells blk po n X Y)
    (hStore : byteO + 1 ≤ blk.length)
    (hDisjoint : ∀ i, i < n →
      po + 16 * i + 16 ≤ byteO ∨ byteO + 1 ≤ po + 16 * i) :
    PointCells (blk.take byteO ++ encodeLE 1 byte ++ blk.drop (byteO + 1)) po n X Y := by
  intro i hi
  exact arr_other_store blk byteO (encodeLE 1 byte) (po + 16 * i) 16
    (encodeLE 8 (X i) ++ encodeLE 8 (Y i)) (hPoints i hi)
    (by rw [encodeLE_length]; exact hStore) (hDisjoint i hi)

/-- A store disjoint from the point-record range preserves the point snapshot.
    This is used to thread `PointCells` through the two ring-link stores in a
    clip. -/
theorem pointCells_store_frame (blk : Block) (po n storeO : Nat) (bs : Block)
    (X Y : Nat → Nat) (hPoints : PointCells blk po n X Y)
    (hStore : storeO + bs.length ≤ blk.length)
    (hDisjoint : ∀ i, i < n →
      po + 16 * i + 16 ≤ storeO ∨ storeO + bs.length ≤ po + 16 * i) :
    PointCells (blk.take storeO ++ bs ++ blk.drop (storeO + bs.length)) po n X Y := by
  intro i hi
  exact arr_other_store blk storeO bs (po + 16 * i) 16
    (encodeLE 8 (X i) ++ encodeLE 8 (Y i)) (hPoints i hi) hStore (hDisjoint i hi)

/-- Combined frame facts consumed by the second reflex refresh: the point
    records and ring links survive, the block length is stable, and the bitmap
    read handles both equal-byte and distinct-byte vertices. -/
theorem l3_reflex_splice_frame (blk : Block) (po no vo n byteO nextByte v : Nat)
    (X Y NX PV : Nat → Nat)
    (hPoints : PointCells blk po n X Y)
    (hCells : RingCells blk no vo n NX PV)
    (hStore : byteO + 1 ≤ blk.length) (hv : v < 256)
    (hPointDisjoint : ∀ i, i < n →
      po + 16 * i + 16 ≤ byteO ∨ byteO + 1 ≤ po + 16 * i)
    (hNoDisjoint : ∀ i, i < n →
      no + 4 * i + 4 ≤ byteO ∨ byteO + 1 ≤ no + 4 * i)
    (hVoDisjoint : ∀ i, i < n →
      vo + 4 * i + 4 ≤ byteO ∨ byteO + 1 ≤ vo + 4 * i) :
    let blk' := blk.take byteO ++ encodeLE 1 v ++ blk.drop (byteO + 1)
    PointCells blk' po n X Y ∧ RingCells blk' no vo n NX PV ∧
      blk'.length = blk.length ∧
      bt blk' nextByte = if nextByte = byteO then v else bt blk nextByte := by
  dsimp
  refine ⟨pointCells_byte_frame blk po n byteO v X Y hPoints hStore hPointDisjoint,
    ringCells_byte_frame blk no vo n byteO v NX PV hCells hStore hNoDisjoint hVoDisjoint,
    ?_, ?_⟩
  · exact bt_upd_len blk byteO v (by omega)
  · exact l3_bt_after_reflex_write blk byteO v nextByte (by omega) hv

theorem l3_ring_store_exs (st : State) (ae ve : Expr)
    (sb ownO otherO n j v : Nat) (blk : Block)
    (NX OTH : Nat → Nat)
    (hAddr : EvE Gen.prog st ae (.ptr sb (ownO + 4 * j)))
    (hVal : EvE Gen.prog st ve (.int u32 v))
    (hMem : st.mem sb = some blk) (hBounds : ownO + 4 * n ≤ blk.length)
    (hOtherBounds : otherO + 4 * n ≤ blk.length) (hRO : st.ro = false)
    (hOwn : ∀ i, i < n → List.take 4 (List.drop (ownO + 4 * i) blk) = encodeLE 4 (NX i))
    (hOther : ∀ i, i < n → List.take 4 (List.drop (otherO + 4 * i) blk) = encodeLE 4 (OTH i))
    (hj : j < n)
    (hDisjoint : ∀ i, i < n →
      otherO + 4 * i + 4 ≤ ownO + 4 * j ∨ ownO + 4 * j + 4 ≤ otherO + 4 * i) :
    ∃ sf, ExS Gen.prog st (.store (.int u32) ae ve) .normal sf ∧
      sf.mem sb = some (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4)) ∧
      (RingCells (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4))
        ownO otherO n (fun i => if i = j then v else NX i) OTH) ∧
      sf.ro = st.ro ∧ sf.locals = st.locals ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  obtain ⟨sf, hEx, hUpdate, hro, hlocals⟩ :=
    store_intK_exs st u32 4 rfl ae ve sb (ownO + 4 * j) blk v
      hAddr hVal hMem (by omega) hRO
  refine ⟨sf, hEx, ?_, ?_, hro, hlocals, ?_⟩
  · rw [hUpdate]
    exact Mem.upd_same st.mem sb _
  · exact arr_cell_store_frame blk ownO otherO n j NX OTH v hOwn hOther
      hBounds hj hOtherBounds hDisjoint
  · intro b hb
    rw [hUpdate]
    exact Mem.upd_ne _ _ hb

/-- A `u32` load from a known cell of an array block. -/
theorem arr_cell_load (m : Mem) (b o n j : Nat) (blk : Block) (NX : Nat → Nat)
    (hm : m b = some blk) (hj : j < n) (hblen : o + 4 * n ≤ blk.length)
    (hN : List.take 4 (List.drop (o + 4 * j) blk) = encodeLE 4 (NX j))
    (hlt : NX j < 4294967296) :
    load m (.int u32) (.ptr b (o + 4 * j)) = .ok (.int u32 (NX j)) :=
  load_u32_at m b (o + 4 * j) blk (NX j) hm (by omega) hN hlt


/-! ## Factoring of the generated loop3 body

The generated `Gen.tobj_tess_run2d_loop3` body is a right-nested `seq` of
14 statements.  They are named here so the refinement proof can address them,
and `loop3_eq` checks the factoring against the generated code by `rfl`. -/

def l3Guard : Expr := (.bin .gt (some ⟨32, false⟩) (.var 15) (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 3))))

def l3S0 : Stmt := (.set 19 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 16) 4)))

def l3S1 : Stmt := (.set 20 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 16) 4)))

def l3S2 : Stmt := (.set 21 (.call 47 [(.var 0), (.var 19)]))

def l3S3 : Stmt := (.set 22 (.call 47 [(.var 0), (.var 16)]))

def l3S4 : Stmt := (.set 23 (.call 47 [(.var 0), (.var 20)]))

def l3S5 : Stmt := (.set 24 (.call 45 [(.var 21), (.var 22), (.var 23)]))

def l3S6 : Stmt := (.set 25 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 24)))

def l3S7 : Stmt := (.set 26 (.bin .mul (some ⟨64, false⟩) (.var 6) (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 0))) (.const (.f64 4607182418800017408)) (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 1))) (.const (.f64 4652007308841189376)) (.const (.f64 4786511204640096256))))))

def l3S8 : Stmt := (.set 27 (.const (.int ⟨32, true⟩ 0)))

def l3S9 : Stmt := (.ite (.bin .le none (.call 41 [(.var 24)]) (.var 26)) (.seq (.set 27 (.const (.int ⟨32, true⟩ 1))) (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))) (.ite (.bin .gt none (.var 25) (.var 26)) (.seq (.set 28 (.const (.int ⟨32, true⟩ 0))) (.seq (.set 29 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 20) 4))) (.seq Gen.tobj_tess_run2d_loop2 (.ite (.un .lnot ⟨32, true⟩ (.var 28)) (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip)))) .skip))

def l3S10 : Stmt := (.ite (.var 27) (.seq (.call none 27 [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)]) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20)) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19)) (.seq (.set 15 (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 15)) (.const (.int ⟨32, false⟩ 1))))) (.seq (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)]) (.seq (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)]) (.seq (.set 16 (.var 20)) (.seq (.set 17 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 18 (.const (.int ⟨32, true⟩ 0))) .cont))))))))) .skip)

def l3S11 : Stmt := (.set 16 (.var 20))

def l3S12 : Stmt := (.set 17 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))))

def l3S13 : Stmt := (.ite (.bin .gt (some ⟨32, false⟩) (.var 17) (.var 15)) (.ite (.bin .lt (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 2))) (.seq (.set 18 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 18)) (.const (.int ⟨32, true⟩ 1))))) (.set 17 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))) (.seq (.set 19 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 16) 4))) (.seq (.set 20 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 16) 4))) (.seq (.call none 27 [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)]) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20)) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19)) (.seq (.set 15 (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 15)) (.const (.int ⟨32, false⟩ 1))))) (.seq (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)]) (.seq (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)]) (.seq (.set 16 (.var 20)) (.seq (.set 17 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 18 (.const (.int ⟨32, true⟩ 0))) (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))))))))))))) .skip)

/-- `19 = prv[cur]` … `27 = 0`, with a continuation. -/
def l3PreTo (k : Stmt) : Stmt := .seq l3S0 (.seq l3S1 (.seq l3S2 (.seq l3S3 (.seq l3S4 (.seq l3S5 (.seq l3S6 (.seq l3S7 (.seq l3S8 k))))))))

/-- The per-iteration tail: `cur := next`, `guard += 1`, escalation. -/
def l3Tail : Stmt := .seq l3S11 (.seq l3S12 l3S13)

/-- The clip decision. -/
def l3Decision : Stmt := l3S9

/-- The clip block. -/
def l3ClipIte : Stmt := l3S10

/-- The whole loop body. -/
def l3Body : Stmt := l3PreTo (.seq l3Decision (.seq l3ClipIte l3Tail))

theorem loop3_eq : Gen.tobj_tess_run2d_loop3 = .loop (.ite l3Guard l3Body .brk) .skip := rfl

/-! ## The two ring-cell loads at the top of loop3 -/

/-- General `u32` array-cell load: `A[i]` from the array at `(b, o)` reached
    through field `fld` of `w`, with `i` read from local `src`. -/
theorem l3_load_arr (m : Mem) (wb b o fld : Nat) (wblk blk : Block) (A : Nat → Nat)
    (i src : Nat) (st : State)
    (hw : m wb = some wblk) (hfld : fld + 8 ≤ wblk.length)
    (hc : (wblk.drop fld).take 8 = encodeLE 8 (ptrPack (.ptr b o)))
    (hb : b < 4294967295) (ho : o < 4294967296)
    (hblk : m b = some blk) (hl : o + i * 4 + 4 ≤ blk.length)
    (hcell : (blk.drop (o + i * 4)).take 4 = encodeLE 4 (A i)) (hA : A i < 4294967296)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (ls : st.locals src = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog st
      (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) fld)) (.var src) 4))
      (.int ⟨32, false⟩ (A i)) := by
  have hwst : st.mem wb = some wblk := by rw [hsm]; exact hw
  have hbst : st.mem b = some blk := by rw [hsm]; exact hblk
  have hf : EvE Gen.prog st (.field (.var 0) fld) (.ptr wb fld) :=
    fa_at st (.var 0) wb fld wblk (EvE.var l0) hwst (by omega)
  have hld : load st.mem .ptr (.ptr wb fld) = .ok (.ptr b o) :=
    load_ptr_at_drop st.mem wb fld wblk b o hwst hb ho hfld hc
  have hp : EvE Gen.prog st (.load .ptr (.field (.var 0) fld)) (.ptr b o) :=
    EvE.load hf hld
  have hidx : EvE Gen.prog st (.index (.load .ptr (.field (.var 0) fld)) (.var src) 4)
      (.ptr b (o + i * 4)) :=
    EvE.index hp (EvE.var ls) (by
      rw [if_neg (by decide)]
      unfold ptrAddN
      simp only [hbst]
      rw [if_pos (by omega), Nat.mul_comm])
  exact EvE.load hidx (load_u32_at st.mem b (o + i * 4) blk (A i) hbst (by omega) hcell hA)

/-- `st.locals 16 = cur`; evaluate `prv[cur]` (field 16 of `w`). -/
theorem l3_load_prv (m : Mem) (wb vb vo : Nat) (wblk vblk : Block)
    (PV : Nat → Nat) (cur : Nat) (st : State)
    (hw : m wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr vb vo)))
    (hvb : vb < 4294967295) (hvo : vo < 4294967296)
    (hvblk : m vb = some vblk) (hvl : vo + cur * 4 + 4 ≤ vblk.length)
    (hcell : (vblk.drop (vo + cur * 4)).take 4 = encodeLE 4 (PV cur))
    (hpv : PV cur < 4294967296)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l16 : st.locals 16 = some (.int ⟨32, false⟩ cur)) :
    EvE Gen.prog st
      (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 16) 4))
      (.int ⟨32, false⟩ (PV cur)) :=
  l3_load_arr m wb vb vo 16 wblk vblk PV cur 16 st hw (by omega) hc16 hvb hvo hvblk hvl hcell hpv hsm l0 l16

/-- `st.locals 16 = cur`; evaluate `nxt[cur]` (field 8 of `w`). -/
theorem l3_load_nxt (m : Mem) (wb nb no : Nat) (wblk nblk : Block)
    (NX : Nat → Nat) (cur : Nat) (st : State)
    (hw : m wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : m nb = some nblk) (hnl : no + cur * 4 + 4 ≤ nblk.length)
    (hcell : (nblk.drop (no + cur * 4)).take 4 = encodeLE 4 (NX cur))
    (hnx : NX cur < 4294967296)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l16 : st.locals 16 = some (.int ⟨32, false⟩ cur)) :
    EvE Gen.prog st
      (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 16) 4))
      (.int ⟨32, false⟩ (NX cur)) :=
  l3_load_arr m wb nb no 8 wblk nblk NX cur 16 st hw (by omega) hc8 hnb hno hnblk hnl hcell hnx hsm l0 l16

/-- The statement `19 := prv[cur]`. -/
theorem l3S0_exs (m : Mem) (wb vb vo : Nat) (wblk vblk : Block) (PV : Nat → Nat)
    (cur : Nat) (st : State) (hw : m wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr vb vo)))
    (hvb : vb < 4294967295) (hvo : vo < 4294967296)
    (hvblk : m vb = some vblk) (hvl : vo + cur * 4 + 4 ≤ vblk.length)
    (hcell : (vblk.drop (vo + cur * 4)).take 4 = encodeLE 4 (PV cur))
    (hpv : PV cur < 4294967296)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l16 : st.locals 16 = some (.int ⟨32, false⟩ cur)) :
    ExS Gen.prog st l3S0 .normal
      { st with locals := st.locals.upd 19 (.int ⟨32, false⟩ (PV cur)) } :=
  ExS.set (l3_load_prv m wb vb vo wblk vblk PV cur st hw hwl hc16 hvb hvo hvblk hvl
    hcell hpv hsm l0 l16)

/-- The statement `20 := nxt[cur]`. -/
theorem l3S1_exs (m : Mem) (wb nb no : Nat) (wblk nblk : Block) (NX : Nat → Nat)
    (cur : Nat) (st : State) (hw : m wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : m nb = some nblk) (hnl : no + cur * 4 + 4 ≤ nblk.length)
    (hcell : (nblk.drop (no + cur * 4)).take 4 = encodeLE 4 (NX cur))
    (hnx : NX cur < 4294967296)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l16 : st.locals 16 = some (.int ⟨32, false⟩ cur)) :
    ExS Gen.prog st l3S1 .normal
      { st with locals := st.locals.upd 20 (.int ⟨32, false⟩ (NX cur)) } :=
  ExS.set (l3_load_nxt m wb nb no wblk nblk NX cur st hw hwl hc8 hnb hno hnblk hnl
    hcell hnx hsm l0 l16)

/-- Derive the generated predecessor and successor loads at the start of an
    active loop3 iteration from the runtime invariant and concrete work
    header. The new locals 19/20 are returned together with the preserved
    invariant. -/
theorem l3Pre_ring_head_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hLayout : ∀ blk, st.mem sb = some blk → L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hn32 : n < 4294967296)
    (hactive : 3 < remaining)
    (l0 : st.locals 0 = some (.ptr sb 0)) :
    ∃ s1 s2, ExS Gen.prog st l3S0 .normal s1 ∧
      ExS Gen.prog s1 l3S1 .normal s2 ∧
      s1.locals 19 = some (.int u32 (PV cur)) ∧
      s2.locals 20 = some (.int u32 (NX cur)) ∧
      PV cur < n ∧ cur < n ∧ NX cur < n ∧
      s1 = { st with locals := st.locals.upd 19 (.int u32 (PV cur)) } ∧
      s2 = { s1 with locals := s1.locals.upd 20 (.int u32 (NX cur)) } ∧
      L3LoopState s2 sb po no vo ro n remaining cur guard relax R
        X Y NX PV F ∧ s2.mem = st.mem := by
  let hState0 := hState
  rcases hState with ⟨blk, hmem, hFull, hrem, hcur, hguard, hrelax⟩
  have hwork := hLayout blk hmem
  rcases hwork with ⟨hwl, _hpt, hc8, hc16, _hro, hptLen, hnLen, hvLen,
    _hreflexLen, hpo, hno, hvo, _hroOff⟩
  rcases hFull with ⟨⟨_hPoints, ⟨hCells, hCount⟩⟩, _hBits⟩
  rcases hCount with ⟨hRing, hRemainingEq, _hRemainingBound⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hRingLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hcurMem : cur ∈ R := by rw [hsplit]; simp
  have hcurLt : cur < n := hBound cur hcurMem
  have hnextMem : NX cur ∈ R := RingInv.succ_mem ring hRingLen cur hcurMem
  have hnextLt : NX cur < n := hBound (NX cur) hnextMem
  have hprevMem : PV cur ∈ R := hPmem cur hcurMem
  have hprevLt : PV cur < n := hBound (PV cur) hprevMem
  have hprevCell : List.take 4 (List.drop (vo + 4 * cur) blk) = encodeLE 4 (PV cur) :=
    hCells.2 cur hcurLt
  have hnextCell : List.take 4 (List.drop (no + 4 * cur) blk) = encodeLE 4 (NX cur) :=
    hCells.1 cur hcurLt
  have hprevLen : vo + cur * 4 + 4 ≤ blk.length := by omega
  have hnextLen : no + cur * 4 + 4 ≤ blk.length := by omega
  let s1 : State := { st with locals := st.locals.upd 19 (.int u32 (PV cur)) }
  let s2 : State := { s1 with locals := s1.locals.upd 20 (.int u32 (NX cur)) }
  have hex0 : ExS Gen.prog st l3S0 .normal s1 := by
    simpa [s1, u32] using l3S0_exs st.mem sb sb vo blk blk PV cur st
      hmem (by omega) hc16 hbase hvo hmem hprevLen (by simpa [Nat.mul_comm] using hprevCell)
      (Nat.lt_trans hprevLt hn32) rfl l0 hcur
  have hState1 : L3LoopState s1 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s1] using l3LoopState_set_frame st sb po no vo ro n remaining cur guard relax
      19 (.int u32 (PV cur)) R X Y NX PV F hState0 (by decide) (by decide) (by decide) (by decide)
  have hl0 : s1.locals 0 = some (.ptr sb 0) := by simpa [s1, Locals.upd] using l0
  have hl16 : s1.locals 16 = some (.int u32 cur) := by simpa [s1, Locals.upd] using hcur
  have hex1 : ExS Gen.prog s1 l3S1 .normal s2 := by
    simpa [s2, u32] using l3S1_exs s1.mem sb sb no blk blk NX cur s1
      (by simpa using hmem) (by omega) hc8 hbase hno (by simpa using hmem)
      hnextLen (by simpa [Nat.mul_comm] using hnextCell) (Nat.lt_trans hnextLt hn32)
      rfl hl0 hl16
  have hState2 : L3LoopState s2 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s2, s1] using l3LoopState_set_frame s1 sb po no vo ro n remaining cur guard relax
      20 (.int u32 (NX cur)) R X Y NX PV F hState1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨s1, s2, hex0, hex1, ?_, ?_, hprevLt, hcurLt, hnextLt, rfl, rfl, hState2, ?_⟩
  · simp [s1, Locals.upd]
  · simp [s2, s1, Locals.upd]
  · rfl

/-! ## The three `tess_pt` calls -/

/-- `dst := tobj_tess_pt(w, i)` where `i` is read from local `src`. -/
theorem pt_set_exs (m : Mem) (wb pb po : Nat) (wblk pblk : Block) (i src dst : Nat)
    (st : State) (hw : m wb = some wblk)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hpblk : m pb = some pblk) (hlen : po + 2 * i * 8 ≤ pblk.length)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (ls : st.locals src = some (.int ⟨32, false⟩ i)) (hi : i < 2147483648)
    (hwl : 8 ≤ wblk.length) :
    ExS Gen.prog st (.set dst (.call 47 [(.var 0), (.var src)])) .normal
      { st with locals := st.locals.upd dst (.ptr pb (po + 2 * i * 8)) } := by
  have hwst : st.mem wb = some wblk := by rw [hsm]; exact hw
  have hpblk' : st.mem pb = some pblk := by rw [hsm]; exact hpblk
  have hpt : EvE Gen.prog st (.call 47 [(.var 0), (.var src)]) (.ptr pb (po + 2 * i * 8)) :=
    EvE.call (EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var ls) EvArgs.nil)) rfl rfl
      (tobj_tess_pt_refines st.mem wb pb po i wblk pblk true hwst hc0 hpb hpo hi hpblk' hlen hwl)
  exact ExS.set hpt

theorem l3S2_exs (m : Mem) (wb pb po : Nat) (wblk pblk : Block) (p : Nat) (st : State)
    (hw : m wb = some wblk)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hpblk : m pb = some pblk) (hlen : po + 2 * p * 8 ≤ pblk.length)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l19 : st.locals 19 = some (.int ⟨32, false⟩ p)) (hp : p < 2147483648)
    (hwl : 8 ≤ wblk.length) :
    ExS Gen.prog st l3S2 .normal
      { st with locals := st.locals.upd 21 (.ptr pb (po + 2 * p * 8)) } :=
  pt_set_exs m wb pb po wblk pblk p 19 21 st hw hc0 hpb hpo hpblk hlen hsm l0 l19 hp hwl

theorem l3S3_exs (m : Mem) (wb pb po : Nat) (wblk pblk : Block) (cur : Nat) (st : State)
    (hw : m wb = some wblk)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hpblk : m pb = some pblk) (hlen : po + 2 * cur * 8 ≤ pblk.length)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l16 : st.locals 16 = some (.int ⟨32, false⟩ cur)) (hc : cur < 2147483648)
    (hwl : 8 ≤ wblk.length) :
    ExS Gen.prog st l3S3 .normal
      { st with locals := st.locals.upd 22 (.ptr pb (po + 2 * cur * 8)) } :=
  pt_set_exs m wb pb po wblk pblk cur 16 22 st hw hc0 hpb hpo hpblk hlen hsm l0 l16 hc hwl

theorem l3S4_exs (m : Mem) (wb pb po : Nat) (wblk pblk : Block) (q : Nat) (st : State)
    (hw : m wb = some wblk)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hpblk : m pb = some pblk) (hlen : po + 2 * q * 8 ≤ pblk.length)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (l20 : st.locals 20 = some (.int ⟨32, false⟩ q)) (hq : q < 2147483648)
    (hwl : 8 ≤ wblk.length) :
    ExS Gen.prog st l3S4 .normal
      { st with locals := st.locals.upd 23 (.ptr pb (po + 2 * q * 8)) } :=
  pt_set_exs m wb pb po wblk pblk q 20 23 st hw hc0 hpb hpo hpblk hlen hsm l0 l20 hq hwl

/-! ## Geometry: `raw = orient2d(pp,pc,pn)`, `o = wind*raw`, `eps_scaled` -/

/-- The relaxed epsilon multiplier selected by `relax`: `1`, `1e3`, `1e12`. -/
def l3EpsSel (relax : Nat) : Nat :=
  if decide (relax = 0) then 4607182418800017408
  else if decide (relax = 1) then 4652007308841189376 else 4786511204640096256

theorem l3S5_exs (m : Mem) (pb : Nat) (pblk : Block) (oa ob oc a0 a1 b0 b1 c0 c1 : Nat)
    (st : State) (hpblk : m pb = some pblk)
    (ha : oa + 16 ≤ pblk.length) (hb : ob + 16 ≤ pblk.length) (hc : oc + 16 ≤ pblk.length)
    (hA : (pblk.drop oa).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1)
    (hB : (pblk.drop ob).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1)
    (hC : (pblk.drop oc).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧
      c0 < 2 ^ 64 ∧ c1 < 2 ^ 64)
    (hsm : st.mem = m) (l21 : st.locals 21 = some (.ptr pb oa))
    (l22 : st.locals 22 = some (.ptr pb ob)) (l23 : st.locals 23 = some (.ptr pb oc)) :
    ExS Gen.prog st l3S5 .normal
      { st with locals := st.locals.upd 24 (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)) } := by
  have hpblk' : st.mem pb = some pblk := by rw [hsm]; exact hpblk
  have hcall : EvE Gen.prog st (.call 45 [(.var 21), (.var 22), (.var 23)])
      (.f64 (orient2dGen a0 a1 b0 b1 c0 c1)) :=
    EvE.call (EvArgs.cons (EvE.var l21) (EvArgs.cons (EvE.var l22)
      (EvArgs.cons (EvE.var l23) EvArgs.nil))) rfl rfl
      (orient_pts st.mem pb pblk oa ob oc a0 a1 b0 b1 c0 c1 true hpblk' ha hb hc hA hB hC hbits)
  exact ExS.set hcall

theorem l3S6_exs (st : State) (wd raw : Nat) (hexpr : Bool)
    (l8 : st.locals 8 = some (.f64 wd)) (l24 : st.locals 24 = some (.f64 raw)) :
    ExS Gen.prog st (.set 25 (.bin .mul (some ⟨64, false⟩) (.var 8) (.var 24))) .normal
      { st with locals := st.locals.upd 25 (.f64 (F64.mulBits wd raw)) } :=
  ExS.set (EvE.bin (EvE.var l8) (EvE.var l24) (evalBin_f64_mul wd raw))

/-- `26 := eps_a * (relax == 0 ? 1.0 : relax == 1 ? 1e3 : 1e12)`. -/
theorem l3S7_exs (st : State) (ed relax : Nat)
    (l6 : st.locals 6 = some (.f64 ed)) (l18 : st.locals 18 = some (.int ⟨32, true⟩ relax))
    (hr : relax < 2147483648) :
    ExS Gen.prog st l3S7 .normal
      { st with locals := st.locals.upd 26 (.f64 (F64.mulBits ed (l3EpsSel relax))) } := by
  have c0 : EvE Gen.prog st (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 0)))
      (boolVal (decide (relax = 0))) :=
    EvE.bin (EvE.var l18) (EvE.const _) (evalBin_eq_i32 relax 0 hr (by omega))
  have c1 : EvE Gen.prog st (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 1)))
      (boolVal (decide (relax = 1))) :=
    EvE.bin (EvE.var l18) (EvE.const _) (evalBin_eq_i32 relax 1 hr (by omega))
  have inner : EvE Gen.prog st
      (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 1)))
        (.const (.f64 4652007308841189376)) (.const (.f64 4786511204640096256)))
      (if decide (relax = 1) then .f64 4652007308841189376 else .f64 4786511204640096256) :=
    EvE.cond c1 (truthy_boolVal_cdx _) (by
      split
      · exact EvE.const _
      · exact EvE.const _)
  have outer : EvE Gen.prog st
      (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 0)))
        (.const (.f64 4607182418800017408))
        (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 1)))
          (.const (.f64 4652007308841189376)) (.const (.f64 4786511204640096256))))
      (if decide (relax = 0) then .f64 4607182418800017408
       else if decide (relax = 1) then .f64 4652007308841189376
       else .f64 4786511204640096256) :=
    EvE.cond c0 (truthy_boolVal_cdx _) (by
      split
      · exact EvE.const _
      · exact inner)
  have hmul : EvE Gen.prog st
      (.bin .mul (some ⟨64, false⟩) (.var 6)
        (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 0)))
          (.const (.f64 4607182418800017408))
          (.cond (.bin .eq (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 1)))
            (.const (.f64 4652007308841189376)) (.const (.f64 4786511204640096256)))))
      (.f64 (F64.mulBits ed (l3EpsSel relax))) := by
    apply EvE.bin (EvE.var l6) outer
    rw [l3EpsSel]
    by_cases h0 : decide (relax = 0) = true
    · rw [if_pos h0, if_pos h0, evalBin_f64_mul]
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : decide (relax = 1) = true
      · rw [if_pos h1, if_pos h1, evalBin_f64_mul]
      · rw [if_neg h1, if_neg h1, evalBin_f64_mul]
  exact ExS.set hmul

theorem l3S8_exs (st : State) :
    ExS Gen.prog st l3S8 .normal { st with locals := st.locals.upd 27 (.int ⟨32, true⟩ 0) } :=
  ExS.set (EvE.const _)

def l3PreS0To8 : Stmt :=
  .seq l3S0 (.seq l3S1 (.seq l3S2 (.seq l3S3 (.seq l3S4
    (.seq l3S5 (.seq l3S6 (.seq l3S7 l3S8)))))))

/-- Derive the predecessor/successor point addresses and the generated
    `orient2d` call from the shared point-cell invariant. This proves the
    first six statements of the loop3 prefix directly from `L3LoopState` and
    the work-object layout. -/
theorem l3Pre_points_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hLayout : ∀ blk, st.mem sb = some blk → L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (wd ed : Nat) (hRelaxBound : relax < 2147483648)
    (l8 : st.locals 8 = some (.f64 wd)) (l6 : st.locals 6 = some (.f64 ed))
    (l0 : st.locals 0 = some (.ptr sb 0)) :
    ∃ s9, ExS Gen.prog st l3PreS0To8 .normal s9 ∧
      s9.locals 24 = some (.f64 (orient2dGen
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) ∧
      s9.locals 25 = some (.f64 (F64.mulBits wd (orient2dGen
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))))) ∧
      s9.locals 26 = some (.f64 (F64.mulBits ed (l3EpsSel relax))) ∧
      s9.locals 27 = some (.int IntTy.i32 0) ∧
      L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      s9.locals 0 = some (.ptr sb 0) ∧ s9.locals 8 = some (.f64 wd) ∧
      s9.locals 19 = some (.int u32 (PV cur)) ∧
      s9.locals 20 = some (.int u32 (NX cur)) ∧
      s9.locals 21 = some (.ptr sb (po + 2 * PV cur * 8)) ∧
      s9.locals 22 = some (.ptr sb (po + 2 * cur * 8)) ∧
      s9.locals 23 = some (.ptr sb (po + 2 * NX cur * 8)) ∧
      (s9.mem = st.mem ∧
      (∃ s1 s2 s3 s4 s5 s6 s7 s8,
        ExS Gen.prog st l3S0 .normal s1 ∧
        ExS Gen.prog s1 l3S1 .normal s2 ∧
        ExS Gen.prog s2 l3S2 .normal s3 ∧
        ExS Gen.prog s3 l3S3 .normal s4 ∧
        ExS Gen.prog s4 l3S4 .normal s5 ∧
        ExS Gen.prog s5 l3S5 .normal s6 ∧
        ExS Gen.prog s6 l3S6 .normal s7 ∧
        ExS Gen.prog s7 l3S7 .normal s8 ∧
        ExS Gen.prog s8 l3S8 .normal s9)) ∧
      (s9.locals 2 = st.locals 2 ∧ s9.ro = st.ro ∧ s9.locals 6 = st.locals 6) := by
  obtain ⟨s1, s2, hex0, hex1, hl19, hl20, hpvLt, hcurLt, hnxtLt,
    hs1, hs2, hState2, hmemFrame⟩ :=
    l3Pre_ring_head_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayout hbase (by omega) hactive l0
  subst s1
  subst s2
  let s1 : State := { st with locals := st.locals.upd 19 (.int u32 (PV cur)) }
  let s2 : State := { s1 with locals := s1.locals.upd 20 (.int u32 (NX cur)) }
  let hState2Saved := hState2
  rcases hState2 with ⟨blk, hmem, hFull, hrem, hcur, hguard, hrelax⟩
  rcases hFull with ⟨⟨hPoints, _hRing⟩, _hBits⟩
  have hmemPre : st.mem sb = some blk := by rw [← hmemFrame]; exact hmem
  have hwork := hLayout blk hmemPre
  rcases hwork with ⟨hwl, hc0, _hc8, _hc16, _hc24, hptLen, _hnLen, _hvLen,
    _hreflexLen, hpo, _hno, _hvo, _hro⟩
  let s3 : State := { s2 with locals := s2.locals.upd 21 (.ptr sb (po + 2 * PV cur * 8)) }
  let s4 : State := { s3 with locals := s3.locals.upd 22 (.ptr sb (po + 2 * cur * 8)) }
  let s5 : State := { s4 with locals := s4.locals.upd 23 (.ptr sb (po + 2 * NX cur * 8)) }
  let s6 : State := { s5 with locals := s5.locals.upd 24 (.f64 (orient2dGen
    (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur)))) }
  have hState2' : L3LoopState s2 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    exact hState2Saved
  have hState3 : L3LoopState s3 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s3] using l3LoopState_set_frame s2 sb po no vo ro n remaining cur guard relax
      21 (.ptr sb (po + 2 * PV cur * 8)) R X Y NX PV F hState2' (by decide) (by decide)
      (by decide) (by decide)
  have hState4 : L3LoopState s4 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s4] using l3LoopState_set_frame s3 sb po no vo ro n remaining cur guard relax
      22 (.ptr sb (po + 2 * cur * 8)) R X Y NX PV F hState3 (by decide) (by decide)
      (by decide) (by decide)
  have hState5 : L3LoopState s5 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s5] using l3LoopState_set_frame s4 sb po no vo ro n remaining cur guard relax
      23 (.ptr sb (po + 2 * NX cur * 8)) R X Y NX PV F hState4 (by decide) (by decide)
      (by decide) (by decide)
  have hState6 : L3LoopState s6 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s6] using l3LoopState_set_frame s5 sb po no vo ro n remaining cur guard relax
      24 (.f64 (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) R X Y NX PV F hState5 (by decide) (by decide)
      (by decide) (by decide)
  have hlenP : po + 2 * PV cur * 8 ≤ blk.length := by omega
  have hlenC : po + 2 * cur * 8 ≤ blk.length := by omega
  have hlenN : po + 2 * NX cur * 8 ≤ blk.length := by omega
  have hrecP : po + 2 * PV cur * 8 + 16 ≤ blk.length := by omega
  have hrecC : po + 2 * cur * 8 + 16 ≤ blk.length := by omega
  have hrecN : po + 2 * NX cur * 8 + 16 ≤ blk.length := by omega
  have hA : List.take 16 (List.drop (po + 2 * PV cur * 8) blk) =
      encodeLE 8 (X (PV cur)) ++ encodeLE 8 (Y (PV cur)) := by
    have h := hPoints (PV cur) hpvLt
    have hi : po + 2 * PV cur * 8 = po + 16 * PV cur := by omega
    rw [hi]
    exact h
  have hB : List.take 16 (List.drop (po + 2 * cur * 8) blk) =
      encodeLE 8 (X cur) ++ encodeLE 8 (Y cur) := by
    have h := hPoints cur hcurLt
    have hi : po + 2 * cur * 8 = po + 16 * cur := by omega
    rw [hi]
    exact h
  have hC : List.take 16 (List.drop (po + 2 * NX cur * 8) blk) =
      encodeLE 8 (X (NX cur)) ++ encodeLE 8 (Y (NX cur)) := by
    have h := hPoints (NX cur) hnxtLt
    have hi : po + 2 * NX cur * 8 = po + 16 * NX cur := by omega
    rw [hi]
    exact h
  have hbits : X (PV cur) < 2 ^ 64 ∧ Y (PV cur) < 2 ^ 64 ∧
      X cur < 2 ^ 64 ∧ Y cur < 2 ^ 64 ∧
      X (NX cur) < 2 ^ 64 ∧ Y (NX cur) < 2 ^ 64 := by
    exact ⟨(hcoordBound _ hpvLt).1, (hcoordBound _ hpvLt).2,
      (hcoordBound _ hcurLt).1, (hcoordBound _ hcurLt).2,
      (hcoordBound _ hnxtLt).1, (hcoordBound _ hnxtLt).2⟩
  have hx0 : s2.locals 0 = some (.ptr sb 0) := by simpa [s2, s1, Locals.upd] using l0
  have hx19 : s2.locals 19 = some (.int u32 (PV cur)) := hl19
  have hx20 : s2.locals 20 = some (.int u32 (NX cur)) := hl20
  have hex2 : ExS Gen.prog s2 l3S2 .normal s3 := by
    simpa [s3, u32] using l3S2_exs s2.mem sb sb po blk blk (PV cur) s2
      (by simpa using hmem) hc0 hbase hpo (by simpa using hmem) hlenP rfl hx0 hx19
      (Nat.lt_trans hpvLt hnSigned) (by omega)
  have hx0_3 : s3.locals 0 = some (.ptr sb 0) := by simpa [s3, s2, s1, Locals.upd] using l0
  have hx16_3 : s3.locals 16 = some (.int u32 cur) := by
    simpa [s3, s2, s1, Locals.upd] using hcur
  have hex3 : ExS Gen.prog s3 l3S3 .normal s4 := by
    simpa [s4, u32] using l3S3_exs s3.mem sb sb po blk blk cur s3
      (by simpa [s3] using hmem) hc0 hbase hpo (by simpa [s3] using hmem) hlenC
      rfl hx0_3 hx16_3 (Nat.lt_trans hcurLt hnSigned) (by omega)
  have hx0_4 : s4.locals 0 = some (.ptr sb 0) := by
    simpa [s4, s3, s2, s1, Locals.upd] using l0
  have hx20_4 : s4.locals 20 = some (.int u32 (NX cur)) := by
    simpa [s4, s3, s2, s1, Locals.upd] using hl20
  have hex4 : ExS Gen.prog s4 l3S4 .normal s5 := by
    simpa [s5, u32] using l3S4_exs s4.mem sb sb po blk blk (NX cur) s4
      (by simpa [s4, s3] using hmem) hc0 hbase hpo (by simpa [s4, s3] using hmem)
      hlenN rfl hx0_4 hx20_4 (Nat.lt_trans hnxtLt hnSigned) (by omega)
  have hx21 : s5.locals 21 = some (.ptr sb (po + 2 * PV cur * 8)) := by
    simp [s5, s4, s3, Locals.upd]
  have hx22 : s5.locals 22 = some (.ptr sb (po + 2 * cur * 8)) := by
    simp [s5, s4, s3, Locals.upd, Nat.mul_comm]
  have hx23 : s5.locals 23 = some (.ptr sb (po + 2 * NX cur * 8)) := by
    simp [s5, s4, s3, Locals.upd]
  have hex5 : ExS Gen.prog s5 l3S5 .normal s6 := by
    simpa [s6] using l3S5_exs s5.mem sb blk
      (po + 2 * PV cur * 8) (po + 2 * cur * 8) (po + 2 * NX cur * 8)
      (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur)) s5
      (by simpa [s5, s4, s3] using hmem) hrecP hrecC hrecN hA hB hC hbits rfl
      hx21 hx22 hx23
  have hprefix : ExS Gen.prog st
      (.seq l3S0 (.seq l3S1 (.seq l3S2 (.seq l3S3 (.seq l3S4 l3S5))))) .normal s6 := by
    exact ExS.seq hex0 (ExS.seq hex1 (ExS.seq hex2 (ExS.seq hex3
      (ExS.seq hex4 hex5))))
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let s7 : State := { s6 with locals := s6.locals.upd 25 (.f64 (F64.mulBits wd raw)) }
  let s8 : State := { s7 with locals := s7.locals.upd 26 (.f64 (F64.mulBits ed (l3EpsSel relax))) }
  let s9 : State := { s8 with locals := s8.locals.upd 27 (.int IntTy.i32 0) }
  have hl8' : s6.locals 8 = some (.f64 wd) := by
    simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using l8
  have hl6' : s6.locals 6 = some (.f64 ed) := by
    simpa [s6, s5, s4, s3, s2, s1, Locals.upd] using l6
  have hl24 : s6.locals 24 = some (.f64 raw) := by simp [raw, s6, Locals.upd]
  have hex6 : ExS Gen.prog s6 l3S6 .normal s7 := by
    simpa [s7, raw, l3S6] using l3S6_exs s6 wd raw true hl8' hl24
  have hState7 : L3LoopState s7 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s7] using l3LoopState_set_frame s6 sb po no vo ro n remaining cur guard relax
      25 (.f64 (F64.mulBits wd raw)) R X Y NX PV F hState6 (by decide) (by decide)
      (by decide) (by decide)
  have hl6'' : s7.locals 6 = some (.f64 ed) := by simpa [s7, Locals.upd] using hl6'
  have hl18'' : s7.locals 18 = some (.int IntTy.i32 relax) := by
    simpa [s7, s6, s5, s4, s3, s2, s1, Locals.upd] using hrelax
  have hex7 : ExS Gen.prog s7 l3S7 .normal s8 := by
    simpa [s8] using l3S7_exs s7 ed relax hl6'' hl18'' hRelaxBound
  have hState8 : L3LoopState s8 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s8] using l3LoopState_set_frame s7 sb po no vo ro n remaining cur guard relax
      26 (.f64 (F64.mulBits ed (l3EpsSel relax))) R X Y NX PV F hState7
      (by decide) (by decide) (by decide) (by decide)
  have hex8 : ExS Gen.prog s8 l3S8 .normal s9 := by
    simpa [s9, IntTy.i32] using l3S8_exs s8
  have hState9 : L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    simpa [s9] using l3LoopState_set_frame s8 sb po no vo ro n remaining cur guard relax
      27 (.int IntTy.i32 0) R X Y NX PV F hState8 (by decide) (by decide)
      (by decide) (by decide)
  have hprefix' : ExS Gen.prog st l3PreS0To8 .normal s9 := by
    rw [l3PreS0To8]
    exact ExS.seq hex0 (ExS.seq hex1 (ExS.seq hex2 (ExS.seq hex3
      (ExS.seq hex4 (ExS.seq hex5 (ExS.seq hex6 (ExS.seq hex7 hex8)))))))
  have hStages : ∃ s1 s2 s3 s4 s5 s6 s7 s8,
      ExS Gen.prog st l3S0 .normal s1 ∧
      ExS Gen.prog s1 l3S1 .normal s2 ∧
      ExS Gen.prog s2 l3S2 .normal s3 ∧
      ExS Gen.prog s3 l3S3 .normal s4 ∧
      ExS Gen.prog s4 l3S4 .normal s5 ∧
      ExS Gen.prog s5 l3S5 .normal s6 ∧
      ExS Gen.prog s6 l3S6 .normal s7 ∧
      ExS Gen.prog s7 l3S7 .normal s8 ∧
      ExS Gen.prog s8 l3S8 .normal s9 :=
    ⟨s1, s2, s3, s4, s5, s6, s7, s8, hex0, hex1, hex2, hex3, hex4,
      hex5, hex6, hex7, hex8⟩
  refine ⟨s9, hprefix', ?_, ?_, ?_, ?_, hState9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, hStages⟩, ?_⟩
  · simpa [s9, s8, s7, Locals.upd] using hl24
  · simp [s9, s8, s7, raw, Locals.upd]
  · simp [s9, s8, s7, Locals.upd]
  · simp [s9, Locals.upd]
  · simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using l0
  · simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd] using l8
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd, Nat.mul_comm]
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
  · constructor
    · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]
    · constructor
      · rfl
      · simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Locals.upd]

/-- Compose the nine fixed statements at the start of each loop3 iteration
    with an execution of the remaining continuation. -/
theorem l3PreTo_exs (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 sf : State) (k : Stmt)
    (o : Outcome)
    (h0 : ExS Gen.prog s0 l3S0 .normal s1)
    (h1 : ExS Gen.prog s1 l3S1 .normal s2)
    (h2 : ExS Gen.prog s2 l3S2 .normal s3)
    (h3 : ExS Gen.prog s3 l3S3 .normal s4)
    (h4 : ExS Gen.prog s4 l3S4 .normal s5)
    (h5 : ExS Gen.prog s5 l3S5 .normal s6)
    (h6 : ExS Gen.prog s6 l3S6 .normal s7)
    (h7 : ExS Gen.prog s7 l3S7 .normal s8)
    (h8 : ExS Gen.prog s8 l3S8 .normal s9)
    (hk : ExS Gen.prog s9 k o sf) :
    ExS Gen.prog s0 (l3PreTo k) o sf := by
  rw [l3PreTo]
  exact ExS.seq h0 (ExS.seq h1 (ExS.seq h2 (ExS.seq h3 (ExS.seq h4
    (ExS.seq h5 (ExS.seq h6 (ExS.seq h7 (ExS.seq h8 hk))))))))

/-- The nine generated prefix assignments preserve `L3LoopState`: they fill
    scratch locals 19–27 and leave the ring, count, reflex bitmap, and loop
    locals 15–18 unchanged. The execution premises can be supplied by the
    corresponding load and geometry lemmas. -/
theorem l3PreTo_loopstate_exs
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (v19 v20 : Nat) (v21 v22 v23 : Val) (raw orient eps : Nat)
    (hState : L3LoopState s0 sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (h0 : ExS Gen.prog s0 l3S0 .normal s1)
    (h1 : ExS Gen.prog s1 l3S1 .normal s2)
    (h2 : ExS Gen.prog s2 l3S2 .normal s3)
    (h3 : ExS Gen.prog s3 l3S3 .normal s4)
    (h4 : ExS Gen.prog s4 l3S4 .normal s5)
    (h5 : ExS Gen.prog s5 l3S5 .normal s6)
    (h6 : ExS Gen.prog s6 l3S6 .normal s7)
    (h7 : ExS Gen.prog s7 l3S7 .normal s8)
    (h8 : ExS Gen.prog s8 l3S8 .normal s9)
    (hs1 : s1 = { s0 with locals := s0.locals.upd 19 (.int u32 v19) })
    (hs2 : s2 = { s1 with locals := s1.locals.upd 20 (.int u32 v20) })
    (hs3 : s3 = { s2 with locals := s2.locals.upd 21 v21 })
    (hs4 : s4 = { s3 with locals := s3.locals.upd 22 v22 })
    (hs5 : s5 = { s4 with locals := s4.locals.upd 23 v23 })
    (hs6 : s6 = { s5 with locals := s5.locals.upd 24 (.f64 raw) })
    (hs7 : s7 = { s6 with locals := s6.locals.upd 25 (.f64 orient) })
    (hs8 : s8 = { s7 with locals := s7.locals.upd 26 (.f64 eps) })
    (hs9 : s9 = { s8 with locals := s8.locals.upd 27 (.int IntTy.i32 0) }) :
    ExS Gen.prog s0 (l3PreTo .skip) .normal s9 ∧
      L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
  have hState1 : L3LoopState s1 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs1]
    exact l3LoopState_set_frame s0 sb po no vo ro n remaining cur guard relax 19 (.int u32 v19)
      R X Y NX PV F hState (by decide) (by decide) (by decide) (by decide)
  have hState2 : L3LoopState s2 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs2]
    exact l3LoopState_set_frame s1 sb po no vo ro n remaining cur guard relax 20 (.int u32 v20)
      R X Y NX PV F hState1 (by decide) (by decide) (by decide) (by decide)
  have hState3 : L3LoopState s3 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs3]
    exact l3LoopState_set_frame s2 sb po no vo ro n remaining cur guard relax 21 v21
      R X Y NX PV F hState2 (by decide) (by decide) (by decide) (by decide)
  have hState4 : L3LoopState s4 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs4]
    exact l3LoopState_set_frame s3 sb po no vo ro n remaining cur guard relax 22 v22
      R X Y NX PV F hState3 (by decide) (by decide) (by decide) (by decide)
  have hState5 : L3LoopState s5 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs5]
    exact l3LoopState_set_frame s4 sb po no vo ro n remaining cur guard relax 23 v23
      R X Y NX PV F hState4 (by decide) (by decide) (by decide) (by decide)
  have hState6 : L3LoopState s6 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs6]
    exact l3LoopState_set_frame s5 sb po no vo ro n remaining cur guard relax 24 (.f64 raw)
      R X Y NX PV F hState5 (by decide) (by decide) (by decide) (by decide)
  have hState7 : L3LoopState s7 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs7]
    exact l3LoopState_set_frame s6 sb po no vo ro n remaining cur guard relax 25 (.f64 orient)
      R X Y NX PV F hState6 (by decide) (by decide) (by decide) (by decide)
  have hState8 : L3LoopState s8 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs8]
    exact l3LoopState_set_frame s7 sb po no vo ro n remaining cur guard relax 26 (.f64 eps)
      R X Y NX PV F hState7 (by decide) (by decide) (by decide) (by decide)
  have hState9 : L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F := by
    rw [hs9]
    exact l3LoopState_set_frame s8 sb po no vo ro n remaining cur guard relax 27 (.int IntTy.i32 0)
      R X Y NX PV F hState8 (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, hState9⟩
  simpa [l3PreTo] using
    l3PreTo_exs s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s9 .skip .normal
      h0 h1 h2 h3 h4 h5 h6 h7 h8 ExS.skip

/-- If the clip branch returns `continue`, the generated tail is skipped and
    the whole loop3 body returns `continue` as well. -/
theorem l3Body_clip_continue_exs (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 sf : State)
    (h0 : ExS Gen.prog s0 l3S0 .normal s1)
    (h1 : ExS Gen.prog s1 l3S1 .normal s2)
    (h2 : ExS Gen.prog s2 l3S2 .normal s3)
    (h3 : ExS Gen.prog s3 l3S3 .normal s4)
    (h4 : ExS Gen.prog s4 l3S4 .normal s5)
    (h5 : ExS Gen.prog s5 l3S5 .normal s6)
    (h6 : ExS Gen.prog s6 l3S6 .normal s7)
    (h7 : ExS Gen.prog s7 l3S7 .normal s8)
    (h8 : ExS Gen.prog s8 l3S8 .normal s9)
    (hDecision : ExS Gen.prog s9 l3Decision .normal s10)
    (hClip : ExS Gen.prog s10 l3ClipIte .cont sf) :
    ExS Gen.prog s0 l3Body .cont sf := by
  have hClipTail : ExS Gen.prog s10 (.seq l3ClipIte l3Tail) .cont sf :=
    ExS.seq_cont hClip
  have hSuffix : ExS Gen.prog s9 (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont sf :=
    ExS.seq hDecision hClipTail
  have hBody := l3PreTo_exs s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
    (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont h0 h1 h2 h3 h4 h5 h6 h7 h8 hSuffix
  simpa [l3Body] using hBody

/-- Compose the non-clipping decision result, a normal clip-ite result, and
    the generated tail into one normal/continue loop3-body execution. -/
theorem l3Body_tail_exs (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 sf : State)
    (o : Outcome)
    (h0 : ExS Gen.prog s0 l3S0 .normal s1)
    (h1 : ExS Gen.prog s1 l3S1 .normal s2)
    (h2 : ExS Gen.prog s2 l3S2 .normal s3)
    (h3 : ExS Gen.prog s3 l3S3 .normal s4)
    (h4 : ExS Gen.prog s4 l3S4 .normal s5)
    (h5 : ExS Gen.prog s5 l3S5 .normal s6)
    (h6 : ExS Gen.prog s6 l3S6 .normal s7)
    (h7 : ExS Gen.prog s7 l3S7 .normal s8)
    (h8 : ExS Gen.prog s8 l3S8 .normal s9)
    (hDecision : ExS Gen.prog s9 l3Decision .normal s10)
    (hClip : ExS Gen.prog s10 l3ClipIte .normal s11)
    (hTail : ExS Gen.prog s11 l3Tail o sf)
    (ho : o = .normal ∨ o = .cont) :
    ExS Gen.prog s0 l3Body o sf := by
  have hClipTail : ExS Gen.prog s10 (.seq l3ClipIte l3Tail) o sf :=
    ExS.seq hClip hTail
  have hSuffix : ExS Gen.prog s9 (.seq l3Decision (.seq l3ClipIte l3Tail)) o sf :=
    ExS.seq hDecision hClipTail
  have hBody := l3PreTo_exs s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
    (.seq l3Decision (.seq l3ClipIte l3Tail)) o h0 h1 h2 h3 h4 h5 h6 h7 h8 hSuffix
  simpa [l3Body] using hBody

/-! ## The clip decision (`l3S9`) -/

def l3Le : Expr := (.bin .le none (.call 41 [(.var 24)]) (.var 26))
def l3Gt : Expr := (.bin .gt none (.var 25) (.var 26))

def l3DegBody : Stmt :=
  (.seq (.set 27 (.const (.int ⟨32, true⟩ 1)))
    (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))

def l3ConvBody : Stmt :=
  (.seq (.set 28 (.const (.int ⟨32, true⟩ 0)))
    (.seq (.set 29 (.load (.int ⟨32, false⟩)
        (.index (.load .ptr (.field (.var 0) 8)) (.var 20) 4)))
      (.seq Gen.tobj_tess_run2d_loop2
        (.ite (.un .lnot ⟨32, true⟩ (.var 28)) (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip))))

theorem l3Decision_eq : l3Decision = .ite l3Le l3DegBody (.ite l3Gt l3ConvBody .skip) := rfl

/-- The degenerate branch: `clip := 1`, `status := 1`. -/
theorem l3S9_deg_exs (st : State) (hle : EvE Gen.prog st l3Le (boolVal true)) :
    ∃ sf, ExS Gen.prog st l3Decision .normal sf ∧
      sf.locals 27 = some (.int ⟨32, true⟩ 1) ∧
      sf.locals 14 = some (.int ⟨32, false⟩ 1) ∧ st.mem = sf.mem ∧ st.ro = sf.ro ∧
      sf.locals 15 = st.locals 15 ∧ sf.locals 16 = st.locals 16 ∧
      sf.locals 17 = st.locals 17 ∧ sf.locals 18 = st.locals 18 ∧
      (∀ i, i ≠ 14 → i ≠ 27 → sf.locals i = st.locals i) := by
  rw [l3Decision_eq]
  let st1 : State := { st with locals := st.locals.upd 27 (.int ⟨32, true⟩ 1) }
  have h1 : ExS Gen.prog st (.set 27 (.const (.int ⟨32, true⟩ 1))) .normal st1 :=
    ExS.set (EvE.const _)
  have hcast : EvE Gen.prog st1 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))
      (.int ⟨32, false⟩ 1) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 1 (by omega))
  have h2 : ExS Gen.prog st1 (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))) .normal
      { st1 with locals := st1.locals.upd 14 (.int ⟨32, false⟩ 1) } :=
    ExS.set hcast
  refine ⟨_, ExS.ite (p := Gen.prog) hle (bc := true) (truthy_boolVal true) (ExS.seq h1 h2),
    ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st1, Locals.upd]
  · simp [st1, Locals.upd]
  · simp [st1, Locals.upd]
  · simp [st1, Locals.upd]
  · simp [st1, Locals.upd]
  · simp [st1, Locals.upd]
  · intro i hi14 hi27
    simp [st1, Locals.upd, hi14, hi27]

/-- Both comparisons false: the decision changes nothing. -/
theorem l3S9_skip_exs (st : State)
    (hle : EvE Gen.prog st l3Le (boolVal false))
    (hgt : EvE Gen.prog st l3Gt (boolVal false)) :
    ExS Gen.prog st l3Decision .normal st := by
  rw [l3Decision_eq]
  refine ExS.ite (p := Gen.prog) hle (bc := false) (truthy_boolVal false) ?_
  rw [if_neg (by decide)]
  exact ExS.ite (p := Gen.prog) hgt (bc := false) (truthy_boolVal false) ExS.skip

/-- The degenerate decision branch changes loop locals only, so it preserves
    the shared point, ring/count, and reflex state. -/
theorem l3S9_deg_fullstate_exs (st : State)
    (po no vo ro n remaining cur : Nat) (R : List Nat) (blk : Block)
    (X Y S P : Nat → Nat) (F : Nat → Bool)
    (hState : L3FullState blk po no vo ro n remaining cur R X Y S P F)
    (hle : EvE Gen.prog st l3Le (boolVal true)) :
    ∃ sf, ExS Gen.prog st l3Decision .normal sf ∧
      sf.locals 27 = some (.int IntTy.i32 1) ∧
      sf.locals 14 = some (.int u32 1) ∧ sf.mem = st.mem ∧ sf.ro = st.ro ∧
      L3FullState blk po no vo ro n remaining cur R X Y S P F := by
  obtain ⟨sf, hrun, h27, h14, hmem, hro, _h15, _h16, _h17, _h18, _hFrames⟩ :=
    l3S9_deg_exs st hle
  exact ⟨sf, hrun, h27, h14, hmem.symm, hro.symm, hState⟩

/-- When both geometric guards are false, the generated decision is a skip
    and the entire shared loop3 state is unchanged. -/
theorem l3S9_skip_fullstate_exs (st : State)
    (po no vo ro n remaining cur : Nat) (R : List Nat) (blk : Block)
    (X Y S P : Nat → Nat) (F : Nat → Bool)
    (hState : L3FullState blk po no vo ro n remaining cur R X Y S P F)
    (hle : EvE Gen.prog st l3Le (boolVal false))
    (hgt : EvE Gen.prog st l3Gt (boolVal false)) :
    ExS Gen.prog st l3Decision .normal st ∧
      L3FullState blk po no vo ro n remaining cur R X Y S P F :=
  ⟨l3S9_skip_exs st hle hgt, hState⟩

/-- The degenerate decision branch preserves the full runtime loop invariant;
    only its status and clip-selection locals are changed. -/
theorem l3S9_deg_loopstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (PX PY NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R PX PY NX PV F)
    (hle : EvE Gen.prog st l3Le (boolVal true)) :
    ∃ sf, ExS Gen.prog st l3Decision .normal sf ∧
      sf.locals 27 = some (.int IntTy.i32 1) ∧
      sf.locals 14 = some (.int u32 1) ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧ sf.locals 2 = st.locals 2 ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R PX PY NX PV F ∧
      (∀ i, i ≠ 14 → i ≠ 27 → sf.locals i = st.locals i) := by
  rcases hState with ⟨shared, hshared, hFull, hrem, hcur, hguard, hrelax⟩
  obtain ⟨sf, hrun, h27, h14, hmem, hro, h15, h16, h17, h18, hFrames⟩ := l3S9_deg_exs st hle
  have hrem' : sf.locals 15 = some (.int u32 remaining) := h15.trans hrem
  have hcur' : sf.locals 16 = some (.int u32 cur) := h16.trans hcur
  have hguard' : sf.locals 17 = some (.int u32 guard) := h17.trans hguard
  have hrelax' : sf.locals 18 = some (.int IntTy.i32 relax) := h18.trans hrelax
  refine ⟨sf, hrun, h27, h14, hmem.symm, hro.symm,
    hFrames 2 (by decide) (by decide), ?_, hFrames⟩
  exact ⟨shared, (congrArg (fun m => m sb) hmem.symm).trans hshared,
    hFull, hrem', hcur', hguard', hrelax'⟩

/-- When both geometric tests are false, the decision statement is a skip and
    the runtime invariant is unchanged. -/
theorem l3S9_skip_loopstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (PX PY NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R PX PY NX PV F)
    (hle : EvE Gen.prog st l3Le (boolVal false))
    (hgt : EvE Gen.prog st l3Gt (boolVal false)) :
    ExS Gen.prog st l3Decision .normal st ∧
      L3LoopState st sb po no vo ro n remaining cur guard relax R PX PY NX PV F :=
  ⟨l3S9_skip_exs st hle hgt, hState⟩

/-- The convex branch runs the predecessor search; the resulting clip flag is
    supplied by the caller. -/
theorem l3S9_conv_exs (st : State) (sf : State)
    (hle : EvE Gen.prog st l3Le (boolVal false))
    (hgt : EvE Gen.prog st l3Gt (boolVal true))
    (hconv : ExS Gen.prog st l3ConvBody .normal sf) :
    ExS Gen.prog st l3Decision .normal sf := by
  rw [l3Decision_eq]
  refine ExS.ite (p := Gen.prog) hle (bc := false) (truthy_boolVal false) ?_
  rw [if_neg (by decide)]
  exact ExS.ite (p := Gen.prog) hgt (bc := true) (truthy_boolVal true) hconv

/-! ## Decision predicate evaluation -/

def l3Deg (raw eps : Nat) : Bool :=
  !(f64IsNaN (dabsBits raw) || f64IsNaN eps) && decide (f64Key (dabsBits raw) ≤ f64Key eps)

def l3Conv (o eps : Nat) : Bool :=
  !f64IsNaN o && !f64IsNaN eps && decide (f64Key o > f64Key eps)

theorem l3Le_eval (st : State) (raw eps : Nat)
    (l24 : st.locals 24 = some (.f64 raw)) (l26 : st.locals 26 = some (.f64 eps)) :
    EvE Gen.prog st l3Le (boolVal (l3Deg raw eps)) := by
  have hd : EvE Gen.prog st (.call 41 [(.var 24)]) (.f64 (dabsBits raw)) :=
    EvE.call (EvArgs.cons (EvE.var l24) EvArgs.nil) rfl rfl (tobj_dabs_refines st.mem raw true)
  have hbin := EvE.bin hd (EvE.var l26) (evalBin_f64_le_none (dabsBits raw) eps)
  exact hbin

theorem l3Gt_eval (st : State) (o eps : Nat)
    (l25 : st.locals 25 = some (.f64 o)) (l26 : st.locals 26 = some (.f64 eps)) :
    EvE Gen.prog st l3Gt (boolVal (l3Conv o eps)) :=
  EvE.bin (EvE.var l25) (EvE.var l26) (evalBin_f64_gt_none o eps)

/-- The complete generated loop3 prefix supplies both exact decision-guard
    evaluations. The booleans are the pure IEEE-key predicates used by the
    degenerate and convex branch refinements. -/
theorem l3Pre_points_guard_eval (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hLayout : ∀ blk, st.mem sb = some blk → L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (wd ed : Nat) (hRelaxBound : relax < 2147483648)
    (l8 : st.locals 8 = some (.f64 wd)) (l6 : st.locals 6 = some (.f64 ed))
    (l0 : st.locals 0 = some (.ptr sb 0)) :
    ∃ sf, ExS Gen.prog st l3PreS0To8 .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      EvE Gen.prog sf l3Le (boolVal (l3Deg
        (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
          (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)))) ∧
      EvE Gen.prog sf l3Gt (boolVal (l3Conv
        (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
          (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)))) := by
  obtain ⟨sf, hex, h24, h25, h26, _h27, hState', _h0, _h8, _h19, _h20,
    _h21, _h22, _h23, _hmem, _hlocal2⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayout hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  refine ⟨sf, hex, hState', ?_, ?_⟩
  · exact l3Le_eval sf
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur)))
      (F64.mulBits ed (l3EpsSel relax)) h24 h26
  · exact l3Gt_eval sf
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))))
      (F64.mulBits ed (l3EpsSel relax)) h25 h26

/-! ## The convex branch body -/

/-- The state after `28 := 0; 29 := nxt[next]`. -/
def l3ConvPre (st : State) (next : Nat) (NX : Nat → Nat) : State :=
  { st with locals := (st.locals.upd 28 (.int ⟨32, true⟩ 0)).upd 29 (.int ⟨32, false⟩ (NX next)) }

/-- Instantiate the generated predecessor search from the loop invariant.
    `RingInv` supplies the finite first-hit path from `nxt[cur]` to `prv[cur]`;
    the shared point, bitmap, and successor cells instantiate each generated
    per-vertex test and step. -/
theorem l3Conv_search_from_loopstate (s : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState s sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : s.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ep : Nat) (hwd : wd < 2 ^ 64) (hep : ep < 2 ^ 64)
    (l0 : s.locals 0 = some (.ptr sb 0))
    (l8 : s.locals 8 = some (.f64 wd))
    (l19 : s.locals 19 = some (.int u32 (PV cur)))
    (l21 : s.locals 21 = some (.ptr sb (po + 2 * PV cur * 8)))
    (l22 : s.locals 22 = some (.ptr sb (po + 2 * cur * 8)))
    (l23 : s.locals 23 = some (.ptr sb (po + 2 * NX cur * 8)))
    (l26 : s.locals 26 = some (.f64 ep)) :
    PredSearchResult (l3ConvPre s (NX cur) NX) R NX (NX (NX cur)) (PV cur)
      (predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))) := by
  rcases hState with ⟨blkState, hblkState, hFull, _hRem, _hCur, _hGuard, _hRelax⟩
  have hBlockEq : blkState = blk := Option.some.inj (hblkState.symm.trans hblk)
  subst blkState
  rcases hFull with ⟨⟨hPoints, ⟨hCells, hCount⟩⟩, hBits⟩
  rcases hCount with ⟨hRing, hRemainingEq, _hRemainingBound⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hRingLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hNextMem : NX cur ∈ R := RingInv.succ_mem ring hRingLen cur hCurMem
  have hStartMem : NX (NX cur) ∈ R := RingInv.succ_mem ring hRingLen (NX cur) hNextMem
  have hEndMem : PV cur ∈ R := hPmem cur hCurMem
  have hCurLt : cur < n := hBound cur hCurMem
  have hPrevLt : PV cur < n := hBound (PV cur) hEndMem
  have hNextLt : NX cur < n := hBound (NX cur) hNextMem
  have hStartLt : NX (NX cur) < n := hBound (NX (NX cur)) hStartMem
  let xv : Nat → Nat := fun v => bt blk (ro + v / 2 ^ 3)
  let oa := po + 2 * PV cur * 8
  let ob := po + 2 * cur * 8
  let oc := po + 2 * NX cur * 8
  let sc := l3ConvPre s (NX cur) NX
  have hfx : PredFixed s.mem (some (.ptr sb 0)) (some (.f64 wd))
      (some (.int u32 (PV cur))) (some (.ptr sb oa)) (some (.ptr sb ob))
      (some (.ptr sb oc)) (some (.f64 ep)) sc := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sc, l3ConvPre, oa, Locals.upd] using l0
    · simpa [sc, l3ConvPre, Locals.upd] using l8
    · simpa [sc, l3ConvPre, Locals.upd] using l19
    · simpa [sc, l3ConvPre, oa, ob, oc, Locals.upd] using l21
    · simpa [sc, l3ConvPre, oa, ob, oc, Locals.upd] using l22
    · simpa [sc, l3ConvPre, oa, ob, oc, Locals.upd] using l23
    · simpa [sc, l3ConvPre, Locals.upd] using l26
  have hCurStart : sc.locals 29 = some (.int ⟨32, false⟩ (NX (NX cur))) := by
    simp [sc, l3ConvPre, Locals.upd]
  have h28 : sc.locals 28 = some (.int ⟨32, true⟩ 0) := by
    simp [sc, l3ConvPre, Locals.upd]
  have hbyte : ∀ v < n,
      (blk.drop (ro + v / 2 ^ 3)).take 1 = encodeLE 1 (xv v) := by
    intro v hv
    have hlen : ((blk.drop (ro + v / 2 ^ 3)).take 1).length = 1 := by
      simp only [List.length_take]
      have hdrop : 1 ≤ (blk.drop (ro + v / 2 ^ 3)).length := by
        simp only [List.length_drop]
        have hoff := hLayout.reflexExtent
        omega
      omega
    simpa [xv, bt] using (enc1_dec1 ((blk.drop (ro + v / 2 ^ 3)).take 1) hlen).symm
  have hxv : ∀ v < n, xv v < 256 := by
    intro v _
    exact l3_bt_lt_256 blk (ro + v / 2 ^ 3)
  have hP : ∀ v < n,
      (blk.drop (po + 2 * v * 8)).take 16 = encodeLE 8 (X v) ++ encodeLE 8 (Y v) ∧
      po + 2 * v * 8 + 16 ≤ blk.length ∧ X v < 2 ^ 64 ∧ Y v < 2 ^ 64 := by
    have hpointsLen := hLayout.pointsExtent
    intro v hv
    have hp := hPoints v hv
    have hidx : po + 2 * v * 8 = po + 16 * v := by omega
    constructor
    · rw [hidx]; exact hp
    · refine ⟨?_, (hcoordBound v hv).1, (hcoordBound v hv).2⟩
      rw [hidx]
      omega
  have hA : (blk.drop oa).take 16 =
      encodeLE 8 (X (PV cur)) ++ encodeLE 8 (Y (PV cur)) := (hP _ hPrevLt).1
  have hB : (blk.drop ob).take 16 =
      encodeLE 8 (X cur) ++ encodeLE 8 (Y cur) := (hP _ hCurLt).1
  have hC : (blk.drop oc).take 16 =
      encodeLE 8 (X (NX cur)) ++ encodeLE 8 (Y (NX cur)) := (hP _ hNextLt).1
  have hbits : X (PV cur) < 2 ^ 64 ∧ Y (PV cur) < 2 ^ 64 ∧
      X cur < 2 ^ 64 ∧ Y cur < 2 ^ 64 ∧
      X (NX cur) < 2 ^ 64 ∧ Y (NX cur) < 2 ^ 64 := by
    exact ⟨(hcoordBound _ hPrevLt).1, (hcoordBound _ hPrevLt).2,
      (hcoordBound _ hCurLt).1, (hcoordBound _ hCurLt).2,
      (hcoordBound _ hNextLt).1, (hcoordBound _ hNextLt).2⟩
  have hnn : ∀ v < n, (blk.drop (no + v * 4)).take 4 = encodeLE 4 (NX v) :=
    fun v hv => by simpa [Nat.mul_comm] using hCells.1 v hv
  have hRingLength : no + 4 * n ≤ blk.length := hLayout.nextExtent
  exact run2d_pred_loop_inst s.mem sb sb po sb no sb ro oa ob oc blk blk blk blk
    xv X Y NX PV n cur (NX (NX cur)) (PV cur) wd ep
    (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur)) R sc
    hnSigned ring hRingLen hStartMem hEndMem hblk hLayout.workLength
    hLayout.pointsPtr hLayout.nextPtr hLayout.reflexPtr hbase hLayout.pointsOffset hbase
    hLayout.nextOffset hbase hLayout.reflexOffset hblk hblk hblk hLayout.reflexExtent
    hbyte hxv hP hA (hP _ hPrevLt).2.1 hB (hP _ hCurLt).2.1
    hC (hP _ hNextLt).2.1 hbits hwd hep hnn hRingLength hNXBound hfx hCurStart h28

theorem l3Conv_pre_exs (st : State) (wb nb no : Nat) (wblk nblk : Block)
    (NX : Nat → Nat) (next : Nat) (k : Stmt) (sf : State)
    (hw : st.mem wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : st.mem nb = some nblk) (hnl : no + next * 4 + 4 ≤ nblk.length)
    (hcell : (nblk.drop (no + next * 4)).take 4 = encodeLE 4 (NX next))
    (hnx : NX next < 4294967296)
    (l0 : st.locals 0 = some (.ptr wb 0))
    (l20 : st.locals 20 = some (.int ⟨32, false⟩ next))
    (hk : ExS Gen.prog (l3ConvPre st next NX) k .normal sf) :
    ExS Gen.prog st
      (.seq (.set 28 (.const (.int ⟨32, true⟩ 0)))
        (.seq (.set 29 (.load (.int ⟨32, false⟩)
            (.index (.load .ptr (.field (.var 0) 8)) (.var 20) 4))) k))
      .normal sf := by
  have hset28 : ExS Gen.prog st (.set 28 (.const (.int ⟨32, true⟩ 0))) .normal
      { st with locals := st.locals.upd 28 (.int ⟨32, true⟩ 0) } :=
    ExS.set (EvE.const _)
  have l0' : ({ st with locals := st.locals.upd 28 (.int ⟨32, true⟩ 0) } : State).locals 0
      = some (.ptr wb 0) := by simp [Locals.upd, l0]
  have l20' : ({ st with locals := st.locals.upd 28 (.int ⟨32, true⟩ 0) } : State).locals 20
      = some (.int ⟨32, false⟩ next) := by simp [Locals.upd, l20]
  let st28 : State := { st with locals := st.locals.upd 28 (.int ⟨32, true⟩ 0) }
  have hload := l3_load_arr st28.mem wb nb no 8 wblk nblk NX next 20 st28
    hw (by omega) hc8 hnb hno hnblk hnl hcell hnx rfl l0' l20'
  have hset29 : ExS Gen.prog st28
      (.set 29 (.load (.int ⟨32, false⟩)
        (.index (.load .ptr (.field (.var 0) 8)) (.var 20) 4))) .normal
      (l3ConvPre st next NX) := by
    simpa [st28, l3ConvPre] using ExS.set hload
  exact ExS.seq hset28 (ExS.seq hset29 hk)

/-- The clip flag after the predecessor search: no blocking vertex ⇒ clip. -/
theorem l3ClipFlag_set (s : State) (h28 : s.locals 28 = some (boolVal false)) :
    ExS Gen.prog s
      (.ite (.un .lnot ⟨32, true⟩ (.var 28)) (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip)
      .normal { s with locals := s.locals.upd 27 (.int ⟨32, true⟩ 1) } :=
  ExS.ite (p := Gen.prog)
    (lnot_bool_eval s false (.var 28) (EvE.var (by simpa [boolVal] using h28)))
    (bc := true) (truthy_boolVal true) (ExS.set (EvE.const _))

/-- A blocking vertex ⇒ no clip. -/
theorem l3ClipFlag_skip (s : State) (h28 : s.locals 28 = some (boolVal true)) :
    ExS Gen.prog s
      (.ite (.un .lnot ⟨32, true⟩ (.var 28)) (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip)
      .normal s :=
  ExS.ite (p := Gen.prog)
    (lnot_bool_eval s true (.var 28) (EvE.var (by simpa [boolVal] using h28)))
    (bc := false) (truthy_boolVal false) ExS.skip

/-- The predecessor search followed by its no-blocker clip-flag update. -/
def l3ConvPredTail : Stmt :=
  .seq Gen.tobj_tess_run2d_loop2
    (.ite (.un .lnot ⟨32, true⟩ (.var 28))
      (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip)

theorem l3ConvBody_factor :
    l3ConvBody = .seq (.set 28 (.const (.int ⟨32, true⟩ 0)))
      (.seq (.set 29 (.load (.int u32)
        (.index (.load .ptr (.field (.var 0) 8)) (.var 20) 4))) l3ConvPredTail) := rfl

/-- Once loop2 returns its blocker flag, run the generated `!blocked` test.
    The flag is set exactly in the no-blocker case. -/
theorem l3ConvPredTail_exs (st sl : State) (blocked : Bool)
    (hloop : ExS Gen.prog st Gen.tobj_tess_run2d_loop2 .normal sl)
    (hmem : sl.mem = st.mem) (hro : sl.ro = st.ro)
    (h20 : sl.locals 20 = st.locals 20)
    (h2 : sl.locals 2 = st.locals 2)
    (h0 : sl.locals 0 = st.locals 0) (h6 : sl.locals 6 = st.locals 6)
    (h8 : sl.locals 8 = st.locals 8) (h19 : sl.locals 19 = st.locals 19)
    (h28 : sl.locals 28 = some (boolVal blocked)) :
    ∃ sf, ExS Gen.prog st l3ConvPredTail .normal sf ∧
      (sf.locals 27 = if blocked then sl.locals 27 else some (.int IntTy.i32 1)) ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 15 = sl.locals 15 ∧ sf.locals 16 = sl.locals 16 ∧
      sf.locals 17 = sl.locals 17 ∧ sf.locals 18 = sl.locals 18 ∧
      sf.locals 20 = st.locals 20 ∧ sf.locals 2 = st.locals 2 ∧
      sf.locals 0 = st.locals 0 ∧ sf.locals 6 = st.locals 6 ∧
      sf.locals 8 = st.locals 8 ∧ sf.locals 19 = st.locals 19 := by
  by_cases hb : blocked
  · have h28' : sl.locals 28 = some (boolVal true) := by simpa [hb] using h28
    have hskip : ExS Gen.prog sl
        (.ite (.un .lnot ⟨32, true⟩ (.var 28))
          (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip) .normal sl :=
      l3ClipFlag_skip sl h28'
    exact ⟨sl, ExS.seq hloop hskip, by simp [hb], hmem, hro,
      rfl, rfl, rfl, rfl, h20, h2, h0, h6, h8, h19⟩
  · have h28' : sl.locals 28 = some (boolVal false) := by simpa [hb] using h28
    have hset : ExS Gen.prog sl
        (.ite (.un .lnot ⟨32, true⟩ (.var 28))
          (.set 27 (.const (.int ⟨32, true⟩ 1))) .skip) .normal
        { sl with locals := sl.locals.upd 27 (.int IntTy.i32 1) } :=
      l3ClipFlag_set sl h28'
    refine ⟨{ sl with locals := sl.locals.upd 27 (.int IntTy.i32 1) },
      ExS.seq hloop hset, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hb, Locals.upd]
    · exact hmem
    · exact hro
    · simp [Locals.upd]
    · simp [Locals.upd]
    · simp [Locals.upd]
    · simp [Locals.upd]
    · exact ⟨by simpa [Locals.upd] using h20, by simpa [Locals.upd] using h2,
        by simpa [Locals.upd] using h0, by simpa [Locals.upd] using h6,
        by simpa [Locals.upd] using h8, by simpa [Locals.upd] using h19⟩

/-- Execute the complete convex branch after a supplied predecessor-search
    execution. The generated `28 := 0; 29 := nxt[next]` prefix is evaluated
    from the shared ring snapshot, then loop2's blocker result controls the
    clip flag exactly as in C. -/
theorem l3ConvBody_from_pred_exs (st : State)
    (wb nb no : Nat) (wblk nblk : Block) (NX : Nat → Nat) (next : Nat)
    (hw : st.mem wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : st.mem nb = some nblk) (hnl : no + next * 4 + 4 ≤ nblk.length)
    (hcell : (nblk.drop (no + next * 4)).take 4 = encodeLE 4 (NX next))
    (hnx : NX next < 4294967296)
    (l0 : st.locals 0 = some (.ptr wb 0))
    (l20 : st.locals 20 = some (.int u32 next))
    (sl : State) (blocked : Bool)
    (hloop : ExS Gen.prog (l3ConvPre st next NX)
      Gen.tobj_tess_run2d_loop2 .normal sl ∧
      sl.locals 27 = (l3ConvPre st next NX).locals 27 ∧
      sl.mem = (l3ConvPre st next NX).mem ∧
      sl.ro = (l3ConvPre st next NX).ro ∧
      sl.locals 15 = (l3ConvPre st next NX).locals 15 ∧
      sl.locals 16 = (l3ConvPre st next NX).locals 16 ∧
      sl.locals 17 = (l3ConvPre st next NX).locals 17 ∧
      sl.locals 18 = (l3ConvPre st next NX).locals 18 ∧
      sl.locals 20 = (l3ConvPre st next NX).locals 20 ∧
      sl.locals 2 = (l3ConvPre st next NX).locals 2 ∧
      sl.locals 0 = (l3ConvPre st next NX).locals 0 ∧
      sl.locals 6 = (l3ConvPre st next NX).locals 6 ∧
      sl.locals 8 = (l3ConvPre st next NX).locals 8 ∧
      sl.locals 19 = (l3ConvPre st next NX).locals 19)
    (h28 : sl.locals 28 = some (boolVal blocked)) :
    ∃ sf, ExS Gen.prog st l3ConvBody .normal sf ∧
      (sf.locals 27 = if blocked then st.locals 27 else some (.int IntTy.i32 1)) ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 15 = st.locals 15 ∧ sf.locals 16 = st.locals 16 ∧
      sf.locals 17 = st.locals 17 ∧ sf.locals 18 = st.locals 18 ∧
      sf.locals 20 = st.locals 20 ∧ sf.locals 2 = st.locals 2 ∧
      sf.locals 0 = st.locals 0 ∧ sf.locals 6 = st.locals 6 ∧
      sf.locals 8 = st.locals 8 ∧ sf.locals 19 = st.locals 19 := by
  obtain ⟨hex, h27Frame, hmemFrame, hroFrame, h15Frame, h16Frame, h17Frame, h18Frame,
    h20Frame, h2Frame, h0Frame, h6Frame, h8Frame, h19Frame⟩ := hloop
  obtain ⟨sf, htail, h27, hmemTail, hroTail, h15Tail, h16Tail, h17Tail, h18Tail,
    h20Tail, h2Tail, h0Tail, h6Tail, h8Tail, h19Tail⟩ :=
    l3ConvPredTail_exs (l3ConvPre st next NX) sl blocked hex hmemFrame hroFrame
      h20Frame h2Frame h0Frame h6Frame h8Frame h19Frame h28
  have hpre27 : (l3ConvPre st next NX).locals 27 = st.locals 27 := by
    simp [l3ConvPre, Locals.upd]
  have h27' : sf.locals 27 =
      if blocked then st.locals 27 else some (.int IntTy.i32 1) := by
    simpa only [h27Frame, hpre27] using h27
  have hmem' : sf.mem = st.mem := by
    exact hmemTail.trans (by simp [l3ConvPre])
  have hro' : sf.ro = st.ro := by
    exact hroTail.trans (by simp [l3ConvPre])
  have h15' : sf.locals 15 = st.locals 15 := by
    exact h15Tail.trans (h15Frame.trans (by simp [l3ConvPre, Locals.upd]))
  have h16' : sf.locals 16 = st.locals 16 := by
    exact h16Tail.trans (h16Frame.trans (by simp [l3ConvPre, Locals.upd]))
  have h17' : sf.locals 17 = st.locals 17 := by
    exact h17Tail.trans (h17Frame.trans (by simp [l3ConvPre, Locals.upd]))
  have h18' : sf.locals 18 = st.locals 18 := by
    exact h18Tail.trans (h18Frame.trans (by simp [l3ConvPre, Locals.upd]))
  have h20' : sf.locals 20 = st.locals 20 := by
    exact h20Tail.trans (by simp [l3ConvPre, Locals.upd])
  have h2' : sf.locals 2 = st.locals 2 := by
    exact h2Tail.trans (by simp [l3ConvPre, Locals.upd])
  have h0' : sf.locals 0 = st.locals 0 := by
    exact h0Tail.trans (by simp [l3ConvPre, Locals.upd])
  have h6' : sf.locals 6 = st.locals 6 := by
    exact h6Tail.trans (by simp [l3ConvPre, Locals.upd])
  have h8' : sf.locals 8 = st.locals 8 := by
    exact h8Tail.trans (by simp [l3ConvPre, Locals.upd])
  have h19' : sf.locals 19 = st.locals 19 := by
    exact h19Tail.trans (by simp [l3ConvPre, Locals.upd])
  rw [l3ConvBody_factor]
  exact ⟨sf, l3Conv_pre_exs st wb nb no wblk nblk NX next l3ConvPredTail sf
    hw hwl hc8 hnb hno hnblk hnl hcell hnx l0 l20 htail, h27', hmem', hro',
    h15', h16', h17', h18', h20', h2', h0', h6', h8', h19'⟩

/-- Feed a complete predecessor-search result into the generated convex
    decision branch, including the `28 := 0; 29 := nxt[next]` prefix and the
    resulting no-blocker clip-flag update. The result is the exact normal
    execution of `l3Decision` under its convex guard. -/
theorem l3S9_conv_from_search_exs (st : State)
    (wb nb no : Nat) (wblk nblk : Block) (NX nx : Nat → Nat)
    (next : Nat) (R : List Nat) (start endv : Nat) (Gv : Nat → Bool)
    (sb po vo ro n remaining cur : Nat) (blk : Block)
    (PX PY PV : Nat → Nat) (F : Nat → Bool)
    (hFullState : L3FullState blk po no vo ro n remaining cur R PX PY NX PV F)
    (hblk : st.mem sb = some blk)
    (hw : st.mem wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : st.mem nb = some nblk) (hnl : no + next * 4 + 4 ≤ nblk.length)
    (hcell : (nblk.drop (no + next * 4)).take 4 = encodeLE 4 (NX next))
    (hnx : NX next < 4294967296)
    (l0 : st.locals 0 = some (.ptr wb 0))
    (l20 : st.locals 20 = some (.int u32 next))
    (hle : EvE Gen.prog st l3Le (boolVal false))
    (hgt : EvE Gen.prog st l3Gt (boolVal true))
    (hsearch : PredSearchResult (l3ConvPre st next NX) R nx start endv Gv) :
    ∃ T sf, T < R.length ∧ iter nx T start = endv ∧
      ExS Gen.prog st l3Decision .normal sf ∧
      (sf.locals 27 = if (List.range T).any (fun t => Gv (iter nx t start))
        then st.locals 27 else some (.int IntTy.i32 1)) ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 15 = st.locals 15 ∧ sf.locals 16 = st.locals 16 ∧
      sf.locals 17 = st.locals 17 ∧ sf.locals 18 = st.locals 18 ∧
      sf.locals 20 = st.locals 20 ∧ sf.locals 2 = st.locals 2 ∧
      sf.locals 0 = st.locals 0 ∧ sf.locals 6 = st.locals 6 ∧
      sf.locals 8 = st.locals 8 ∧ sf.locals 19 = st.locals 19 ∧
      sf.mem sb = some blk ∧
      L3FullState blk po no vo ro n remaining cur R PX PY NX PV F := by
  obtain ⟨T, sl, hT, hchain, hloop, h28, h27, hmem, hro,
    h15, h16, h17, h18, h20, h2, h0, h6, h8, h19⟩ := hsearch
  let blocked : Bool := (List.range T).any (fun t => Gv (iter nx t start))
  have h28' : sl.locals 28 = some (boolVal blocked) := by
    simpa [blocked] using h28
  obtain ⟨sconv, hconv, hclipFlag, hmemConv, hroConv,
    h15Conv, h16Conv, h17Conv, h18Conv, h20ConvPair⟩ :=
    l3ConvBody_from_pred_exs st wb nb no wblk nblk NX next hw hwl hc8 hnb hno
      hnblk hnl hcell hnx l0 l20 sl blocked
      ⟨hloop, h27, hmem, hro, h15, h16, h17, h18, h20, h2, h0, h6, h8, h19⟩ h28'
  have h20Conv := h20ConvPair.1
  have h2Conv := h20ConvPair.2.1
  have h0Conv := h20ConvPair.2.2.1
  have h6Conv := h20ConvPair.2.2.2.1
  have h8Conv := h20ConvPair.2.2.2.2.1
  have h19Conv := h20ConvPair.2.2.2.2.2
  have hclipFlag' : sconv.locals 27 =
      if (List.range T).any (fun t => Gv (iter nx t start))
      then st.locals 27 else some (.int IntTy.i32 1) := by
    simpa [blocked] using hclipFlag
  have hdecision := l3S9_conv_exs st sconv hle hgt hconv
  have hblk' : sconv.mem sb = some blk := by rw [hmemConv]; exact hblk
  exact ⟨T, sconv, hT, hchain, hdecision, hclipFlag', hmemConv, hroConv,
    h15Conv, h16Conv, h17Conv, h18Conv, h20Conv, h2Conv,
    h0Conv, h6Conv, h8Conv, h19Conv, hblk', hFullState⟩

/-- The convex decision consumes and returns the complete runtime invariant.
    This exposes the predecessor-search result at the exact interface used by
    the measured loop step. -/
theorem l3S9_conv_loopstate_from_search_exs (st : State)
    (wb nb no : Nat) (wblk nblk : Block) (NX nx : Nat → Nat)
    (next : Nat) (R : List Nat) (start endv : Nat) (Gv : Nat → Bool)
    (sb po vo ro n remaining cur guard relax : Nat) (blk : Block)
    (PX PY PV : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R PX PY NX PV F)
    (hw : st.mem wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hnblk : st.mem nb = some nblk) (hnl : no + next * 4 + 4 ≤ nblk.length)
    (hcell : (nblk.drop (no + next * 4)).take 4 = encodeLE 4 (NX next))
    (hnx : NX next < 4294967296)
    (l0 : st.locals 0 = some (.ptr wb 0))
    (l20 : st.locals 20 = some (.int u32 next))
    (hle : EvE Gen.prog st l3Le (boolVal false))
    (hgt : EvE Gen.prog st l3Gt (boolVal true))
    (hsearch : PredSearchResult (l3ConvPre st next NX) R nx start endv Gv) :
    ∃ T sf, T < R.length ∧ iter nx T start = endv ∧
      ExS Gen.prog st l3Decision .normal sf ∧
      (sf.locals 27 = if (List.range T).any (fun t => Gv (iter nx t start))
        then st.locals 27 else some (.int IntTy.i32 1)) ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R PX PY NX PV F ∧
      sf.locals 20 = st.locals 20 ∧ sf.locals 2 = st.locals 2 ∧
      sf.locals 0 = st.locals 0 ∧ sf.locals 6 = st.locals 6 ∧
      sf.locals 8 = st.locals 8 ∧ sf.locals 19 = st.locals 19 ∧
      sf.mem = st.mem ∧ sf.ro = st.ro := by
  rcases hState with ⟨shared, hshared, hFull, hrem, hcur, hguard, hrelax⟩
  obtain ⟨T, sf, hT, hchain, hdecision, h27, hmem, hro,
    h15, h16, h17, h18, h20, h2, h0, h6, h8, h19, hShared', hFull'⟩ :=
    l3S9_conv_from_search_exs st wb nb no wblk nblk NX nx next R start endv Gv
      sb po vo ro n remaining cur shared PX PY PV F hFull hshared hw hwl hc8 hnb hno
      hnblk hnl hcell hnx l0 l20 hle hgt hsearch
  have hrem' : sf.locals 15 = some (.int u32 remaining) := by
    rw [h15]
    exact hrem
  have hcur' : sf.locals 16 = some (.int u32 cur) := by
    rw [h16]
    exact hcur
  have hguard' : sf.locals 17 = some (.int u32 guard) := by
    rw [h17]
    exact hguard
  have hrelax' : sf.locals 18 = some (.int IntTy.i32 relax) := by
    rw [h18]
    exact hrelax
  refine ⟨T, sf, hT, hchain, hdecision, h27, ?_, h20, h2, h0, h6, h8, h19, hmem, hro⟩
  exact ⟨shared, hShared', hFull', hrem', hcur', hguard', hrelax'⟩

/-- Convex-arm decision from a prepared prefix and the concrete loop invariant.
    This removes the abstract predecessor-search premise: the generated loop2
    search is instantiated from the same shared point, bitmap, and ring cells. -/
theorem l3S9_conv_from_loopstate_exs (s s9 : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hPrefix : ExS Gen.prog s l3PreS0To8 .normal s9)
    (hState : L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (h27zero : s9.locals 27 = some (.int IntTy.i32 0))
    (hblk : s9.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd raw orient ep : Nat) (hwd : wd < 2 ^ 64) (hep : ep < 2 ^ 64)
    (l0 : s9.locals 0 = some (.ptr sb 0))
    (l8 : s9.locals 8 = some (.f64 wd))
    (l19 : s9.locals 19 = some (.int u32 (PV cur)))
    (l20 : s9.locals 20 = some (.int u32 (NX cur)))
    (l21 : s9.locals 21 = some (.ptr sb (po + 2 * PV cur * 8)))
    (l22 : s9.locals 22 = some (.ptr sb (po + 2 * cur * 8)))
    (l23 : s9.locals 23 = some (.ptr sb (po + 2 * NX cur * 8)))
    (l24 : s9.locals 24 = some (.f64 raw))
    (l25 : s9.locals 25 = some (.f64 orient))
    (l26 : s9.locals 26 = some (.f64 ep))
    (hdeg : l3Deg raw ep = false) (hconv : l3Conv orient ep = true) :
    ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog s9 l3Decision .normal sf ∧
      (sf.locals 27 = if (List.range T).any (fun t =>
        predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
          (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
          (iter NX t (NX (NX cur))))
        then s9.locals 27 else some (.int IntTy.i32 1)) ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      sf.locals 20 = s9.locals 20 ∧ sf.locals 2 = s9.locals 2 ∧
      sf.locals 0 = s9.locals 0 ∧ sf.locals 6 = s9.locals 6 ∧
      sf.locals 8 = s9.locals 8 ∧ sf.locals 19 = s9.locals 19 ∧
      sf.mem = s9.mem ∧ sf.ro = s9.ro := by
  let state0 := hState
  rcases hState with ⟨blkState, hblkState, hFull, _hRem, _hCur, _hGuard, _hRelax⟩
  have hBlockEq : blkState = blk := Option.some.inj (hblkState.symm.trans hblk)
  subst blkState
  rcases hFull with ⟨⟨_hPoints, ⟨hCells, hCount⟩⟩, _hBits⟩
  rcases hCount with ⟨hRing, hRemainingEq, _hRemainingBound⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hRingLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hNextMem : NX cur ∈ R := RingInv.succ_mem ring hRingLen cur hCurMem
  have hStartMem : NX (NX cur) ∈ R := RingInv.succ_mem ring hRingLen (NX cur) hNextMem
  have hNextLt : NX cur < n := hBound (NX cur) hNextMem
  have hnextCell : (blk.drop (no + NX cur * 4)).take 4 =
      encodeLE 4 (NX (NX cur)) := by
    simpa [Nat.mul_comm] using hCells.1 (NX cur) hNextLt
  have hnextLen : no + NX cur * 4 + 4 ≤ blk.length := by
    have hext := hLayout.nextExtent
    omega
  let blocker := predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
    (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
  have hsearch := l3Conv_search_from_loopstate s9 sb po no vo ro n remaining cur
    guard relax R X Y NX PV F blk state0 hblk hLayout hbase hnSigned hactive
    hcoordBound hNXBound wd ep hwd hep l0 l8 l19 l21 l22 l23 l26
  have hle : EvE Gen.prog s9 l3Le (boolVal false) := by
    simpa [hdeg] using l3Le_eval s9 raw ep l24 l26
  have hgt : EvE Gen.prog s9 l3Gt (boolVal true) := by
    simpa [hconv] using l3Gt_eval s9 orient ep l25 l26
  have hHeader : 24 ≤ blk.length := Nat.le_trans (by decide) hLayout.workLength
  obtain ⟨T, sf, hT, hchain, hdecision, h27, hLoop, h20, h2, h0, h6, h8, h19,
    hmem, hro⟩ := l3S9_conv_loopstate_from_search_exs s9 sb sb no blk blk NX NX (NX cur) R
      (NX (NX cur)) (PV cur) blocker sb po vo ro n remaining cur guard relax blk
      X Y PV F state0 hblk hHeader hLayout.nextPtr hbase hLayout.nextOffset
      hblk hnextLen hnextCell (hNXBound (NX cur) hNextLt) l0 l20 hle hgt hsearch
  exact ⟨T, sf, hT, hchain, hdecision, by simpa [blocker] using h27,
    hLoop, h20, h2, h0, h6, h8, h19, hmem, hro⟩

/-- If every candidate visited by the concrete convex predecessor search is
    clear, the generated decision sets the clip flag to one. -/
theorem l3S9_conv_unblocked_flag_exs (s s9 : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block) (wd ep : Nat)
    (hResult : ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog s9 l3Decision .normal sf ∧
      (sf.locals 27 = if (List.range T).any (fun t =>
        predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
          (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
          (iter NX t (NX (NX cur))))
        then s9.locals 27 else some (.int IntTy.i32 1)) ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      sf.locals 20 = s9.locals 20 ∧ sf.locals 2 = s9.locals 2 ∧
      sf.locals 0 = s9.locals 0 ∧ sf.locals 6 = s9.locals 6 ∧
      sf.locals 8 = s9.locals 8 ∧ sf.locals 19 = s9.locals 19 ∧
      sf.mem = s9.mem ∧ sf.ro = s9.ro)
    (hClear : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      ∀ t, t < T → predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur))) = false) :
    ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog s9 l3Decision .normal sf ∧
      sf.locals 27 = some (.int IntTy.i32 1) ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      sf.locals 20 = s9.locals 20 ∧ sf.locals 2 = s9.locals 2 ∧
      sf.locals 0 = s9.locals 0 ∧ sf.locals 6 = s9.locals 6 ∧
      sf.locals 8 = s9.locals 8 ∧ sf.locals 19 = s9.locals 19 ∧
      sf.mem = s9.mem ∧ sf.ro = s9.ro := by
  obtain ⟨T, sf, hT, hchain, hdecision, h27, hLoop, h20, h2, h0, h6, h8, h19,
    hmem, hro⟩ := hResult
  have hAny : (List.range T).any (fun t =>
      predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur)))) = false := by
    apply List.any_eq_false.mpr
    intro t ht
    have hclear := hClear T hT hchain t (List.mem_range.mp ht)
    simp [hclear]
  have hflag : sf.locals 27 = some (.int IntTy.i32 1) := by
    rw [hAny] at h27
    simpa using h27
  exact ⟨T, sf, hT, hchain, hdecision, hflag, hLoop, h20, h2, h0, h6, h8, h19,
    hmem, hro⟩

/-- Dispatch the three generated loop3 decision arms from one prepared prefix.
    Degenerate and double-false cases preserve the runtime invariant directly;
    the convex case uses the predecessor search derived from the ring state. -/
theorem l3S9_decision_from_loopstate_exs (s s9 : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hPrefix : ExS Gen.prog s l3PreS0To8 .normal s9)
    (hState : L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (h27zero : s9.locals 27 = some (.int IntTy.i32 0))
    (hblk : s9.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd raw orient ep : Nat) (hwd : wd < 2 ^ 64) (hep : ep < 2 ^ 64)
    (l0 : s9.locals 0 = some (.ptr sb 0))
    (l8 : s9.locals 8 = some (.f64 wd))
    (l19 : s9.locals 19 = some (.int u32 (PV cur)))
    (l20 : s9.locals 20 = some (.int u32 (NX cur)))
    (l21 : s9.locals 21 = some (.ptr sb (po + 2 * PV cur * 8)))
    (l22 : s9.locals 22 = some (.ptr sb (po + 2 * cur * 8)))
    (l23 : s9.locals 23 = some (.ptr sb (po + 2 * NX cur * 8)))
    (l24 : s9.locals 24 = some (.f64 raw))
    (l25 : s9.locals 25 = some (.f64 orient))
    (l26 : s9.locals 26 = some (.f64 ep)) :
    ∃ sf, ExS Gen.prog s9 l3Decision .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      (sf.locals 27 = some (.int IntTy.i32 0) ∨
        sf.locals 27 = some (.int IntTy.i32 1)) := by
  by_cases hdeg : l3Deg raw ep = true
  · have hle : EvE Gen.prog s9 l3Le (boolVal true) := by
      simpa [hdeg] using l3Le_eval s9 raw ep l24 l26
    obtain ⟨sf, hrun, _h27, _h14, _hmem, _hro, _hlocal2, hLoop, _hFrames⟩ := l3S9_deg_loopstate_exs s9
      sb po no vo ro n remaining cur guard relax R X Y NX PV F hState hle
    exact ⟨sf, hrun, hLoop, Or.inr (by simpa using _h27)⟩
  · by_cases hconv : l3Conv orient ep = true
    · have hle : EvE Gen.prog s9 l3Le (boolVal false) := by
        have hdegFalse : l3Deg raw ep = false := Bool.eq_false_iff.mpr hdeg
        simpa [hdegFalse] using l3Le_eval s9 raw ep l24 l26
      have hgt : EvE Gen.prog s9 l3Gt (boolVal true) := by
        simpa [hconv] using l3Gt_eval s9 orient ep l25 l26
      obtain ⟨_T, sf, _hT, _hchain, hrun, _h27, hLoop, _h20⟩ :=
        l3S9_conv_from_loopstate_exs s s9 sb po no vo ro n remaining cur guard relax R
          X Y NX PV F blk hPrefix hState h27zero hblk hLayout hbase hnSigned hactive
          hcoordBound hNXBound wd raw orient ep hwd hep l0 l8 l19 l20 l21 l22 l23
          l24 l25 l26 (Bool.eq_false_iff.mpr hdeg) hconv
      have hflag : sf.locals 27 = some (.int IntTy.i32 0) ∨
          sf.locals 27 = some (.int IntTy.i32 1) := by
        by_cases hb : (List.range _T).any (fun t =>
            predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
              (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
              (iter NX t (NX (NX cur)))) = true
        · left
          have h := _h27
          simp [hb] at h
          rw [h27zero] at h
          exact h
        · right
          have h := _h27
          simp [hb] at h
          exact h
      exact ⟨sf, hrun, hLoop, hflag⟩
    · have hle : EvE Gen.prog s9 l3Le (boolVal false) := by
        have hdegFalse : l3Deg raw ep = false := Bool.eq_false_iff.mpr hdeg
        simpa [hdegFalse] using l3Le_eval s9 raw ep l24 l26
      have hgt : EvE Gen.prog s9 l3Gt (boolVal false) := by
        have hconvFalse : l3Conv orient ep = false := Bool.eq_false_iff.mpr hconv
        simpa [hconvFalse] using l3Gt_eval s9 orient ep l25 l26
      refine ⟨s9, (l3S9_skip_loopstate_exs s9 sb po no vo ro n remaining cur guard relax
        R X Y NX PV F hState hle hgt).1,
        (l3S9_skip_loopstate_exs s9 sb po no vo ro n remaining cur guard relax
          R X Y NX PV F hState hle hgt).2, ?_⟩
      exact Or.inl h27zero

/-- Derive the nine-statement prefix and dispatch the following decision
    directly from the shared work layout and runtime loop invariant. -/
theorem l3Pre_decision_from_loopstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd)) :
    ∃ s9 sf, ExS Gen.prog st l3PreS0To8 .normal s9 ∧
      ExS Gen.prog s9 l3Decision .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      (sf.locals 27 = some (.int IntTy.i32 0) ∨
        sf.locals 27 = some (.int IntTy.i32 1)) := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, h24, h25, h26, h27zero, hState9, l0', l8', l19, l20,
    l21, l22, l23, hmemStages, hlocal2⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  obtain ⟨hmem, _hStages⟩ := hmemStages
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let ep := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmem]; exact hblk
  have hDecision := l3S9_decision_from_loopstate_exs st s9 sb po no vo ro n
    remaining cur guard relax R X Y NX PV F blk hPrefix hState9 h27zero hblk9 hLayout
    hbase hnSigned hactive hcoordBound hNXBound wd raw orient ep hwd
    hep l0' l8' l19 l20 l21 l22 l23 h24 h25 h26
  exact ⟨s9, hDecision.choose, hPrefix, hDecision.choose_spec.1,
    hDecision.choose_spec.2.1, hDecision.choose_spec.2.2⟩

/-! ## The clip block (`l3S10`) and the tail -/

def l3ClipBody : Stmt := (.seq (.call none 27 [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)]) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20)) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19)) (.seq (.set 15 (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 15)) (.const (.int ⟨32, false⟩ 1))))) (.seq (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)]) (.seq (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)]) (.seq (.set 16 (.var 20)) (.seq (.set 17 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 18 (.const (.int ⟨32, true⟩ 0))) .cont)))))))))

theorem l3ClipIte_eq : l3ClipIte = .ite (.var 27) l3ClipBody .skip := rfl

/-- Execute the generated clip ite when local 27 selects clipping. -/
theorem l3ClipIte_clip_exs (st sf : State)
    (h27 : st.locals 27 = some (.int IntTy.i32 1))
    (hclip : ExS Gen.prog st l3ClipBody .cont sf) :
    ExS Gen.prog st l3ClipIte .cont sf := by
  rw [l3ClipIte_eq]
  exact ExS.ite (p := Gen.prog) (EvE.var h27) (bc := true)
    (truthy_boolVal true) hclip

/-- Execute the generated clip ite when local 27 selects a scan iteration. -/
theorem l3ClipIte_skip_exs (st : State)
    (h27 : st.locals 27 = some (.int IntTy.i32 0)) :
    ExS Gen.prog st l3ClipIte .normal st := by
  rw [l3ClipIte_eq]
  exact ExS.ite (p := Gen.prog) (EvE.var h27) (bc := false)
    (truthy_boolVal false) ExS.skip

theorem l3Tail_eq : l3Tail = .seq (.set 16 (.var 20)) (.seq (.set 17 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 17)) (.cast ⟨32, false⟩ (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1))))))) (.ite (.bin .gt (some ⟨32, false⟩) (.var 17) (.var 15)) (.ite (.bin .lt (some ⟨32, true⟩) (.var 18) (.const (.int ⟨32, true⟩ 2))) (.seq (.set 18 (.cast ⟨32, true⟩ (.bin .add (some ⟨32, true⟩) (.cast ⟨32, true⟩ (.var 18)) (.const (.int ⟨32, true⟩ 1))))) (.set 17 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0))))) (.seq (.set 19 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 16) 4))) (.seq (.set 20 (.load (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 16) 4))) (.seq (.call none 27 [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)]) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20)) (.seq (.store (.int ⟨32, false⟩) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19)) (.seq (.set 15 (.cast ⟨32, false⟩ (.bin .sub (some ⟨32, false⟩) (.cast ⟨32, false⟩ (.var 15)) (.const (.int ⟨32, false⟩ 1))))) (.seq (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)]) (.seq (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)]) (.seq (.set 16 (.var 20)) (.seq (.set 17 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 0)))) (.seq (.set 18 (.const (.int ⟨32, true⟩ 0))) (.set 14 (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ 1)))))))))))))))) .skip)) := rfl

/-- The ordinary scan-tail path advances the cursor and guard when the new
    guard remains at most `remaining`; no escalation or forced clip runs. -/
theorem l3Tail_advance_exs (st : State) (next rem guard : Nat)
    (h20 : st.locals 20 = some (.int u32 next))
    (h15 : st.locals 15 = some (.int u32 rem))
    (h17 : st.locals 17 = some (.int u32 guard))
    (h20lt : next < 4294967296) (hGuardLt : guard < 4294967296)
    (hRemLt : rem < 4294967296) (hStep : guard + 1 ≤ rem) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 (guard + 1)) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → sf.locals i = st.locals i) := by
  let s1 : State := { st with locals := st.locals.upd 16 (.int u32 next) }
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.int u32 (guard + 1)) }
  have hset16 : ExS Gen.prog st (.set 16 (.var 20)) .normal s1 := by
    simpa [s1] using ExS.set (p := Gen.prog) (EvE.var h20)
  have h17eval : EvE Gen.prog s1
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))
      (.int u32 (guard + 1)) := by
    have h17s1 : s1.locals 17 = some (.int u32 guard) := by
      simp [s1, Locals.upd_ne]
      exact h17
    have hsum : EvE Gen.prog s1
        (.bin .add (some u32) (.cast u32 (.var 17))
          (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1)))))
        (.int u32 (guard + 1)) := by
      exact EvE.bin
        (EvE.cast (EvE.var h17s1) (cast_u32_u32 guard hGuardLt))
        (EvE.cast (EvE.cast (EvE.const _) cast_u32_i32_one)
          (cast_u32_u32 1 (by decide)))
        (add_u32 guard 1 (by omega))
    exact EvE.cast hsum (cast_u32_u32 (guard + 1) (by omega))
  have hset17 : ExS Gen.prog s1
      (.set 17 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))) .normal s2 := by
    simpa [s2] using ExS.set (p := Gen.prog) h17eval
  have h15s2 : s2.locals 15 = some (.int u32 rem) := by
    simp [s2, s1, Locals.upd_ne, h15]
  have hgt : EvE Gen.prog s2 (.bin .gt (some u32) (.var 17) (.var 15))
      (boolVal false) := by
    have h17s2 : s2.locals 17 = some (.int u32 (guard + 1)) := by simp [s2]
    apply EvE.bin (EvE.var h17s2) (EvE.var h15s2)
    have hdec : decide (guard + 1 > rem) = false :=
      decide_eq_false_iff_not.mpr (by omega)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.modulus, Res.bind, hdec]
  have hS13 : ExS Gen.prog s2 l3S13 .normal s2 := by
    unfold l3S13
    refine ExS.ite (p := Gen.prog) hgt (bc := false) (truthy_boolVal false) ?_
    exact ExS.skip
  have hrun : ExS Gen.prog st l3Tail .normal s2 := by
    rw [l3Tail_eq]
    exact ExS.seq hset16 (ExS.seq hset17 hS13)
  refine ⟨s2, hrun, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · simp [s2, s1, Locals.upd]
  · simp [s2, s1, Locals.upd]
  · intro i hi16 hi17
    simp only [s2, s1]
    rw [Locals.upd_ne (h := hi17), Locals.upd_ne (h := hi16)]

/-- Execute only the cursor and guard assignments at the front of the tail.
    Unlike the ordinary advance theorem, this prefix is valid when the new
    guard exceeds `remaining`; it supplies the rotated invariant used by the
    exhausted-relax forced-clip branch. -/
theorem l3Tail_advance_prefix_fullstate_exs (st : State)
    (sb po no vo ro n rem cur next guard relax : Nat) (S P : Nat → Nat)
    (R : List Nat)
    (X Y : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n rem cur guard relax R X Y S P F)
    (hLen : 2 ≤ R.length) (hNext : next = S cur)
    (h20 : st.locals 20 = some (.int u32 next))
    (h20lt : next < 4294967296) (hGuardLt : guard < 4294967296)
    (hGuardStepLt : guard + 1 < 4294967296) :
    ∃ s1 s2, ExS Gen.prog st (.set 16 (.var 20)) .normal s1 ∧
      ExS Gen.prog s1
        (.set 17 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
          (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))) .normal s2 ∧
      ExS Gen.prog st
      (.seq (.set 16 (.var 20))
        (.seq (.set 17 (.cast u32 (.bin .add (some u32)
          (.cast u32 (.var 17))
          (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))) .skip))
      .normal s2 ∧
      s1 = { st with locals := st.locals.upd 16 (.int u32 next) } ∧
      s2 = { s1 with locals := s1.locals.upd 17 (.int u32 (guard + 1)) } ∧
      L3LoopState s2 sb po no vo ro n rem next (guard + 1) relax (rotate R) X Y S P F ∧
      s2.mem = st.mem ∧ s2.ro = st.ro := by
  rcases hState with ⟨blk, hmem, hFull, h15, h16, h17, h18⟩
  rcases hFull with ⟨⟨hPoints, ⟨hCells, hCount⟩⟩, hBits⟩
  let s1 : State := { st with locals := st.locals.upd 16 (.int u32 next) }
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.int u32 (guard + 1)) }
  have hset16 : ExS Gen.prog st (.set 16 (.var 20)) .normal s1 := by
    simpa [s1] using ExS.set (p := Gen.prog) (EvE.var h20)
  have h17s1 : s1.locals 17 = some (.int u32 guard) := by
    simp [s1, Locals.upd_ne]
    exact h17
  have hsum : EvE Gen.prog s1
      (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1)))))
      (.int u32 (guard + 1)) := by
    exact EvE.bin
      (EvE.cast (EvE.var h17s1) (cast_u32_u32 guard hGuardLt))
      (EvE.cast (EvE.cast (EvE.const _) cast_u32_i32_one)
        (cast_u32_u32 1 (by decide)))
      (add_u32 guard 1 hGuardStepLt)
  have h17eval : EvE Gen.prog s1
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))
      (.int u32 (guard + 1)) := by
    exact EvE.cast hsum (cast_u32_u32 (guard + 1) hGuardStepLt)
  have hset17 : ExS Gen.prog s1
      (.set 17 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))) .normal s2 := by
    simpa [s2] using ExS.set (p := Gen.prog) h17eval
  have hrun : ExS Gen.prog st
      (.seq (.set 16 (.var 20))
        (.seq (.set 17 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
          (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))) .skip))
      .normal s2 := by
    exact ExS.seq hset16 (ExS.seq hset17 ExS.skip)
  have hCount' : RingCountInv S P n rem next (rotate R) := by
    simpa [hNext] using RingCountInv.rotate hCount hLen
  have hFull' : L3FullState blk po no vo ro n rem next (rotate R) X Y S P F := by
    exact ⟨⟨hPoints, ⟨hCells, hCount'⟩⟩, hBits⟩
  have hState' : L3LoopState s2 sb po no vo ro n rem next (guard + 1) relax
      (rotate R) X Y S P F := by
    refine ⟨blk, ?_, hFull', ?_, ?_, ?_, ?_⟩
    · simpa [s2, s1] using hmem
    · simpa [s2, s1, Locals.upd] using h15
    · simp [s2, s1, Locals.upd]
    · simp [s2, s1, Locals.upd]
    · simpa [s2, s1, Locals.upd] using h18
  exact ⟨s1, s2, hset16, hset17, hrun, rfl, rfl, hState', rfl, rfl⟩

/-- Compose an ordinary generated scan-tail execution with the abstract ring
    rotation: the cursor advances to `next`, while the successor/predecessor
    arrays and remaining count stay unchanged. -/
theorem l3Tail_advance_countinv_exs (st : State)
    (S P : Nat → Nat) (n rem cur next guard : Nat) (R : List Nat)
    (blk : Block) (po no vo : Nat) (X Y : Nat → Nat)
    (hState : L3CoreState blk po no vo n rem cur R X Y S P)
    (hLen : 2 ≤ R.length)
    (hNext : next = S cur)
    (h20 : st.locals 20 = some (.int u32 next))
    (h15 : st.locals 15 = some (.int u32 rem))
    (h17 : st.locals 17 = some (.int u32 guard))
    (h20lt : next < 4294967296) (hGuardLt : guard < 4294967296)
    (hRemLt : rem < 4294967296) (hStep : guard + 1 ≤ rem) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 (guard + 1)) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → sf.locals i = st.locals i) ∧
      L3CoreState blk po no vo n rem next (rotate R) X Y S P := by
  obtain ⟨sf, hrun, hmem, hro, h16, h17, hlocals⟩ :=
    l3Tail_advance_exs st next rem guard h20 h15 h17 h20lt hGuardLt hRemLt hStep
  rcases hState with ⟨hPoints, hRingState⟩
  rcases hRingState with ⟨hCells, hCount⟩
  refine ⟨sf, hrun, hmem, hro, h16, h17, hlocals, ⟨hPoints, ⟨hCells, ?_⟩⟩⟩
  simpa [hNext] using RingCountInv.rotate hCount hLen

/-- The ordinary scan advance preserves the packed reflex interpretation as
    well as rotating the cursor and ring list. -/
theorem l3Tail_advance_fullstate_exs (st : State)
    (S P : Nat → Nat) (n rem cur next guard ro : Nat) (R : List Nat)
    (blk : Block) (po no vo : Nat) (X Y : Nat → Nat) (F : Nat → Bool)
    (hState : L3FullState blk po no vo ro n rem cur R X Y S P F)
    (hLen : 2 ≤ R.length) (hNext : next = S cur)
    (h20 : st.locals 20 = some (.int u32 next))
    (h15 : st.locals 15 = some (.int u32 rem))
    (h17 : st.locals 17 = some (.int u32 guard))
    (h20lt : next < 4294967296) (hGuardLt : guard < 4294967296)
    (hRemLt : rem < 4294967296) (hStep : guard + 1 ≤ rem) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 (guard + 1)) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → sf.locals i = st.locals i) ∧
      L3FullState blk po no vo ro n rem next (rotate R) X Y S P F := by
  rcases hState with ⟨hCore, hBits⟩
  obtain ⟨sf, hrun, hmem, hro, h16, h17, hlocals, hCore'⟩ :=
    l3Tail_advance_countinv_exs st S P n rem cur next guard R blk po no vo X Y
      hCore hLen hNext h20 h15 h17 h20lt hGuardLt hRemLt hStep
  exact ⟨sf, hrun, hmem, hro, h16, h17, hlocals, ⟨hCore', hBits⟩⟩

theorem l3_i32_lt_two (relax : Nat) (hRelax : relax < 2) :
    evalBin .lt (some IntTy.i32) (.int IntTy.i32 relax) (.int IntTy.i32 2) =
      .ok (boolVal true) := by
  cases relax with
  | zero => simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32,
      IntTy.toInt, IntTy.maxVal, IntTy.modulus, Res.bind]
  | succ r =>
      have hr : r = 0 := by omega
      subst r
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32,
        IntTy.toInt, IntTy.maxVal, IntTy.modulus, Res.bind]

theorem l3_i32_add_one (relax : Nat) (hRelax : relax < 2) :
    evalBin .add (some IntTy.i32) (.int IntTy.i32 relax) (.int IntTy.i32 1) =
      .ok (.int IntTy.i32 (relax + 1)) := by
  cases relax with
  | zero => simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.i32,
      IntTy.toInt, IntTy.minVal, IntTy.maxVal, IntTy.modulus, IntTy.wrap,
      IntTy.inRange, Res.bind]
  | succ r =>
      have hr : r = 0 := by omega
      subst r
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, arith, IntTy.i32,
        IntTy.toInt, IntTy.minVal, IntTy.maxVal, IntTy.modulus, IntTy.wrap,
        IntTy.inRange, Res.bind]

/-- Exhausting a scan phase while another relax attempt remains increments
    `relax`, resets the scan guard, and advances the cursor. -/
theorem l3Tail_relax_exs (st : State) (next rem guard relax : Nat)
    (h20 : st.locals 20 = some (.int u32 next))
    (h15 : st.locals 15 = some (.int u32 rem))
    (h17 : st.locals 17 = some (.int u32 guard))
    (h18 : st.locals 18 = some (.int IntTy.i32 relax))
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hRemLt : rem < 4294967296) (hForce : rem < guard + 1)
    (hRelax : relax < 2) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 0) ∧
      sf.locals 18 = some (.int IntTy.i32 (relax + 1)) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → i ≠ 18 → sf.locals i = st.locals i) := by
  let s1 : State := { st with locals := st.locals.upd 16 (.int u32 next) }
  let s2 : State := { s1 with locals := s1.locals.upd 17 (.int u32 (guard + 1)) }
  let s3 : State := { s2 with locals := s2.locals.upd 18 (.int IntTy.i32 (relax + 1)) }
  let s4 : State := { s3 with locals := s3.locals.upd 17 (.int u32 0) }
  have hset16 : ExS Gen.prog st (.set 16 (.var 20)) .normal s1 := by
    simpa [s1] using ExS.set (p := Gen.prog) (EvE.var h20)
  have h17s1 : s1.locals 17 = some (.int u32 guard) := by
    simp [s1, Locals.upd_ne]
    exact h17
  have h17eval : EvE Gen.prog s1
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))
      (.int u32 (guard + 1)) := by
    have hsum : EvE Gen.prog s1
        (.bin .add (some u32) (.cast u32 (.var 17))
          (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1)))))
        (.int u32 (guard + 1)) :=
      EvE.bin (EvE.cast (EvE.var h17s1) (cast_u32_u32 guard hGuardLt))
        (EvE.cast (EvE.cast (EvE.const _) cast_u32_i32_one)
          (cast_u32_u32 1 (by decide)))
        (add_u32 guard 1 hGuardStepLt)
    exact EvE.cast hsum (cast_u32_u32 (guard + 1) hGuardStepLt)
  have hset17 : ExS Gen.prog s1
      (.set 17 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 17))
        (.cast u32 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))) .normal s2 := by
    simpa [s2] using ExS.set (p := Gen.prog) h17eval
  have h15s2 : s2.locals 15 = some (.int u32 rem) := by
    simp [s2, s1, Locals.upd_ne, h15]
  have h17s2 : s2.locals 17 = some (.int u32 (guard + 1)) := by simp [s2]
  have hgt : EvE Gen.prog s2 (.bin .gt (some u32) (.var 17) (.var 15))
      (boolVal true) := by
    apply EvE.bin (EvE.var h17s2) (EvE.var h15s2)
    have hdec : decide (guard + 1 > rem) = true := decide_eq_true (by omega)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.modulus, Res.bind, hdec]
  have h18s2 : s2.locals 18 = some (.int IntTy.i32 relax) := by
    simp [s2, s1, Locals.upd_ne, h18]
  have hlt : EvE Gen.prog s2 (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal true) :=
    EvE.bin (EvE.var h18s2) (EvE.const _) (l3_i32_lt_two relax hRelax)
  have hcastRelax : evalCast IntTy.i32 (.int IntTy.i32 relax) =
      .ok (.int IntTy.i32 relax) := by
    simp [evalCast, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
    omega
  have hcastSum : evalCast IntTy.i32 (.int IntTy.i32 (relax + 1)) =
      .ok (.int IntTy.i32 (relax + 1)) := by
    simp [evalCast, IntTy.i32, IntTy.toInt, IntTy.wrap, IntTy.modulus]
    omega
  have hset18eval : EvE Gen.prog s2
      (.cast IntTy.i32 (.bin .add (some IntTy.i32) (.cast IntTy.i32 (.var 18))
        (.const (.int IntTy.i32 1)))) (.int IntTy.i32 (relax + 1)) := by
    apply EvE.cast
    exact EvE.bin (EvE.cast (EvE.var h18s2) hcastRelax) (EvE.const _)
      (l3_i32_add_one relax hRelax)
    exact hcastSum
  have hset18 : ExS Gen.prog s2
      (.set 18 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
        (.cast IntTy.i32 (.var 18)) (.const (.int IntTy.i32 1))))) .normal s3 := by
    simpa [s3] using ExS.set (p := Gen.prog) hset18eval
  have hset17zero : ExS Gen.prog s3
      (.set 17 (.cast u32 (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    simpa [s4, u32] using ExS.set (p := Gen.prog)
      (EvE.cast (EvE.const _) cast_u32_i32_zero)
  have hS13 : ExS Gen.prog s2 l3S13 .normal s4 := by
    unfold l3S13
    exact ExS.ite (p := Gen.prog) hgt (bc := true) (truthy_boolVal true)
      (ExS.ite (p := Gen.prog) hlt (bc := true) (truthy_boolVal true)
        (ExS.seq hset18 hset17zero))
  have hrun : ExS Gen.prog st l3Tail .normal s4 := by
    rw [l3Tail_eq]
    exact ExS.seq hset16 (ExS.seq hset17 hS13)
  refine ⟨s4, ?_⟩
  constructor
  · exact hrun
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · simp [s4, s3, s2, s1, Locals.upd]
  constructor
  · simp [s4, s3, s2, s1, Locals.upd]
  constructor
  · simp [s4, s3, s2, s1, Locals.upd]
  · intro i hi16 hi17 hi18
    simp only [s4, s3, s2, s1]
    rw [Locals.upd_ne (h := hi17), Locals.upd_ne (h := hi18),
      Locals.upd_ne (h := hi17), Locals.upd_ne (h := hi16)]

/-- A relax retry advances the cursor and resets scan metadata, so it rotates
    the abstract ring while preserving its concrete arrays and reflex bits. -/
theorem l3Tail_relax_fullstate_exs (st : State)
    (po no vo ro n cur next rem guard relax : Nat) (R : List Nat)
    (blk : Block) (X Y S P : Nat → Nat) (F : Nat → Bool)
    (hState : L3FullState blk po no vo ro n rem cur R X Y S P F)
    (hLen : 2 ≤ R.length) (hNext : next = S cur)
    (h20 : st.locals 20 = some (.int u32 next))
    (h15 : st.locals 15 = some (.int u32 rem))
    (h17 : st.locals 17 = some (.int u32 guard))
    (h18 : st.locals 18 = some (.int IntTy.i32 relax))
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hRemLt : rem < 4294967296) (hForce : rem < guard + 1)
    (hRelax : relax < 2) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 0) ∧
      sf.locals 18 = some (.int IntTy.i32 (relax + 1)) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → i ≠ 18 → sf.locals i = st.locals i) ∧
      L3FullState blk po no vo ro n rem next (rotate R) X Y S P F := by
  obtain ⟨sf, hrun, hmem, hro, h16, h17', h18, hlocals⟩ :=
    l3Tail_relax_exs st next rem guard relax h20 h15 h17 h18 hGuardLt
      hGuardStepLt hRemLt hForce hRelax
  rcases hState with ⟨hCore, hBits⟩
  rcases hCore with ⟨hPoints, ⟨hCells, hCount⟩⟩
  have hCount' : RingCountInv S P n rem next (rotate R) := by
    simpa [hNext] using RingCountInv.rotate hCount hLen
  exact ⟨sf, hrun, hmem, hro, h16, h17', h18, hlocals,
    ⟨⟨hPoints, ⟨hCells, hCount'⟩⟩, hBits⟩⟩

/-! ## Emit into the output array, and the output-cell model -/

/-- `tobj_tess_emit(out, &k, a, b, c)` with the out pointer in local `outL` and
    the counter cell in block `kb`. -/
theorem emit_call_at_exs (s : State) (outL kb : Nat) (ob k a b c : Nat)
    (oblk : Block) (lout : s.locals outL = some (.ptr ob 0))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit
          [(.var outL), (.const (.ptr kb 0)),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ a))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ b))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ c)))]) .normal s' ∧
      s'.mem = ((s.mem.upd ob (splice (splice (splice oblk (12 * k) (encodeLE 4 a))
          (12 * k + 4) (encodeLE 4 b)) (12 * k + 8) (encodeLE 4 c))).upd kb
          (encodeLE 4 (k + 1))) ∧
      (∀ t, s'.locals t = s.locals t) ∧ s'.ro = s.ro := by
  have hargs : EvArgs Gen.prog s
      [(.var outL), (.const (.ptr kb 0)),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ a))),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ b))),
       (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ c)))]
      [.ptr ob 0, .ptr kb 0, .int ⟨32, false⟩ a, .int ⟨32, false⟩ b,
       .int ⟨32, false⟩ c] :=
    EvArgs.cons (EvE.var lout) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 a (by omega)))
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 b (by omega)))
      (EvArgs.cons (EvE.cast (p := Gen.prog) (EvE.const _)
        (evalCast_i32_to_u32 c (by omega))) EvArgs.nil))))
  obtain ⟨se, hse, hmem⟩ := emit_exs s.mem ob kb oblk k a b c hne hob hkb hk hlen ha hb hc
  have hse' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_emit.params
        [.ptr ob 0, .ptr kb 0, .int ⟨32, false⟩ a, .int ⟨32, false⟩ b,
         .int ⟨32, false⟩ c], s.mem, s.ro⟩ Gen.tobj_tess_emit.body .normal se := by
    rw [show s.ro = false from hro]
    exact hse
  refine ⟨_, ExS.call (p := Gen.prog) hargs rfl rfl hse' (Or.inl rfl), ?_, ?_, ?_⟩
  · exact hmem
  · intro t; rfl
  · rfl

/-- `emit` writes only its output block and its counter block, so every other
    block survives the call untouched. -/
theorem emit_call_at_exs_frame (s : State) (outL kb : Nat) (ob k a b c : Nat)
    (oblk : Block) (lout : s.locals outL = some (.ptr ob 0))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit
          [(.var outL), (.const (.ptr kb 0)),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ a))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ b))),
           (.cast ⟨32, false⟩ (.const (.int ⟨32, true⟩ c)))]) .normal s' ∧
      (∀ x, x ≠ ob → x ≠ kb → s'.mem x = s.mem x) := by
  obtain ⟨s', hrun, hmem, -, -⟩ :=
    emit_call_at_exs s outL kb ob k a b c oblk lout hne hob hkb hk hlen ha hb hc hro
  refine ⟨s', hrun, fun x hx hxk => ?_⟩
  rw [hmem]
  simp [Mem.upd, hx, hxk]

/-- Emit whose three corner arguments are read from locals. -/
theorem emit_call_vars_exs (s : State) (outL kb lA lB lC : Nat) (ob k a b c : Nat)
    (oblk : Block) (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a)) (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit
          [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)]) .normal s' ∧
      s'.mem = ((s.mem.upd ob (splice (splice (splice oblk (12 * k) (encodeLE 4 a))
          (12 * k + 4) (encodeLE 4 b)) (12 * k + 8) (encodeLE 4 c))).upd kb
          (encodeLE 4 (k + 1))) ∧
      (∀ t, s'.locals t = s.locals t) ∧ s'.ro = s.ro := by
  have hargs : EvArgs Gen.prog s
      [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)]
      [.ptr ob 0, .ptr kb 0, .int ⟨32, false⟩ a, .int ⟨32, false⟩ b, .int ⟨32, false⟩ c] :=
    EvArgs.cons (EvE.var lout) (EvArgs.cons (EvE.const _)
      (EvArgs.cons (EvE.var la) (EvArgs.cons (EvE.var lb) (EvArgs.cons (EvE.var lc)
        EvArgs.nil))))
  obtain ⟨se, hse, hmem⟩ := emit_exs s.mem ob kb oblk k a b c hne hob hkb hk hlen ha hb hc
  have hse' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_emit.params
        [.ptr ob 0, .ptr kb 0, .int ⟨32, false⟩ a, .int ⟨32, false⟩ b,
         .int ⟨32, false⟩ c], s.mem, s.ro⟩ Gen.tobj_tess_emit.body .normal se := by
    rw [show s.ro = false from hro]
    exact hse
  refine ⟨_, ExS.call (p := Gen.prog) hargs rfl rfl hse' (Or.inl rfl), ?_, ?_, ?_⟩
  · exact hmem
  · intro t; rfl
  · rfl

/-- Appending a suffix after the complete triangle prefix preserves its cells. -/
theorem OutCells_append_suffix (blk suffix : Block) (oo : Nat) (ts : List Tri)
    (hcells : OutCells blk oo ts)
    (hprefix : oo + 12 * ts.length ≤ blk.length) :
    OutCells (blk ++ suffix) oo ts := by
  intro i hi
  have hCells := hcells i hi
  have hCell (off : Nat) (hoff : off + 4 ≤ blk.length) :
      ((blk ++ suffix).drop off).take 4 = (blk.drop off).take 4 := by
    rw [List.drop_append_of_le_length (by omega)]
    rw [List.take_append_of_le_length (by simp; omega)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hCell (oo + 12 * i) (by omega)]
    exact hCells.1
  · rw [hCell (oo + 12 * i + 4) (by omega)]
    exact hCells.2.1
  · rw [hCell (oo + 12 * i + 8) (by omega)]
    exact hCells.2.2

/-- The concatenated byte encoding of a triangle list satisfies its output
    cell predicate. This connects bulk fan emission to the same cell contract
    used by the incremental Loop3 emitter. -/
theorem OutCells_flatMap_triBytes (ts : List Tri) :
    OutCells (ts.flatMap triBytes) 0 ts := by
  induction ts with
  | nil =>
      intro i hi
      simp [OutCells] at hi
  | cons t ts ih =>
      intro i hi
      by_cases hi0 : i = 0
      · subst i
        rw [show List.flatMap triBytes (t :: ts) = triBytes t ++ ts.flatMap triBytes from rfl]
        have hA : (encodeLE 4 t.1).length = 4 := encodeLE_length 4 t.1
        have hB : (encodeLE 4 t.2.1).length = 4 := encodeLE_length 4 t.2.1
        have hC : (encodeLE 4 t.2.2).length = 4 := encodeLE_length 4 t.2.2
        have hDrop8 : (triBytes t ++ ts.flatMap triBytes).drop 8 =
            encodeLE 4 t.2.2 ++ ts.flatMap triBytes := by
          rw [show (8 : Nat) = 4 + 4 by omega, ← List.drop_drop]
          simp [triBytes, List.drop_append, hA, hB]
        refine ⟨?_, ?_, ?_⟩
        · simp [triBytes, hA]
        · simp [triBytes, hA, hB]
        · rw [hDrop8, List.take_left' hC]
          simp
      · have hiTail : i - 1 < ts.length := by
          simp at hi
          omega
        have hShift : 12 * i = 12 + 12 * (i - 1) := by omega
        have hShift4 : 12 * i + 4 = 12 + (12 * (i - 1) + 4) := by omega
        have hShift8 : 12 * i + 8 = 12 + (12 * (i - 1) + 8) := by omega
        have hTail := ih (i - 1) hiTail
        rcases hTail with ⟨h0, h4, h8⟩
        have hDrop (k : Nat) :
            (triBytes t ++ ts.flatMap triBytes).drop (12 + k) =
              (ts.flatMap triBytes).drop k := by
          rw [List.drop_append]
          simp [triBytes_length]
        rw [show List.flatMap triBytes (t :: ts) = triBytes t ++ ts.flatMap triBytes from rfl]
        have hGet : (t :: ts).getD i (0, 0, 0) = ts.getD (i - 1) (0, 0, 0) := by
          have hiEq : i = (i - 1) + 1 := by omega
          rw [hiEq]
          simp
        refine ⟨?_, ?_, ?_⟩
        · simp only [Nat.zero_add]
          rw [hShift, hDrop (12 * (i - 1))]
          rw [hGet]
          simpa using h0
        · simp only [Nat.zero_add]
          rw [hShift4, hDrop (12 * (i - 1) + 4)]
          rw [hGet]
          simpa using h4
        · simp only [Nat.zero_add]
          rw [hShift8, hDrop (12 * (i - 1) + 8)]
          rw [hGet]
          simpa using h8

/-- Extract the output-block effect of a translated local-argument emit call. -/
theorem emit_call_vars_block (s : State) (outL kb lA lB lC ob k a b c : Nat)
    (oblk : Block)
    (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a))
    (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit [(.var outL), (.const (.ptr kb 0)),
          (.var lA), (.var lB), (.var lC)]) .normal s' ∧
      s'.mem ob = some (splice oblk (12 * k)
        (encodeLE 4 a ++ encodeLE 4 b ++ encodeLE 4 c)) := by
  obtain ⟨s', hcall, hmem, _, _⟩ :=
    emit_call_vars_exs s outL kb lA lB lC ob k a b c oblk lout la lb lc
      hne hob hkb hk hlen ha hb hc hro
  refine ⟨s', hcall, ?_⟩
  rw [hmem, Mem.upd_ne _ _ hne, Mem.upd_same]
  exact congrArg (fun B => some B) (triple_splice oblk (12 * k) a b c (by omega))

/-- The translated emit updates the output block and appends one abstract
    triangle to its cell invariant. -/
theorem emit_call_vars_outcells (s : State) (outL kb lA lB lC ob k a b c : Nat)
    (ts : List Tri) (oblk : Block)
    (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a))
    (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k)) (hklen : k = ts.length)
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hout : OutCells oblk 0 ts) (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit [(.var outL), (.const (.ptr kb 0)),
          (.var lA), (.var lB), (.var lC)]) .normal s' ∧
      ∃ out', s'.mem ob = some out' ∧ OutCells out' 0 (ts ++ [(a, b, c)]) := by
  obtain ⟨s', hcall, houtMem⟩ := emit_call_vars_block s outL kb lA lB lC ob k a b c
    oblk lout la lb lc hne hob hkb hk hlen ha hb hc hro
  have hcells := OutCells_append oblk 0 ts (a, b, c) hout (by omega)
  have hsp := triple_splice oblk (12 * ts.length) a b c (by omega)
  have hcells' : OutCells (splice oblk (12 * ts.length)
      (encodeLE 4 a ++ encodeLE 4 b ++ encodeLE 4 c)) 0 (ts ++ [(a, b, c)]) := by
    rw [← hsp]
    simpa only [Nat.zero_add] using hcells
  refine ⟨s', hcall, splice oblk (12 * k)
    (encodeLE 4 a ++ encodeLE 4 b ++ encodeLE 4 c), houtMem, ?_⟩
  rw [hklen]
  exact hcells'

/-- The emit call frames any scratch block distinct from its output and counter
    blocks; this lets the loop continue with its ring arrays in place. -/
theorem emit_call_vars_frame (s : State) (outL kb lA lB lC ob k a b c scratch : Nat)
    (oblk : Block)
    (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a))
    (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) (hOb : ob ≠ scratch) (hKb : kb ≠ scratch) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit [(.var outL), (.const (.ptr kb 0)),
          (.var lA), (.var lB), (.var lC)]) .normal s' ∧
      s'.mem scratch = s.mem scratch ∧ s'.locals = s.locals ∧ s'.ro = s.ro := by
  obtain ⟨s', hcall, hmem, hlocals, hro'⟩ :=
    emit_call_vars_exs s outL kb lA lB lC ob k a b c oblk lout la lb lc
      hne hob hkb hk hlen ha hb hc hro
  refine ⟨s', hcall, ?_, ?_, hro'⟩
  · rw [hmem, Mem.upd_ne _ _ (Ne.symm hKb), Mem.upd_ne _ _ (Ne.symm hOb)]
  · exact funext hlocals

/-- `emit` changes only the output block and its counter: every other block is
    framed.  This is the general form of `emit_call_vars_frame`. -/
theorem emit_call_vars_blocks_frame (s : State) (outL kb lA lB lC ob k a b c : Nat)
    (oblk : Block)
    (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a))
    (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) :
    ∃ s', ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit [(.var outL), (.const (.ptr kb 0)),
          (.var lA), (.var lB), (.var lC)]) .normal s' ∧
      (∀ x, x ≠ ob → x ≠ kb → s'.mem x = s.mem x) := by
  obtain ⟨s', hcall, hmem, -, -⟩ :=
    emit_call_vars_exs s outL kb lA lB lC ob k a b c oblk lout la lb lc
      hne hob hkb hk hlen ha hb hc hro
  refine ⟨s', hcall, fun x hx hxk => ?_⟩
  rw [hmem]
  simp [Mem.upd, hx, hxk]

/-- Emit one local-index triangle while extending `OutCells` and preserving
    the shared loop scratch block in the same generated-call execution. -/
theorem emit_call_vars_outcells_frame (s : State)
    (outL kb lA lB lC ob k a b c scratch : Nat) (ts : List Tri) (oblk : Block)
    (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a))
    (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k)) (hklen : k = ts.length)
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hout : OutCells oblk 0 ts) (hro : s.ro = false)
    (hOb : ob ≠ scratch) (hKb : kb ≠ scratch) :
    ∃ s' out',
      ExS Gen.prog s
        (.call none Gen.fid_tobj_tess_emit
          [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)])
        .normal s' ∧
      s'.mem ob = some out' ∧
      s'.mem kb = some (encodeLE 4 (k + 1)) ∧
      OutCells out' 0 (ts ++ [(a, b, c)]) ∧
      s'.mem scratch = s.mem scratch ∧ s'.locals = s.locals ∧ s'.ro = s.ro ∧
      (∀ x, x ≠ ob → x ≠ kb → s'.mem x = s.mem x) ∧
      out'.length = oblk.length := by
  obtain ⟨s', hcall, hmem, hlocals, hro'⟩ :=
    emit_call_vars_exs s outL kb lA lB lC ob k a b c oblk lout la lb lc
      hne hob hkb hk hlen ha hb hc hro
  let out' := splice oblk (12 * k)
    (encodeLE 4 a ++ encodeLE 4 b ++ encodeLE 4 c)
  have hOutMem : s'.mem ob = some out' := by
    rw [hmem, Mem.upd_ne _ _ hne, Mem.upd_same]
    dsimp [out']
    rw [triple_splice oblk (12 * k) a b c (by omega)]
  have hCells : OutCells out' 0 (ts ++ [(a, b, c)]) := by
    dsimp [out']
    rw [hklen]
    rw [← triple_splice oblk (12 * ts.length) a b c (by omega)]
    simpa only [Nat.zero_add] using
      OutCells_append oblk 0 ts (a, b, c) hout (by omega)
  have hCounter : s'.mem kb = some (encodeLE 4 (k + 1)) := by
    rw [hmem, Mem.upd_same]
  refine ⟨s', out', hcall, hOutMem, hCounter, hCells, ?_, funext hlocals, hro', ?_, ?_⟩
  · rw [hmem, Mem.upd_ne _ _ (Ne.symm hKb), Mem.upd_ne _ _ (Ne.symm hOb)]
  · intro x hx hxk
    rw [hmem]
    simp [Mem.upd, hx, hxk]
  · dsimp [out']
    apply splice_length
    simp only [List.length_append, encodeLE_length]
    omega

/-- Output accounting for loop3: the emitted triple sequence, its cell block,
    and the generated local-2 pointer remain in step with the counter block. -/
def L3OutputState (st : State) (ob k : Nat) (ts : List Tri) : Prop :=
  st.locals 2 = some (.ptr ob 0) ∧
  (∃ out, st.mem ob = some out ∧ OutCells out 0 ts) ∧
  st.mem 1004 = some (encodeLE 4 k) ∧ k = ts.length

/-- The output component of the outer Loop3 invariant. The fixed allocation
    remains large enough for the complete `n - 2` triangle result, while `k`
    and `remaining` account for the emitted and unprocessed ring vertices. -/
def L3OutputBudgetState (st : State) (ob n remaining k : Nat)
    (ts : List Tri) : Prop :=
  L3OutputState st ob k ts ∧ k + remaining = n ∧
  (∀ out, st.mem ob = some out → 12 * (n - 2) ≤ out.length)

/-- Every output triangle refers only to corners of the original polygon. -/
def L3TriangleCornersValid (n : Nat) (ts : List Tri) : Prop :=
  ∀ t, t ∈ ts → t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n

/-- The generated `tobj_tess_run2d` tail after loop3: load the three remaining
    ring vertices, append their triangle, and leave status handling to the
    caller's following return statement. -/
def l3Run2dFinalEmit : Stmt :=
  .seq (.set 30 (.var 16))
    (.seq (.set 31 (.load (.int u32)
        (.index (.load .ptr (.field (.var 0) 8)) (.var 30) 4)))
      (.seq (.set 32 (.load (.int u32)
          (.index (.load .ptr (.field (.var 0) 8)) (.var 31) 4)))
        (.call none Gen.fid_tobj_tess_emit
          [(.var 2), (.const (.ptr 1004 0)), (.var 30), (.var 31), (.var 32)])))

/-- Exact right-associated caller tail, including the final return. -/
def l3Run2dFinalEmitRet : Stmt :=
  .seq (.set 30 (.var 16))
    (.seq (.set 31 (.load (.int u32)
        (.index (.load .ptr (.field (.var 0) 8)) (.var 30) 4)))
      (.seq (.set 32 (.load (.int u32)
          (.index (.load .ptr (.field (.var 0) 8)) (.var 31) 4)))
        (.seq (.call none Gen.fid_tobj_tess_emit
          [(.var 2), (.const (.ptr 1004 0)), (.var 30), (.var 31), (.var 32)])
          (.ret (some (.var 14))))))

/-- From an exit Loop3 state with three live vertices, execute the caller's
    final load-and-emit sequence and append the last triangle to `OutCells`. -/
theorem l3Run2dFinalEmit_exs (st : State)
    (sb po no vo ro n ob : Nat) (X Y NX PV : Nat → Nat)
    (R : List Nat) (cur guard relax k : Nat) (ts : List Tri)
    (F : Nat → Bool) (blk : Block) (wd ed : Nat) (status : Val)
    (hState : L3LoopState st sb po no vo ro n 3 cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hBudget : L3OutputBudgetState st ob n 3 k ts)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (hStatus : st.locals 14 = some status)
    (hro : st.ro = false)
    (hNXBound : ∀ i, i < n → NX i < 4294967296)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) :
    ∃ sf, ExS Gen.prog st l3Run2dFinalEmit .normal sf ∧
      L3OutputState sf ob (k + 1) (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      sf.locals 14 = st.locals 14 ∧ sf.ro = false ∧
      ExS Gen.prog st l3Run2dFinalEmitRet (.ret (some status)) sf ∧
      (∀ x, x ≠ ob → x ≠ 1004 → sf.mem x = st.mem x) := by
  rcases hState with ⟨blkState, hmemState, hFull, h15, h16, h17, h18⟩
  have hblkEq : blkState = blk := Option.some.inj (hmemState.symm.trans hblk)
  subst blkState
  rcases hFull with ⟨⟨_hPoints, ⟨hCells, hCount⟩⟩, _hBits⟩
  rcases hCount with ⟨hRing, hRemainingEq, _hRemainingBound⟩
  have hRingLen : R.length = 3 := by omega
  rcases hRing with ⟨hCycle, hNodup, hRingBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hRingBound, hClose, hPmem, hPS, hSP⟩
  have hRingLen1 : 1 ≤ R.length := by omega
  have hRingLen2 : 2 ≤ R.length := by omega
  have hData := RingInv_data ring hRingLen1
  have hCurMem : cur ∈ R := by rw [hData]; simp
  have hNextMem := RingInv.succ_mem ring hRingLen2 cur hCurMem
  have hNextNextMem := RingInv.succ_mem ring hRingLen2 (NX cur) hNextMem
  have hCurLt : cur < n := hRingBound cur hCurMem
  have hNextLt : NX cur < n := hRingBound (NX cur) hNextMem
  have hNextNextLt : NX (NX cur) < n := hRingBound (NX (NX cur)) hNextNextMem
  have hCurCell := hCells.1 cur hCurLt
  have hNextCell := hCells.1 (NX cur) hNextLt
  have hCurCell' : List.take 4 (List.drop (no + cur * 4) blk) =
      encodeLE 4 (NX cur) := by simpa [Nat.mul_comm] using hCurCell
  have hNextCell' : List.take 4 (List.drop (no + (NX cur) * 4) blk) =
      encodeLE 4 (NX (NX cur)) := by simpa [Nat.mul_comm] using hNextCell
  have hCurLen : no + cur * 4 + 4 ≤ blk.length := by
    have hExtent := hLayout.nextExtent
    omega
  have hNextLen : no + (NX cur) * 4 + 4 ≤ blk.length := by
    have hExtent := hLayout.nextExtent
    omega
  rcases hBudget with ⟨hOutput, hCountBudget, hCapacity⟩
  rcases hOutput with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hKLen⟩
  have hKNext : k + 1 = n - 2 := by omega
  have hEmitIndex : 3 * (k + 1) < 4294967296 := by
    rw [hKNext]
    exact hIndexBudget
  have hEmitCapacity : 12 * (k + 1) ≤ out.length := by
    rw [hKNext]
    exact hCapacity out hOutMem
  have hCurU32 : cur < 4294967296 := by omega
  have hNextU32 : NX cur < 4294967296 := hNXBound cur hCurLt
  have hNextNextU32 : NX (NX cur) < 4294967296 := hNXBound (NX cur) hNextLt
  let s1 : State := { st with locals := st.locals.upd 30 (.int u32 cur) }
  have hSet30 : ExS Gen.prog st (.set 30 (.var 16)) .normal s1 := by
    simpa [s1] using ExS.set (EvE.var h16)
  have h0_1 : s1.locals 0 = some (.ptr sb 0) := by simp [s1, h0]
  have h30_1 : s1.locals 30 = some (.int u32 cur) := by simp [s1]
  have hLoad31 : EvE Gen.prog s1
      (.load (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 30) 4))
      (.int u32 (NX cur)) := by
    exact l3_load_arr st.mem sb sb no 8 blk blk NX cur 30 s1 hblk
      (by have := hLayout.workLength; omega) hLayout.nextPtr hbase
      hLayout.nextOffset hblk hCurLen hCurCell'
      hNextU32 rfl h0_1 h30_1
  let s2 : State := { s1 with locals := s1.locals.upd 31 (.int u32 (NX cur)) }
  have hSet31 : ExS Gen.prog s1 (.set 31
      (.load (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 30) 4)))
      .normal s2 := by
    simpa [s2] using ExS.set hLoad31
  have h0_2 : s2.locals 0 = some (.ptr sb 0) := by simp [s2, s1, h0]
  have h31_2 : s2.locals 31 = some (.int u32 (NX cur)) := by simp [s2]
  have hLoad32 : EvE Gen.prog s2
      (.load (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 31) 4))
      (.int u32 (NX (NX cur))) := by
    have hBlkMem : s2.mem sb = some blk := by simpa [s2, s1] using hblk
    exact l3_load_arr st.mem sb sb no 8 blk blk NX (NX cur) 31 s2 hblk
      (by have := hLayout.workLength; omega) hLayout.nextPtr hbase
      hLayout.nextOffset hblk hNextLen hNextCell'
      hNextNextU32 rfl h0_2 h31_2
  let s3 : State := { s2 with locals := s2.locals.upd 32 (.int u32 (NX (NX cur))) }
  have hSet32 : ExS Gen.prog s2 (.set 32
      (.load (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 31) 4)))
      .normal s3 := by
    simpa [s3] using ExS.set hLoad32
  have h30_3 : s3.locals 30 = some (.int u32 cur) := by simp [s3, s2, s1]
  have h31_3 : s3.locals 31 = some (.int u32 (NX cur)) := by simp [s3, s2]
  have h32_3 : s3.locals 32 = some (.int u32 (NX (NX cur))) := by simp [s3]
  obtain ⟨sf, out', hEmit, hOutMem', hCounter', hOutCells', _hScratch,
      hLocals, hro', hFrameLen⟩ :=
    emit_call_vars_outcells_frame s3 2 1004 30 31 32 ob k cur (NX cur)
      (NX (NX cur)) sb (ts) out hOutLocal h30_3 h31_3 h32_3
      hObCounter hOutMem hCounter hKLen hEmitIndex hEmitCapacity
      hCurU32 hNextU32 hNextNextU32 hOutCells hro hObScratch hCounterScratch
  have hOutputFinal : L3OutputState sf ob (k + 1)
      (ts ++ [(cur, NX cur, NX (NX cur))]) := by
    refine ⟨?_, ⟨out', hOutMem', hOutCells'⟩, hCounter', ?_⟩
    · calc
        sf.locals 2 = s3.locals 2 := congrArg (fun ls : Locals => ls 2) hLocals
        _ = some (.ptr ob 0) := by simpa [s3, s2, s1] using hOutLocal
    · rw [hKLen]
      simp
  have hStatusFrame : sf.locals 14 = st.locals 14 := by
    calc
      sf.locals 14 = s3.locals 14 := congrArg (fun ls : Locals => ls 14) hLocals
      _ = st.locals 14 := by simp [s3, s2, s1]
  have hRun : ExS Gen.prog st l3Run2dFinalEmit .normal sf := by
    unfold l3Run2dFinalEmit
    exact ExS.seq hSet30 (ExS.seq hSet31 (ExS.seq hSet32 hEmit))
  have hStatusFinal : sf.locals 14 = some status := by
    rw [hStatusFrame]
    exact hStatus
  have hReturn : ExS Gen.prog sf (.ret (some (.var 14)))
      (.ret (some status)) sf := ExS.ret (EvE.var hStatusFinal)
  have hRunFlat : ExS Gen.prog st l3Run2dFinalEmitRet
      (.ret (some status)) sf := by
    unfold l3Run2dFinalEmitRet
    exact ExS.seq hSet30 (ExS.seq hSet31 (ExS.seq hSet32 (ExS.seq hEmit hReturn)))
  exact ⟨sf, hRun, hOutputFinal, hStatusFrame,
    hro'.trans (by simp [s3, s2, s1, hro]), hRunFlat,
    fun x hx hxk => (hFrameLen.1 x hx hxk).trans (by simp [s3, s2, s1])⟩

/-- A measured body outcome preserves the fixed output allocation length. -/
theorem l3OutputCapacity_transport (st sf : State) (ob n : Nat)
    (hCapacity : ∀ out, st.mem ob = some out → 12 * (n - 2) ≤ out.length)
    (hSameLength : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length) :
    ∀ out, sf.mem ob = some out → 12 * (n - 2) ≤ out.length := by
  rcases hSameLength with ⟨before, after, hBefore, hAfter, hLength⟩
  intro out hOut
  have hOutEq : out = after := Option.some.inj (hOut.symm.trans hAfter)
  subst out
  simpa [hLength] using hCapacity before hBefore

/-- A full-triangulation output budget supplies the one-emission bounds needed
    by the measured body at every active loop iteration. The count equation
    tracks one emitted triangle per removed ring vertex; while the loop is
    active, the remaining ring has at least four vertices, so the current
    output plus its next triangle fits within the final `n - 2` triangle
    budget (including the final triangle emitted after loop3). -/
theorem l3OutputBudget_body_bounds (st : State)
    (ob k n remaining : Nat) (ts : List Tri)
    (hOutput : L3OutputState st ob k ts)
    (hCount : k + remaining = n)
    (hActive : 3 < remaining)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hCapacity : ∀ out, st.mem ob = some out →
      12 * (n - 2) ≤ out.length) :
    3 * (k + 1) < 4294967296 ∧
      (∀ out, st.mem ob = some out → OutCells out 0 ts →
        12 * (k + 1) ≤ out.length) := by
  have hn : 2 ≤ n := by omega
  have hNextCount : k + 1 ≤ n - 2 := by omega
  constructor
  · have hMul : 3 * (k + 1) ≤ 3 * (n - 2) := Nat.mul_le_mul_left 3 hNextCount
    omega
  · intro out hMem _hCells
    have hMul : 12 * (k + 1) ≤ 12 * (n - 2) := Nat.mul_le_mul_left 12 hNextCount
    exact Nat.le_trans hMul (hCapacity out hMem)

/-- Extract the classifier's one-emission bounds directly from the output
    component of the outer-loop invariant. -/
theorem l3OutputBudgetState_body_bounds (st : State)
    (ob n remaining k : Nat) (ts : List Tri)
    (hBudget : L3OutputBudgetState st ob n remaining k ts)
    (hActive : 3 < remaining) (hIndexBudget : 3 * (n - 2) < 4294967296) :
    3 * (k + 1) < 4294967296 ∧
      (∀ out, st.mem ob = some out → OutCells out 0 ts →
        12 * (k + 1) ≤ out.length) := by
  exact l3OutputBudget_body_bounds st ob k n remaining ts hBudget.1
    hBudget.2.1 hActive hIndexBudget hBudget.2.2

/-- Clipping preserves the output/ring budget when it emits one triangle and
    removes one vertex from the active ring. -/
theorem l3OutputBudget_clip_step (k remaining n : Nat)
    (hCount : k + remaining = n) (hActive : 0 < remaining) :
    (k + 1) + (remaining - 1) = n := by omega

/-- Search advance and relax retry preserve the output/ring budget because
    neither branch emits a triangle nor removes a ring vertex. -/
theorem l3OutputBudget_scan_step (k remaining n : Nat)
    (hCount : k + remaining = n) :
    k + remaining = n := hCount

/-- The forced clip head loads the predecessor and successor at the already
    advanced cursor. This composes those generated loads with the loop and
    output invariants, framing the locals and memory used by clip emission. -/
theorem l3Pre_ring_head_outputstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k wd ed : Nat)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (ts : List Tri)
    (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hn32 : n < 4294967296)
    (hactive : 3 < remaining)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed)) (l8 : st.locals 8 = some (.f64 wd)) :
    ∃ s1 s2, ExS Gen.prog st l3S0 .normal s1 ∧
      ExS Gen.prog s1 l3S1 .normal s2 ∧
      s1.locals 19 = some (.int u32 (PV cur)) ∧
      s2.locals 20 = some (.int u32 (NX cur)) ∧
      s2.locals 19 = s1.locals 19 ∧ s2.locals 16 = st.locals 16 ∧
      PV cur < n ∧ cur < n ∧ NX cur < n ∧
      L3LoopState s2 sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      L3OutputState s2 ob k ts ∧
      s2.locals 0 = st.locals 0 ∧ s2.locals 6 = st.locals 6 ∧
      s2.locals 8 = st.locals 8 ∧ s2.ro = st.ro ∧ s2.mem = st.mem := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have heq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s1, s2, hfirst, hsecond, h19, h20, hprevLt, hcurLt, hnextLt,
      hs1, hs2, hState2, hmemFrame⟩ :=
    l3Pre_ring_head_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hn32 hactive l0
  subst s1
  subst s2
  let s1 : State := { st with locals := st.locals.upd 19 (.int u32 (PV cur)) }
  let s2 : State := { s1 with locals := s1.locals.upd 20 (.int u32 (NX cur)) }
  rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hLength⟩
  have hOutput2 : L3OutputState s2 ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hLength⟩
    · simpa [s2, s1, Locals.upd] using hLocal2
    · simpa [s2, s1] using hOutMem
    · simpa [s2, s1] using hCounter
  exact ⟨s1, s2, hfirst, hsecond, h19, h20,
    (by simp [s2, s1, Locals.upd]), (by simp [s2, s1, Locals.upd]),
    hprevLt, hcurLt, hnextLt,
    hState2, hOutput2,
    (by simp [s2, s1, Locals.upd]),
    (by simp [s2, s1, Locals.upd]),
    (by simp [s2, s1, Locals.upd]), rfl, hmemFrame⟩

/-- The degenerate clip decision changes only the flag/status locals. It
    preserves both loop state and the output accounting invariant. -/
theorem l3S9_deg_outputstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (ts : List Tri)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hOutput : L3OutputState st ob k ts)
    (hle : EvE Gen.prog st l3Le (boolVal true)) :
    ∃ sf, ExS Gen.prog st l3Decision .normal sf ∧
      sf.locals 27 = some (.int IntTy.i32 1) ∧
      sf.mem = st.mem ∧ sf.ro = st.ro ∧ sf.locals 2 = st.locals 2 ∧
      L3LoopState sf sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      L3OutputState sf ob k ts ∧
      (∀ i, i ≠ 14 → i ≠ 27 → sf.locals i = st.locals i) := by
  obtain ⟨sf, hrun, h27, _h14, hmem, hro, hlocal2, hLoop, hFrames⟩ :=
    l3S9_deg_loopstate_exs st sb po no vo ro n remaining cur guard relax R
      X Y NX PV F hState hle
  rcases hOutput with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hLen⟩
  have hOutputFinal : L3OutputState sf ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hLen⟩
    · rw [hlocal2]
      exact hOutLocal
    · rw [hmem]
      exact hOutMem
    · rw [hmem]
      exact hCounter
  exact ⟨sf, hrun, h27, hmem, hro, hlocal2, hLoop, hOutputFinal, hFrames⟩

/-- The generated loop3 prefix computes the turn geometry without changing
    output buffers or their counter, so output accounting is ready at the
    decision state. -/
theorem l3Pre_points_outputstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (ts : List Tri)
    (blk : Block) (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hOutput : L3OutputState st ob k ts)
    (hblk : st.mem sb = some blk) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (wd ed : Nat) (hRelaxBound : relax < 2147483648)
    (l8 : st.locals 8 = some (.f64 wd)) (l6 : st.locals 6 = some (.f64 ed))
    (l0 : st.locals 0 = some (.ptr sb 0)) :
    ∃ s9, ExS Gen.prog st l3PreS0To8 .normal s9 ∧
      L3LoopState s9 sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
      L3OutputState s9 ob k ts := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, _, _, _, _, hState9, _, _, _, _, _, _, _, hmemStages,
      hLocalFrame⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmem, _hStages⟩
  rcases hLocalFrame with ⟨hLocal2, _hRO, _hLocal6⟩
  rcases hOutput with ⟨hOutputLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hLen⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hLen⟩
    · rw [hLocal2]
      exact hOutputLocal2
    · rw [hmem]
      exact hOutMem
    · rw [hmem]
      exact hCounter
  exact ⟨s9, hPrefix, hState9, hOutput9⟩

/-- The generated clip emission appends `(prev,cur,next)` to the output
    accounting state and frames the loop's shared scratch block. -/
theorem l3Clip_emit_outstate_exs (st : State)
    (sb ob k prev cur next : Nat) (ts : List Tri) (out : Block)
    (hOutput : L3OutputState st ob k ts)
    (h19 : st.locals 19 = some (.int u32 prev))
    (h16 : st.locals 16 = some (.int u32 cur))
    (h20 : st.locals 20 = some (.int u32 next))
    (hprev : prev < 4294967296) (hcur : cur < 4294967296)
    (hnext : next < 4294967296)
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ out.length)
    (hro : st.ro = false) (hob : ob ≠ 1004)
    (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hOutMem : st.mem ob = some out) (hOutCells : OutCells out 0 ts) :
    ∃ sf,
      ExS Gen.prog st
        (.call none Gen.fid_tobj_tess_emit
          [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)])
        .normal sf ∧
      L3OutputState sf ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      sf.mem sb = st.mem sb ∧ sf.locals = st.locals ∧ sf.ro = st.ro ∧
      (∀ x, x ≠ ob → x ≠ 1004 → sf.mem x = st.mem x) ∧
      (∃ out', sf.mem ob = some out' ∧ out'.length = out.length) := by
  rcases hOutput with ⟨hLocal2, hOutState, hCounter, hklen⟩
  obtain ⟨sf, out', hEmit, hMemOut, hMemCounter, hCells,
    hMemScratch, hLocals, hRO, hBlockFrame, hOutLen⟩ :=
    emit_call_vars_outcells_frame st 2 1004 19 16 20 ob k prev cur next sb ts out
      hLocal2 h19 h16 h20 hob hOutMem hCounter hklen hk hlen
      hprev hcur hnext hOutCells hro hObScratch hCounterScratch
  have hLocal2' : sf.locals 2 = some (.ptr ob 0) := by rw [hLocals]; exact hLocal2
  exact ⟨sf, hEmit, ⟨hLocal2', ⟨out', hMemOut, hCells⟩,
    hMemCounter, by simp [hklen]⟩, hMemScratch, hLocals, hRO,
    hBlockFrame, ⟨out', hMemOut, hOutLen⟩⟩

/-! ## Ring-array address evaluation -/

/-- The address `&w->arr[i]` for the array reached through field `fld`. -/
theorem l3_idx_arr (m : Mem) (wb b o fld : Nat) (wblk blk : Block)
    (i src : Nat) (st : State)
    (hw : m wb = some wblk) (hfld : fld + 8 ≤ wblk.length)
    (hc : (wblk.drop fld).take 8 = encodeLE 8 (ptrPack (.ptr b o)))
    (hb : b < 4294967295) (ho : o < 4294967296)
    (hblk : m b = some blk) (hl : o + i * 4 + 4 ≤ blk.length)
    (hsm : st.mem = m) (l0 : st.locals 0 = some (.ptr wb 0))
    (ls : st.locals src = some (.int ⟨32, false⟩ i)) :
    EvE Gen.prog st (.index (.load .ptr (.field (.var 0) fld)) (.var src) 4)
      (.ptr b (o + i * 4)) := by
  have hwst : st.mem wb = some wblk := by rw [hsm]; exact hw
  have hbst : st.mem b = some blk := by rw [hsm]; exact hblk
  have hf : EvE Gen.prog st (.field (.var 0) fld) (.ptr wb fld) :=
    fa_at st (.var 0) wb fld wblk (EvE.var l0) hwst (by omega)
  have hld : load st.mem .ptr (.ptr wb fld) = .ok (.ptr b o) :=
    load_ptr_at_drop st.mem wb fld wblk b o hwst hb ho hfld hc
  have hp : EvE Gen.prog st (.load .ptr (.field (.var 0) fld)) (.ptr b o) :=
    EvE.load hf hld
  exact EvE.index hp (EvE.var ls) (by
    rw [if_neg (by decide)]
    unfold ptrAddN
    simp only [hbst]
    rw [if_pos (by omega), Nat.mul_comm])

/-- Instantiate the generic ring-store rule for the actual generated array
    expression `w->field[index]` and a value held in a local. -/
theorem l3_field_store_exs (st : State) (wb sb ownBase otherO ownO fld idxL valL : Nat)
    (n j v : Nat) (wblk blk : Block) (NX OTH : Nat → Nat)
    (hw : st.mem wb = some wblk) (hwl : fld + 8 ≤ wblk.length)
    (hptr : (wblk.drop fld).take 8 = encodeLE 8 (ptrPack (.ptr sb ownBase)))
    (hsb : sb < 4294967295) (hbase : ownBase < 4294967296)
    (hblk : st.mem sb = some blk) (hidx : st.locals idxL = some (.int u32 j))
    (hval : st.locals valL = some (.int u32 v))
    (hzero : st.locals 0 = some (.ptr wb 0)) (hro : st.ro = false)
    (hBounds : ownO + 4 * n ≤ blk.length) (hOtherBounds : otherO + 4 * n ≤ blk.length)
    (hOwn : ∀ i, i < n → List.take 4 (List.drop (ownO + 4 * i) blk) = encodeLE 4 (NX i))
    (hOther : ∀ i, i < n → List.take 4 (List.drop (otherO + 4 * i) blk) = encodeLE 4 (OTH i))
    (hj : j < n) (hOffset : ownBase = ownO)
    (hIndexBounds : ownBase + 4 * j + 4 ≤ blk.length)
    (hDisjoint : ∀ i, i < n →
      otherO + 4 * i + 4 ≤ ownO + 4 * j ∨ ownO + 4 * j + 4 ≤ otherO + 4 * i) :
    ∃ sf, ExS Gen.prog st
        (.store (.int u32)
          (.index (.load .ptr (.field (.var 0) fld)) (.var idxL) 4) (.var valL)) .normal sf ∧
      sf.mem sb = some (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4)) ∧
      RingCells (blk.take (ownO + 4 * j) ++ encodeLE 4 v ++ blk.drop (ownO + 4 * j + 4))
        ownO otherO n (fun i => if i = j then v else NX i) OTH ∧
      sf.ro = st.ro ∧ sf.locals = st.locals ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  have hIdxLen : ownBase + j * 4 + 4 ≤ blk.length := by omega
  have hAddr := l3_idx_arr st.mem wb sb ownBase fld wblk blk j idxL st hw hwl hptr
    hsb hbase hblk hIdxLen rfl hzero hidx
  rw [hOffset] at hAddr
  rw [Nat.mul_comm j 4] at hAddr
  exact l3_ring_store_exs st
    (.index (.load .ptr (.field (.var 0) fld)) (.var idxL) 4) (.var valL)
    sb ownO otherO n j v blk NX OTH hAddr (EvE.var hval) hblk hBounds
    hOtherBounds hro hOwn hOther hj hDisjoint

/-- Concrete `nxt[prev] := next` link update used by the clip branch. -/
theorem l3_store_nxt_exs (st : State) (wb sb no vo n prev next : Nat)
    (wblk blk : Block) (NX PV : Nat → Nat)
    (hw : st.mem wb = some wblk) (hwl : 16 ≤ wblk.length)
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)))
    (hsb : sb < 4294967295) (hno : no < 4294967296)
    (hblk : st.mem sb = some blk)
    (h19 : st.locals 19 = some (.int u32 prev))
    (h20 : st.locals 20 = some (.int u32 next))
    (h0 : st.locals 0 = some (.ptr wb 0)) (hro : st.ro = false)
    (hN : no + 4 * n ≤ blk.length) (hV : vo + 4 * n ≤ blk.length)
    (hNX : ∀ i, i < n → List.take 4 (List.drop (no + 4 * i) blk) = encodeLE 4 (NX i))
    (hPV : ∀ i, i < n → List.take 4 (List.drop (vo + 4 * i) blk) = encodeLE 4 (PV i))
    (hp : prev < n) (hnv : next < 4294967296) (hsep : no + 4 * n ≤ vo) :
    ∃ sf, ExS Gen.prog st
        (.store (.int u32)
          (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20)) .normal sf ∧
      sf.mem sb = some (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4)) ∧
      (RingCells (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4))
        no vo n (fun i => if i = prev then next else NX i) PV) ∧
      sf.ro = st.ro ∧ sf.locals = st.locals ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  have hdis : ∀ i, i < n → vo + 4 * i + 4 ≤ no + 4 * prev ∨
      no + 4 * prev + 4 ≤ vo + 4 * i := by
    intro i hi
    right
    have : prev + 1 ≤ n := by omega
    omega
  exact l3_field_store_exs st wb sb no vo no 8 19 20 n prev next wblk blk NX PV
    hw hwl hc8 hsb hno hblk h19 h20 h0 hro hN hV hNX hPV hp rfl
    (by omega) hdis

/-- Derive the clip branch's first link store directly from the runtime ring
    invariant and work layout. The intermediate state has the updated `nxt`
    cells while `prv` remains framed. -/
theorem l3Clip_nxt_store_from_loopstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax prev next : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hro : st.ro = false) (h0 : st.locals 0 = some (.ptr sb 0))
    (h19 : st.locals 19 = some (.int u32 prev))
    (h20 : st.locals 20 = some (.int u32 next))
    (hprev : prev = PV cur) (hnext : next = NX cur)
    (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hsep : no + 4 * n ≤ vo) (hsb : sb < 4294967295)
    (hblk : st.mem sb = some blk) :
    ∃ sf, ExS Gen.prog st
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
          (.var 20)) .normal sf ∧
      sf.mem sb = some
        (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4)) ∧
      RingCells
        (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4))
        no vo n (fun i => if i = prev then next else NX i) PV ∧
      sf.locals = st.locals ∧ sf.ro = false ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  rcases hState with ⟨blkState, hmemState, hFull, _, _, _, _⟩
  have hBlkEq : blkState = blk := Option.some.inj (hmemState.symm.trans hblk)
  subst blkState
  have hblkState : st.mem sb = some blk := hblk
  rcases hFull with ⟨⟨_, ⟨hCells, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hdata := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hdata]; simp
  have hprevMem : PV cur ∈ R := hPmem cur hCurMem
  have hnextMem : NX cur ∈ R := RingInv.succ_mem ring hLen cur hCurMem
  have hprevLt : prev < n := by rw [hprev]; exact hBound (PV cur) hprevMem
  have hnextLt : next < n := by rw [hnext]; exact hBound (NX cur) hnextMem
  have hWorkLen : 16 ≤ blk.length := Nat.le_trans (by decide) hLayout.workLength
  obtain ⟨sf, hstore, hmem, hcells, hro', hlocals, hframe⟩ :=
    l3_store_nxt_exs st sb sb no vo n prev next blk blk NX PV hblkState
      hWorkLen hLayout.nextPtr hsb hLayout.nextOffset hblkState
      h19 h20 h0 hro hLayout.nextExtent hLayout.prevExtent hCells.1 hCells.2
      hprevLt (by omega) hsep
  exact ⟨sf, hstore, hmem, hcells, hlocals, hro'.trans hro, hframe⟩

/-- Compose a successful clip emission and the generated first ring-link store
    directly from loop3's ring and output invariants. The result advances the
    output triple sequence and exposes the intermediate `nxt` cell update. -/
theorem l3Clip_emit_nxt_from_loopstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k prev next : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hOutput : L3OutputState st ob k ts)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hro : st.ro = false) (h0 : st.locals 0 = some (.ptr sb 0))
    (h19 : st.locals 19 = some (.int u32 prev))
    (h16 : st.locals 16 = some (.int u32 cur))
    (h20 : st.locals 20 = some (.int u32 next))
    (hprev : prev = PV cur) (hnext : next = NX cur)
    (hk : 3 * (k + 1) < 4294967296) (hlen : ∀ out, st.mem ob = some out →
      OutCells out 0 ts → 12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) (hsep : no + 4 * n ≤ vo)
    (hnSigned : n < 2147483648) (hactive : 3 < remaining)
    (hsb : sb < 4294967295) :
    ∃ sEmit sNext blkN,
      ExS Gen.prog st
        (.call none 27 [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)])
        .normal sEmit ∧
      sEmit.mem sb = st.mem sb ∧ sEmit.locals = st.locals ∧
      sEmit.ro = st.ro ∧
      L3OutputState sEmit ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      ExS Gen.prog sEmit
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
          (.var 20)) .normal sNext ∧
      sNext.mem sb = some blkN ∧
      blkN = blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4) ∧
      RingCells blkN no vo n (fun i => if i = prev then next else NX i) PV ∧
      L3OutputState sNext ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sNext.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      sNext.locals = st.locals ∧ sNext.ro = false ∧
      (∀ b, b ≠ sb → sNext.mem b = sEmit.mem b) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sNext.mem b = st.mem b) := by
  rcases hState with ⟨blkState, hmemState, hFull, h15, h16State, h17, h18⟩
  have hBlkEq : blkState = blk := Option.some.inj (hmemState.symm.trans hblk)
  subst blkState
  have hFullRaw := hFull
  rcases hFull with ⟨⟨_, ⟨hCells, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hdata := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hdata]; simp
  have hprevMem : PV cur ∈ R := hPmem cur hCurMem
  have hnextMem : NX cur ∈ R := RingInv.succ_mem ring hLen cur hCurMem
  have hprevLt : prev < n := by rw [hprev]; exact hBound (PV cur) hprevMem
  have hcurLt : cur < n := hBound cur hCurMem
  have hnextLt : next < n := by rw [hnext]; exact hBound (NX cur) hnextMem
  rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hklen⟩
  obtain ⟨sEmit, hEmit, hOutStateEmit, hMemScratch, hLocalsEmit, hROEmit,
    hEmitFrame, hOutLenEmit⟩ :=
    l3Clip_emit_outstate_exs st sb ob k prev cur next ts out
      ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hklen⟩
      h19 h16 h20 (by omega) (by omega) (by omega) hk
      (hlen out hOutMem hOutCells) hro hob hObScratch hCounterScratch
      hOutMem hOutCells
  have hmemEmit : sEmit.mem sb = some blk := by rw [hMemScratch]; exact hmemState
  have hStateEmit : L3LoopState sEmit sb po no vo ro n remaining cur guard relax R
      X Y NX PV F := by
    refine ⟨blk, hmemEmit, hFullRaw, ?_, ?_, ?_, ?_⟩
    · rw [hLocalsEmit]; exact h15
    · rw [hLocalsEmit]; exact h16State
    · rw [hLocalsEmit]; exact h17
    · rw [hLocalsEmit]; exact h18

  have hroEmit : sEmit.ro = false := hROEmit.trans hro
  have h0Emit : sEmit.locals 0 = some (.ptr sb 0) := by rw [hLocalsEmit]; exact h0
  have h19Emit : sEmit.locals 19 = some (.int u32 prev) := by rw [hLocalsEmit]; exact h19
  have h20Emit : sEmit.locals 20 = some (.int u32 next) := by rw [hLocalsEmit]; exact h20
  obtain ⟨sNext, hStore, hmemNext, hCellsNext, hLocalsNext, hroNext, hFrameNext⟩ :=
    l3Clip_nxt_store_from_loopstate_exs sEmit sb po no vo ro n remaining cur guard relax
      prev next R X Y NX PV F blk hStateEmit hLayout hroEmit h0Emit h19Emit h20Emit
      hprev hnext hnSigned hactive hsep hsb hmemEmit
  rcases hOutStateEmit with ⟨hLocal2Emit, ⟨outEmit, hMemOutEmit, hCellsEmit⟩,
    hCounterEmit, hKEmit⟩
  rcases hOutLenEmit with ⟨outEmit', hMemOutEmit', hLenEmit'⟩
  have hOutEmitEq : outEmit' = outEmit := Option.some.inj (hMemOutEmit'.symm.trans hMemOutEmit)
  have hLenEmit : outEmit.length = out.length := by rw [← hOutEmitEq]; exact hLenEmit'
  have hOutputEmit : L3OutputState sEmit ob (k + 1) (ts ++ [(prev, cur, next)]) :=
    ⟨hLocal2Emit, ⟨outEmit, hMemOutEmit, hCellsEmit⟩, hCounterEmit, hKEmit⟩
  have hLocal2Next : sNext.locals 2 = some (.ptr ob 0) := by
    rw [hLocalsNext, hLocalsEmit]
    exact hLocal2
  have hOutMemNext : sNext.mem ob = some outEmit := by
    rw [hFrameNext ob hObScratch]
    exact hMemOutEmit
  have hCounterNext : sNext.mem 1004 = some (encodeLE 4 (k + 1)) := by
    rw [hFrameNext 1004 hCounterScratch]
    exact hCounterEmit
  have hOutputNext : L3OutputState sNext ob (k + 1) (ts ++ [(prev, cur, next)]) := by
    exact ⟨hLocal2Next, ⟨outEmit, hOutMemNext, hCellsEmit⟩,
      hCounterNext, by simp [hklen]⟩
  have hOutputLenNext : ∃ outBefore outAfter, st.mem ob = some outBefore ∧
      sNext.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    exact ⟨out, outEmit, hOutMem, hOutMemNext, hLenEmit⟩
  have hFullFrame : ∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sNext.mem b = st.mem b := by
    intro b hbo hbc hbs
    rw [hFrameNext b hbs, hEmitFrame b hbo hbc]
  exact ⟨sEmit, sNext,
    (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4)),
    hEmit, hMemScratch, hLocalsEmit, hROEmit, hOutputEmit,
    hStore, hmemNext, rfl, hCellsNext, hOutputNext, hOutputLenNext,
    hLocalsNext.trans hLocalsEmit, hroNext, hFrameNext, hFullFrame⟩

/-- Compose output emission with the first link update of a clip. -/
theorem l3_emit_nxt_store_exs (s : State)
    (outL kb lA lB lC ob k a b c sb no vo n prev next : Nat)
    (oblk blk : Block) (NX PV : Nat → Nat)
    (lout : s.locals outL = some (.ptr ob 0))
    (la : s.locals lA = some (.int ⟨32, false⟩ a))
    (lb : s.locals lB = some (.int ⟨32, false⟩ b))
    (lc : s.locals lC = some (.int ⟨32, false⟩ c))
    (hne : ob ≠ kb) (hob : s.mem ob = some oblk)
    (hkb : s.mem kb = some (encodeLE 4 k))
    (hk : 3 * (k + 1) < 4294967296) (hlen : 12 * (k + 1) ≤ oblk.length)
    (ha : a < 4294967296) (hb : b < 4294967296) (hc : c < 4294967296)
    (hro : s.ro = false) (hobS : ob ≠ sb) (hkbS : kb ≠ sb)
    (hblk : s.mem sb = some blk) (hwl : 16 ≤ blk.length)
    (hc8 : (blk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)))
    (hsb : sb < 4294967295) (hno : no < 4294967296)
    (h19 : s.locals 19 = some (.int u32 prev))
    (h20 : s.locals 20 = some (.int u32 next))
    (h0 : s.locals 0 = some (.ptr sb 0))
    (hN : no + 4 * n ≤ blk.length) (hV : vo + 4 * n ≤ blk.length)
    (hNX : ∀ i, i < n → List.take 4 (List.drop (no + 4 * i) blk) = encodeLE 4 (NX i))
    (hPV : ∀ i, i < n → List.take 4 (List.drop (vo + 4 * i) blk) = encodeLE 4 (PV i))
    (hp : prev < n) (hn : next < 4294967296) (hsep : no + 4 * n ≤ vo) :
    ∃ s1 sf, ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_emit
        [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)]) .normal s1 ∧
      s1.mem sb = some blk ∧ s1.locals = s.locals ∧ s1.ro = s.ro ∧
      ExS Gen.prog s1
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20))
        .normal sf ∧
      sf.mem sb = some (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4)) ∧
      RingCells (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4))
        no vo n (fun i => if i = prev then next else NX i) PV ∧
      sf.ro = s.ro ∧ sf.locals = s.locals := by
  obtain ⟨s1, hemit, hframe, hlocals, hro1⟩ := emit_call_vars_frame s
    outL kb lA lB lC ob k a b c sb oblk lout la lb lc hne hob hkb hk hlen ha hb hc
    hro hobS hkbS
  have hw1 : s1.mem sb = some blk := by rw [hframe]; exact hblk
  have h191 : s1.locals 19 = some (.int u32 prev) := by rw [hlocals]; exact h19
  have h201 : s1.locals 20 = some (.int u32 next) := by rw [hlocals]; exact h20
  have h01 : s1.locals 0 = some (.ptr sb 0) := by rw [hlocals]; exact h0
  have hro' : s1.ro = false := hro1.trans hro
  obtain ⟨sf, hstore, hmem, hcells, hro2, hlocals2, _hframe2⟩ := l3_store_nxt_exs s1 sb sb no vo n prev next
    blk blk NX PV hw1 hwl hc8 hsb hno hw1 h191 h201 h01 hro' hN hV hNX hPV hp hn hsep
  have hroFinal : sf.ro = s.ro := hro2.trans hro1
  have hlocFinal : sf.locals = s.locals := hlocals2.trans hlocals
  have hframeBlk : s1.mem sb = some blk := by rw [hframe]; exact hblk
  exact ⟨s1, sf, hemit, hframeBlk, hlocals, hro1, hstore, hmem, hcells, hroFinal, hlocFinal⟩

/-- Concrete `prv[next] := prev` link update used by the clip branch. -/
theorem l3_store_prv_exs (st : State) (wb sb no vo n prev next : Nat)
    (wblk blk : Block) (NX PV : Nat → Nat)
    (hw : st.mem wb = some wblk) (hwl : 24 ≤ wblk.length)
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (hsb : sb < 4294967295) (hvo : vo < 4294967296)
    (hblk : st.mem sb = some blk)
    (h19 : st.locals 19 = some (.int u32 prev))
    (h20 : st.locals 20 = some (.int u32 next))
    (h0 : st.locals 0 = some (.ptr wb 0)) (hro : st.ro = false)
    (hN : no + 4 * n ≤ blk.length) (hV : vo + 4 * n ≤ blk.length)
    (hNX : ∀ i, i < n → List.take 4 (List.drop (no + 4 * i) blk) = encodeLE 4 (NX i))
    (hPV : ∀ i, i < n → List.take 4 (List.drop (vo + 4 * i) blk) = encodeLE 4 (PV i))
    (hn : next < n) (hpv : prev < 4294967296) (hsep : no + 4 * n ≤ vo) :
    ∃ sf, ExS Gen.prog st
        (.store (.int u32)
          (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19)) .normal sf ∧
      sf.mem sb = some (blk.take (vo + 4 * next) ++ encodeLE 4 prev ++ blk.drop (vo + 4 * next + 4)) ∧
      (RingCells (blk.take (vo + 4 * next) ++ encodeLE 4 prev ++ blk.drop (vo + 4 * next + 4))
        vo no n (fun i => if i = next then prev else PV i) NX) ∧
      sf.ro = st.ro ∧ sf.locals = st.locals ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  have hdis : ∀ i, i < n → no + 4 * i + 4 ≤ vo + 4 * next ∨
      vo + 4 * next + 4 ≤ no + 4 * i := by
    intro i hi
    left
    have : i + 1 ≤ n := by omega
    omega
  exact l3_field_store_exs st wb sb vo no vo 16 20 19 n next prev wblk blk PV NX
    hw hwl hc16 hsb hvo hblk h20 h19 h0 hro hV hN hPV hNX hn rfl
    (by omega) hdis

/-- Encoding the value of a byte list at its own length reconstructs the list. -/
theorem l3_encodeLE_decodeLE (xs : Block) :
    encodeLE xs.length (decodeLE xs) = xs := by
  induction xs with
  | nil => simp [encodeLE, decodeLE]
  | cons b xs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hmod : (b.toNat + 256 * decodeLE xs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decodeLE xs) / 256 = decodeLE xs := by omega
    change encodeLE (xs.length + 1) (b.toNat + 256 * decodeLE xs) = b :: xs
    rw [show xs.length + 1 = Nat.succ xs.length from rfl]
    simp only [encodeLE]
    rw [hmod, hdiv]
    simp [ih, Nat.toUInt8, hb]

/-- Any allocated block has a well-defined pair of abstract `u32` link maps
    for two in-bounds arrays. This initializes the full-cell invariant without
    assuming anything about the allocator's prior bytes. -/
theorem l3RingCells_of_any_block (blk : Block) (no vo n : Nat)
    (hNo : no + 4 * n ≤ blk.length) (hVo : vo + 4 * n ≤ blk.length) :
    RingCells blk no vo n
      (fun i => decodeLE ((blk.drop (no + 4 * i)).take 4))
      (fun i => decodeLE ((blk.drop (vo + 4 * i)).take 4)) := by
  constructor
  · intro i hi
    have hCellLen : ((blk.drop (no + 4 * i)).take 4).length = 4 := by
      have hPos : no + 4 * i + 4 ≤ blk.length := by omega
      have hDrop : 4 ≤ (blk.drop (no + 4 * i)).length := by
        rw [List.length_drop]
        omega
      rw [List.length_take]
      exact Nat.min_eq_left hDrop
    have hRound := l3_encodeLE_decodeLE ((blk.drop (no + 4 * i)).take 4)
    rw [hCellLen] at hRound
    exact hRound.symm
  · intro i hi
    have hCellLen : ((blk.drop (vo + 4 * i)).take 4).length = 4 := by
      have hPos : vo + 4 * i + 4 ≤ blk.length := by omega
      have hDrop : 4 ≤ (blk.drop (vo + 4 * i)).length := by
        rw [List.length_drop]
        omega
      rw [List.length_take]
      exact Nat.min_eq_left hDrop
    have hRound := l3_encodeLE_decodeLE ((blk.drop (vo + 4 * i)).take 4)
    rw [hCellLen] at hRound
    exact hRound.symm

/-- One generated Loop0 iteration over the real shared scratch allocation.
    The two generated stores update disjoint `nxt` and `prv` ranges in one
    block, while preserving the work header and its layout. -/
theorem run2d_init_iteration_shared_exs (st : State)
    (sb po no vo ro n j : Nat) (NX PV X Y : Nat → Nat)
    (B : Nat → Bool) (blk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hCells : RingCells blk no vo n NX PV)
    (hPoints : PointCells blk po n X Y) (hBits : ReflexBits blk ro n B)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h1 : st.locals 1 = some (.int u32 n))
    (h10 : st.locals 10 = some (.int u32 j))
    (hblk : st.mem sb = some blk) (hro : st.ro = false)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn : 0 < n) (hnSigned : n < 2147483648) (hj : j < n)
    (hsep : no + 4 * n ≤ vo) :
    ∃ sf blk', ExS Gen.prog st initBody .normal sf ∧
      sf.mem sb = some blk' ∧
      L3WorkLayout blk' sb po no vo ro n ∧
      PointCells blk' po n X Y ∧ ReflexBits blk' ro n B ∧
      RingCells blk' no vo n
        (fun i => if i = j then nxtVal n j else NX i)
        (fun i => if i = j then prvVal n j else PV i) ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  rcases hLayout with ⟨hWork, hc0, hc8, hc16, hc24, hPointLen, hNextLen,
    hPrevLen, hReflexLen, hPo, hNo, hVo, hRo⟩
  rcases hCells with ⟨hNX, hPV⟩
  have hWorkState : st.mem sb = some blk := hblk
  have hNextAddr : EvE Gen.prog st
      (.index (.load .ptr (.field (.var 0) 8)) (.var 10) 4)
      (.ptr sb (no + 4 * j)) := by
    have h := l3_idx_arr st.mem sb sb no 8 blk blk j 10 st hblk
      (by omega) hc8 hsb hNo hblk (by omega) rfl h0 h10
    simpa [Nat.mul_comm] using h
  have hNextVal : EvE Gen.prog st
      (.bin .mod (some ⟨32, false⟩)
        (.bin .add (some ⟨32, false⟩) (.var 10)
          (.const (.int ⟨32, false⟩ 1))) (.var 1))
      (.int u32 (nxtVal n j)) := by
    exact EvE.bin (EvE.bin (EvE.var h10) (EvE.const _)
      (add_u32 j 1 (by omega))) (EvE.var h1) (mod_u32 (j + 1) n (by omega))
  obtain ⟨s1, hStoreN, hMemN, hRoN, hLocN⟩ :=
    store_intK_exs st u32 4 rfl
      (.index (.load .ptr (.field (.var 0) 8)) (.var 10) 4)
      (.bin .mod (some ⟨32, false⟩)
        (.bin .add (some ⟨32, false⟩) (.var 10)
          (.const (.int ⟨32, false⟩ 1))) (.var 1))
      sb (no + 4 * j) blk (nxtVal n j) hNextAddr hNextVal hblk
      (by omega) hro
  let blkN := blk.take (no + 4 * j) ++ encodeLE 4 (nxtVal n j) ++
    blk.drop (no + 4 * j + 4)
  have hPointsN : PointCells blkN po n X Y := by
    have h := pointCells_store_frame blk po n (no + 4 * j)
      (encodeLE 4 (nxtVal n j)) X Y hPoints
      (by rw [encodeLE_length]; omega)
      (by intro i hi; left; have := hPointNext; omega)
    simpa [blkN, splice, encodeLE_length] using h
  have hBitsN : ReflexBits blkN ro n B := by
    have h := reflexBits_splice_frame blk (no + 4 * j)
      (encodeLE 4 (nxtVal n j)) ro n B hBits
      (by rw [encodeLE_length]; omega)
      (by intro i hi; right
          calc
            no + 4 * j + 4 ≤ no + 4 * n := by omega
            _ ≤ ro := hNextBitmap
            _ ≤ ro + i / 8 := by omega)
    simpa [blkN, splice, encodeLE_length] using h
  have hMemN' : s1.mem sb = some blkN := by
    rw [hMemN]
    exact Mem.upd_same st.mem sb blkN
  have hLayoutN : L3WorkLayout blkN sb po no vo ro n := by
    have h := l3WorkLayout_splice_frame blk (no + 4 * j)
      (encodeLE 4 (nxtVal n j)) sb po no vo ro n
      ⟨hWork, hc0, hc8, hc16, hc24, hPointLen, hNextLen,
        hPrevLen, hReflexLen, hPo, hNo, hVo, hRo⟩
      (by rw [encodeLE_length]; omega) (by omega)
    simpa [blkN, splice, encodeLE_length] using h
  have hCellsN : RingCells blkN no vo n
      (fun i => if i = j then nxtVal n j else NX i) PV := by
    exact arr_cell_store_frame blk no vo n j NX PV (nxtVal n j)
      hNX hPV hNextLen hj hPrevLen (by
        intro i hi
        right
        omega)
  have hLoc0N : s1.locals 0 = some (.ptr sb 0) := by
    rw [hLocN]
    exact h0
  have hLoc1N : s1.locals 1 = some (.int u32 n) := by
    rw [hLocN]
    exact h1
  have hLoc10N : s1.locals 10 = some (.int u32 j) := by
    rw [hLocN]
    exact h10
  have hPrevAddr : EvE Gen.prog s1
      (.index (.load .ptr (.field (.var 0) 16)) (.var 10) 4)
      (.ptr sb (vo + 4 * j)) := by
    have h := l3_idx_arr s1.mem sb sb vo 16 blkN blkN j 10 s1 hMemN'
      (by have := hLayoutN.workLength; omega) hLayoutN.prevPtr hsb
      hLayoutN.prevOffset hMemN' (by have := hLayoutN.prevExtent; omega)
      rfl hLoc0N hLoc10N
    simpa [Nat.mul_comm] using h
  have hPrevVal : EvE Gen.prog s1
      (.bin .mod (some ⟨32, false⟩)
        (.bin .sub (some ⟨32, false⟩)
          (.bin .add (some ⟨32, false⟩) (.var 10) (.var 1))
          (.const (.int ⟨32, false⟩ 1))) (.var 1))
      (.int u32 (prvVal n j)) := by
    exact EvE.bin
      (EvE.bin (EvE.bin (EvE.var hLoc10N) (EvE.var hLoc1N)
        (add_u32 j n (by omega))) (EvE.const _)
        (sub_u32_ok (j + n) 1 (by omega)))
      (EvE.var hLoc1N) (mod_u32 (j + n - 1) n (by omega))
  obtain ⟨sf, hStoreP, hMemP, hRoP, hLocP⟩ :=
    store_intK_exs s1 u32 4 rfl
      (.index (.load .ptr (.field (.var 0) 16)) (.var 10) 4)
      (.bin .mod (some ⟨32, false⟩)
        (.bin .sub (some ⟨32, false⟩)
          (.bin .add (some ⟨32, false⟩) (.var 10) (.var 1))
          (.const (.int ⟨32, false⟩ 1))) (.var 1))
      sb (vo + 4 * j) blkN (prvVal n j) hPrevAddr hPrevVal hMemN'
      (by have := hLayoutN.prevExtent; omega) (hRoN.trans hro)
  let blkP := blkN.take (vo + 4 * j) ++ encodeLE 4 (prvVal n j) ++
    blkN.drop (vo + 4 * j + 4)
  have hPointsP : PointCells blkP po n X Y := by
    have h := pointCells_store_frame blkN po n (vo + 4 * j)
      (encodeLE 4 (prvVal n j)) X Y hPointsN
      (by rw [encodeLE_length]; have := hLayoutN.prevExtent; omega)
      (by intro i hi; left; have := hPointPrev; omega)
    simpa [blkP, splice, encodeLE_length] using h
  have hBitsP : ReflexBits blkP ro n B := by
    have h := reflexBits_splice_frame blkN (vo + 4 * j)
      (encodeLE 4 (prvVal n j)) ro n B hBitsN
      (by rw [encodeLE_length]; have := hLayoutN.prevExtent; omega)
      (by intro i hi; right
          calc
            vo + 4 * j + 4 ≤ vo + 4 * n := by omega
            _ ≤ ro := hPrevBitmap
            _ ≤ ro + i / 8 := by omega)
    simpa [blkP, splice, encodeLE_length] using h
  have hMemP' : sf.mem sb = some blkP := by
    rw [hMemP]
    exact Mem.upd_same s1.mem sb blkP
  have hLayoutP : L3WorkLayout blkP sb po no vo ro n := by
    have h := l3WorkLayout_splice_frame blkN (vo + 4 * j)
      (encodeLE 4 (prvVal n j)) sb po no vo ro n hLayoutN
      (by rw [encodeLE_length]; have := hLayoutN.prevExtent; omega)
      (by have := hLayoutN.workLength; omega)
    simpa [blkP, splice, encodeLE_length] using h
  have hCellsP : RingCells blkP no vo n
      (fun i => if i = j then nxtVal n j else NX i)
      (fun i => if i = j then prvVal n j else PV i) := by
    have hTmp := arr_cell_store_frame blkN vo no n j PV
      (fun i => if i = j then nxtVal n j else NX i) (prvVal n j)
      hCellsN.2 hCellsN.1 hLayoutN.prevExtent hj hLayoutN.nextExtent (by
        intro i hi
        left
        omega)
    exact ⟨hTmp.2, hTmp.1⟩
  have hFrame : ∀ b, b ≠ sb → sf.mem b = st.mem b := by
    intro b hb
    rw [hMemP, Mem.upd_ne _ _ hb, hMemN, Mem.upd_ne _ _ hb]
  exact ⟨sf, blkP, ExS.seq hStoreN hStoreP, hMemP', hLayoutP,
    hPointsP, hBitsP, hCellsP, hFrame⟩

/-- The complete generated Loop0 initializes both link arrays when they are
    ranges of the same work allocation. Initial array bytes are interpreted as
    arbitrary `u32` values; after the loop every in-range cell has the ring
    predecessor/successor value used by Loop3. -/
theorem run2d_init_loop_shared_exs (st : State)
    (sb po no vo ro n : Nat) (X Y : Nat → Nat) (B : Nat → Bool) (blk : Block)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hBits : ReflexBits blk ro n B)
    (hblk : st.mem sb = some blk)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn : 0 < n) (hnSigned : n < 2147483648)
    (hsep : no + 4 * n ≤ vo)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h1 : st.locals 1 = some (.int u32 n))
    (h10 : st.locals 10 = some (.int u32 0)) (hro : st.ro = false) :
    ∃ sf blk', ExS Gen.prog st Gen.tobj_tess_run2d_loop0 .normal sf ∧
      sf.mem sb = some blk' ∧ L3WorkLayout blk' sb po no vo ro n ∧
      PointCells blk' po n X Y ∧ ReflexBits blk' ro n B ∧
      RingCells blk' no vo n (nxtVal n) (prvVal n) ∧
      (∀ a, a ≠ sb → sf.mem a = st.mem a) := by
  rw [initLoop_eq]
  let NX0 : Nat → Nat := fun i => decodeLE ((blk.drop (no + 4 * i)).take 4)
  let PV0 : Nat → Nat := fun i => decodeLE ((blk.drop (vo + 4 * i)).take 4)
  let P : Nat → State → Prop := fun k s =>
    k ≤ n ∧ s.locals 0 = some (.ptr sb 0) ∧
    s.locals 1 = some (.int u32 n) ∧
    s.locals 10 = some (.int u32 (n - k)) ∧ s.ro = false ∧
    ∃ b NX PV, s.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n ∧
      PointCells b po n X Y ∧ ReflexBits b ro n B ∧
      RingCells b no vo n NX PV ∧
      (∀ a, a ≠ sb → s.mem a = st.mem a) ∧
      (∀ i, i < n - k → NX i = nxtVal n i ∧ PV i = prvVal n i)
  have hCells0 : RingCells blk no vo n NX0 PV0 := by
    exact l3RingCells_of_any_block blk no vo n hLayout.nextExtent hLayout.prevExtent
  have hinv0 : P n st := by
    refine ⟨Nat.le_refl n, h0, h1, ?_, hro, blk, NX0, PV0, hblk, hLayout,
      hPoints, hBits, hCells0, ?_, ?_⟩
    · rw [show n - n = 0 by omega]
      exact h10
    · intro a ha
      rfl
    · intro i hi
      omega
  have hstep : ∀ k s, P (k + 1) s →
      ∃ sA sB,
        ExS Gen.prog s (.ite initGuard initBody .brk) .normal sA ∧
        ExS Gen.prog sA initStep .normal sB ∧ P k sB := by
    intro k s hs
    rcases hs with ⟨hk, l0, l1, l10, hroS, b, NX, PV, hmem, hLayoutS,
      hPointsS, hBitsS, hCells, hMemFrame, hPrefix⟩
    let j := n - (k + 1)
    have hjEq : j = n - (k + 1) := rfl
    have hjn : j < n := by dsimp [j]; omega
    have hbody := run2d_init_iteration_shared_exs s sb po no vo ro n j NX PV X Y B b
      hLayoutS hCells hPointsS hBitsS hPointNext hPointPrev hNextBitmap hPrevBitmap
      l0 l1 (by simpa [j] using l10) hmem hroS hsb hNoHeader hn hnSigned hjn hsep
    rcases hbody with ⟨sA, bA, hRunBody, hMemA, hLayoutA,
      hPointsA, hBitsA, hCellsA, hFrameA⟩
    have hLocal0A : sA.locals 0 = some (.ptr sb 0) := by
      have hFrame := ExS.frame hRunBody 0 (by simp [initBody, Stmt.writesLocal])
      exact hFrame.trans l0
    have hLocal1A : sA.locals 1 = some (.int u32 n) := by
      have hFrame := ExS.frame hRunBody 1 (by simp [initBody, Stmt.writesLocal])
      exact hFrame.trans l1
    have hLocal10A : sA.locals 10 = some (.int u32 j) := by
      have hFrame := ExS.frame hRunBody 10 (by simp [initBody, Stmt.writesLocal])
      simpa [j] using hFrame.trans l10
    have hroA : sA.ro = false := by
      exact (ExS.ro_frame hRunBody).trans hroS
    let sB : State := { sA with locals := sA.locals.upd 10 (.int u32 (j + 1)) }
    have hStepEval : EvE Gen.prog sA
        (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 1))))
        (.int u32 (j + 1)) := by
      exact EvE.cast
        (EvE.bin (EvE.cast (EvE.var hLocal10A) (cast_u32 j (by omega)))
          (EvE.const _) (add_u32 j 1 (by omega)))
        (cast_u32 (j + 1) (by omega))
    have hRunStep : ExS Gen.prog sA initStep .normal sB := by
      change ExS Gen.prog sA
        (.set 10 (.cast ⟨32, false⟩ (.bin .add (some ⟨32, false⟩)
          (.cast ⟨32, false⟩ (.var 10)) (.const (.int ⟨32, false⟩ 1)))))
        .normal sB
      simpa [sB] using ExS.set hStepEval
    have hLocal0B : sB.locals 0 = some (.ptr sb 0) := by
      simpa [sB, Locals.upd] using hLocal0A
    have hLocal1B : sB.locals 1 = some (.int u32 n) := by
      simpa [sB, Locals.upd] using hLocal1A
    have hLocal10B : sB.locals 10 = some (.int u32 (n - k)) := by
      have hjstep : j + 1 = n - k := by dsimp [j]; omega
      simpa [sB, Locals.upd, hjstep] using hLocal10A
    have hPrefixB : ∀ i, i < n - k →
        (fun i => if i = j then nxtVal n j else NX i) i = nxtVal n i ∧
        (fun i => if i = j then prvVal n j else PV i) i = prvVal n i := by
      intro i hi
      by_cases hij : i = j
      · subst i
        simp
      · have hijLt : i < j := by dsimp [j] at *; omega
        have hOld := hPrefix i (by dsimp [j] at *; omega)
        simpa [hij] using hOld
    have hP : P k sB := by
      refine ⟨by omega, hLocal0B, hLocal1B, hLocal10B, hroA,
        bA, (fun i => if i = j then nxtVal n j else NX i),
        (fun i => if i = j then prvVal n j else PV i), hMemA,
        hLayoutA, hPointsA, hBitsA, hCellsA, ?_, hPrefixB⟩
      intro a ha
      have hA := hFrameA a ha
      have hS := hMemFrame a ha
      simpa [sB] using hA.trans hS
    have hGuard : EvE Gen.prog s initGuard (boolVal true) := by
      unfold initGuard
      exact EvE.bin (EvE.var l10) (EvE.var l1) (by
        have : n - (k + 1) < n := by dsimp [j] at hjn; exact hjn
        change evalBin .lt (some u32) (.int u32 (n - (k + 1)))
          (.int u32 n) = .ok (boolVal true)
        exact (lt_u32 (n - (k + 1)) n).trans
          (congrArg (fun b : Bool => Res.ok (boolVal b))
            (decide_eq_true_eq.mpr this)))
    have hBodyEx : ExS Gen.prog s (.ite initGuard initBody .brk) .normal sA := by
      exact ExS.ite hGuard (bc := true) (truthy_boolVal true) hRunBody
    exact ⟨sA, sB, hBodyEx, hRunStep, hP⟩
  have hexit : ∀ s, P 0 s →
      ∃ s1, ExS Gen.prog s (.ite initGuard initBody .brk) .brk s1 ∧
        ∃ b, s1.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n ∧
          PointCells b po n X Y ∧ ReflexBits b ro n B ∧
          RingCells b no vo n (nxtVal n) (prvVal n) ∧
          (∀ a, a ≠ sb → s1.mem a = st.mem a) := by
    intro s hs
    rcases hs with ⟨_, l0, l1, l10, hroS, b, NX, PV, hmem, hLayoutS,
      hPointsS, hBitsS, hCells, hMemFrame, hPrefix⟩
    have hFalse : EvE Gen.prog s initGuard (boolVal false) := by
      unfold initGuard
      exact EvE.bin (EvE.var l10) (EvE.var l1) (by
        change evalBin .lt (some u32) (.int u32 n) (.int u32 n) =
          .ok (boolVal false)
        exact (lt_u32 n n).trans
          (congrArg (fun b : Bool => Res.ok (boolVal b))
            (decide_eq_false_iff_not.mpr (by omega))))
    refine ⟨s, ExS.ite hFalse (bc := false) (truthy_boolVal false) (ExS.brk),
      b, hmem, hLayoutS, hPointsS, hBitsS, ?_, ?_⟩
    · constructor
      · intro i hi
        have hVal := (hPrefix i (by simpa using hi)).1
        simpa [hVal] using hCells.1 i hi
      · intro i hi
        have hVal := (hPrefix i (by simpa using hi)).2
        simpa [hVal] using hCells.2 i hi
    · exact hMemFrame
  obtain ⟨sf, hRun, hPost⟩ := ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun s => ∃ b, s.mem sb = some b ∧
      L3WorkLayout b sb po no vo ro n ∧ PointCells b po n X Y ∧
      ReflexBits b ro n B ∧ RingCells b no vo n (nxtVal n) (prvVal n) ∧
      (∀ a, a ≠ sb → s.mem a = st.mem a))
    (n := n) (s := st) hinv0 hstep hexit
  rcases hPost with ⟨blk', hRest⟩
  exact ⟨sf, blk', hRun, hRest⟩

/-- Compose emit, `nxt[prev] := next`, and `prv[next] := prev`. The work-block
    `prv` pointer lies before the `nxt` array, so its bytes survive the first
    splice and can be used for the second generated store. -/
theorem l3_emit_links_exs (s : State) (s1 s2 : State)
    (outL kb lA lB lC ob sb k a b c po no vo n prev next : Nat)
    (oblk blk blkN : Block) (NX PV : Nat → Nat)
    (X Y : Nat → Nat)
    (cur : Nat) (R : List Nat)
    (hout : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_emit
        [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)]) .normal s1)
    (hnxt : ExS Gen.prog s1
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20))
      .normal s2)
    (hmem1 : s1.mem sb = some blk) (hloc1 : s1.locals = s.locals) (hro1 : s1.ro = s.ro)
    (hmem2 : s2.mem sb = some blkN) (hloc2 : s2.locals = s.locals) (hro2 : s2.ro = s.ro)
    (hcellsN : RingCells blkN no vo n (fun i => if i = prev then next else NX i) PV)
    (hPoints : PointCells blk po n X Y)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hro : s.ro = false)
    (hblkN : blkN = blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4))
    (hc16 : (blk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (hN : no + 4 * n ≤ blk.length) (hV : vo + 4 * n ≤ blk.length)
    (hNX : ∀ i, i < n → List.take 4 (List.drop (no + 4 * i) blk) = encodeLE 4 (NX i))
    (hPV : ∀ i, i < n → List.take 4 (List.drop (vo + 4 * i) blk) = encodeLE 4 (PV i))
    (hPrev : prev < n) (hNext : next < n) (hLen : 32 ≤ blk.length)
    (hSep : no + 4 * n ≤ vo) (hNo : 32 ≤ no)
    (hsb : sb < 4294967295) (hvo : vo < 4294967296)
    (h19 : s.locals 19 = some (.int u32 prev))
    (h20 : s.locals 20 = some (.int u32 next))
    (h0 : s.locals 0 = some (.ptr sb 0))
    (hRing : RingInv NX PV n cur R) (hRingLen : 2 ≤ R.length)
    (hPrev : prev = PV cur) (hNext : next = NX cur)
    (hPrev32 : prev < 4294967296) (hNextLt : next < n) :
    ∃ sf, ExS Gen.prog s
      (.seq
        (.call none Gen.fid_tobj_tess_emit
          [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)])
        (.seq
          (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20))
          (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19))))
      .normal sf ∧
      ExS Gen.prog s2
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19))
        .normal sf ∧
      sf.mem sb = some (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4)) ∧
      RingCells (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
        vo no n (fun i => if i = next then prev else PV i)
          (fun i => if i = prev then next else NX i) ∧ sf.ro = s.ro ∧ sf.locals = s.locals ∧
      PointCells (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
        po n X Y ∧
      (∀ b, b ≠ sb → sf.mem b = s2.mem b) ∧
      RingInv (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) n next (unlink R) := by
  have hptr16 : (blkN.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)) := by
    rw [hblkN]
    exact arr_other_store blk (no + 4 * prev) (encodeLE 4 next) 16 8
      (encodeLE 8 (ptrPack (.ptr sb vo))) hc16
      (by rw [encodeLE_length]; omega) (Or.inl (by omega))
  have hlenN : blkN.length = blk.length := by
    rw [hblkN]
    simp only [List.length_append, List.length_take, List.length_drop, encodeLE_length]
    omega
  have hPointsN : PointCells blkN po n X Y := by
    rw [hblkN]
    exact pointCells_store_frame blk po n (no + 4 * prev) (encodeLE 4 next) X Y
      hPoints (by rw [encodeLE_length]; omega)
      (by intro i hi; left; omega)
  have hPointsP : PointCells
      (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
      po n X Y :=
    pointCells_store_frame blkN po n (vo + 4 * next) (encodeLE 4 prev) X Y hPointsN
      (by rw [encodeLE_length, hlenN]; omega)
      (by intro i hi; left; omega)
  have hroFinal : s2.ro = false := hro2.trans hro
  have h191 : s2.locals 19 = some (.int u32 prev) := by rw [hloc2]; exact h19
  have h201 : s2.locals 20 = some (.int u32 next) := by rw [hloc2]; exact h20
  have h01 : s2.locals 0 = some (.ptr sb 0) := by rw [hloc2]; exact h0
  obtain ⟨sf, hprv, hmemP, hcells, hroP, hlocP, hframeP⟩ := l3_store_prv_exs s2 sb sb no vo n prev next
    blkN blkN (fun i => if i = prev then next else NX i) PV hmem2
    (by rw [hlenN]; omega) hptr16 hsb hvo hmem2 h191 h201 h01 hroFinal
    (by rw [hlenN]; exact hN) (by rw [hlenN]; exact hV)
    (by exact hcellsN.1) (by exact hcellsN.2) hNextLt hPrev32 hSep
  have hroFinal' : sf.ro = s.ro := hroP.trans hro2
  have hlocFinal' : sf.locals = s.locals := hlocP.trans hloc2
  have hRing' : RingInv (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i) n next (unlink R) := by
    subst prev
    subst next
    exact RingInv_unlink hRing hRingLen
  exact ⟨sf, ExS.seq hout (ExS.seq hnxt hprv), hprv, hmemP, hcells,
    hroFinal', hlocFinal', hPointsP, hframeP, hRing'⟩

/-! ## The clip's emission and ring update -/

/-- The part of the generated clip branch that emits the removed ear, repairs
    the two ring links, and decrements the remaining-vertex count. -/
def l3ClipStoreTo (outL kb lA lB lC : Nat) (tail : Stmt) : Stmt :=
  .seq
    (.call none Gen.fid_tobj_tess_emit
      [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)])
    (.seq
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20))
      (.seq
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4) (.var 19))
        (.seq
          (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
            (.const (.int u32 1))))) tail)))

/-- The two reflex-bitmap refreshes and loop locals following the ring repair. -/
def l3ClipReflexTail : Stmt :=
  .seq (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
    (.seq (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
      (.seq (.set 16 (.var 20))
        (.seq (.set 17 (.cast u32 (.const (.int ⟨32, true⟩ 0))))
          (.seq (.set 18 (.const (.int ⟨32, true⟩ 0))) .cont))))

/-- The forced-clip tail uses the same two reflex calls and local resets as the
    ordinary clip, then marks status 1 and returns normally to loop3. -/
def l3ClipReflexStatusTail : Stmt :=
  .seq (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
    (.seq (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
      (.seq (.set 16 (.var 20))
        (.seq (.set 17 (.cast u32 (.const (.int ⟨32, true⟩ 0))))
          (.seq (.set 18 (.const (.int ⟨32, true⟩ 0)))
            (.set 14 (.cast u32 (.const (.int ⟨32, true⟩ 1))))))))

/-- The generated clip branch splits into the store/decrement prefix followed
    by the two reflex refreshes and the three local updates. -/
theorem l3ClipBody_parts :
    l3ClipBody = l3ClipStoreTo 2 1004 19 16 20 l3ClipReflexTail := rfl

/-- Execute the local suffix after both reflex calls have completed. This keeps
    the call-specific bitmap proof separate from the deterministic local tail. -/
theorem l3ClipReflexTail_exs (s s1 s2 : State) (next : Nat)
    (hfirst : ExS Gen.prog s (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
      .normal s1)
    (hsecond : ExS Gen.prog s1 (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
      .normal s2)
    (h20 : s2.locals 20 = some (.int u32 next)) :
    ∃ sf, ExS Gen.prog s l3ClipReflexTail .cont sf ∧
      sf.mem = s2.mem ∧ sf.ro = s2.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 0) ∧
      sf.locals 18 = some (.int ⟨32, true⟩ 0) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → i ≠ 18 → sf.locals i = s2.locals i) := by
  let s3 : State := { s2 with locals := s2.locals.upd 16 (.int u32 next) }
  let s4 : State := { s3 with locals := s3.locals.upd 17 (.int u32 0) }
  let s5 : State := { s4 with locals := s4.locals.upd 18 (.int ⟨32, true⟩ 0) }
  have hs16 : ExS Gen.prog s2 (.set 16 (.var 20)) .normal s3 := by
    simpa [s3] using ExS.set (p := Gen.prog) (EvE.var h20)
  have hs17 : ExS Gen.prog s3
      (.set 17 (.cast u32 (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    exact ExS.set (p := Gen.prog) (EvE.cast (EvE.const _) cast_u32_i32_zero)
  have hs18 : ExS Gen.prog s4 (.set 18 (.const (.int ⟨32, true⟩ 0))) .normal s5 := by
    exact ExS.set (p := Gen.prog) (EvE.const _)
  have hcont : ExS Gen.prog s5 .cont .cont s5 := by
    exact ⟨1, by intro n hn; cases n with | zero => omega | succ n => rfl⟩
  refine ⟨s5, ?_⟩
  constructor
  · simpa [l3ClipReflexTail] using
      ExS.seq hfirst (ExS.seq hsecond (ExS.seq hs16 (ExS.seq hs17 (ExS.seq hs18 hcont))))
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · simp [s5, s4, s3, Locals.upd]
  constructor
  · simp [s5, s4, s3, Locals.upd]
  constructor
  · simp [s5, s4, s3, Locals.upd]
  · intro i hi16 hi17 hi18
    simp only [s5, s4, s3]
    rw [Locals.upd_ne (h := hi18), Locals.upd_ne (h := hi17),
      Locals.upd_ne (h := hi16)]

/-- Execute the forced-clip suffix after both reflex calls; status becomes one
    and the tail completes normally. -/
theorem l3ClipReflexStatusTail_exs (s s1 s2 : State) (next : Nat)
    (hfirst : ExS Gen.prog s (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
      .normal s1)
    (hsecond : ExS Gen.prog s1 (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
      .normal s2)
    (h20 : s2.locals 20 = some (.int u32 next)) :
    ∃ sf, ExS Gen.prog s l3ClipReflexStatusTail .normal sf ∧
      sf.mem = s2.mem ∧ sf.ro = s2.ro ∧
      sf.locals 16 = some (.int u32 next) ∧
      sf.locals 17 = some (.int u32 0) ∧
      sf.locals 18 = some (.int ⟨32, true⟩ 0) ∧
      sf.locals 14 = some (.int u32 1) ∧
      (∀ i, i ≠ 16 → i ≠ 17 → i ≠ 18 → i ≠ 14 → sf.locals i = s2.locals i) := by
  let s3 : State := { s2 with locals := s2.locals.upd 16 (.int u32 next) }
  let s4 : State := { s3 with locals := s3.locals.upd 17 (.int u32 0) }
  let s5 : State := { s4 with locals := s4.locals.upd 18 (.int ⟨32, true⟩ 0) }
  let s6 : State := { s5 with locals := s5.locals.upd 14 (.int u32 1) }
  have hs16 : ExS Gen.prog s2 (.set 16 (.var 20)) .normal s3 := by
    simpa [s3] using ExS.set (p := Gen.prog) (EvE.var h20)
  have hs17 : ExS Gen.prog s3
      (.set 17 (.cast u32 (.const (.int ⟨32, true⟩ 0)))) .normal s4 := by
    simpa [s4, s3, u32] using ExS.set (p := Gen.prog)
      (EvE.cast (EvE.const _) cast_u32_i32_zero)
  have hs18 : ExS Gen.prog s4 (.set 18 (.const (.int ⟨32, true⟩ 0))) .normal s5 := by
    exact ExS.set (p := Gen.prog) (EvE.const _)
  have hs14 : ExS Gen.prog s5
      (.set 14 (.cast u32 (.const (.int ⟨32, true⟩ 1)))) .normal s6 := by
    simpa [s6, u32] using ExS.set (p := Gen.prog)
      (EvE.cast (EvE.const _) cast_u32_i32_one)
  refine ⟨s6, ?_⟩
  constructor
  · simpa [l3ClipReflexStatusTail] using
      ExS.seq hfirst (ExS.seq hsecond (ExS.seq hs16 (ExS.seq hs17 (ExS.seq hs18 hs14))))
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · simp [s6, s5, s4, s3, Locals.upd]
  constructor
  · simp [s6, s5, s4, s3, Locals.upd]
  constructor
  · simp [s6, s5, s4, s3, Locals.upd]
  constructor
  · simp [s6, s5, s4, s3, Locals.upd]
  · intro i hi16 hi17 hi18 hi14
    simp only [s6, s5, s4, s3]
    rw [Locals.upd_ne (h := hi14), Locals.upd_ne (h := hi18),
      Locals.upd_ne (h := hi17), Locals.upd_ne (h := hi16)]

/-- Compose the emitted ear, two link stores, decrement, and the paired reflex
    refreshes into the generated clip branch, ending at its `.cont`. The store
    and shared-reflex theorems provide these intermediate executions. -/
theorem l3ClipBody_compose_exs (s s1 s2 s3 s4 : State)
    (outL kb lA lB lC next : Nat)
    (hEmit : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_emit
        [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)])
      .normal s1)
    (hNxt : ExS Gen.prog s1
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
        (.var 20)) .normal s2)
    (hPrv : ExS Gen.prog s2
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
        (.var 19)) .normal s3)
    (hDec : ExS Gen.prog s3
      (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
        (.const (.int u32 1))))) .normal s4)
    (hPair : ∃ sm sf,
      ExS Gen.prog s4 (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
        .normal sm ∧
      ExS Gen.prog sm (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
        .normal sf ∧ sf.locals 20 = some (.int u32 next)) :
    ∃ sf, ExS Gen.prog s
      (l3ClipStoreTo outL kb lA lB lC l3ClipReflexTail) .cont sf := by
  obtain ⟨sm, sf, hfirst, hsecond, h20⟩ := hPair
  obtain ⟨send, htail, _, _, _, _, _⟩ :=
    l3ClipReflexTail_exs s4 sm sf next hfirst hsecond h20
  refine ⟨send, ?_⟩
  simpa [l3ClipStoreTo, l3ClipReflexTail] using
    ExS.seq hEmit (ExS.seq hNxt (ExS.seq hPrv (ExS.seq hDec htail)))

/-- Forced-clip counterpart of `l3ClipBody_compose_exs`: after the same emit,
    link repairs, decrement, and paired reflex refreshes, set status to one and
    return normally. -/
theorem l3ClipBodyStatus_compose_exs (s s1 s2 s3 s4 : State)
    (outL kb lA lB lC next : Nat)
    (hEmit : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_emit
        [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)])
      .normal s1)
    (hNxt : ExS Gen.prog s1
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
        (.var 20)) .normal s2)
    (hPrv : ExS Gen.prog s2
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
        (.var 19)) .normal s3)
    (hDec : ExS Gen.prog s3
      (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
        (.const (.int u32 1))))) .normal s4)
    (hPair : ∃ sm sf,
      ExS Gen.prog s4 (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
        .normal sm ∧
      ExS Gen.prog sm (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
        .normal sf ∧ sf.locals 20 = some (.int u32 next)) :
    ∃ sf, ExS Gen.prog s
      (l3ClipStoreTo outL kb lA lB lC l3ClipReflexStatusTail) .normal sf ∧
      sf.locals 14 = some (.int u32 1) := by
  obtain ⟨sm, sf, hfirst, hsecond, h20⟩ := hPair
  obtain ⟨send, htail, _, _, _, _, _, h14, _⟩ :=
    l3ClipReflexStatusTail_exs s4 sm sf next hfirst hsecond h20
  refine ⟨send, ?_, ?_⟩
  · simpa [l3ClipStoreTo, l3ClipReflexStatusTail] using
      ExS.seq hEmit (ExS.seq hNxt (ExS.seq hPrv (ExS.seq hDec htail)))
  · exact h14

def l3RelaxTailBranch : Stmt :=
  .seq (.set 18 (.cast IntTy.i32 (.bin .add (some IntTy.i32)
    (.cast IntTy.i32 (.var 18)) (.const (.int IntTy.i32 1)))))
    (.set 17 (.cast u32 (.const (.int ⟨32, true⟩ 0))))

def l3TailForceBranch : Stmt :=
  .seq l3S0 (.seq l3S1
    (l3ClipStoreTo 2 1004 19 16 20 l3ClipReflexStatusTail))

theorem l3S13_force_factor :
    l3S13 = .ite (.bin .gt (some u32) (.var 17) (.var 15))
      (.ite (.bin .lt (some IntTy.i32) (.var 18)
        (.const (.int IntTy.i32 2))) l3RelaxTailBranch l3TailForceBranch) .skip := rfl

/-- When the guard is exhausted and the relax budget is exhausted too, the
    `l3S13` dispatch selects the forced-clip branch. -/
theorem l3S13_force_exs (s sf : State)
    (hgt : EvE Gen.prog s (.bin .gt (some u32) (.var 17) (.var 15)) (boolVal true))
    (hlt : EvE Gen.prog s (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal false))
    (hforce : ExS Gen.prog s l3TailForceBranch .normal sf) :
    ExS Gen.prog s l3S13 .normal sf := by
  rw [l3S13_force_factor]
  exact ExS.ite (p := Gen.prog) hgt (bc := true) (truthy_boolVal true)
    (ExS.ite (p := Gen.prog) hlt (bc := false) (truthy_boolVal false) hforce)

/-- Execute the complete forced-clip branch after the exhausted guard and
    relax checks.  This packages the already-proved loads, emission, ring
    repair, remaining decrement, and paired reflex refresh into `l3S13`. -/
theorem l3TailForceBranch_exs (s s0 s1 s2 s3 s4 sf : State)
    (next : Nat)
    (h0 : ExS Gen.prog s l3S0 .normal s0)
    (h1 : ExS Gen.prog s0 l3S1 .normal s1)
    (hEmit : ExS Gen.prog s1
      (.call none Gen.fid_tobj_tess_emit
        [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)])
      .normal s2)
    (hNxt : ExS Gen.prog s2
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
        (.var 20)) .normal s3)
    (hPrv : ExS Gen.prog s3
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
        (.var 19)) .normal s4)
    (hDec : ExS Gen.prog s4
      (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
        (.const (.int u32 1))))) .normal sf)
    (hPair : ∃ sm sf',
      ExS Gen.prog sf (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
        .normal sm ∧
      ExS Gen.prog sm (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
        .normal sf' ∧ sf'.locals 20 = some (.int u32 next)) :
    ∃ send, ExS Gen.prog s l3TailForceBranch .normal send ∧
      send.locals 14 = some (.int u32 1) := by
  obtain ⟨send, hclip, hstatus⟩ := l3ClipBodyStatus_compose_exs
    s1 s2 s3 s4 sf 2 1004 19 16 20 next hEmit hNxt hPrv hDec hPair
  refine ⟨send, ?_, hstatus⟩
  simpa [l3TailForceBranch] using ExS.seq h0 (ExS.seq h1 hclip)

/-- The forced tail dispatch selects the forced-clip branch and returns with
    status set when both generated guards have the stated outcomes. -/
theorem l3S13_force_status_exs (s s0 s1 s2 s3 s4 sf : State)
    (next : Nat)
    (hgt : EvE Gen.prog s (.bin .gt (some u32) (.var 17) (.var 15))
      (boolVal true))
    (hlt : EvE Gen.prog s (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal false))
    (h0 : ExS Gen.prog s l3S0 .normal s0)
    (h1 : ExS Gen.prog s0 l3S1 .normal s1)
    (hEmit : ExS Gen.prog s1
      (.call none Gen.fid_tobj_tess_emit
        [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)])
      .normal s2)
    (hNxt : ExS Gen.prog s2
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
        (.var 20)) .normal s3)
    (hPrv : ExS Gen.prog s3
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
        (.var 19)) .normal s4)
    (hDec : ExS Gen.prog s4
      (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
        (.const (.int u32 1))))) .normal sf)
    (hPair : ∃ sm sf',
      ExS Gen.prog sf (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
        .normal sm ∧
      ExS Gen.prog sm (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
        .normal sf' ∧ sf'.locals 20 = some (.int u32 next)) :
    ∃ send, ExS Gen.prog s l3S13 .normal send ∧
      send.locals 14 = some (.int u32 1) := by
  obtain ⟨send, hforce, hstatus⟩ := l3TailForceBranch_exs
    s s0 s1 s2 s3 s4 sf next h0 h1 hEmit hNxt hPrv hDec hPair
  exact ⟨send, l3S13_force_exs s send hgt hlt hforce, hstatus⟩

/-- Evaluate the forced-clip dispatch from the concrete tail locals.  This
    isolates the arithmetic side conditions from the branch execution proof. -/
theorem l3S13_force_guards (s : State) (rem guard relax : Nat)
    (h15 : s.locals 15 = some (.int u32 rem))
    (h17 : s.locals 17 = some (.int u32 (guard + 1)))
    (h18 : s.locals 18 = some (.int IntTy.i32 relax))
    (hRelax : 2 ≤ relax) (hRelax32 : relax < 2147483648)
    (hForce : rem < guard + 1) :
    EvE Gen.prog s (.bin .gt (some u32) (.var 17) (.var 15)) (boolVal true) ∧
    EvE Gen.prog s (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal false) := by
  have hgt : EvE Gen.prog s (.bin .gt (some u32) (.var 17) (.var 15))
      (boolVal true) := by
    apply EvE.bin (EvE.var h17) (EvE.var h15)
    have hdec : decide (guard + 1 > rem) = true := decide_eq_true (by omega)
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32, IntTy.modulus, Res.bind, hdec]
  have hlt : EvE Gen.prog s (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal false) := by
    apply EvE.bin (EvE.var h18) (EvE.const _)
    have hdec : decide ((relax : Int) < (2 : Int)) = false := by
      apply decide_eq_false
      have hInt : (2 : Int) ≤ (relax : Int) := by exact_mod_cast hRelax
      omega
    have hthreshold : ¬ 2147483648 ≤ relax := by omega
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, IntTy.i32,
      IntTy.toInt, hdec, hthreshold, IntTy.modulus, Res.bind]
  exact ⟨hgt, hlt⟩

/-- Execute emission, both generated ring stores, and `remaining -= 1`.
    Ring facts in the result are the concrete unlink of the original ring. -/
theorem l3ClipStore_exs (s s1 s2 : State)
    (outL kb lA lB lC ob sb k a b c po no vo ro n prev next rem : Nat)
    (oblk blk blkN : Block) (NX PV X Y : Nat → Nat)
    (cur : Nat) (R : List Nat)
    (hout : ExS Gen.prog s
      (.call none Gen.fid_tobj_tess_emit
        [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)]) .normal s1)
    (hnxt : ExS Gen.prog s1
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4) (.var 20))
      .normal s2)
    (hmem1 : s1.mem sb = some blk) (hloc1 : s1.locals = s.locals) (hro1 : s1.ro = s.ro)
    (hmem2 : s2.mem sb = some blkN) (hloc2 : s2.locals = s.locals) (hro2 : s2.ro = s.ro)
    (hFrameN : ∀ b, b ≠ sb → s2.mem b = s1.mem b)
    (hcellsN : RingCells blkN no vo n (fun i => if i = prev then next else NX i) PV)
    (hPoints : PointCells blk po n X Y)
    (F : Nat → Bool) (hBits : ReflexBits blk ro n F)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hro : s.ro = false)
    (hblkN : blkN = blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4))
    (hc16 : (blk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (hN : no + 4 * n ≤ blk.length) (hV : vo + 4 * n ≤ blk.length)
    (hNX : ∀ i, i < n → List.take 4 (List.drop (no + 4 * i) blk) = encodeLE 4 (NX i))
    (hPV : ∀ i, i < n → List.take 4 (List.drop (vo + 4 * i) blk) = encodeLE 4 (PV i))
    (hPrevRing : prev < n) (hNextRing : next < n) (hLen : 32 ≤ blk.length)
    (hSep : no + 4 * n ≤ vo) (hNo : 32 ≤ no)
    (hsb : sb < 4294967295) (hvo : vo < 4294967296)
    (h19 : s.locals 19 = some (.int u32 prev))
    (h20 : s.locals 20 = some (.int u32 next))
    (h0 : s.locals 0 = some (.ptr sb 0))
    (hRingCount : RingCountInv NX PV n rem cur R) (hRingLen : 2 ≤ R.length)
    (hPrev : prev = PV cur) (hNext : next = NX cur)
    (hPrev32 : prev < 4294967296) (hNextLt : next < n)
    (h15 : s.locals 15 = some (.int u32 rem)) (hRem : 1 ≤ rem)
    (hRemLt : rem < 4294967296) :
    ∃ sf, ExS Gen.prog s (l3ClipStoreTo outL kb lA lB lC .skip) .normal sf ∧
      (∃ sl, ExS Gen.prog s2
          (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
            (.var 19)) .normal sl ∧
        ExS Gen.prog sl
          (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
            (.const (.int u32 1))))) .normal sf) ∧
      sf.mem sb = some
        ((blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))) ∧
      L3FullState
        (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
        po no vo ro n (rem - 1) next (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) F ∧
      sf.locals 15 = some (.int u32 (rem - 1)) ∧ sf.ro = s.ro ∧
      (∀ i, i ≠ 15 → sf.locals i = s.locals i) ∧
      (∀ b, b ≠ sb → sf.mem b = s1.mem b) := by
  rcases hRingCount with ⟨hRing, hRemCount, hRemLeN⟩
  obtain ⟨s2', hlinks, hprv, hmem, hcells, hro', hloc', hPoints', hframe', _hRing'⟩ :=
    l3_emit_links_exs s s1 s2 outL kb lA lB lC ob sb k a b c po no vo n prev next
      oblk blk blkN NX PV X Y cur R hout hnxt hmem1 hloc1 hro1
      hmem2 hloc2 hro2 hcellsN
      hPoints hPointN hPointV
      hro hblkN hc16 hN hV hNX hPV hPrevRing hNextRing hLen hSep hNo hsb hvo
      h19 h20 h0 hRing hRingLen hPrev hNext hPrev32 hNextLt
  have h152 : s2'.locals 15 = some (.int u32 rem) := by
    rw [hloc']
    exact h15
  have hsub : EvE Gen.prog s2'
      (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
        (.const (.int u32 1)))) (.int u32 (rem - 1)) := by
    have hinner : EvE Gen.prog s2'
        (.bin .sub (some u32) (.cast u32 (.var 15)) (.const (.int u32 1)))
        (.int u32 (rem - 1)) :=
      EvE.bin (EvE.cast (EvE.var h152) (cast_u32_u32 rem hRemLt)) (EvE.const _)
        (sub_u32_ok rem 1 (by omega))
    exact EvE.cast hinner (cast_u32_u32 (rem - 1) (by omega))
  have hset : ExS Gen.prog s2'
      (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
        (.const (.int u32 1))))) .normal
      { s2' with locals := s2'.locals.upd 15 (.int u32 (rem - 1)) } := ExS.set hsub
  have hCount : RingCountInv
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i)
      n (rem - 1) next (unlink R) := by
    have hBase := RingCountInv.unlink ⟨hRing, hRemCount, hRemLeN⟩ hRingLen
    simpa [hPrev, hNext] using hBase
  have hState : L3CoreState
      (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
      po no vo n (rem - 1) next (unlink R) X Y
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i) :=
    ⟨hPoints', ⟨⟨hcells.2, hcells.1⟩, hCount⟩⟩
  have hBitsN : ReflexBits blkN ro n F := by
    rw [hblkN]
    exact reflexBits_u32_array_store_frame blk no n prev next ro F hBits hN
      hPrevRing hNoBitmap
  have hlenN : blkN.length = blk.length := by
    rw [hblkN]
    simp only [List.length_append, List.length_take, List.length_drop, encodeLE_length]
    omega
  have hBitsFinal : ReflexBits
      (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
      ro n F :=
    reflexBits_u32_array_store_frame blkN vo n next prev ro F hBitsN
      (by rw [hlenN]; exact hV) hNextRing hVoBitmap
  refine ⟨{ s2' with locals := s2'.locals.upd 15 (.int u32 (rem - 1)) }, ?_,
    ⟨s2', hprv, hset⟩, hmem, ⟨hState, hBitsFinal⟩, ?_, ?_, ?_, ?_⟩
  · simpa [l3ClipStoreTo] using
      ExS.seq hout (ExS.seq hnxt (ExS.seq hprv (ExS.seq hset ExS.skip)))
  · simp [Locals.upd]
  · exact hro'
  · intro i hi
    rw [hloc']
    simp [Locals.upd, hi]
  · intro b hb
    rw [hframe' b hb, hFrameN b hb]

/-- The two generated ring-link writes preserve the work object's four pointer
    fields and all of its layout bounds. This remains true when the work
    object and the ring arrays share one allocation. -/
theorem l3Clip_link_updates_preserve_layout (blk blkN finalBlk : Block)
    (sb po no vo ro n prev next : Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hFirst : blkN =
      blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4))
    (hFinal : finalBlk = blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++
      blkN.drop (vo + 4 * next + 4))
    (hprev : prev < n) (hnext : next < n)
    (hsep : no + 4 * n ≤ vo) (hNo : 32 ≤ no) :
    L3WorkLayout finalBlk sb po no vo ro n := by
  have hFirstBound : no + 4 * prev + 4 ≤ blk.length := by
    have h := hLayout.nextExtent
    omega
  have hFirstLen : blkN.length = blk.length := by
    rw [hFirst]
    simp only [List.length_append, List.length_take, List.length_drop, encodeLE_length]
    omega
  have hSecondBound : vo + 4 * next + 4 ≤ blkN.length := by
    rw [hFirstLen]
    have h := hLayout.prevExtent
    omega
  have hFinalLen : finalBlk.length = blk.length := by
    rw [hFinal]
    simp only [List.length_append, List.length_take, List.length_drop, encodeLE_length]
    rw [hFirstLen]
    omega
  have hHeader (cellO : Nat) (old : Block)
      (hOld : List.take 8 (List.drop cellO blk) = old)
      (hHeaderEnd : cellO + 8 ≤ 32) :
      List.take 8 (List.drop cellO finalBlk) = old := by
    have hFirst : List.take 8 (List.drop cellO blkN) = old := by
      rw [hFirst]
      apply arr_other_store blk (no + 4 * prev) (encodeLE 4 next) cellO 8 old hOld
      · rw [encodeLE_length]
        exact hFirstBound
      · left
        omega
    rw [hFinal]
    apply arr_other_store blkN (vo + 4 * next) (encodeLE 4 prev) cellO 8 old hFirst
    · rw [encodeLE_length]
      exact hSecondBound
    · left
      have hVo : 32 ≤ vo := by omega
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFinalLen]
    exact hLayout.workLength
  · exact hHeader 0 _ hLayout.pointsPtr (by omega)
  · exact hHeader 8 _ hLayout.nextPtr (by omega)
  · exact hHeader 16 _ hLayout.prevPtr (by omega)
  · exact hHeader 24 _ hLayout.reflexPtr (by omega)
  · rw [hFinalLen]
    exact hLayout.pointsExtent
  · rw [hFinalLen]
    exact hLayout.nextExtent
  · rw [hFinalLen]
    exact hLayout.prevExtent
  · rw [hFinalLen]
    exact hLayout.reflexExtent
  · exact hLayout.pointsOffset
  · exact hLayout.nextOffset
  · exact hLayout.prevOffset
  · exact hLayout.reflexOffset

/-- Starting from loop3's runtime and output invariants, execute emission,
    both generated link stores, and the remaining-count decrement. This
    packages the concrete post-unlink snapshot consumed by the reflex bridge. -/
theorem l3Clip_store_from_loopstate_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k prev next : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hOutput : L3OutputState st ob k ts)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hro : st.ro = false) (h0 : st.locals 0 = some (.ptr sb 0))
    (h19 : st.locals 19 = some (.int u32 prev))
    (h16 : st.locals 16 = some (.int u32 cur))
    (h20 : st.locals 20 = some (.int u32 next))
    (hprev : prev = PV cur) (hnext : next = NX cur)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) (hsep : no + 4 * n ≤ vo)
    (hnSigned : n < 2147483648) (hactive : 3 < remaining)
    (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no) :
    ∃ sEmit sNext sf sl finalBlk,
      ExS Gen.prog st
        (.call none 27 [(.var 2), (.const (.ptr 1004 0)), (.var 19), (.var 16), (.var 20)])
        .normal sEmit ∧
      sEmit.locals = st.locals ∧ sEmit.ro = st.ro ∧
      L3OutputState sEmit ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      ExS Gen.prog sEmit
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
          (.var 20)) .normal sNext ∧
      L3OutputState sNext ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      ExS Gen.prog sNext
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
          (.var 19)) .normal sl ∧
      ExS Gen.prog sl
        (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
          (.const (.int u32 1))))) .normal sf ∧
      sf.mem sb = some finalBlk ∧
      finalBlk = (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4)).take (vo + 4 * next) ++ encodeLE 4 prev ++ (blk.take (no + 4 * prev) ++ encodeLE 4 next ++ blk.drop (no + 4 * prev + 4)).drop (vo + 4 * next + 4) ∧
      L3WorkLayout finalBlk sb po no vo ro n ∧
      L3FullState finalBlk po no vo ro n (remaining - 1) next (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) F ∧
      sf.locals 15 = some (.int u32 (remaining - 1)) ∧
      sf.ro = st.ro ∧ (∀ i, i ≠ 15 → sf.locals i = st.locals i) ∧
      (∀ b, b ≠ sb → sf.mem b = sEmit.mem b) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sEmit.mem b = st.mem b) := by
  have hStateOrig := hState
  have hOutputOrig := hOutput
  rcases hState with ⟨blkState, hStateMem, hFull, h15, _, _, _⟩
  have hBlkEq : blkState = blk := Option.some.inj (hStateMem.symm.trans hblk)
  subst blkState
  rcases hFull with ⟨⟨hPoints, ⟨⟨hNXCells, hPVCells⟩, hRingCount⟩⟩, hBits⟩
  have hRingCountOrig := hRingCount
  rcases hOutput with ⟨_, ⟨out, hOutMem, hOutCells⟩, _, _⟩
  obtain ⟨sEmit, sNext, blkN, hEmit, hMemScratch, hLocalsEmit, hROEmit,
      hOutputEmit, hNxt, hmemNext, hblkN, hCellsNext, hOutputNext, hOutputLenNext,
      hLocalsNext, hroNext,
      hFrameNext⟩ :=
    l3Clip_emit_nxt_from_loopstate_exs st sb po no vo ro n remaining cur guard relax
      ob k prev next ts R X Y NX PV F blk hStateOrig hblk hOutputOrig hLayout hro h0 h19 h16 h20
      hprev hnext hk hlen hob hObScratch hCounterScratch hsep hnSigned hactive hsb
  have hRingLen : 2 ≤ R.length := by
    rcases hRingCount with ⟨_, hRemainingEq, _⟩
    rw [← hRemainingEq]
    omega
  rcases hRingCount with ⟨hRing, _, _⟩
  have hdata := RingInv_data hRing (by omega)
  have hCurMem : cur ∈ R := by rw [hdata]; simp
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hprevMem : PV cur ∈ R := hPmem cur hCurMem
  have hnextMem : NX cur ∈ R := RingInv.succ_mem ring hRingLen cur hCurMem
  have hprevLt : prev < n := by rw [hprev]; exact hBound (PV cur) hprevMem
  have hnextLt : next < n := by rw [hnext]; exact hBound (NX cur) hnextMem
  have hRemLt : remaining < 4294967296 := by omega
  obtain ⟨sf, hClipStore, ⟨sl, hPrv, hDec⟩, hmemFinal, hFullFinal, h15Final,
      hroFinal, hlocalsFinal, hframeFinal⟩ :=
    l3ClipStore_exs st sEmit sNext 2 1004 19 16 20 ob sb k prev cur next po no vo ro n
      prev next remaining out blk blkN NX PV X Y cur R hEmit hNxt (by rw [hMemScratch]; exact hblk) hLocalsEmit hROEmit
      hmemNext hLocalsNext (hroNext.trans hro.symm) hFrameNext.1 hCellsNext hPoints F hBits
      hPointN hPointV hNoBitmap hVoBitmap hro
      hblkN hLayout.prevPtr hLayout.nextExtent hLayout.prevExtent hNXCells hPVCells
      hprevLt hnextLt hLayout.workLength hsep hNo hsb hLayout.prevOffset
      h19 h20 h0 hRingCountOrig hRingLen hprev hnext
      (by omega) hnextLt h15
      (by omega) hRemLt
  have hFinalLayout := l3Clip_link_updates_preserve_layout blk blkN
      (blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4))
      sb po no vo ro n prev next hLayout hblkN rfl hprevLt hnextLt hsep hNo
  have hOutputLenFinal : ∃ outBefore outAfter, st.mem ob = some outBefore ∧
      sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    rcases hOutputLenNext with ⟨outBefore, outNext, hOutBefore, hOutNext, hOutLength⟩
    have hOutEmit : sEmit.mem ob = some outNext := by
      calc
        sEmit.mem ob = sNext.mem ob := (hFrameNext.1 ob hObScratch).symm
        _ = some outNext := hOutNext
    have hOutFinal : sf.mem ob = some outNext := by
      calc
        sf.mem ob = sEmit.mem ob := hframeFinal ob hObScratch
        _ = some outNext := hOutEmit
    exact ⟨outBefore, outNext, hOutBefore, hOutFinal, hOutLength⟩
  exact ⟨sEmit, sNext, sf, sl,
    blkN.take (vo + 4 * next) ++ encodeLE 4 prev ++ blkN.drop (vo + 4 * next + 4),
    hEmit, hLocalsEmit, hROEmit, hOutputEmit, hNxt, hOutputNext, hPrv, hDec, hmemFinal,
    (by rw [hblkN]), hFinalLayout, hFullFinal,
    h15Final, hroFinal, hlocalsFinal, hframeFinal, hOutputLenFinal,
    fun b hbo hbc hbs => (hFrameNext.1 b hbs).symm.trans (hFrameNext.2 b hbo hbc hbs)⟩

/-- The concrete `nxt`/`prv` cell updates are exactly the abstract unlink
    functions used by the ring invariant, when `prev` and `next` are the
    predecessor and successor of the current corner. -/
theorem l3_clip_ringinv {S P : Nat → Nat} {n cur prev next : Nat} {R : List Nat}
    (hRing : RingInv S P n cur R) (hLen : 2 ≤ R.length)
    (hprev : prev = P cur) (hnext : next = S cur) :
    RingInv (fun i => if i = prev then next else S i)
      (fun i => if i = next then prev else P i) n next (unlink R) := by
  subst prev
  subst next
  exact RingInv_unlink hRing hLen

/-- The concrete predecessor/successor names from the clip branch instantiate
    `RingCountInv.unlink`: after the link stores, `remaining` and the ring
    length both decrease by one, and the new cursor is `next`. -/
theorem l3_clip_countinv {S P : Nat → Nat} {n cur prev next rem : Nat} {R : List Nat}
    (hRing : RingCountInv S P n rem cur R) (hLen : 2 ≤ R.length)
    (hprev : prev = P cur) (hnext : next = S cur) :
    RingCountInv
      (fun i => if i = prev then next else S i)
      (fun i => if i = next then prev else P i)
      n (rem - 1) next (unlink R) := by
  subst prev
  subst next
  exact RingCountInv.unlink hRing hLen

/-- Ranking function for the loop3 scan, including the two relax retries. -/
def l3Measure (n relax remaining guard : Nat) : Nat :=
  remaining * ((n + 2) * (n + 2)) + (2 - relax) * (n + 2) + (remaining + 1 - guard)

/-- The measure's scale dominates any ring whose size is bounded by the
    original polygon vertex count. -/
theorem l3Measure_scale (n remaining : Nat) (hremaining : remaining ≤ n) :
    remaining ≤ (n + 2) * (n + 2) := by
  have hn : n ≤ n + 2 := by omega
  have hk : 1 ≤ n + 2 := by omega
  have hmul := Nat.mul_le_mul_left (n + 2) hk
  have hsq : n + 2 ≤ (n + 2) * (n + 2) := by simpa using hmul
  omega

/-- The scale also covers the one extra unit needed when a forced scan at
    `guard = remaining` clips immediately after incrementing the guard. -/
theorem l3Measure_scale_force (n remaining : Nat) (hremaining : remaining ≤ n) :
    remaining + 1 ≤ (n + 2) * (n + 2) := by
  have hsq : n + 2 ≤ (n + 2) * (n + 2) := by
    have hk : 1 ≤ n + 2 := by omega
    have hmul := Nat.mul_le_mul_left (n + 2) hk
    simpa using hmul
  omega

/-- A non-clipping scan iteration increments `guard` and decreases the rank. -/
theorem l3Measure_advance (n relax remaining guard : Nat)
    (hguard : guard ≤ remaining) :
    l3Measure n relax remaining (guard + 1) + 1 =
      l3Measure n relax remaining guard := by
  simp only [l3Measure]
  omega

/-- A clip removes one survivor and resets `guard`; the rank strictly falls.
    `hScale` is the invariant that the ring size is bounded by the scale used
    in the ranking function. -/
theorem l3Measure_clip (n relax remaining guard : Nat)
    (hrem : 1 ≤ remaining) (hguard : guard ≤ remaining)
    (hScale : remaining ≤ (n + 2) * (n + 2)) :
    l3Measure n relax (remaining - 1) 0 + 1 ≤
      l3Measure n relax remaining guard := by
  simp only [l3Measure]
  have hmul : remaining * ((n + 2) * (n + 2)) =
      (remaining - 1) * ((n + 2) * (n + 2)) + (n + 2) * (n + 2) := by
    have hsplit : remaining = (remaining - 1) + 1 := by omega
    rw [hsplit, Nat.add_mul]
    simp
  omega

/-- The ring-count invariant supplies the scale bound needed to prove that a
    concrete clip decreases the loop3 ranking function. -/
theorem l3Measure_clip_of_count (S P : Nat → Nat) (n relax remaining cur guard : Nat)
    (R : List Nat) (hCount : RingCountInv S P n remaining cur R)
    (hrem : 1 ≤ remaining) (hguard : guard ≤ remaining) :
    l3Measure n relax (remaining - 1) 0 + 1 ≤
      l3Measure n relax remaining guard := by
  exact l3Measure_clip n relax remaining guard hrem hguard
    (l3Measure_scale n remaining hCount.2.2)

/-- Forced clipping follows an exhausted scan.  Since the incoming guard was
    bounded by `remaining`, exhaustion makes the incremented guard exactly
    `remaining + 1`; the tail term is therefore zero before clipping. -/
theorem l3Measure_force_clip (n relax remaining guard : Nat)
    (hrem : 1 ≤ remaining) (hguard : guard ≤ remaining)
    (hForce : remaining < guard + 1)
    (hScale : remaining + 1 ≤ (n + 2) * (n + 2)) :
    l3Measure n relax (remaining - 1) 0 + 1 ≤
      l3Measure n relax remaining (guard + 1) := by
  have hguardEq : guard = remaining := by omega
  rw [hguardEq]
  have htail : remaining + 1 - (remaining + 1) = 0 := by omega
  simp only [l3Measure, htail]
  have hsplit : remaining = (remaining - 1) + 1 := by omega
  have hmul : remaining * ((n + 2) * (n + 2)) =
      (remaining - 1) * ((n + 2) * (n + 2)) + (n + 2) * (n + 2) := by
    rw [hsplit, Nat.add_mul]
    simp
  omega

/-- Ring size bounds also cover the guard's single increment before a forced
    clip, so that path decreases the same ranking function. -/
theorem l3Measure_force_clip_of_count (S P : Nat → Nat)
    (n relax remaining cur guard : Nat) (R : List Nat)
    (hCount : RingCountInv S P n remaining cur R)
    (hrem : 1 ≤ remaining) (hguard : guard ≤ remaining)
    (hForce : remaining < guard + 1) :
    l3Measure n relax (remaining - 1) 0 + 1 ≤
      l3Measure n relax remaining (guard + 1) := by
  exact l3Measure_force_clip n relax remaining guard hrem hguard hForce
    (l3Measure_scale_force n remaining hCount.2.2)

/-- Exhausting one relax scan phase resets the guard and advances `relax`; the
    phase-scale term dominates the restarted guard count. -/
theorem l3Measure_relax (n relax remaining guard : Nat)
    (hRelax : relax < 2) (hGuard : guard ≤ remaining)
    (hForce : remaining < guard + 1) (hRemaining : remaining ≤ n) :
    l3Measure n (relax + 1) remaining 0 + 1 ≤
      l3Measure n relax remaining guard := by
  have hGuardEq : guard = remaining := by omega
  rw [hGuardEq]
  cases relax with
  | zero => simp [l3Measure]; omega
  | succ r =>
      have hr : r = 0 := by omega
      subst r
      simp [l3Measure]
      omega

/-- Loop termination rank normalized to zero exactly when the generated guard
    `remaining > 3` is false. -/
def l3LoopRank (n relax remaining guard : Nat) : Nat :=
  if remaining ≤ 3 then 0 else l3Measure n relax remaining guard

theorem l3LoopRank_clip_drop (n relax remaining guard : Nat)
    (hRemaining : remaining ≤ n) (hRelax : relax ≤ 2)
    (hGuard : guard ≤ remaining) (hActive : 3 < remaining) :
    l3LoopRank n 0 (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining guard := by
  by_cases hSmall : remaining ≤ 4
  · have hNew : remaining - 1 ≤ 3 := by omega
    have hnot : ¬ remaining ≤ 3 := by omega
    have hPos : 0 < l3LoopRank n relax remaining guard := by
      rw [l3LoopRank, if_neg hnot]
      simp [l3Measure]
      omega
    simp [l3LoopRank, hNew]
    exact hPos
  · have hNewActive : 3 < remaining - 1 := by omega
    have hScale : relax * (n + 2) + guard ≤ (n + 2) * (n + 2) := by
      have hRelaxScaled : relax * (n + 2) ≤ 2 * (n + 2) :=
        Nat.mul_le_mul_right (n + 2) hRelax
      have hThreeScaled : 3 * (n + 2) ≤ (n + 2) * (n + 2) :=
        Nat.mul_le_mul_right (n + 2) (by omega)
      have hGuardScaled : guard ≤ n + 2 := by omega
      omega
    have hPotential : (2 - relax) * (n + 2) + relax * (n + 2) =
        2 * (n + 2) := by
      calc
        (2 - relax) * (n + 2) + relax * (n + 2) =
            ((2 - relax) + relax) * (n + 2) := by rw [Nat.add_mul]
        _ = 2 * (n + 2) := by rw [Nat.sub_add_cancel hRelax]
    have hGuardPotential : remaining + 1 - guard + guard = remaining + 1 := by
      omega
    have hScaleSplit : remaining * ((n + 2) * (n + 2)) =
        (remaining - 1) * ((n + 2) * (n + 2)) + (n + 2) * (n + 2) := by
      calc
        remaining * ((n + 2) * (n + 2)) =
            ((remaining - 1) + 1) * ((n + 2) * (n + 2)) := by congr 1 <;> omega
        _ = (remaining - 1) * ((n + 2) * (n + 2)) +
            (n + 2) * (n + 2) := by rw [Nat.add_mul]; simp
    simp [l3LoopRank, show ¬ remaining ≤ 3 by omega,
      show ¬ remaining - 1 ≤ 3 by omega, l3Measure]
    omega

/-- An active loop state has positive normalized rank. -/
theorem l3LoopRank_pos (n relax remaining guard : Nat) (hactive : 3 < remaining) :
    0 < l3LoopRank n relax remaining guard := by
  have hnot : ¬ remaining ≤ 3 := by omega
  rw [l3LoopRank, if_neg hnot]
  simp only [l3Measure]
  have hn2 : 0 < n + 2 := by omega
  have hscale : 0 < (n + 2) * (n + 2) := Nat.mul_pos hn2 hn2
  have hmul : 0 < remaining * ((n + 2) * (n + 2)) := Nat.mul_pos (by omega) hscale
  exact Nat.lt_of_lt_of_le hmul (by
    calc
      remaining * ((n + 2) * (n + 2)) ≤
          remaining * ((n + 2) * (n + 2)) + (2 - relax) * (n + 2) :=
            Nat.le_add_right _ _
      _ ≤ remaining * ((n + 2) * (n + 2)) + (2 - relax) * (n + 2) +
          (remaining + 1 - guard) := Nat.le_add_right _ _)

/-- Advancing the scan lowers the normalized rank while the loop remains
    active. -/
theorem l3LoopRank_advance (n relax remaining guard : Nat)
    (hactive : 3 < remaining) (hguard : guard ≤ remaining) :
    l3LoopRank n relax remaining (guard + 1) + 1 =
      l3LoopRank n relax remaining guard := by
  have hnot : ¬ remaining ≤ 3 := by omega
  simp [l3LoopRank, hnot]
  exact l3Measure_advance n relax remaining guard hguard

/-- Removing one corner lowers the normalized rank, including the iteration
    that reaches the loop's `remaining ≤ 3` exit boundary. -/
theorem l3LoopRank_clip (n relax remaining guard : Nat)
    (hactive : 3 < remaining) (hrem : 1 ≤ remaining)
    (hguard : guard ≤ remaining)
    (hScale : remaining ≤ (n + 2) * (n + 2)) :
    l3LoopRank n relax (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining guard := by
  by_cases hnext : remaining - 1 ≤ 3
  · have hnew : remaining ≤ 4 := by omega
    have hnot : ¬ remaining ≤ 3 := by omega
    simp only [l3LoopRank, if_pos hnext, if_neg hnot]
    have hpos := l3LoopRank_pos n relax remaining guard hactive
    simpa [l3LoopRank, if_neg hnot] using Nat.succ_le_iff.mpr hpos
  · have hnextActive : ¬ remaining - 1 ≤ 3 := hnext
    have hnew : ¬ remaining ≤ 4 := by omega
    have hnot : ¬ remaining ≤ 3 := by omega
    simp only [l3LoopRank, if_neg hnextActive, if_neg hnot]
    exact l3Measure_clip n relax remaining guard hrem hguard hScale

/-- The ring-count invariant supplies the scale bound for normalized clip
    descent. -/
theorem l3LoopRank_clip_of_count (S P : Nat → Nat) (n relax remaining cur guard : Nat)
    (R : List Nat) (hCount : RingCountInv S P n remaining cur R)
    (hactive : 3 < remaining) (hrem : 1 ≤ remaining)
    (hguard : guard ≤ remaining) :
    l3LoopRank n relax (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining guard := by
  exact l3LoopRank_clip n relax remaining guard hactive hrem hguard
    (l3Measure_scale n remaining hCount.2.2)

/-- Exhausting one scan phase and raising `relax` lowers the normalized rank
    while `remaining` keeps the loop active. -/
theorem l3LoopRank_relax (n relax remaining guard : Nat)
    (hactive : 3 < remaining) (hRelax : relax < 2)
    (hGuard : guard ≤ remaining) (hForce : remaining < guard + 1)
    (hRemaining : remaining ≤ n) :
    l3LoopRank n (relax + 1) remaining 0 + 1 ≤
      l3LoopRank n relax remaining guard := by
  have hnot : ¬ remaining ≤ 3 := by omega
  simp only [l3LoopRank, if_neg hnot]
  exact l3Measure_relax n relax remaining guard hRelax hGuard hForce hRemaining

/-- The ring-count invariant provides the vertex bound for a relax retry. -/
theorem l3LoopRank_relax_of_count (S P : Nat → Nat) (n relax remaining cur guard : Nat)
    (R : List Nat) (hCount : RingCountInv S P n remaining cur R)
    (hactive : 3 < remaining) (hRelax : relax < 2)
    (hGuard : guard ≤ remaining) (hForce : remaining < guard + 1) :
    l3LoopRank n (relax + 1) remaining 0 + 1 ≤
      l3LoopRank n relax remaining guard :=
  l3LoopRank_relax n relax remaining guard hactive hRelax hGuard hForce hCount.2.2

/-- A generated scan advance consumes the concrete runtime invariant, rotates
    its abstract ring cursor, and decreases the normalized loop rank. -/
theorem l3Tail_advance_loopstate_rank_exs (st : State)
    (sb po no vo ro n remaining cur next guard relax : Nat) (R : List Nat)
    (X Y S P : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y S P F)
    (hLen : 2 ≤ R.length) (hNext : next = S cur)
    (h20 : st.locals 20 = some (.int u32 next))
    (h20lt : next < 4294967296) (hGuardLt : guard < 4294967296)
    (hRemLt : remaining < 4294967296) (hStep : guard + 1 ≤ remaining)
    (hactive : 3 < remaining) (hGuardBound : guard ≤ remaining) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining next (guard + 1) relax
        (rotate R) X Y S P F ∧
      l3LoopRank n relax remaining (guard + 1) + 1 =
        l3LoopRank n relax remaining guard ∧ sf.mem = st.mem ∧
      sf.locals 2 = st.locals 2 := by
  rcases hState with ⟨blk, hblk, hFull, h15, h16, h17, h18⟩
  obtain ⟨sf, hrun, hmem, hro, h16', h17', hlocals, hFull'⟩ :=
    l3Tail_advance_fullstate_exs st S P n remaining cur next guard ro R blk po no vo X Y F
      hFull hLen hNext h20 h15 h17 h20lt hGuardLt hRemLt hStep
  have h15' : sf.locals 15 = some (.int u32 remaining) := by
    rw [hlocals 15 (by decide) (by decide), h15]
  have h18' : sf.locals 18 = some (.int IntTy.i32 relax) := by
    rw [hlocals 18 (by decide) (by decide), h18]
  have hblk' : sf.mem sb = some blk := by rw [hmem]; exact hblk
  refine ⟨sf, hrun, ⟨blk, hblk', hFull', h15', h16', h17', h18'⟩, ?_, hmem, ?_⟩
  · exact l3LoopRank_advance n relax remaining guard hactive hGuardBound
  · exact hlocals 2 (by decide) (by decide)

/-- One complete no-clip iteration in the ordinary scan-advance case. The
    prefix is derived from shared memory, both decision guards are false, and
    the generated clip test skips before the measured tail advance. -/
theorem l3Body_skip_advance_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvFalse : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hGuardLt : guard < 4294967296) (hRemLt : remaining < 4294967296)
    (hGuardBound : guard ≤ remaining) (hAdvance : guard + 1 ≤ remaining) :
    ∃ sf, ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining (NX cur) (guard + 1) relax
        (rotate R) X Y NX PV F ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      guard + 1 ≤ remaining ∧
      l3LoopRank n relax remaining (guard + 1) + 1 =
        l3LoopRank n relax remaining guard ∧ L3OutputState sf ob k ts ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      sf.mem = st.mem := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, _hPrefix, hRaw, hOrient, hEps, hFlag, hState9, h0, h8,
      h19, h20, _h21, _h22, _h23, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hFrames9.1.trans hLocal2
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hle : EvE Gen.prog s9 l3Le (boolVal false) := by
    simpa [raw, eps, hDegFalse] using l3Le_eval s9 raw eps hRaw hEps
  have hgt : EvE Gen.prog s9 l3Gt (boolVal false) := by
    simpa [raw, orient, eps, hConvFalse] using l3Gt_eval s9 orient eps hOrient hEps
  have hDecision : ExS Gen.prog s9 l3Decision .normal s9 :=
    l3S9_skip_exs s9 hle hgt
  have hClip : ExS Gen.prog s9 l3ClipIte .normal s9 :=
    l3ClipIte_skip_exs s9 hFlag
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hCurLt : cur < n := hBound cur hCurMem
  obtain ⟨sf, hTail, hPost, hRank, hTailMem, hTailLocal2⟩ :=
    l3Tail_advance_loopstate_rank_exs s9 sb po no vo ro n remaining cur
      (NX cur) guard relax R X Y NX PV F hState9 hLen rfl h20
      (hNXBound cur hCurLt) hGuardLt hRemLt hAdvance hactive
      hGuardBound
  have hOutputPost : L3OutputState sf ob k ts := by
    rcases hOutput9 with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hTailLocal2.trans hLocal2
    · calc
        sf.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hTailMem
        _ = some out := hOutMem
    · calc
        sf.mem 1004 = s9.mem 1004 := congrArg (fun mem => mem 1004) hTailMem
        _ = encodeLE 4 k := hCounter
  have hBody : ExS Gen.prog st l3Body .normal sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal sf :=
      ExS.seq hDecision (ExS.seq hClip hTail)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  have hOutputCapacity : ∃ outBefore outAfter, st.mem ob = some outBefore ∧
      sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    rcases hOutput with ⟨_, ⟨out, hOutMem, _⟩, _, _⟩
    refine ⟨out, out, hOutMem, ?_, rfl⟩
    calc
      sf.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hTailMem
      _ = st.mem ob := congrArg (fun mem => mem ob) hmemPre
      _ = some out := hOutMem
  have hLayoutPost : ∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n := by
    have hmemSf : sf.mem sb = some blk := by
      calc
        sf.mem sb = s9.mem sb := congrArg (fun mem => mem sb) hTailMem
        _ = st.mem sb := congrArg (fun mem => mem sb) hmemPre
        _ = some blk := hblk
    exact ⟨blk, hmemSf, hLayout⟩
  exact ⟨sf, hBody, hPost, hLayoutPost, hAdvance, hRank, hOutputPost, hOutputCapacity,
    hTailMem.trans hmemPre⟩

/-- The double-false decision also composes with a no-clip relax retry. This
    closes the second non-forced tail outcome of the generated loop3 body. -/
theorem l3Body_skip_relax_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvFalse : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hRemLt : remaining < 4294967296) (hGuardBound : guard ≤ remaining)
    (hForce : remaining < guard + 1) (hRelax : relax < 2) :
    ∃ sf, ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining (NX cur) 0 (relax + 1)
        (rotate R) X Y NX PV F ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n (relax + 1) remaining 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧ L3OutputState sf ob k ts ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      sf.mem = st.mem := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, _hPrefix, hRaw, hOrient, hEps, hFlag, hState9, h0, h8,
      h19, h20, _h21, _h22, _h23, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hFrames9.1.trans hLocal2
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hle : EvE Gen.prog s9 l3Le (boolVal false) := by
    simpa [raw, eps, hDegFalse] using l3Le_eval s9 raw eps hRaw hEps
  have hgt : EvE Gen.prog s9 l3Gt (boolVal false) := by
    simpa [raw, orient, eps, hConvFalse] using l3Gt_eval s9 orient eps hOrient hEps
  have hDecision : ExS Gen.prog s9 l3Decision .normal s9 :=
    l3S9_skip_exs s9 hle hgt
  have hClip : ExS Gen.prog s9 l3ClipIte .normal s9 :=
    l3ClipIte_skip_exs s9 hFlag
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hCurLt : cur < n := hBound cur hCurMem
  have hblkPrefix : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  rcases hState9 with ⟨blk9, hblkState, hFull, h15, _h16, h17, h18⟩
  have hBlkEq : blk9 = blk := Option.some.inj (hblkState.symm.trans hblkPrefix)
  subst blk9
  obtain ⟨sf, hTail, hmem, hro, h16', h17', h18', hlocals, hFull'⟩ :=
    l3Tail_relax_fullstate_exs s9 po no vo ro n cur (NX cur) remaining guard relax R
      blk X Y NX PV F hFull hLen rfl h20 h15 h17 h18 hGuardLt hGuardStepLt
      hRemLt hForce hRelax
  have h15' : sf.locals 15 = some (.int u32 remaining) := by
    rw [hlocals 15 (by decide) (by decide) (by decide), h15]
  have hblk' : sf.mem sb = some blk := by rw [hmem]; exact hblkPrefix
  have hPost : L3LoopState sf sb po no vo ro n remaining (NX cur) 0 (relax + 1)
      (rotate R) X Y NX PV F := ⟨blk, hblk', hFull', h15', h16', h17', h18'⟩
  have hOutputPost : L3OutputState sf ob k ts := by
    rcases hOutput9 with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hlocals 2 (by decide) (by decide) (by decide) |>.trans hLocal2
    · calc
        sf.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hmem
        _ = some out := hOutMem
    · calc
        sf.mem 1004 = s9.mem 1004 := congrArg (fun mem => mem 1004) hmem
        _ = encodeLE 4 k := hCounter
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  have hRank : l3LoopRank n (relax + 1) remaining 0 + 1 ≤
      l3LoopRank n relax remaining guard :=
    l3LoopRank_relax_of_count NX PV n relax remaining cur guard R hCount
      hactive hRelax hGuardBound hForce
  have hBody : ExS Gen.prog st l3Body .normal sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal sf :=
      ExS.seq hDecision (ExS.seq hClip hTail)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  have hOutputCapacity : ∃ outBefore outAfter, st.mem ob = some outBefore ∧
      sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    rcases hOutput with ⟨_, ⟨out, hOutMem, _⟩, _, _⟩
    refine ⟨out, out, hOutMem, ?_, rfl⟩
    calc
      sf.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hmem
      _ = st.mem ob := congrArg (fun mem => mem ob) hmemPre
      _ = some out := hOutMem
  have hLayoutPost : ∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n := by
    have hmemSf : sf.mem sb = some blk := by
      calc
        sf.mem sb = s9.mem sb := congrArg (fun mem => mem sb) hmem
        _ = st.mem sb := congrArg (fun mem => mem sb) hmemPre
        _ = some blk := hblk
    exact ⟨blk, hmemSf, hLayout⟩
  exact ⟨sf, hBody, hPost, hLayoutPost, hRank, hOutputPost, hOutputCapacity,
    hmem.trans hmemPre⟩

/-- A convex, blocker-found iteration also skips clipping and advances the scan.
    The predecessor loop is instantiated from the ring state, its endpoint and
    blocker flag determine local 27, and the measured ordinary tail follows. -/
theorem l3Body_conv_blocked_advance_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvTrue : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hBlocked : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      (List.range T).any (fun t =>
        predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
          (F64.mulBits ed (l3EpsSel relax))
          (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
          (iter NX t (NX (NX cur)))) = true)
    (hGuardLt : guard < 4294967296) (hRemLt : remaining < 4294967296)
    (hGuardBound : guard ≤ remaining) (hAdvance : guard + 1 ≤ remaining) :
    ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining (NX cur) (guard + 1) relax
        (rotate R) X Y NX PV F ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax remaining (guard + 1) + 1 =
        l3LoopRank n relax remaining guard ∧ L3OutputState sf ob k ts ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      sf.mem = st.mem := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, hRaw, hOrient, hEps, hFlag, hState9, h0, h8,
      h19, h20, h21, h22, h23, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hFrames9.1.trans hLocal2
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have hDecisionResult := l3S9_conv_from_loopstate_exs st s9 sb po no vo ro n
    remaining cur guard relax R X Y NX PV F blk hPrefix hState9 hFlag hblk9 hLayout
    hbase hnSigned hactive hcoordBound hNXBound wd raw orient eps hwd hep
    h0 h8 h19 h20 h21 h22 h23 hRaw hOrient hEps hDegFalse hConvTrue
  obtain ⟨T, s10, hT, hChain, hDecision, h27, hState10, h20Frame⟩ := hDecisionResult
  rcases h20Frame with ⟨h20PreFrame, hLocal2Frame, _h0Frame, _h6Frame,
    _h8Frame, _h19Frame, hMemFrame, _hRoFrame⟩
  have hBlockers := hBlocked T hT hChain
  have hBlockers' : (List.range T).any (fun t =>
      predGv (fun v => bt blk (ro + v / 8)) X Y wd eps
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur)))) = true := by
    simpa [eps] using hBlockers
  have hFlagZero : s10.locals 27 = some (.int IntTy.i32 0) := by
    calc
      s10.locals 27 = (if (List.range T).any (fun t =>
          predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd eps
            (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
            (iter NX t (NX (NX cur)))) then s9.locals 27
            else some (.int IntTy.i32 1)) := h27
      _ = some (.int IntTy.i32 0) := by rw [if_pos hBlockers']; exact hFlag
  have hClip : ExS Gen.prog s10 l3ClipIte .normal s10 :=
    l3ClipIte_skip_exs s10 hFlagZero
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hCurLt : cur < n := hBound cur hCurMem
  have h20' : s10.locals 20 = some (.int u32 (NX cur)) := h20PreFrame.trans h20
  obtain ⟨sf, hTail, hPost, hRank, hTailMem, hTailLocal2⟩ :=
    l3Tail_advance_loopstate_rank_exs s10 sb po no vo ro n remaining cur
      (NX cur) guard relax R X Y NX PV F hState10 hLen rfl h20'
      (hNXBound cur hCurLt) hGuardLt hRemLt hAdvance hactive hGuardBound
  have hOutput10 : L3OutputState s10 ob k ts := by
    rcases hOutput9 with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hLocal2Frame.trans hLocal2
    · calc
        s10.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hMemFrame
        _ = some out := hOutMem
    · calc
        s10.mem 1004 = s9.mem 1004 := congrArg (fun mem => mem 1004) hMemFrame
        _ = encodeLE 4 k := hCounter
  have hOutputPost : L3OutputState sf ob k ts := by
    rcases hOutput10 with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hTailLocal2.trans hLocal2
    · calc
        sf.mem ob = s10.mem ob := congrArg (fun mem => mem ob) hTailMem
        _ = some out := hOutMem
    · calc
        sf.mem 1004 = s10.mem 1004 := congrArg (fun mem => mem 1004) hTailMem
        _ = encodeLE 4 k := hCounter
  have hBody : ExS Gen.prog st l3Body .normal sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal sf :=
      ExS.seq hDecision (ExS.seq hClip hTail)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  have hOutputCapacity : ∃ outBefore outAfter, st.mem ob = some outBefore ∧
      sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    rcases hOutput with ⟨_, ⟨out, hOutMem, _⟩, _, _⟩
    refine ⟨out, out, hOutMem, ?_, rfl⟩
    calc
      sf.mem ob = s10.mem ob := congrArg (fun mem => mem ob) hTailMem
      _ = s9.mem ob := congrArg (fun mem => mem ob) hMemFrame
      _ = st.mem ob := congrArg (fun mem => mem ob) hmemPre
      _ = some out := hOutMem
  have hLayoutPost : ∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n := by
    have hmemSf : sf.mem sb = some blk := by
      calc
        sf.mem sb = s10.mem sb := congrArg (fun mem => mem sb) hTailMem
        _ = s9.mem sb := congrArg (fun mem => mem sb) hMemFrame
        _ = st.mem sb := congrArg (fun mem => mem sb) hmemPre
        _ = some blk := hblk
    exact ⟨blk, hmemSf, hLayout⟩
  exact ⟨T, sf, hT, hChain, hBody, hPost, hLayoutPost, hRank, hOutputPost, hOutputCapacity,
    hTailMem.trans (hMemFrame.trans hmemPre)⟩

/-- A generated relax retry preserves the shared memory and cursor, resets
    the scan guard, increments `relax`, and lowers the same runtime rank. -/
theorem l3Tail_relax_loopstate_rank_exs (st : State)
    (sb po no vo ro n remaining cur next guard relax : Nat) (R : List Nat)
    (X Y S P : Nat → Nat) (F : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y S P F)
    (h20 : st.locals 20 = some (.int u32 next))
    (hLen : 2 ≤ R.length) (hNext : next = S cur)
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hRemLt : remaining < 4294967296) (hForce : remaining < guard + 1)
    (hRelax : relax < 2) (hactive : 3 < remaining)
    (hGuardBound : guard ≤ remaining) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining next 0 (relax + 1)
        (rotate R) X Y S P F ∧
      l3LoopRank n (relax + 1) remaining 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧ sf.mem = st.mem ∧
      sf.locals 2 = st.locals 2 := by
  rcases hState with ⟨blk, hblk, hFull, h15, h16, h17, h18⟩
  obtain ⟨sf, hrun, hmem, hro, h16', h17', h18', hlocals, hFull'⟩ :=
    l3Tail_relax_fullstate_exs st po no vo ro n cur next remaining guard relax R blk
      X Y S P F hFull hLen hNext h20 h15 h17 h18 hGuardLt hGuardStepLt hRemLt hForce hRelax
  have h15' : sf.locals 15 = some (.int u32 remaining) := by
    rw [hlocals 15 (by decide) (by decide) (by decide), h15]
  have hblk' : sf.mem sb = some blk := by rw [hmem]; exact hblk
  refine ⟨sf, hrun,
    ⟨blk, hblk', hFull', h15', h16', h17', h18'⟩, ?_, hmem, ?_⟩
  ·
    rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
    exact l3LoopRank_relax_of_count S P n relax remaining cur guard R hCount
      hactive hRelax hGuardBound hForce
  · exact hlocals 2 (by decide) (by decide) (by decide)

/-- A convex decision with a predecessor blocker skips clipping and takes
    the generated relax retry. The retry preserves the current loop state and
    lowers the runtime rank. -/
theorem l3Body_conv_blocked_relax_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvTrue : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hBlocked : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      (List.range T).any (fun t =>
        predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
          (F64.mulBits ed (l3EpsSel relax))
          (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
          (iter NX t (NX (NX cur)))) = true)
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hRemLt : remaining < 4294967296) (hGuardBound : guard ≤ remaining)
    (hForce : remaining < guard + 1) (hRelax : relax < 2) :
    ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining (NX cur) 0 (relax + 1)
        (rotate R) X Y NX PV F ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n (relax + 1) remaining 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧ L3OutputState sf ob k ts ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      sf.mem = st.mem := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, hRaw, hOrient, hEps, hFlag, hState9, h0, h8,
      h19, h20, h21, h22, h23, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hFrames9.1.trans hLocal2
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have hDecisionResult := l3S9_conv_from_loopstate_exs st s9 sb po no vo ro n
    remaining cur guard relax R X Y NX PV F blk hPrefix hState9 hFlag hblk9 hLayout
    hbase hnSigned hactive hcoordBound hNXBound wd raw orient eps hwd hep
    h0 h8 h19 h20 h21 h22 h23 hRaw hOrient hEps hDegFalse hConvTrue
  obtain ⟨T, s10, hT, hChain, hDecision, h27, hState10, h20Frame⟩ := hDecisionResult
  rcases h20Frame with ⟨h20PreFrame, hLocal2Frame, _h0Frame, _h6Frame,
    _h8Frame, _h19Frame, hMemFrame, _hRoFrame⟩
  have hBlockers := hBlocked T hT hChain
  have hBlockers' : (List.range T).any (fun t =>
      predGv (fun v => bt blk (ro + v / 8)) X Y wd eps
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur)))) = true := by
    simpa [eps] using hBlockers
  have hFlagZero : s10.locals 27 = some (.int IntTy.i32 0) := by
    calc
      s10.locals 27 = (if (List.range T).any (fun t =>
          predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd eps
            (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
            (iter NX t (NX (NX cur)))) then s9.locals 27
            else some (.int IntTy.i32 1)) := h27
      _ = some (.int IntTy.i32 0) := by rw [if_pos hBlockers']; exact hFlag
  have hClip : ExS Gen.prog s10 l3ClipIte .normal s10 :=
    l3ClipIte_skip_exs s10 hFlagZero
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hCurLt : cur < n := hBound cur hCurMem
  have h20' : s10.locals 20 = some (.int u32 (NX cur)) := h20PreFrame.trans h20
  obtain ⟨sf, hTail, hPost, hRank, hTailMem, hTailLocal2⟩ :=
    l3Tail_relax_loopstate_rank_exs s10 sb po no vo ro n remaining cur
      (NX cur) guard relax R X Y NX PV F hState10 h20' hLen rfl hGuardLt
      hGuardStepLt hRemLt hForce hRelax hactive hGuardBound
  have hOutput10 : L3OutputState s10 ob k ts := by
    rcases hOutput9 with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hLocal2Frame.trans hLocal2
    · calc
        s10.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hMemFrame
        _ = some out := hOutMem
    · calc
        s10.mem 1004 = s9.mem 1004 := congrArg (fun mem => mem 1004) hMemFrame
        _ = encodeLE 4 k := hCounter
  have hOutputPost : L3OutputState sf ob k ts := by
    rcases hOutput10 with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hK⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hK⟩
    · exact hTailLocal2.trans hLocal2
    · calc
        sf.mem ob = s10.mem ob := congrArg (fun mem => mem ob) hTailMem
        _ = some out := hOutMem
    · calc
        sf.mem 1004 = s10.mem 1004 := congrArg (fun mem => mem 1004) hTailMem
        _ = encodeLE 4 k := hCounter
  have hBody : ExS Gen.prog st l3Body .normal sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal sf :=
      ExS.seq hDecision (ExS.seq hClip hTail)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  have hOutputCapacity : ∃ outBefore outAfter, st.mem ob = some outBefore ∧
      sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    rcases hOutput with ⟨_, ⟨out, hOutMem, _⟩, _, _⟩
    refine ⟨out, out, hOutMem, ?_, rfl⟩
    calc
      sf.mem ob = s10.mem ob := congrArg (fun mem => mem ob) hTailMem
      _ = s9.mem ob := congrArg (fun mem => mem ob) hMemFrame
      _ = st.mem ob := congrArg (fun mem => mem ob) hmemPre
      _ = some out := hOutMem
  have hLayoutPost : ∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n := by
    have hmemSf : sf.mem sb = some blk := by
      calc
        sf.mem sb = s10.mem sb := congrArg (fun mem => mem sb) hTailMem
        _ = s9.mem sb := congrArg (fun mem => mem sb) hMemFrame
        _ = st.mem sb := congrArg (fun mem => mem sb) hmemPre
        _ = some blk := hblk
    exact ⟨blk, hmemSf, hLayout⟩
  exact ⟨T, sf, hT, hChain, hBody, hPost, hLayoutPost, hRank, hOutputPost, hOutputCapacity,
    hTailMem.trans (hMemFrame.trans hmemPre)⟩

/-- A degenerate turn selects the clip arm, and a supplied generated clip
    continuation completes one measured body iteration. -/
theorem l3Body_deg_clip_continue_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (wd ed : Nat) (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hDegTrue : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hGuardBound : guard ≤ remaining)
    (hClipContinue : ∀ s10,
      L3LoopState s10 sb po no vo ro n remaining cur guard relax R X Y NX PV F →
      s10.locals 27 = some (.int IntTy.i32 1) →
      ∃ sf F', ExS Gen.prog s10 l3ClipIte .cont sf ∧
        L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0
          (unlink R) X Y (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) F') :
    ∃ sf F', ExS Gen.prog st l3Body .cont sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0
        (unlink R) X Y (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i) F' ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, h24, _h25, h26, _h27zero, hState9, _l0', _l8',
      _l19, _l20, _l21, _l22, _l23, hmemStages, _hlocal2⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have hle : EvE Gen.prog s9 l3Le (boolVal true) := by
    simpa [raw, eps, hDegTrue] using l3Le_eval s9 raw eps h24 h26
  obtain ⟨s10, hDecision, h27, _h14, hmemDecision, hroDecision, hlocal2Decision, hState10, hDecisionFrames⟩ :=
    l3S9_deg_loopstate_exs s9 sb po no vo ro n remaining cur guard relax R
      X Y NX PV F hState9 hle
  obtain ⟨sf, F', hClip, hPost⟩ := hClipContinue s10 hState10 h27
  have hBody : ExS Gen.prog st l3Body .cont sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont sf :=
      ExS.seq hDecision (ExS.seq_cont hClip)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  have hRank := l3LoopRank_clip_of_count NX PV n relax remaining cur guard R
    hCount hactive (by omega) hGuardBound
  exact ⟨sf, F', hBody, hPost, hRank⟩

/-- A clear convex predecessor search selects the clip arm. This theorem
    composes that concrete decision with a supplied clip continuation and
    proves the unlink transition decreases the loop rank. -/
theorem l3Body_conv_clear_clip_continue_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvTrue : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hClear : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      ∀ t, t < T → predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
        (F64.mulBits ed (l3EpsSel relax))
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur))) = false)
    (hGuardBound : guard ≤ remaining)
    (hClipContinue : ∀ s10,
      L3LoopState s10 sb po no vo ro n remaining cur guard relax R X Y NX PV F →
      s10.locals 27 = some (.int IntTy.i32 1) →
      ∃ sf F', ExS Gen.prog s10 l3ClipIte .cont sf ∧
        L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0
          (unlink R) X Y (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) F') :
    ∃ T sf F', T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog st l3Body .cont sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0
        (unlink R) X Y (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i) F' ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, h24, h25, h26, h27zero, hState9, l0', l8', l19, l20,
      l21, l22, l23, hmemStages, hlocal2⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have hDecisionResult := l3S9_conv_from_loopstate_exs st s9 sb po no vo ro n
    remaining cur guard relax R X Y NX PV F blk hPrefix hState9 h27zero hblk9
    hLayout hbase hnSigned hactive hcoordBound hNXBound wd raw orient eps hwd hep
    l0' l8' l19 l20 l21 l22 l23 h24 h25 h26 hDegFalse hConvTrue
  have hClear' : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      ∀ t, t < T → predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd eps
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur))) = false := by
    simpa [eps] using hClear
  obtain ⟨T, s10, hT, hChain, hDecision, hFlagOne, hState10, _h20⟩ :=
    l3S9_conv_unblocked_flag_exs st s9 sb po no vo ro n remaining cur guard relax R
      X Y NX PV F blk wd eps hDecisionResult hClear'
  obtain ⟨sf, F', hClip, hPost⟩ := hClipContinue s10 hState10 hFlagOne
  have hBody : ExS Gen.prog st l3Body .cont sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont sf :=
      ExS.seq hDecision (ExS.seq_cont hClip)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  have hRank := l3LoopRank_clip_of_count NX PV n relax remaining cur guard R
    hCount hactive (by omega) hGuardBound
  exact ⟨T, sf, F', hT, hChain, hBody, hPost, hRank⟩

/-- A forced clip lowers the rank even when it also crosses the loop's exit
    boundary. -/
theorem l3LoopRank_force_clip (n relax remaining guard : Nat)
    (hactive : 3 < remaining) (hrem : 1 ≤ remaining)
    (hguard : guard ≤ remaining) (hForce : remaining < guard + 1)
    (hScale : remaining + 1 ≤ (n + 2) * (n + 2)) :
    l3LoopRank n relax (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining (guard + 1) := by
  by_cases hnext : remaining - 1 ≤ 3
  · have hnot : ¬ remaining ≤ 3 := by omega
    simp only [l3LoopRank, if_pos hnext, if_neg hnot]
    have hpos := l3LoopRank_pos n relax remaining (guard + 1) hactive
    simpa [l3LoopRank, if_neg hnot] using Nat.succ_le_iff.mpr hpos
  · have hnot : ¬ remaining ≤ 3 := by omega
    simp only [l3LoopRank, if_neg hnext, if_neg hnot]
    exact l3Measure_force_clip n relax remaining guard hrem hguard hForce hScale

/-- The ring-count invariant supplies the scale bound for a forced clip. -/
theorem l3LoopRank_force_clip_of_count (S P : Nat → Nat)
    (n relax remaining cur guard : Nat) (R : List Nat)
    (hCount : RingCountInv S P n remaining cur R)
    (hactive : 3 < remaining) (hrem : 1 ≤ remaining)
    (hguard : guard ≤ remaining) (hForce : remaining < guard + 1) :
    l3LoopRank n relax (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining (guard + 1) :=
  l3LoopRank_force_clip n relax remaining guard hactive hrem hguard hForce
    (l3Measure_scale_force n remaining hCount.2.2)

/-- The ordinary clip outcome is a measured runtime-state transition: it
    returns `continue`, unlinks the current vertex, resets scan locals, and
    decreases rank using the pre-state `RingCountInv`. -/
theorem l3LoopState_clip_continue_rank_exs (st sf : State)
    (sb po no vo ro n remaining cur guard relax prev next : Nat)
    (R : List Nat) (X Y S P : Nat → Nat) (F F' : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y S P F)
    (hBody : ExS Gen.prog st l3Body .cont sf)
    (hPost : L3LoopState sf sb po no vo ro n (remaining - 1) next 0 0
      (unlink R) X Y (fun i => if i = prev then next else S i)
      (fun i => if i = next then prev else P i) F')
    (hactive : 3 < remaining) (hGuard : guard ≤ remaining) :
    ExS Gen.prog st l3Body .cont sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) next 0 0
        (unlink R) X Y (fun i => if i = prev then next else S i)
        (fun i => if i = next then prev else P i) F' ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard := by
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  exact ⟨hBody, hPost,
    l3LoopRank_clip_of_count S P n relax remaining cur guard R hCount
      hactive (by omega) hGuard⟩

/-- The forced clip outcome is the normal-return counterpart of the ordinary
    `.cont` clip transition. Its rank comparison includes the just-incremented
    scan guard. -/
theorem l3LoopState_force_clip_rank_exs (st sf : State)
    (sb po no vo ro n remaining cur guard relax prev next : Nat)
    (R : List Nat) (X Y S P : Nat → Nat) (F F' : Nat → Bool)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y S P F)
    (hBody : ExS Gen.prog st l3Body .normal sf)
    (hPost : L3LoopState sf sb po no vo ro n (remaining - 1) next 0 0
      (unlink R) X Y (fun i => if i = prev then next else S i)
      (fun i => if i = next then prev else P i) F')
    (hactive : 3 < remaining) (hGuard : guard ≤ remaining)
    (hForce : remaining < guard + 1) :
    ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) next 0 0
        (unlink R) X Y (fun i => if i = prev then next else S i)
        (fun i => if i = next then prev else P i) F' ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining (guard + 1) := by
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  exact ⟨hBody, hPost,
    l3LoopRank_force_clip_of_count S P n relax remaining cur guard R hCount
      hactive (by omega) hGuard hForce⟩

/-- At normalized rank zero, the generated loop guard must be false. -/
theorem l3LoopRank_zero_exit (n relax remaining guard : Nat)
    (hrank : l3LoopRank n relax remaining guard = 0) : remaining ≤ 3 := by
  by_cases h : remaining ≤ 3
  · exact h
  · have hpos := l3LoopRank_pos n relax remaining guard (by omega)
    rw [l3LoopRank, if_neg h] at hrank
    rw [l3LoopRank, if_neg h] at hpos
    omega

/-- A positive normalized rank implies that the generated remaining-count
    guard evaluates to true. -/
theorem l3LoopRank_guard_true_exs (st : State) (n relax remaining guard : Nat)
    (hrank : 0 < l3LoopRank n relax remaining guard)
    (h15 : st.locals 15 = some (.int u32 remaining)) :
    EvE Gen.prog st l3Guard (boolVal true) := by
  have hactive : 3 < remaining := by
    by_cases h : remaining ≤ 3
    · simp [l3LoopRank, h] at hrank
    · omega
  have hcast : EvE Gen.prog st
      (.cast u32 (.const (.int ⟨32, true⟩ 3))) (.int u32 3) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega))
  unfold l3Guard
  apply EvE.bin (EvE.var h15) hcast
  have hdec : decide (remaining > 3) = true := by simp [hactive]
  have hcmp : evalBin .gt (some u32) (.int u32 remaining) (.int u32 3) =
      .ok (boolVal true) := by
    simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32,
      IntTy.modulus, Res.bind, hdec]
  exact hcmp

/-- The generated loop guard is false whenever the normalized rank is zero,
    so the loop body exits through `break`. -/
theorem l3LoopRank_exit_exs (st : State) (n relax remaining guard : Nat)
    (hrank : l3LoopRank n relax remaining guard = 0)
    (h15 : st.locals 15 = some (.int u32 remaining)) :
    ExS Gen.prog st (.ite l3Guard l3Body .brk) .brk st := by
  have hrem := l3LoopRank_zero_exit n relax remaining guard hrank
  have hcast : EvE Gen.prog st
      (.cast u32 (.const (.int ⟨32, true⟩ 3))) (.int u32 3) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 3 (by omega))
  have hguard : EvE Gen.prog st l3Guard (boolVal false) := by
    unfold l3Guard
    apply EvE.bin (EvE.var h15) hcast
    have hcmp : evalBin .gt (some u32) (.int u32 remaining) (.int u32 3) =
        .ok (boolVal false) := by
      have hdec : decide (remaining > 3) = false := by simp [hrem]
      simp [evalBin, isPtr, evalBinInt, binInt, intOf, u32,
        IntTy.modulus, Res.bind, hdec]
    exact hcmp
  exact ExS.ite hguard (bc := false) (truthy_boolVal false) ExS.brk

/-- Assemble a decreasing body invariant into an execution of generated
    loop3. The body may return either `normal` or `continue`; at rank zero,
    the concrete remaining-count local and normalized rank establish the
    generated break branch. -/
theorem l3Loop3_terminate_of_decreasing_body {P : Nat → State → Prop}
    {rank : Nat} {st : State} (vertices : Nat)
    (hinv : P rank st)
    (hstep : ∀ k s, P (k + 1) s → ∃ sf o,
      EvE Gen.prog s l3Guard (boolVal true) ∧
      ExS Gen.prog s l3Body o sf ∧ (o = .normal ∨ o = .cont) ∧ P k sf)
    (hexit : ∀ s, P 0 s → ∃ remaining relax guard,
      s.locals 15 = some (.int u32 remaining) ∧
      l3LoopRank vertices relax remaining guard = 0) :
    ∃ sf, ExS Gen.prog st Gen.tobj_tess_run2d_loop3 .normal sf := by
  have hLoop := ExS.loop_decreasing_post_continue
    (p := Gen.prog) (body := .ite l3Guard l3Body .brk) (step := .skip)
    (P := P) (Q := fun _ => True) hinv
    (by
      intro k s hP
      obtain ⟨sf, o, hguard, hbody, houtcome, hnext⟩ := hstep k s hP
      exact ⟨sf, sf, o,
        ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody,
        houtcome, ExS.skip, hnext⟩)
    (by
      intro s hP
      obtain ⟨remaining, relax, guard, h15, hrank⟩ := hexit s hP
      exact ⟨s, l3LoopRank_exit_exs s vertices relax remaining guard hrank h15, trivial⟩)
  rcases hLoop with ⟨sf, hLoop, _⟩
  exact ⟨sf, by simpa only [loop3_eq] using hLoop⟩

/-- Assemble an arbitrary strict decrease of the normalized Loop3 rank into
    an execution of the generated loop. Unlike the predecessor-only rule,
    this accepts clip and relax transitions that drop the encoded rank by more
    than one. -/
theorem l3Loop3_terminate_of_strictly_decreasing_body
    {P : Nat → State → Prop} {rank : Nat} {st : State} (vertices : Nat)
    (hinv : P rank st)
    (hstep : ∀ k s, P (k + 1) s → ∃ k' sf o,
      EvE Gen.prog s l3Guard (boolVal true) ∧
      ExS Gen.prog s l3Body o sf ∧ (o = .normal ∨ o = .cont) ∧
      P k' sf ∧ k' < k + 1)
    (hexit : ∀ s, P 0 s → ∃ remaining relax guard,
      s.locals 15 = some (.int u32 remaining) ∧
      l3LoopRank vertices relax remaining guard = 0) :
    ∃ sf, ExS Gen.prog st Gen.tobj_tess_run2d_loop3 .normal sf ∧ P 0 sf := by
  have hLoop := ExS.loop_strict_decreasing_post_continue
    (p := Gen.prog) (body := .ite l3Guard l3Body .brk) (step := .skip)
    (P := P) (Q := fun sf => P 0 sf) hinv
    (by
      intro k s hP hk
      have hkEq : (k - 1) + 1 = k := by omega
      have hP' : P ((k - 1) + 1) s := by rw [hkEq]; exact hP
      obtain ⟨k', sf, o, hguard, hbody, houtcome, hnext, hlt⟩ :=
        hstep (k - 1) s hP'
      exact ⟨sf, sf, o, k',
        ExS.ite (p := Gen.prog) hguard (bc := true) (truthy_boolVal true) hbody,
        houtcome, ExS.skip, hnext, (by simpa [hkEq] using hlt)⟩)
    (by
      intro s hP
      obtain ⟨remaining, relax, guard, h15, hrank⟩ := hexit s hP
      exact ⟨s, l3LoopRank_exit_exs s vertices relax remaining guard hrank h15, hP⟩)
  rcases hLoop with ⟨sf, hLoop, hExitInv⟩
  exact ⟨sf, by simpa only [loop3_eq] using hLoop, hExitInv⟩

/-! ## The `update_reflex` statement call -/

/-- The byte written by `tobj_tess_set_reflex(cur, v)` in the reflex bitmap. -/
def rflxByte (wd ed a0 a1 b0 b1 c0 c1 x cur : Nat) : Nat :=
  if (!(f64IsNaN (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1)) || f64IsNaN (F64.negBits ed))
      && decide (f64Key (F64.mulBits wd (orient2dGen a0 a1 b0 b1 c0 c1))
        < f64Key (F64.negBits ed)))
    then x ||| 2 ^ (cur &&& 7) else x &&& (255 - 2 ^ (cur &&& 7))

/-- Bitmap interpretation after refreshing `prev` and then `next`. -/
def l3ReflexPairFlags (wd ed : Nat) (X Y NX PV : Nat → Nat)
    (prev next : Nat) (F : Nat → Bool) : Nat → Bool :=
  fun i => if i = next then
      reflexFlag wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
        (X (NX next)) (Y (NX next))
    else if i = prev then
      reflexFlag wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
        (X (NX prev)) (Y (NX prev))
    else F i

/-- The explicit byte splice written by one reflex refresh at `cur`. -/
def l3ReflexStore (blk : Block) (ro cur wd ed : Nat)
    (X Y NX PV : Nat → Nat) : Block :=
  let o := ro + cur / 8
  blk.take o ++ encodeLE 1
    (rflxByte wd ed (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur)) (bt blk o) cur) ++ blk.drop (o + 1)

/-- One generated reflex refresh changes precisely the selected bitmap bit; all
    other vertex flags keep their value. -/
theorem l3ReflexStore_bits (blk : Block) (ro n cur wd ed : Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hBits : ReflexBits blk ro n F) (hcur : cur < n)
    (hbyte : ro + cur / 8 + 1 ≤ blk.length) :
    ReflexBits (l3ReflexStore blk ro cur wd ed X Y NX PV) ro n
      (fun i => if i = cur then reflexFlag wd ed
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)) else F i) := by
  intro i hi
  have hlen : ro + cur / 8 < blk.length := by omega
  have hbit := bit_after_set blk ro cur i
    (reflexFlag wd ed (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur)))
    hlen
  simpa [l3ReflexStore, rflxByte, reflexFlag, hBits i hi] using hbit

/-- The paired clip refreshes leave every other reflex bit unchanged and set
    the two endpoint bits to their recomputed geometric flags. -/
theorem l3ReflexStore_pair_bits (blk : Block) (ro n prev next wd ed : Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hBits : ReflexBits blk ro n F) (hprev : prev < n) (hnext : next < n)
    (hPrevByte : ro + prev / 8 + 1 ≤ blk.length)
    (hNextByte : ro + next / 8 + 1 ≤ blk.length) :
    ReflexBits
      (l3ReflexStore (l3ReflexStore blk ro prev wd ed X Y NX PV)
        ro next wd ed X Y NX PV) ro n
      (fun i => if i = next then
          reflexFlag wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
            (X (NX next)) (Y (NX next))
        else if i = prev then
          reflexFlag wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
            (X (NX prev)) (Y (NX prev))
        else F i) := by
  have hlen1 : (l3ReflexStore blk ro prev wd ed X Y NX PV).length = blk.length := by
    simpa [l3ReflexStore] using
      (bt_upd_len blk (ro + prev / 8)
        (rflxByte wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
          (X (NX prev)) (Y (NX prev)) (bt blk (ro + prev / 8)) prev)
        (by omega))
  have hNextByte' : ro + next / 8 + 1 ≤
      (l3ReflexStore blk ro prev wd ed X Y NX PV).length := by
    rw [hlen1]
    exact hNextByte
  have hFirst := l3ReflexStore_bits blk ro n prev wd ed X Y NX PV F
    hBits hprev hPrevByte
  have hSecond := l3ReflexStore_bits
    (l3ReflexStore blk ro prev wd ed X Y NX PV) ro n next wd ed X Y NX PV
    (fun i => if i = prev then
      reflexFlag wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
        (X (NX prev)) (Y (NX prev)) else F i)
    hFirst hnext hNextByte'
  exact hSecond

/-- The two generated reflex stores preserve projected points and both ring
    arrays, while updating exactly the two packed bitmap bits. This packages
    the post-refresh shared memory as one loop3 state. -/
theorem l3ReflexPair_fullState (blk : Block) (po no vo ro n remaining cur prev next : Nat)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (wd ed : Nat)
    (hState : L3CoreState blk po no vo n remaining cur R X Y NX PV)
    (hBits : ReflexBits blk ro n F)
    (hPointsBefore : po + 16 * n ≤ ro)
    (hNxtBefore : no + 4 * n ≤ ro) (hPrvBefore : vo + 4 * n ≤ ro)
    (hprev : prev < n) (hnext : next < n)
    (hPrevByte : ro + prev / 8 + 1 ≤ blk.length)
    (hNextByte : ro + next / 8 + 1 ≤ blk.length) :
    L3FullState
      (l3ReflexStore (l3ReflexStore blk ro prev wd ed X Y NX PV)
        ro next wd ed X Y NX PV)
      po no vo ro n remaining cur R X Y NX PV
      (fun i => if i = next then
          reflexFlag wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
            (X (NX next)) (Y (NX next))
        else if i = prev then
          reflexFlag wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
            (X (NX prev)) (Y (NX prev))
        else F i) := by
  rcases hState with ⟨hPoints, ⟨hCells, hCount⟩⟩
  let byte1 := ro + prev / 8
  let value1 := rflxByte wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
    (X (NX prev)) (Y (NX prev)) (bt blk byte1) prev
  let blk1 := blk.take byte1 ++ encodeLE 1 value1 ++ blk.drop (byte1 + 1)
  let byte2 := ro + next / 8
  let value2 := rflxByte wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
    (X (NX next)) (Y (NX next)) (bt blk1 byte2) next
  let blk2 := blk1.take byte2 ++ encodeLE 1 value2 ++ blk1.drop (byte2 + 1)
  have hstore1 : byte1 + 1 ≤ blk.length := by dsimp [byte1]; omega
  have hdisjointP1 : ∀ i, i < n →
      po + 16 * i + 16 ≤ byte1 ∨ byte1 + 1 ≤ po + 16 * i := by
    intro i hi
    left
    dsimp [byte1]
    omega
  have hdisjointN1 : ∀ i, i < n →
      no + 4 * i + 4 ≤ byte1 ∨ byte1 + 1 ≤ no + 4 * i := by
    intro i hi
    left
    dsimp [byte1]
    omega
  have hdisjointV1 : ∀ i, i < n →
      vo + 4 * i + 4 ≤ byte1 ∨ byte1 + 1 ≤ vo + 4 * i := by
    intro i hi
    left
    dsimp [byte1]
    omega
  have hPoints1 : PointCells blk1 po n X Y := by
    dsimp [blk1, byte1, value1]
    exact pointCells_byte_frame blk po n (ro + prev / 8)
      (rflxByte wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
        (X (NX prev)) (Y (NX prev)) (bt blk (ro + prev / 8)) prev)
      X Y hPoints hstore1 (by simpa [byte1] using hdisjointP1)
  have hCells1 : RingCells blk1 no vo n NX PV := by
    dsimp [blk1, byte1, value1]
    exact ringCells_byte_frame blk no vo n (ro + prev / 8)
      (rflxByte wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
        (X (NX prev)) (Y (NX prev)) (bt blk (ro + prev / 8)) prev)
      NX PV hCells hstore1 (by simpa [byte1] using hdisjointN1)
      (by simpa [byte1] using hdisjointV1)
  have hlen1 : blk1.length = blk.length := by
    dsimp [blk1, byte1, value1]
    exact bt_upd_len blk (ro + prev / 8)
      (rflxByte wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
        (X (NX prev)) (Y (NX prev)) (bt blk (ro + prev / 8)) prev)
      (by omega)
  have hstore2 : byte2 + 1 ≤ blk1.length := by
    rw [hlen1]
    dsimp [byte2]
    exact hNextByte
  have hdisjointP2 : ∀ i, i < n →
      po + 16 * i + 16 ≤ byte2 ∨ byte2 + 1 ≤ po + 16 * i := by
    intro i hi
    left
    dsimp [byte2]
    omega
  have hdisjointN2 : ∀ i, i < n →
      no + 4 * i + 4 ≤ byte2 ∨ byte2 + 1 ≤ no + 4 * i := by
    intro i hi
    left
    dsimp [byte2]
    omega
  have hdisjointV2 : ∀ i, i < n →
      vo + 4 * i + 4 ≤ byte2 ∨ byte2 + 1 ≤ vo + 4 * i := by
    intro i hi
    left
    dsimp [byte2]
    omega
  have hPoints2 : PointCells blk2 po n X Y := by
    dsimp [blk2, byte2, value2]
    exact pointCells_byte_frame blk1 po n (ro + next / 8)
      (rflxByte wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
        (X (NX next)) (Y (NX next)) (bt blk1 (ro + next / 8)) next)
      X Y hPoints1 hstore2 (by simpa [byte2] using hdisjointP2)
  have hCells2 : RingCells blk2 no vo n NX PV := by
    dsimp [blk2, byte2, value2]
    exact ringCells_byte_frame blk1 no vo n (ro + next / 8)
      (rflxByte wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
        (X (NX next)) (Y (NX next)) (bt blk1 (ro + next / 8)) next)
      NX PV hCells1 hstore2 (by simpa [byte2] using hdisjointN2)
      (by simpa [byte2] using hdisjointV2)
  have hBits2 := l3ReflexStore_pair_bits blk ro n prev next wd ed X Y NX PV F
    hBits hprev hnext hPrevByte hNextByte
  refine ⟨⟨hPoints2, ⟨hCells2, hCount⟩⟩, ?_⟩
  simpa [blk1, blk2, byte1, byte2, value1, value2, l3ReflexStore] using hBits2

theorem l3_rflxByte_lt (wd ed a0 a1 b0 b1 c0 c1 x cur : Nat)
    (hx : x < 256) : rflxByte wd ed a0 a1 b0 b1 c0 c1 x cur < 256 := by
  simp only [rflxByte]
  split
  · have ht : cur &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hp : 2 ^ (cur &&& 7) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) ht
    exact Nat.or_lt_two_pow (by omega) hp
  · exact Nat.lt_of_le_of_lt Nat.and_le_left hx

/-- `tobj_tess_update_reflex(w, cur, wind, eps)` as a statement call: the reflex
    bitmap is the only thing rewritten (an explicit one-byte splice). -/
theorem update_reflex_at_exs (st : State) (srcL : Nat)
    (wb pb po nb no vb vo rb ro_ cur p q wd ed : Nat)
    (wblk pblk nblk vblk rblk : Block) (a0 a1 b0 b1 c0 c1 : Nat)
    (hw : st.mem wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr pb po)))
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr nb no)))
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr vb vo)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr rb ro_)))
    (hpb : pb < 4294967295) (hpo : po < 4294967296)
    (hnb : nb < 4294967295) (hno : no < 4294967296)
    (hvb : vb < 4294967295) (hvo : vo < 4294967296)
    (hrb : rb < 4294967295) (hro_ : ro_ < 4294967296)
    (hpblk : st.mem pb = some pblk) (hnblk : st.mem nb = some nblk)
    (hvblk : st.mem vb = some vblk) (hrblk : st.mem rb = some rblk)
    (hcur : cur < 2147483648) (hp : p < 2147483648) (hq : q < 2147483648)
    (hvv : (vblk.drop (vo + cur * 4)).take 4 = encodeLE 4 p) (hvl : vo + cur * 4 + 4 ≤ vblk.length)
    (hnn : (nblk.drop (no + cur * 4)).take 4 = encodeLE 4 q) (hnl : no + cur * 4 + 4 ≤ nblk.length)
    (hpl : po + 2 * p * 8 + 16 ≤ pblk.length) (hcl : po + 2 * cur * 8 + 16 ≤ pblk.length)
    (hql : po + 2 * q * 8 + 16 ≤ pblk.length)
    (hA : (pblk.drop (po + 2 * p * 8)).take 16 = encodeLE 8 a0 ++ encodeLE 8 a1)
    (hB : (pblk.drop (po + 2 * cur * 8)).take 16 = encodeLE 8 b0 ++ encodeLE 8 b1)
    (hC : (pblk.drop (po + 2 * q * 8)).take 16 = encodeLE 8 c0 ++ encodeLE 8 c1)
    (hbits : a0 < 2 ^ 64 ∧ a1 < 2 ^ 64 ∧ b0 < 2 ^ 64 ∧ b1 < 2 ^ 64 ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hrl : ro_ + cur / 2 ^ 3 + 1 ≤ rblk.length)
    (l0 : st.locals 0 = some (.ptr wb 0)) (l8 : st.locals 8 = some (.f64 wd))
    (l6 : st.locals 6 = some (.f64 ed))
    (ls : st.locals srcL = some (.int ⟨32, false⟩ cur)) (hro : st.ro = false) :
    ∃ sf, ExS Gen.prog st (.call none 49 [(.var 0), (.var srcL), (.var 8), (.var 6)]) .normal sf ∧
      sf.mem rb = some (rblk.take (ro_ + cur / 2 ^ 3)
        ++ encodeLE 1 (rflxByte wd ed a0 a1 b0 b1 c0 c1 (bt rblk (ro_ + cur / 2 ^ 3)) cur)
        ++ rblk.drop (ro_ + cur / 2 ^ 3 + 1)) ∧
      sf.locals = st.locals ∧ sf.ro = st.ro ∧
      (∀ b, b ≠ rb → sf.mem b = st.mem b) := by
  obtain ⟨sf, hsf, hmem⟩ := tobj_tess_update_reflex_refines st.mem wb pb po nb no vb vo rb ro_
    cur p q (bt rblk (ro_ + cur / 2 ^ 3)) wd ed a0 a1 b0 b1 c0 c1 wblk pblk nblk vblk rblk hw hwl hc0 hc8 hc16 hc24
    hpb hpo hnb hno hvb hvo hrb hro_ hpblk hnblk hvblk hrblk hcur hp hq hvv hvl hnn hnl
    hpl hcl hql hA hB hC hbits hwd hed hrl (enc_bt rblk (ro_ + cur / 2 ^ 3) (by omega))
    (bt_lt rblk (ro_ + cur / 2 ^ 3) (by omega))
  have hargs : EvArgs Gen.prog st [(.var 0), (.var srcL), (.var 8), (.var 6)]
      [.ptr wb 0, .int ⟨32, false⟩ cur, .f64 wd, .f64 ed] :=
    EvArgs.cons (EvE.var l0) (EvArgs.cons (EvE.var ls)
      (EvArgs.cons (EvE.var l8) (EvArgs.cons (EvE.var l6) EvArgs.nil)))
  have hsf' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_update_reflex.params
        [.ptr wb 0, .int ⟨32, false⟩ cur, .f64 wd, .f64 ed], st.mem, st.ro⟩
      Gen.tobj_tess_update_reflex.body .normal sf := by
    rw [show st.ro = false from hro]
    exact hsf
  have hcall := ExS.call (p := Gen.prog) (f := 49) (fn := Gen.tobj_tess_update_reflex)
    hargs rfl rfl hsf' (Or.inl rfl)
  have hnow := hmem
  rw [rflxByte]
  refine ⟨_, hcall, ?_, ?_, ?_, ?_⟩
  · rw [hnow]
    exact Mem.upd_same st.mem rb _
  · rfl
  · rfl
  · intro b hb
    show sf.mem b = st.mem b
    rw [hnow]
    exact Mem.upd_ne st.mem _ hb

/-- Specialize one reflex refresh to the real work-buffer layout: `p2d`,
    `nxt`, `prv`, and `reflex` are all sub-arrays of the same scratch block.
    The point/ring snapshots supply the three geometric points and the two
    predecessor/successor reads. -/
theorem l3_shared_reflex_call_exs (st : State) (srcL wb sb po no vo ro_ n cur p q wd ed : Nat)
    (wblk blk : Block) (X Y NX PV : Nat → Nat)
    (h0 : st.locals 0 = some (.ptr wb 0))
    (l8 : st.locals 8 = some (.f64 wd)) (l6 : st.locals 6 = some (.f64 ed))
    (ls : st.locals srcL = some (.int u32 cur)) (hro : st.ro = false)
    (hw : st.mem wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb po)))
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)))
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb ro_)))
    (hsb : sb < 4294967295)
    (hpo : po < 4294967296) (hno : no < 4294967296)
    (hvo : vo < 4294967296) (hro_ : ro_ < 4294967296)
    (hblk : st.mem sb = some blk)
    (hPoints : PointCells blk po n X Y)
    (hCells : RingCells blk no vo n NX PV)
    (hPointBounds : po + 16 * n ≤ blk.length)
    (hNoBounds : no + 4 * n ≤ blk.length)
    (hVoBounds : vo + 4 * n ≤ blk.length)
    (hBitmapBounds : ro_ + (n + 7) / 8 ≤ blk.length)
    (hcurN : cur < n) (hpN : p < n) (hqN : q < n)
    (hcur : cur < 2147483648) (hp : p < 2147483648) (hq : q < 2147483648)
    (hpv : p = PV cur) (hqn : q = NX cur)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64) :
    ∃ sf, ExS Gen.prog st (.call none 49 [(.var 0), (.var srcL), (.var 8), (.var 6)])
        .normal sf ∧
      sf.mem sb = some (blk.take (ro_ + cur / 8)
        ++ encodeLE 1 (rflxByte wd ed (X p) (Y p) (X cur) (Y cur) (X q) (Y q)
          (bt blk (ro_ + cur / 8)) cur)
        ++ blk.drop (ro_ + cur / 8 + 1)) ∧
      sf.locals = st.locals ∧ sf.ro = st.ro ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  have hA : List.take 16 (List.drop (po + 2 * p * 8) blk) =
      encodeLE 8 (X p) ++ encodeLE 8 (Y p) := by
    have hh := hPoints p hpN
    simpa [show po + 2 * p * 8 = po + 16 * p by omega] using hh
  have hB : List.take 16 (List.drop (po + 2 * cur * 8) blk) =
      encodeLE 8 (X cur) ++ encodeLE 8 (Y cur) := by
    have hh := hPoints cur hcurN
    simpa [show po + 2 * cur * 8 = po + 16 * cur by omega] using hh
  have hC : List.take 16 (List.drop (po + 2 * q * 8) blk) =
      encodeLE 8 (X q) ++ encodeLE 8 (Y q) := by
    have hh := hPoints q hqN
    simpa [show po + 2 * q * 8 = po + 16 * q by omega] using hh
  have hvv : (blk.drop (vo + cur * 4)).take 4 = encodeLE 4 p := by
    have hh := hCells.2 cur hcurN
    rw [show vo + cur * 4 = vo + 4 * cur by omega, hpv]
    exact hh
  have hnn : (blk.drop (no + cur * 4)).take 4 = encodeLE 4 q := by
    have hh := hCells.1 cur hcurN
    rw [show no + cur * 4 = no + 4 * cur by omega, hqn]
    exact hh
  have hbits : X p < 2 ^ 64 ∧ Y p < 2 ^ 64 ∧ X cur < 2 ^ 64 ∧
      Y cur < 2 ^ 64 ∧ X q < 2 ^ 64 ∧ Y q < 2 ^ 64 := by
    exact ⟨(hxy p hpN).1, (hxy p hpN).2, (hxy cur hcurN).1, (hxy cur hcurN).2,
      (hxy q hqN).1, (hxy q hqN).2⟩
  exact update_reflex_at_exs st srcL wb sb po sb no sb vo sb ro_ cur p q wd ed
    wblk blk blk blk blk (X p) (Y p) (X cur) (Y cur) (X q) (Y q)
    hw hwl hc0 hc8 hc16 hc24 hsb hpo hsb hno hsb hvo hsb hro_
    hblk hblk hblk hblk hcur hp hq hvv (by omega) hnn (by omega)
    (by omega) (by omega) (by omega) hA hB hC hbits hwd hed (by omega)
    h0 l8 l6 ls hro

/-- Execute the generated `set_reflex(w, i, flag)` call when its bitmap shares
    the scratch allocation with the points and ring arrays. The selected bit
    is updated, all other recorded bits are framed, and the work layout,
    projected points, and ring cells are preserved. -/
theorem l3_set_reflex_shared_exs (st : State)
    (sb po no vo ro n remaining cur i : Nat) (flag : Bool) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hFull : L3FullState blk po no vo ro n remaining cur R X Y NX PV F)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hNoHeader : 32 ≤ ro)
    (hPointsBefore : po + 16 * n ≤ ro)
    (hNextBefore : no + 4 * n ≤ ro) (hPrevBefore : vo + 4 * n ≤ ro)
    (hblk : st.mem sb = some blk)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h11 : st.locals 11 = some (.int u32 i))
    (h13 : st.locals 13 = some (.int IntTy.i32 (if flag then 1 else 0)))
    (hro : st.ro = false) (hsb : sb < 4294967295)
    (hNoHeader : 32 ≤ ro) (hi : i < n) (hi32 : i < 4294967296)
    (hPointsBefore : po + 16 * n ≤ ro)
    (hNextBefore : no + 4 * n ≤ ro) (hPrevBefore : vo + 4 * n ≤ ro) :
    ∃ sf blk',
      ExS Gen.prog st
        (.call none Gen.fid_tobj_tess_set_reflex [.var 0, .var 11, .var 13])
        .normal sf ∧
      sf.mem sb = some blk' ∧
      L3WorkLayout blk' sb po no vo ro n ∧
      L3FullState blk' po no vo ro n remaining cur R X Y NX PV
        (fun k => if k = i then flag else F k) ∧
      sf.locals = st.locals ∧ sf.ro = st.ro ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  rcases hFull with ⟨⟨hPoints, ⟨hCells, hCount⟩⟩, hBits⟩
  let byteO := ro + i / 8
  let oldByte := bt blk byteO
  let newByte := if flag then oldByte ||| 2 ^ (i &&& 7)
    else oldByte &&& (255 - 2 ^ (i &&& 7))
  have hByteRange : byteO + 1 ≤ blk.length := by
    have hdiv : i / 8 ≤ n / 8 := Nat.div_le_div_right (by omega)
    have := hLayout.reflexExtent
    dsimp [byteO]
    omega
  have hByte : (blk.drop byteO).take 1 = encodeLE 1 oldByte := by
    exact enc_bt blk byteO (by
      exact hByteRange)
  have hOldByte : oldByte < 256 := bt_lt blk byteO (by omega)
  have hBitLt : i &&& 7 < 8 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hNewByte : newByte < 256 := by
    dsimp [newByte]
    split
    · exact Nat.or_lt_two_pow hOldByte
        (Nat.pow_lt_pow_right (by decide) hBitLt)
    · exact Nat.lt_of_le_of_lt Nat.and_le_left hOldByte
  have hCallBody := tobj_tess_set_reflex_refines st.mem sb sb ro i oldByte
    (if flag then 1 else 0) blk blk hblk hLayout.workLength
    hLayout.reflexPtr hsb hLayout.reflexOffset hblk
    (by simpa [byteO] using hByteRange)
    (by simpa [byteO] using hByte) hOldByte hi32
  rcases hCallBody with ⟨callee, hBody, hMemCallee⟩
  have hArgs : EvArgs Gen.prog st [.var 0, .var 11, .var 13]
      [.ptr sb 0, .int u32 i,
        .int IntTy.i32 (if flag then 1 else 0)] :=
    EvArgs.cons (EvE.var h0) (EvArgs.cons (EvE.var h11)
      (EvArgs.cons (EvE.var h13) EvArgs.nil))
  have hBody' : ExS Gen.prog
      ⟨frameLocals Gen.tobj_tess_set_reflex.params
        [.ptr sb 0, .int u32 i,
          .int IntTy.i32 (if flag then 1 else 0)], st.mem, st.ro⟩
      Gen.tobj_tess_set_reflex.body .normal callee := by
    rw [hro]
    exact hBody
  have hCall := ExS.call (p := Gen.prog) (f := Gen.fid_tobj_tess_set_reflex)
    (fn := Gen.tobj_tess_set_reflex) hArgs rfl rfl hBody' (Or.inl rfl)
  let sf : State := { st with mem := callee.mem }
  have hWrite : sf.mem sb = some
      (blk.take byteO ++ encodeLE 1 newByte ++ blk.drop (byteO + 1)) := by
    dsimp [sf, newByte, byteO]
    rw [hMemCallee]
    cases flag <;> simp [Mem.upd_same]
  have hLayout' : L3WorkLayout
      (blk.take byteO ++ encodeLE 1 newByte ++ blk.drop (byteO + 1))
      sb po no vo ro n := by
    apply l3WorkLayout_splice_frame blk byteO (encodeLE 1 newByte)
      sb po no vo ro n hLayout
    · simpa [byteO, encodeLE_length] using hByteRange
    · have := hNoHeader
      dsimp [byteO]
      omega
  have hPoints' : PointCells
      (blk.take byteO ++ encodeLE 1 newByte ++ blk.drop (byteO + 1))
      po n X Y := by
    apply pointCells_byte_frame blk po n byteO newByte X Y hPoints
    · simpa [byteO] using hByteRange
    · intro k hk
      left
      dsimp [byteO]
      omega
  have hCells' : RingCells
      (blk.take byteO ++ encodeLE 1 newByte ++ blk.drop (byteO + 1))
      no vo n NX PV := by
    apply ringCells_byte_frame blk no vo n byteO newByte NX PV hCells
    · simpa [byteO] using hByteRange
    · intro k hk
      left
      dsimp [byteO]
      omega
    · intro k hk
      left
      dsimp [byteO]
      omega
  have hBits' : ReflexBits
      (blk.take byteO ++ encodeLE 1 newByte ++ blk.drop (byteO + 1)) ro n
      (fun k => if k = i then flag else F k) := by
    intro k hk
    have hbyteRange : ro + i / 8 < blk.length := by
      have := hLayout.reflexExtent
      omega
    simpa [byteO, newByte, hBits k hk] using
      (bit_after_set blk ro i k flag hbyteRange)
  refine ⟨sf, blk.take byteO ++ encodeLE 1 newByte ++ blk.drop (byteO + 1),
    ?_, hWrite, hLayout', ⟨⟨hPoints', ⟨hCells', hCount⟩⟩, hBits'⟩, rfl, rfl, ?_⟩
  · exact hCall
  · intro b hb
    dsimp [sf]
    rw [hMemCallee]
    exact Mem.upd_ne _ _ hb

/-- Execute Loop1's generated `count += flag` assignment after a shared-block
    reflex write. The explicit bound is the C `u32` no-overflow condition. -/
theorem l3_reflex_count_update_exs (st : State) (c : Nat) (flag : Bool)
    (h9 : st.locals 9 = some (.int u32 c))
    (h13 : st.locals 13 = some (.int IntTy.i32 (if flag then 1 else 0)))
    (hc : c < 4294967296)
    (hSum : c + (if flag then 1 else 0) < 4294967296) :
    ∃ sf, ExS Gen.prog st
      (.set 9 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 9))
        (.cast u32 (.cast u32 (.var 13)))))) .normal sf ∧
      sf.locals 9 = some (.int u32 (c + (if flag then 1 else 0))) := by
  have hc9 : EvE Gen.prog st (.cast u32 (.var 9)) (.int u32 c) :=
    EvE.cast (EvE.var h9) (cast_u32_u32 c hc)
  have hc13 : EvE Gen.prog st (.cast u32 (.cast u32 (.var 13)))
      (.int u32 (if flag then 1 else 0)) := by
    exact EvE.cast (EvE.cast (EvE.var h13)
      (cast_u32_i32_const _ (by cases flag <;> simp)))
      (cast_u32_u32 _ (by cases flag <;> simp))
  have hadd : EvE Gen.prog st
      (.bin .add (some u32) (.cast u32 (.var 9))
        (.cast u32 (.cast u32 (.var 13))))
      (.int u32 (c + (if flag then 1 else 0))) :=
    EvE.bin hc9 hc13 (add_u32 c (if flag then 1 else 0) (by
      cases flag <;> simp_all <;> omega))
  have hset : EvE Gen.prog st
      (.cast u32 (.bin .add (some u32) (.cast u32 (.var 9))
        (.cast u32 (.cast u32 (.var 13)))))
      (.int u32 (c + (if flag then 1 else 0))) :=
    EvE.cast hadd (cast_u32_u32 _ hSum)
  let sf : State := { st with locals :=
      (st.locals.upd 9 (.int u32 (c + (if flag then 1 else 0)))) }
  refine ⟨sf, ?_, ?_⟩
  · exact ExS.set (p := Gen.prog) (i := 9) hset
  · simp [sf, Locals.upd]

/-- Compose the actual generated reflex call with the following generated
    count increment. The call preserves the caller locals, so the precomputed
    flag and count witnesses feed directly into the assignment. -/
theorem l3_set_reflex_then_count_exs (st sc : State) (c : Nat) (flag : Bool)
    (hCall : ExS Gen.prog st
      (.call none Gen.fid_tobj_tess_set_reflex [.var 0, .var 11, .var 13])
      .normal sc)
    (hLocals : sc.locals = st.locals)
    (h9 : st.locals 9 = some (.int u32 c))
    (h13 : st.locals 13 = some (.int IntTy.i32 (if flag then 1 else 0)))
    (hc : c < 4294967296)
    (hSum : c + (if flag then 1 else 0) < 4294967296) :
    ∃ sf, ExS Gen.prog st
      (.seq (.call none Gen.fid_tobj_tess_set_reflex [.var 0, .var 11, .var 13])
        (.set 9 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 9))
          (.cast u32 (.cast u32 (.var 13))))))) .normal sf ∧
      sf.locals 9 = some (.int u32 (c + (if flag then 1 else 0))) := by
  have h9' : sc.locals 9 = some (.int u32 c) := by rw [hLocals]; exact h9
  have h13' : sc.locals 13 = some (.int IntTy.i32 (if flag then 1 else 0)) := by
    rw [hLocals]
    exact h13
  obtain ⟨sf, hCount, hOut⟩ := l3_reflex_count_update_exs sc c flag h9' h13' hc hSum
  exact ⟨sf, ExS.seq hCall hCount, hOut⟩

/-- One complete generated Loop1 iteration over the shared work allocation.
    The existing geometric iteration proof is instantiated with all four
    arrays at the same base; point/ring cells are then framed across its
    bitmap-byte update, while the reflex interpretation and count advance. -/
theorem l3_reflex_iteration_shared_exs (st : State)
    (sb po no vo ro n remaining ringCur i c : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F B : Nat → Bool) (blk : Block)
    (wd ed : Nat)
    (hFull : L3FullState blk po no vo ro n remaining ringCur R X Y NX PV B)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hNoHeader : 32 ≤ ro)
    (hPointsBefore : po + 16 * n ≤ ro)
    (hNextBefore : no + 4 * n ≤ ro) (hPrevBefore : vo + 4 * n ≤ ro)
    (hblk : st.mem sb = some blk)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h9 : st.locals 9 = some (.int u32 c))
    (h11 : st.locals 11 = some (.int u32 i))
    (h6 : st.locals 6 = some (.f64 ed)) (h8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false) (hsb : sb < 4294967295)
    (hn : n < 2147483648) (hcur : i < n)
    (hPV : ∀ j, j < n → PV j < n) (hNX : ∀ j, j < n → NX j < n)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (PV j)) (Y (PV j)) (X j) (Y j)
        (X (NX j)) (Y (NX j)))
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hCount : c + 1 < 4294967296) :
    ∃ sf blk', ExS Gen.prog st reflexIterBody .normal sf ∧
      sf.mem sb = some blk' ∧
      L3WorkLayout blk' sb po no vo ro n ∧
      L3FullState blk' po no vo ro n remaining ringCur R X Y NX PV
        (fun k => if k = i then F i else B k) ∧
      sf.locals 9 = some (.int u32 (c + (if F i then 1 else 0))) ∧
      (∀ k, k ≠ 9 → k ≠ 12 → k ≠ 13 → sf.locals k = st.locals k) ∧
      sf.ro = st.ro ∧ (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  rcases hFull with ⟨⟨hPoints, ⟨hCells, hCountInv⟩⟩, hBits⟩
  let p := PV i
  let q := NX i
  let oldByte := bt blk (ro + i / 8)
  let newByte := if F i then oldByte ||| 2 ^ (i &&& 7)
    else oldByte &&& (255 - 2 ^ (i &&& 7))
  have hp : p < n := by dsimp [p]; exact hPV i hcur
  have hq : q < n := by dsimp [q]; exact hNX i hcur
  have hp31 : p < 2147483648 := by dsimp [p]; omega
  have hq31 : q < 2147483648 := by dsimp [q]; omega
  have hByteRange : ro + i / 8 + 1 ≤ blk.length := by
    have hdiv : i / 8 ≤ n / 8 := Nat.div_le_div_right (by omega)
    have := hLayout.reflexExtent
    omega
  have hByte : (blk.drop (ro + i / 8)).take 1 = encodeLE 1 oldByte :=
    enc_bt blk (ro + i / 8) (by omega)
  have hOldByte : oldByte < 256 := bt_lt blk (ro + i / 8) (by omega)
  have hA : (blk.drop (po + 2 * p * 8)).take 16 =
      encodeLE 8 (X p) ++ encodeLE 8 (Y p) := by
    dsimp [p]
    simpa [show 2 * PV i * 8 = 16 * PV i by omega] using hPoints (PV i) (hPV i hcur)
  have hB : (blk.drop (po + 2 * i * 8)).take 16 =
      encodeLE 8 (X i) ++ encodeLE 8 (Y i) := by
    simpa [show 2 * i * 8 = 16 * i by omega] using hPoints i hcur
  have hC : (blk.drop (po + 2 * q * 8)).take 16 =
      encodeLE 8 (X q) ++ encodeLE 8 (Y q) := by
    dsimp [q]
    simpa [show 2 * NX i * 8 = 16 * NX i by omega] using hPoints (NX i) (hNX i hcur)
  have hbits : X p < 2 ^ 64 ∧ Y p < 2 ^ 64 ∧ X i < 2 ^ 64 ∧
      Y i < 2 ^ 64 ∧ X q < 2 ^ 64 ∧ Y q < 2 ^ 64 := by
    exact ⟨(hXY p hp).1, (hXY p hp).2, (hXY i hcur).1, (hXY i hcur).2,
      (hXY q hq).1, (hXY q hq).2⟩
  have hFcur : F i = reflexFlag wd ed (X p) (Y p) (X i) (Y i) (X q) (Y q) := by
    dsimp [p, q]
    exact hF i hcur
  have hRaw :
      reflexFlag wd ed (X p) (Y p) (X i) (Y i) (X q) (Y q) = F i := hFcur.symm
  have hStep := reflex_iter_refines st.mem sb sb po sb no sb vo sb ro i p q oldByte
    wd ed c (X p) (Y p) (X i) (Y i) (X q) (Y q) blk blk blk blk blk st rfl hro
    h0 h9 h11 h6 h8 hblk hLayout.workLength hLayout.pointsPtr hLayout.nextPtr
    hLayout.prevPtr hLayout.reflexPtr hsb hLayout.pointsOffset hsb hLayout.nextOffset
    hsb hLayout.prevOffset hsb hLayout.reflexOffset hblk hblk hblk hblk
    (by omega) hp31 hq31
    (by simpa [p, Nat.mul_comm] using hCells.2 i hcur)
    (by have := hLayout.prevExtent; omega)
    (by simpa [q, Nat.mul_comm] using hCells.1 i hcur)
    (by have := hLayout.nextExtent; omega)
    (by have := hLayout.pointsExtent; dsimp [p]; omega)
    (by have := hLayout.pointsExtent; omega)
    (by have := hLayout.pointsExtent; dsimp [q]; omega)
    hA hB hC hbits hwd hed hCount hByteRange hByte hOldByte
  rcases hStep with ⟨sf, hExec, hMem, hLoc9, _hOtherLocals, _hRo⟩
  have hRaw' := hRaw
  simp only [reflexFlag] at hRaw'
  rw [hRaw'] at hMem hLoc9
  let blk' := blk.take (ro + i / 8) ++ encodeLE 1 newByte ++
    blk.drop (ro + i / 8 + 1)
  have hByteValue : sf.mem sb = some blk' := by
    rw [hMem]
    simp [blk', Mem.upd_same, newByte, oldByte]
  have hLayout' : L3WorkLayout blk' sb po no vo ro n := by
    apply l3WorkLayout_splice_frame blk (ro + i / 8) (encodeLE 1 newByte)
      sb po no vo ro n hLayout
    · simpa [blk', encodeLE_length] using hByteRange
    · have := hNoHeader
      omega
  have hPoints' : PointCells blk' po n X Y := by
    apply pointCells_byte_frame blk po n (ro + i / 8) newByte X Y hPoints
    · simpa [blk'] using hByteRange
    · intro k hk
      left
      have := hPointsBefore
      omega
  have hCells' : RingCells blk' no vo n NX PV := by
    apply ringCells_byte_frame blk no vo n (ro + i / 8) newByte NX PV hCells
    · simpa [blk'] using hByteRange
    · intro k hk
      left
      have := hNextBefore
      omega
    · intro k hk
      left
      have := hPrevBefore
      omega
  have hBits' : ReflexBits blk' ro n (fun k => if k = i then F i else B k) := by
    intro k hk
    have hbyte : ro + i / 8 < blk.length := by omega
    rw [bit_after_set blk ro i k (F i) hbyte]
    by_cases hkc : k = i
    · simp [hkc]
    · simp [hkc, hBits k hk]
  have hFrame : ∀ b, b ≠ sb → sf.mem b = st.mem b := by
    intro b hb
    rw [hMem, Mem.upd_ne _ _ hb]
  refine ⟨sf, blk', hExec, hByteValue, hLayout',
    ⟨⟨hPoints', ⟨hCells', hCountInv⟩⟩, hBits'⟩, ?_, ?_, ?_, hFrame⟩
  · simpa [u32] using hLoc9
  · exact _hOtherLocals
  · exact _hRo

/-- Run all generated Loop1 reflex/count iterations with the bitmap sharing
    the points and ring arrays. The prefix invariant leaves unvisited bitmap
    bits at their initial values, so the theorem covers arbitrary allocator
    contents rather than assuming a preinitialized bitmap. -/
theorem l3_reflex_loop_shared_exs (s : State)
    (sb po no vo ro n remaining ringCur : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F B0 : Nat → Bool) (blk : Block)
    (wd ed : Nat)
    (hFull0 : L3FullState blk po no vo ro n remaining ringCur R X Y NX PV B0)
    (hLayout0 : L3WorkLayout blk sb po no vo ro n)
    (hmem0 : s.mem sb = some blk)
    (h0 : s.locals 0 = some (.ptr sb 0))
    (h1 : s.locals 1 = some (.int u32 n))
    (h6 : s.locals 6 = some (.f64 ed)) (h8 : s.locals 8 = some (.f64 wd))
    (h9 : s.locals 9 = some (.int u32 0))
    (h11 : s.locals 11 = some (.int u32 0))
    (hro : s.ro = false) (hsb : sb < 4294967295)
    (hNoHeader : 32 ≤ ro)
    (hPointsBefore : po + 16 * n ≤ ro)
    (hNextBefore : no + 4 * n ≤ ro) (hPrevBefore : vo + 4 * n ≤ ro)
    (hn : n < 2147483648)
    (hPV : ∀ j, j < n → PV j < n) (hNX : ∀ j, j < n → NX j < n)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (PV j)) (Y (PV j)) (X j) (Y j)
        (X (NX j)) (Y (NX j)))
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64) :
    ∃ sf blkF, ExS Gen.prog s Gen.tobj_tess_run2d_loop1 .normal sf ∧
      sf.mem sb = some blkF ∧
      L3WorkLayout blkF sb po no vo ro n ∧
      L3FullState blkF po no vo ro n remaining ringCur R X Y NX PV F ∧
      sf.locals 9 = some (.int u32 (cntN F n)) ∧
      sf.locals 11 = some (.int u32 n) ∧
      (∀ b, b ≠ sb → sf.mem b = s.mem b) := by
  rw [loop1_eq]
  let P : Nat → State → Prop := fun k st =>
    k ≤ n ∧
    st.locals 0 = some (.ptr sb 0) ∧
    st.locals 1 = some (.int u32 n) ∧
    st.locals 6 = some (.f64 ed) ∧
    st.locals 8 = some (.f64 wd) ∧
    st.locals 11 = some (.int u32 (n - k)) ∧
    st.locals 9 = some (.int u32 (cntN F (n - k))) ∧
    st.ro = false ∧
    (∀ b, b ≠ sb → st.mem b = s.mem b) ∧
    ∃ current, st.mem sb = some current ∧
      L3WorkLayout current sb po no vo ro n ∧
      L3FullState current po no vo ro n remaining ringCur R X Y NX PV
        (fun j => if j < n - k then F j else B0 j)
  have hinv0 : P n s := by
    refine ⟨Nat.le_refl n, h0, h1, h6, h8, ?_, ?_, hro, ?_, blk, hmem0, hLayout0, ?_⟩
    · simpa using h11
    · simp [cntN, h9]
    · intro b hb
      rfl
    · simpa [show n - n = 0 by omega] using hFull0
  have hstep : ∀ k st, P (k + 1) st → ∃ sA sB,
      ExS Gen.prog st
        (.ite (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) reflexIterBody .brk)
        .normal sA ∧
      ExS Gen.prog sA
        (.set 11 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 11))
          (.const (.int u32 1))))) .normal sB ∧ P k sB := by
    intro k st hs
    rcases hs with ⟨hk, l0s, l1s, l6s, l8s, l11s, l9s, hros, hMemFrame,
      current, hcurrent, hLayout, hFull⟩
    let j := n - (k + 1)
    have hjn : j < n := by dsimp [j]; omega
    have hjdiv : j / 8 ≤ n / 8 := Nat.div_le_div_right (by omega)
    have hguard : EvE Gen.prog st
        (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) (boolVal true) := by
      exact EvE.bin (EvE.var l11s) (EvE.var l1s) (by
        simpa [u32, j, show n - (k + 1) < n by omega] using
          (lt_u32 (n - (k + 1)) n))
    have hcountBound : cntN F j + 1 < 4294967296 := by
      have hle := cntN_le F j
      have hjbound : j < 2147483648 := by dsimp [j]; omega
      omega
    obtain ⟨s', current', hbody, hmem', hLayout', hFull', hloc9', hother', hro', hFrame'⟩ :=
      l3_reflex_iteration_shared_exs st sb po no vo ro n remaining ringCur j
        (cntN F j) R X Y NX PV F (fun x => if x < j then F x else B0 x)
        current wd ed hFull hLayout hNoHeader hPointsBefore hNextBefore hPrevBefore
        hcurrent l0s l9s (by simpa [j] using l11s) l6s l8s hros hsb hn hjn
        hPV hNX hXY hF hwd hed hcountBound
    have hif : ExS Gen.prog st
        (.ite (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) reflexIterBody .brk)
        .normal s' :=
      ExS.ite hguard (bc := true) (truthy_boolVal true) hbody
    have hl11' : s'.locals 11 = some (.int u32 j) := by
      rw [hother' 11 (by decide) (by decide) (by decide)]
      simpa [j] using l11s
    have hinc : EvE Gen.prog s'
        (.cast u32 (.bin .add (some u32) (.cast u32 (.var 11))
          (.const (.int u32 1)))) (.int u32 (j + 1)) := by
      exact EvE.cast
        (EvE.bin (EvE.cast (EvE.var hl11') (cast_u32_u32 j (by omega)))
          (EvE.const _) (add_u32 j 1 (by omega)))
        (cast_u32_u32 (j + 1) (by omega))
    let sB : State := { s' with locals := s'.locals.upd 11 (.int u32 (j + 1)) }
    have hset : ExS Gen.prog s'
        (.set 11 (.cast u32 (.bin .add (some u32) (.cast u32 (.var 11))
          (.const (.int u32 1))))) .normal sB := by
      simpa [sB] using (ExS.set (p := Gen.prog) (i := 11) hinc)
    refine ⟨s', sB, hif, hset, ?_⟩
    have h0' : s'.locals 0 = some (.ptr sb 0) :=
      by rw [hother' 0 (by decide) (by decide) (by decide)]; exact l0s
    have h1' : s'.locals 1 = some (.int u32 n) :=
      by rw [hother' 1 (by decide) (by decide) (by decide)]; exact l1s
    have h6' : s'.locals 6 = some (.f64 ed) :=
      by rw [hother' 6 (by decide) (by decide) (by decide)]; exact l6s
    have h8' : s'.locals 8 = some (.f64 wd) :=
      by rw [hother' 8 (by decide) (by decide) (by decide)]; exact l8s
    have hnewCount : cntN F j + (if F j then 1 else 0) = cntN F (j + 1) :=
      (cntN_succ F j).symm
    have hBitsEq :
        (fun x => if x = j then F j else if x < j then F x else B0 x) =
          (fun x => if x < j + 1 then F x else B0 x) := by
      funext x
      by_cases hx : x < j
      · have hxnext : x < j + 1 := by omega
        simp [hx, hxnext, show x ≠ j by omega]
      · by_cases heq : x = j
        · subst x
          simp
        · have hx' : ¬ x < j + 1 := by omega
          simp [hx, heq, hx']
    have hfullPrefix : L3FullState current' po no vo ro n remaining ringCur R X Y NX PV
        (fun x => if x < j + 1 then F x else B0 x) := by
      simpa [hBitsEq, show j + 1 = n - k by dsimp [j]; omega] using hFull'
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [sB, Locals.upd, h0']
    · simpa [sB, Locals.upd, h1']
    · simpa [sB, Locals.upd, h6']
    · simpa [sB, Locals.upd, h8']
    · simpa [sB, Locals.upd, show j + 1 = n - k by dsimp [j]; omega]
    · simpa [sB, Locals.upd, hloc9', show j + 1 = n - k by dsimp [j]; omega,
        hnewCount]
    · exact hro'.trans hros
    · intro b hb
      rw [hFrame' b hb, hMemFrame b hb]
    · exact ⟨current', by simpa [sB] using hmem', hLayout',
        by simpa [show j + 1 = n - k by dsimp [j]; omega] using hfullPrefix⟩
  have hexit : ∀ st, P 0 st → ∃ s1,
      ExS Gen.prog st
        (.ite (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) reflexIterBody .brk)
        .brk s1 ∧
      s1.locals 9 = some (.int u32 (cntN F n)) ∧
      (∀ b, b ≠ sb → s1.mem b = s.mem b) ∧
      (∃ current, s1.mem sb = some current ∧
        L3WorkLayout current sb po no vo ro n ∧
        L3FullState current po no vo ro n remaining ringCur R X Y NX PV F) ∧
      s1.locals 11 = some (.int u32 n) := by
    intro st hs
    rcases hs with ⟨_, l0s, l1s, l6s, l8s, l11s, l9s, _, hMemFrame,
      current, hcurrent, hLayout, hFull⟩
    have l11n : st.locals 11 = some (.int u32 n) := by
      simpa using l11s
    have hguard : EvE Gen.prog st
        (.bin .lt (some ⟨32, false⟩) (.var 11) (.var 1)) (boolVal false) := by
      exact EvE.bin (EvE.var l11n) (EvE.var l1s) (by
        simpa [u32] using (lt_u32 n n))
    have hFullF : L3FullState current po no vo ro n remaining ringCur R X Y NX PV F := by
      rcases hFull with ⟨⟨hPoints, ⟨hCells, hCountInv⟩⟩, hBits⟩
      refine ⟨⟨hPoints, ⟨hCells, hCountInv⟩⟩, ?_⟩
      intro j hj
      have hbit := hBits j hj
      have hjn : j < n := by omega
      simpa [hjn] using hbit
    refine ⟨st, ExS.ite hguard (bc := false) (truthy_boolVal false)
      (ExS.brk (p := Gen.prog)), l9s, hMemFrame, ⟨current, hcurrent, hLayout, hFullF⟩, l11n⟩
  have hLoop := ExS.loop_decreasing_post (p := Gen.prog) (P := P)
    (Q := fun st => st.locals 9 = some (.int u32 (cntN F n)) ∧
      (∀ b, b ≠ sb → st.mem b = s.mem b) ∧
      (∃ current, st.mem sb = some current ∧
        L3WorkLayout current sb po no vo ro n ∧
        L3FullState current po no vo ro n remaining ringCur R X Y NX PV F) ∧
      st.locals 11 = some (.int u32 n))
    (n := n) (s := s) hinv0 hstep hexit
  rcases hLoop with ⟨sf, hex, hQ⟩
  have hCountF := hQ.1
  have hMemFrame := hQ.2.1
  have hIndexF := hQ.2.2.2
  rcases hQ.2.2.1 with ⟨current, hmemF, hLayoutF, hFullF⟩
  exact ⟨sf, current, by simpa [u32] using hex, hmemF, hLayoutF,
    hFullF, hCountF, hIndexF, hMemFrame⟩

/-- Run the actual shared-block Loop0 and Loop1 consecutively. Loop0 installs
    both ring arrays while preserving points and the arbitrary initial bitmap;
    Loop1 then computes the geometric reflex bitmap and its count. The result
    is the complete memory state consumed by Loop3's entry initialization. -/
theorem run2d_init_reflex_loops_shared_exs (st : State)
    (sb po no vo ro n : Nat) (R : List Nat)
    (X Y : Nat → Nat) (F B0 : Nat → Bool) (blk : Block)
    (wd ed : Nat)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hPoints : PointCells blk po n X Y) (hBits : ReflexBits blk ro n B0)
    (hblk : st.mem sb = some blk)
    (hsb : sb < 4294967295) (hNoHeader : 32 ≤ no)
    (hn : 3 ≤ n) (hnSigned : n < 2147483648)
    (hPointNext : po + 16 * n ≤ no) (hPointPrev : po + 16 * n ≤ vo)
    (hNextPrev : no + 4 * n ≤ vo)
    (hPointBitmap : po + 16 * n ≤ ro)
    (hNextBitmap : no + 4 * n ≤ ro) (hPrevBitmap : vo + 4 * n ≤ ro)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h1 : st.locals 1 = some (.int u32 n))
    (h6 : st.locals 6 = some (.f64 ed)) (h8 : st.locals 8 = some (.f64 wd))
    (h9 : st.locals 9 = some (.int u32 0))
    (h10 : st.locals 10 = some (.int u32 0))
    (hro : st.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j))) :
    ∃ s0 s0' sf blkF,
      ExS Gen.prog st Gen.tobj_tess_run2d_loop0 .normal s0 ∧
      ExS Gen.prog s0 (.set 11 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s0' ∧
      ExS Gen.prog s0' Gen.tobj_tess_run2d_loop1 .normal sf ∧
      sf.mem sb = some blkF ∧ L3WorkLayout blkF sb po no vo ro n ∧
      L3FullState blkF po no vo ro n n 0 (List.range n) X Y
        (nxtVal n) (prvVal n) F ∧
      sf.locals 9 = some (.int u32 (cntN F n)) ∧
      sf.locals 11 = some (.int u32 n) ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) := by
  have hn0 : 0 < n := by omega
  have hInit := run2d_init_loop_shared_exs st sb po no vo ro n X Y B0 blk
    hLayout hPoints hBits hblk hsb hNoHeader hn0 hnSigned hNextPrev
    hPointNext hPointPrev hNextBitmap hPrevBitmap h0 h1 h10 hro
  rcases hInit with ⟨s0, blk0, hRun0, hmem0, hLayout0, hPoints0, hBits0,
    ⟨hCells0, hFrame0⟩⟩
  have hl0 : s0.locals 0 = some (.ptr sb 0) := by
    exact (ExS.frame hRun0 0 (by simp [initLoop_eq, initBody, initStep, Stmt.writesLocal])).trans h0
  have hl1 : s0.locals 1 = some (.int u32 n) := by
    exact (ExS.frame hRun0 1 (by simp [initLoop_eq, initBody, initStep, Stmt.writesLocal])).trans h1
  have hl6 : s0.locals 6 = some (.f64 ed) := by
    exact (ExS.frame hRun0 6 (by simp [initLoop_eq, initBody, initStep, Stmt.writesLocal])).trans h6
  have hl8 : s0.locals 8 = some (.f64 wd) := by
    exact (ExS.frame hRun0 8 (by simp [initLoop_eq, initBody, initStep, Stmt.writesLocal])).trans h8
  have hl9 : s0.locals 9 = some (.int u32 0) := by
    exact (ExS.frame hRun0 9 (by simp [initLoop_eq, initBody, initStep, Stmt.writesLocal])).trans h9
  have hro0 : s0.ro = false := (ExS.ro_frame hRun0).trans hro
  have hFull0 : L3FullState blk0 po no vo ro n n 0 (List.range n) X Y
      (nxtVal n) (prvVal n) B0 := by
    exact ⟨⟨hPoints0, ⟨hCells0, ringCountInv_init n hn0⟩⟩, hBits0⟩
  have h11Eval : EvE Gen.prog s0
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) cast_u32_i32_zero
  let s0' : State := { s0 with locals := s0.locals.upd 11 (.int u32 0) }
  have hSet11 : ExS Gen.prog s0
      (.set 11 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s0' := by
    simpa [s0'] using ExS.set h11Eval
  have hl11 : s0'.locals 11 = some (.int u32 0) := by simp [s0', Locals.upd]
  have hRun1 := l3_reflex_loop_shared_exs s0' sb po no vo ro n n 0
    (List.range n) X Y (nxtVal n) (prvVal n) F B0 blk0 wd ed
    hFull0 hLayout0 hmem0
    (by simpa [s0', Locals.upd] using hl0)
    (by simpa [s0', Locals.upd] using hl1)
    (by simpa [s0', Locals.upd] using hl6)
    (by simpa [s0', Locals.upd] using hl8)
    (by simpa [s0', Locals.upd] using hl9) hl11 hro0 hsb
    (by omega) hPointBitmap hNextBitmap hPrevBitmap hnSigned
    (by intro j hj; dsimp [prvVal]; exact Nat.mod_lt _ hn0)
    (by intro j hj; dsimp [nxtVal]; exact Nat.mod_lt _ hn0)
    hXY hF hwd hed
  rcases hRun1 with ⟨sf, blkF, hExec1, hmemF, hLayoutF, hFullF,
    hCountF, ⟨hIndexF, hFrame1⟩⟩
  have hFrame : ∀ b, b ≠ sb → sf.mem b = st.mem b := by
    intro b hb
    exact (hFrame1 b hb).trans (hFrame0 b hb)
  exact ⟨s0, s0', sf, blkF, hRun0, hSet11, hExec1, hmemF, hLayoutF, hFullF,
    hCountF, hIndexF, hFrame⟩

/-- Execute the two clip-branch reflex refreshes in the actual shared-block
    layout. The second call sees the first call's byte (including the case in
    which both indices share that byte), while the point records and ring-link
    arrays are framed across both writes. -/
theorem l3_shared_reflex_pair_exs (st : State)
    (wb sb po no vo ro_ n prev next wd ed : Nat)
    (wblk blk : Block) (X Y NX PV : Nat → Nat)
    (remaining : Nat) (R : List Nat) (F : Nat → Bool)
    (h0 : st.locals 0 = some (.ptr wb 0))
    (l8 : st.locals 8 = some (.f64 wd)) (l6 : st.locals 6 = some (.f64 ed))
    (h19 : st.locals 19 = some (.int u32 prev))
    (h20 : st.locals 20 = some (.int u32 next)) (hro : st.ro = false)
    (hw : st.mem wb = some wblk) (hwl : 32 ≤ wblk.length)
    (hc0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb po)))
    (hc8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)))
    (hc16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (hc24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb ro_)))
    (hsb : sb < 4294967295)
    (hpo : po < 4294967296) (hno : no < 4294967296)
    (hvo : vo < 4294967296) (hro_ : ro_ < 4294967296)
    (hblk : st.mem sb = some blk)
    (hPoints : PointCells blk po n X Y)
    (hCells : RingCells blk no vo n NX PV)
    (hCount : RingCountInv NX PV n remaining next R)
    (hRemainingLower : 2 ≤ remaining)
    (hBits : ReflexBits blk ro_ n F)
    (hPointBounds : po + 16 * n ≤ blk.length)
    (hNoBounds : no + 4 * n ≤ blk.length)
    (hVoBounds : vo + 4 * n ≤ blk.length)
    (hBitmapBounds : ro_ + (n + 7) / 8 ≤ blk.length)
    (hPointsBefore : po + 16 * n ≤ ro_)
    (hNxtBefore : no + 4 * n ≤ ro_) (hPrvBefore : vo + 4 * n ≤ ro_)
    (hn : n < 2147483648)
    (hprev : prev < n) (hnext : next < n)
    (hprevP : PV prev < n) (hprevN : NX prev < n)
    (hnextP : PV next < n) (hnextN : NX next < n)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64) :
    ∃ s1 sf,
      ExS Gen.prog st (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
        .normal s1 ∧
      ExS Gen.prog s1 (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
        .normal sf ∧
      sf.mem sb = some
        (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y NX PV)
          ro_ next wd ed X Y NX PV) ∧
      PointCells (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y NX PV)
        ro_ next wd ed X Y NX PV) po n X Y ∧
      RingCells (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y NX PV)
        ro_ next wd ed X Y NX PV) no vo n NX PV ∧
      sf.locals = st.locals ∧ sf.ro = st.ro ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) ∧
      L3FullState
        (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y NX PV)
          ro_ next wd ed X Y NX PV)
        po no vo ro_ n remaining next R X Y NX PV
        (fun i => if i = next then
            reflexFlag wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
              (X (NX next)) (Y (NX next))
          else if i = prev then
            reflexFlag wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
              (X (NX prev)) (Y (NX prev))
          else F i) := by
  let byte1 := ro_ + prev / 8
  let val1 := rflxByte wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
    (X (NX prev)) (Y (NX prev)) (bt blk byte1) prev
  let blk1 := blk.take byte1 ++ encodeLE 1 val1 ++ blk.drop (byte1 + 1)
  let byte2 := ro_ + next / 8
  let val2 := rflxByte wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
    (X (NX next)) (Y (NX next)) (bt blk1 byte2) next
  let blk2 := blk1.take byte2 ++ encodeLE 1 val2 ++ blk1.drop (byte2 + 1)
  have hstore1 : byte1 + 1 ≤ blk.length := by dsimp [byte1]; omega
  have hval1 : val1 < 256 := by
    dsimp [val1]
    exact l3_rflxByte_lt wd ed (X (PV prev)) (Y (PV prev)) (X prev) (Y prev)
      (X (NX prev)) (Y (NX prev)) (bt blk byte1) prev
      (bt_lt blk byte1 (by dsimp [byte1]; omega))
  have hframe1 := l3_reflex_splice_frame blk po no vo n byte1 (ro_ + next / 8) val1 X Y NX PV
    hPoints hCells hstore1 hval1
    (by intro i hi; left; dsimp [byte1]; omega)
    (by intro i hi; left; dsimp [byte1]; omega)
    (by intro i hi; left; dsimp [byte1]; omega)
  rcases hframe1 with ⟨hPoints1, hCells1, hlen1, hbt1⟩
  obtain ⟨s1, hcall1, hmem1, hloc1, hro1, hframeMem1⟩ :=
    l3_shared_reflex_call_exs st 19 wb sb po no vo ro_ n prev (PV prev) (NX prev) wd ed
      wblk blk X Y NX PV h0 l8 l6 h19 hro hw hwl hc0 hc8 hc16 hc24 hsb hpo hno hvo hro_
      hblk hPoints hCells hPointBounds hNoBounds hVoBounds hBitmapBounds hprev
      hprevP hprevN (by omega) (by omega) (by omega) rfl rfl hxy hwd hed
  have hblk1 : s1.mem sb = some blk1 := by simpa [blk1, byte1, val1] using hmem1
  let wblk1 := if wb = sb then blk1 else wblk
  have hw1 : s1.mem wb = some wblk1 := by
    by_cases hwb : wb = sb
    · subst wb
      simpa [wblk1] using hblk1
    · have hw1' : s1.mem wb = some wblk := by
        rw [hframeMem1 wb hwb]
        exact hw
      simpa [wblk1, hwb] using hw1'
  have hwblkEq : wb = sb → wblk = blk := by
    intro hwb
    apply Option.some.inj
    calc
      some wblk = st.mem wb := hw.symm
      _ = st.mem sb := by rw [hwb]
      _ = some blk := hblk
  have hRemainLe := hCount.2.2
  have hnLower : 2 ≤ n := by omega
  have hHeaderBefore : 32 ≤ ro_ := by
    calc
      32 ≤ po + 16 * n := by omega
      _ ≤ ro_ := hPointsBefore
  have hwl1 : 32 ≤ wblk1.length := by
    by_cases hwb : wb = sb
    · have hEq := hwblkEq hwb
      rw [show wblk1 = blk1 by simp [wblk1, hwb], hlen1, ← hEq]
      exact hwl
    · simpa [wblk1, hwb] using hwl
  have hc0' : (wblk1.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb po)) := by
    by_cases hwb : wb = sb
    · have hEq := hwblkEq hwb
      subst wb
      have hread := arr_other_store blk byte1 (encodeLE 1 val1) 0 8
        (encodeLE 8 (ptrPack (.ptr sb po))) (by simpa [hEq] using hc0) hstore1
        (Or.inl (by dsimp [byte1]; omega))
      simpa [wblk1, blk1, byte1, val1] using hread
    · simpa [wblk1, hwb] using hc0
  have hc8' : (wblk1.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)) := by
    by_cases hwb : wb = sb
    · have hEq := hwblkEq hwb
      subst wb
      have hread := arr_other_store blk byte1 (encodeLE 1 val1) 8 8
        (encodeLE 8 (ptrPack (.ptr sb no))) (by simpa [hEq] using hc8) hstore1
        (Or.inl (by dsimp [byte1]; omega))
      simpa [wblk1, blk1, byte1, val1] using hread
    · simpa [wblk1, hwb] using hc8
  have hc16' : (wblk1.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)) := by
    by_cases hwb : wb = sb
    · have hEq := hwblkEq hwb
      subst wb
      have hread := arr_other_store blk byte1 (encodeLE 1 val1) 16 8
        (encodeLE 8 (ptrPack (.ptr sb vo))) (by simpa [hEq] using hc16) hstore1
        (Or.inl (by dsimp [byte1]; omega))
      simpa [wblk1, blk1, byte1, val1] using hread
    · simpa [wblk1, hwb] using hc16
  have hc24' : (wblk1.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb ro_)) := by
    by_cases hwb : wb = sb
    · have hEq := hwblkEq hwb
      subst wb
      have hread := arr_other_store blk byte1 (encodeLE 1 val1) 24 8
        (encodeLE 8 (ptrPack (.ptr sb ro_))) (by simpa [hEq] using hc24) hstore1
        (Or.inl (by dsimp [byte1]; omega))
      simpa [wblk1, blk1, byte1, val1] using hread
    · simpa [wblk1, hwb] using hc24
  have h01 : s1.locals 0 = some (.ptr wb 0) := by rw [hloc1]; exact h0
  have h81 : s1.locals 8 = some (.f64 wd) := by rw [hloc1]; exact l8
  have h61 : s1.locals 6 = some (.f64 ed) := by rw [hloc1]; exact l6
  have h201 : s1.locals 20 = some (.int u32 next) := by rw [hloc1]; exact h20
  have hro1False : s1.ro = false := hro1.trans hro
  have hstore2 : byte2 + 1 ≤ blk1.length := by
    rw [show blk1.length = blk.length by dsimp [blk1]; exact bt_upd_len blk byte1 val1 (by omega)]
    dsimp [byte2]
    omega
  have hval2 : val2 < 256 := by
    dsimp [val2]
    exact l3_rflxByte_lt wd ed (X (PV next)) (Y (PV next)) (X next) (Y next)
      (X (NX next)) (Y (NX next)) (bt blk1 byte2) next
      (bt_lt blk1 byte2 (by dsimp [byte2]; omega))
  have hframe2 := l3_reflex_splice_frame blk1 po no vo n byte2 (ro_ + next / 8) val2 X Y NX PV
    hPoints1 hCells1 hstore2 hval2
    (by intro i hi; left; dsimp [byte2]; omega)
    (by intro i hi; left; dsimp [byte2]; omega)
    (by intro i hi; left; dsimp [byte2]; omega)
  rcases hframe2 with ⟨hPoints2, hCells2, hlen2, hbt2⟩
  obtain ⟨sf, hcall2, hmem2, hloc2, hro2, hframeMem2⟩ :=
    l3_shared_reflex_call_exs s1 20 wb sb po no vo ro_ n next (PV next) (NX next) wd ed
      wblk1 blk1 X Y NX PV h01 h81 h61 h201 hro1False hw1 hwl1 hc0' hc8' hc16' hc24'
      hsb hpo hno hvo hro_ hblk1 hPoints1 hCells1
      (by rw [hlen1]; exact hPointBounds)
      (by rw [hlen1]; exact hNoBounds)
      (by rw [hlen1]; exact hVoBounds)
      (by rw [hlen1]; exact hBitmapBounds) hnext hnextP hnextN
      (by omega) (by omega) (by omega) rfl rfl hxy hwd hed
  have hblk2 : sf.mem sb = some blk2 := by simpa [blk2, blk1, byte2, val2] using hmem2
  have hlocFinal : sf.locals = st.locals := hloc2.trans hloc1
  have hroFinal : sf.ro = st.ro := hro2.trans hro1
  have hFull := l3ReflexPair_fullState blk po no vo ro_ n remaining next prev next R
    X Y NX PV F wd ed ⟨hPoints, ⟨hCells, hCount⟩⟩ hBits
    hPointsBefore hNxtBefore hPrvBefore hprev hnext
    (by omega) (by omega)
  refine ⟨s1, sf, hcall1, hcall2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [blk2, blk1, byte2, byte1, val2, val1, l3ReflexStore] using hblk2
  · simpa [blk2, blk1, byte2, byte1, val2, val1, l3ReflexStore] using hPoints2
  · simpa [blk2, blk1, byte2, byte1, val2, val1, l3ReflexStore] using hCells2
  · exact hlocFinal
  · exact hroFinal
  · intro b hb
    rw [hframeMem2 b hb, hframeMem1 b hb]
  · exact hFull

/-- From the post-clip point/ring snapshots and the clip's frames, execute the
    actual paired reflex refreshes and forced-status suffix. This is the bridge
    used to feed concrete shared-block facts into the generated clip branch. -/
theorem l3ClipReflexStatus_from_snapshot_exs (st : State)
    (wb sb po no vo ro_ n prev next wd ed remaining : Nat)
    (wblk blk : Block) (X Y NX PV : Nat → Nat) (R : List Nat) (F : Nat → Bool)
    (h0st : st.locals 0 = some (.ptr wb 0))
    (l8st : st.locals 8 = some (.f64 wd)) (l6st : st.locals 6 = some (.f64 ed))
    (h19st : st.locals 19 = some (.int u32 prev))
    (h20st : st.locals 20 = some (.int u32 next))
    (hwst : st.mem wb = some wblk)
    (hro : st.ro = false)
    (h0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb po)))
    (h8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)))
    (h16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (h24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb ro_)))
    (hwl : 32 ≤ wblk.length) (hsb : sb < 4294967295)
    (hpo : po < 4294967296) (hno : no < 4294967296)
    (hvo : vo < 4294967296) (hro_ : ro_ < 4294967296)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro_ n)
    (hPoints : PointCells blk po n X Y)
    (hCells : RingCells blk no vo n
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i))
    (hCount : RingCountInv
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i) n remaining next R)
    (hRemainingLower : 2 ≤ remaining)
    (hBits : ReflexBits blk ro_ n F)
    (hPointBounds : po + 16 * n ≤ blk.length)
    (hNoBounds : no + 4 * n ≤ blk.length) (hVoBounds : vo + 4 * n ≤ blk.length)
    (hBitmapBounds : ro_ + (n + 7) / 8 ≤ blk.length)
    (hPointsBefore : po + 16 * n ≤ ro_)
    (hNxtBefore : no + 4 * n ≤ ro_) (hPrvBefore : vo + 4 * n ≤ ro_)
    (hn : n < 2147483648) (hprev : prev < n) (hnext : next < n)
    (hprevP : (if prev = next then prev else PV prev) < n)
    (hprevN : (if prev = prev then next else NX prev) < n)
    (hnextP : (if next = next then prev else PV next) < n)
    (hnextN : (if next = prev then next else NX next) < n)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64) :
    ∃ s1 sf send,
      ExS Gen.prog st (.call none 49 [(.var 0), (.var 19), (.var 8), (.var 6)])
        .normal s1 ∧
      ExS Gen.prog s1 (.call none 49 [(.var 0), (.var 20), (.var 8), (.var 6)])
        .normal sf ∧
      ExS Gen.prog st l3ClipReflexStatusTail .normal send ∧
      sf.mem sb = some
        (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i))
          ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i)) ∧
      PointCells (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i))
        ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)) po n X Y ∧
      RingCells (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i))
        ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)) no vo n
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) ∧
      sf.locals = st.locals ∧ sf.ro = st.ro ∧
      (∀ b, b ≠ sb → sf.mem b = st.mem b) ∧
      L3FullState
        (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i))
          ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i))
        po no vo ro_ n remaining next R X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
      send.mem sb = some
        (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i))
          ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i)) ∧
      send.mem = sf.mem ∧
      (∀ i, i ≠ 16 → i ≠ 17 → i ≠ 18 → i ≠ 14 →
        send.locals i = sf.locals i) ∧
      send.ro = st.ro ∧
      send.locals 15 = st.locals 15 ∧
      send.locals 16 = some (.int u32 next) ∧
      send.locals 17 = some (.int u32 0) ∧
      send.locals 18 = some (.int IntTy.i32 0) ∧
      send.locals 14 = some (.int u32 1) ∧
      L3WorkLayout
        (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i))
          ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i)) sb po no vo ro_ n := by
  obtain ⟨s1, sf, hfirst, hsecond, hmem, hpoints, hcells, hlocals, hro', hmemFrame, hfull⟩ :=
    l3_shared_reflex_pair_exs st wb sb po no vo ro_ n prev next wd ed wblk blk X Y
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i)
      remaining R F h0st l8st l6st h19st h20st hro hwst hwl h0 h8 h16 h24
      hsb hpo hno hvo hro_ hblk hPoints hCells hCount hRemainingLower hBits
      hPointBounds hNoBounds hVoBounds hBitmapBounds
      hPointsBefore hNxtBefore hPrvBefore hn hprev hnext hprevP hprevN hnextP hnextN
      hxy hwd hed
  have h20sf : sf.locals 20 = some (.int u32 next) := by rw [hlocals]; exact h20st
  obtain ⟨send, htail, hsendMem, hsendRo, h16send, h17send, h18send, h14, htailFrame⟩ :=
    l3ClipReflexStatusTail_exs st s1 sf next hfirst hsecond h20sf
  have h15send : send.locals 15 = st.locals 15 := by
    rw [htailFrame 15 (by decide) (by decide) (by decide) (by decide), hlocals]
  have hnLower : 2 ≤ n := Nat.le_trans hRemainingLower hCount.2.2
  have hHeaderBefore : 32 ≤ ro_ := by
    calc
      32 ≤ po + 16 * n := by omega
      _ ≤ ro_ := hPointsBefore
  have hprevByte : ro_ + prev / 8 + 1 ≤ blk.length := by omega
  have hnextByte : ro_ + next / 8 + 1 ≤ blk.length := by omega
  have hLayoutPrev : L3WorkLayout
      (l3ReflexStore blk ro_ prev wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)) sb po no vo ro_ n := by
    have hFrame := l3WorkLayout_splice_frame blk (ro_ + prev / 8)
      (encodeLE 1 (rflxByte wd ed
        (X (if prev = next then prev else PV prev))
        (Y (if prev = next then prev else PV prev))
        (X prev) (Y prev) (X next) (Y next) (bt blk (ro_ + prev / 8)) prev))
      sb po no vo ro_ n hLayout (by rw [encodeLE_length]; exact hprevByte)
      (by omega)
    simpa [l3ReflexStore] using hFrame
  have hPrevLength :
      (l3ReflexStore blk ro_ prev wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)).length = blk.length := by
    simpa [l3ReflexStore] using bt_upd_len blk (ro_ + prev / 8)
      (rflxByte wd ed
        (X (if prev = next then prev else PV prev))
        (Y (if prev = next then prev else PV prev))
        (X prev) (Y prev) (X next) (Y next) (bt blk (ro_ + prev / 8)) prev)
      (by omega)
  have hLayoutFinal : L3WorkLayout
      (l3ReflexStore
        (l3ReflexStore blk ro_ prev wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i))
        ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)) sb po no vo ro_ n := by
    have hFrame := l3WorkLayout_splice_frame
      (l3ReflexStore blk ro_ prev wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i))
      (ro_ + next / 8)
      (encodeLE 1 (rflxByte wd ed
        (X prev) (Y prev) (X next) (Y next)
        (X (if next = prev then next else NX next))
        (Y (if next = prev then next else NX next))
        (bt (l3ReflexStore blk ro_ prev wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i)) (ro_ + next / 8)) next))
      sb po no vo ro_ n hLayoutPrev
      (by rw [encodeLE_length, hPrevLength]; exact hnextByte)
      (by omega)
    simpa [l3ReflexStore] using hFrame
  exact ⟨s1, sf, send, hfirst, hsecond, htail, hmem, hpoints, hcells,
    hlocals, hro', hmemFrame, hfull, by rw [hsendMem]; exact hmem,
    hsendMem, (by
      intro i hi16 hi17 hi18 hi14
      exact htailFrame i hi16 hi17 hi18 hi14),
    hsendRo.trans hro', h15send, h16send, h17send, h18send, h14,
    hLayoutFinal⟩

/-- Compose the concrete post-unlink snapshots from `l3ClipStore_exs` with the
    paired shared-block reflex refreshes. This executes the generated clip
    branch through its status-one suffix without asking callers to provide the
    two reflex-call executions separately. -/
theorem l3ClipBodyStatus_from_store_snapshot_exs
    (src s1 s2 : State) (outL kb lA lB lC sb wb po no vo ro_ n prev next wd ed remaining : Nat)
    (wblk : Block) (ob kOut : Nat) (tsOut : List Tri)
    (X Y NX PV : Nat → Nat) (R : List Nat) (F : Nat → Bool)
    (houtL : outL = 2) (hkb : kb = 1004) (hlA : lA = 19)
    (hlB : lB = 16) (hlC : lC = 20)
    (hEmit : ExS Gen.prog src
      (.call none Gen.fid_tobj_tess_emit
        [(.var outL), (.const (.ptr kb 0)), (.var lA), (.var lB), (.var lC)])
      .normal s1)
    (hOutputEmit : L3OutputState s1 ob kOut tsOut)
    (hNxt : ExS Gen.prog s1
      (.store (.int u32) (.index (.load .ptr (.field (.var 0) 8)) (.var 19) 4)
        (.var 20)) .normal s2)
    (hStore : ∃ st sl blk,
      ExS Gen.prog s2
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
          (.var 19)) .normal sl ∧
      ExS Gen.prog sl
        (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
          (.const (.int u32 1))))) .normal st ∧
      st.mem sb = some blk ∧
      st.locals 15 = some (.int u32 remaining) ∧
      L3FullState blk po no vo ro_ n remaining next R X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) F ∧
      L3WorkLayout blk sb po no vo ro_ n ∧
      po + 16 * n ≤ blk.length ∧ no + 4 * n ≤ blk.length ∧
      vo + 4 * n ≤ blk.length ∧ ro_ + (n + 7) / 8 ≤ blk.length ∧
      st.mem wb = some wblk ∧ st.ro = s1.ro ∧
      (∀ i, i ≠ 15 → st.locals i = s1.locals i) ∧
      (∀ b, b ≠ sb → st.mem b = s1.mem b) ∧
      (∃ outBefore outAfter, src.mem ob = some outBefore ∧
        st.mem ob = some outAfter ∧ outAfter.length = outBefore.length))
    (h0emit : s1.locals 0 = some (.ptr wb 0))
    (l8emit : s1.locals 8 = some (.f64 wd)) (l6emit : s1.locals 6 = some (.f64 ed))
    (h19emit : s1.locals 19 = some (.int u32 prev))
    (h20emit : s1.locals 20 = some (.int u32 next))
    (hroEmit : s1.ro = false)
    (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (h0 : (wblk.drop 0).take 8 = encodeLE 8 (ptrPack (.ptr sb po)))
    (h8 : (wblk.drop 8).take 8 = encodeLE 8 (ptrPack (.ptr sb no)))
    (h16 : (wblk.drop 16).take 8 = encodeLE 8 (ptrPack (.ptr sb vo)))
    (h24 : (wblk.drop 24).take 8 = encodeLE 8 (ptrPack (.ptr sb ro_)))
    (hwl : 32 ≤ wblk.length) (hsb : sb < 4294967295)
    (hpo : po < 4294967296) (hno : no < 4294967296)
    (hvo : vo < 4294967296) (hro_ : ro_ < 4294967296)
    (hPointsBefore : po + 16 * n ≤ ro_)
    (hNxtBefore : no + 4 * n ≤ ro_) (hPrvBefore : vo + 4 * n ≤ ro_)
    (hn : n < 2147483648) (hRemainingLower : 2 ≤ remaining)
    (hprev : prev < n) (hnext : next < n)
    (hprevP : (if prev = next then prev else PV prev) < n)
    (hprevN : next < n)
    (hnextP : prev < n)
    (hnextN : (if next = prev then next else NX next) < n)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64) :
    ∃ sf, ExS Gen.prog src
      (l3ClipStoreTo outL kb lA lB lC l3ClipReflexStatusTail) .normal sf ∧
      sf.locals 14 = some (.int u32 1) ∧
      ∃ sn, ExS Gen.prog src
        (l3ClipStoreTo outL kb lA lB lC l3ClipReflexTail) .cont sn ∧
      ∃ postBlk, L3FullState postBlk po no vo ro_ n remaining next R X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
        L3WorkLayout postBlk sb po no vo ro_ n ∧
        sf.mem sb = some postBlk ∧ sn.mem sb = some postBlk ∧
        L3LoopState sf sb po no vo ro_ n remaining next 0 0 R X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i)
          (l3ReflexPairFlags wd ed X Y
            (fun i => if i = prev then next else NX i)
            (fun i => if i = next then prev else PV i) prev next F) ∧
      L3LoopState sn sb po no vo ro_ n remaining next 0 0 R X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
      L3OutputState sf ob kOut tsOut ∧ L3OutputState sn ob kOut tsOut ∧
      sf.mem ob = s1.mem ob ∧ sn.mem ob = s1.mem ob ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s1.mem b) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sn.mem b = s1.mem b) := by
  obtain ⟨st, sl, blk, hPrv, hDec, hblk, h15St, hFullState, hLayout,
    hPointBounds, hNoBounds, hVoBounds, hBitmapBounds,
    hwSt, hroSt, hlocSt, hmemSt, hOutputLengthStore⟩ := hStore
  rcases hFullState with ⟨⟨hPoints, ⟨hCells, hCount⟩⟩, hBits⟩
  have hro : st.ro = false := by rw [hroSt]; exact hroEmit
  have h0st : st.locals 0 = some (.ptr wb 0) := by
    rw [hlocSt 0 (by decide)]; exact h0emit
  have l8st : st.locals 8 = some (.f64 wd) := by
    rw [hlocSt 8 (by decide)]; exact l8emit
  have l6st : st.locals 6 = some (.f64 ed) := by
    rw [hlocSt 6 (by decide)]; exact l6emit
  have h19st : st.locals 19 = some (.int u32 prev) := by
    rw [hlocSt 19 (by decide)]; exact h19emit
  have h20st : st.locals 20 = some (.int u32 next) := by
    rw [hlocSt 20 (by decide)]; exact h20emit
  obtain ⟨r1, r2, rsend, hfirst, hsecond, htail, hmemBlock, _, _, hlocals, _, hmemFrame,
    hfull, hFinalMem, hsendMemEq, hsendLocalFrame, hsendRo, h15Send,
    h16Send, h17Send, h18Send, h14, hLayoutFinalRef⟩ :=
    l3ClipReflexStatus_from_snapshot_exs st wb sb po no vo ro_ n prev next wd ed remaining
      wblk blk X Y NX PV R F h0st l8st l6st h19st h20st hwSt hro
    h0 h8 h16 h24 hwl hsb hpo hno hvo hro_ hblk hLayout hPoints hCells
      hCount hRemainingLower hBits
      hPointBounds hNoBounds hVoBounds hBitmapBounds hPointsBefore hNxtBefore hPrvBefore
      hn hprev hnext hprevP (by simpa using hprevN) (by simpa using hnextP) hnextN hxy hwd hed
  have h20r2 : r2.locals 20 = some (.int u32 next) := by
    rw [hlocals, h20st]
  have hbranch : ExS Gen.prog src
      (l3ClipStoreTo outL kb lA lB lC l3ClipReflexStatusTail) .normal rsend := by
    simpa [l3ClipStoreTo, l3ClipReflexStatusTail] using
      ExS.seq hEmit (ExS.seq hNxt (ExS.seq hPrv (ExS.seq hDec htail)))
  have h15r2 : r2.locals 15 = some (.int u32 remaining) := by
    rw [hlocals]
    exact h15St
  obtain ⟨snormal, htailNormal, hnormalMem, _, h16Normal, h17Normal,
    h18Normal, hnormalFrame⟩ :=
      l3ClipReflexTail_exs st r1 r2 next hfirst hsecond h20r2
  have hnormal : ExS Gen.prog src
      (l3ClipStoreTo outL kb lA lB lC l3ClipReflexTail) .cont snormal := by
    simpa [l3ClipStoreTo, l3ClipReflexTail] using
      ExS.seq hEmit (ExS.seq hNxt (ExS.seq hPrv (ExS.seq hDec htailNormal)))
  have hnormalFinalMem : snormal.mem sb = some
      (l3ReflexStore (l3ReflexStore blk ro_ prev wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i))
        ro_ next wd ed X Y (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)) := by
    rw [hnormalMem]
    exact hmemBlock
  have h15Normal : snormal.locals 15 = some (.int u32 remaining) := by
    rw [hnormalFrame 15 (by decide) (by decide) (by decide), h15r2]
  let postFlags := l3ReflexPairFlags wd ed X Y
    (fun i => if i = prev then next else NX i)
    (fun i => if i = next then prev else PV i) prev next F
  have hLoopStatus : L3LoopState rsend sb po no vo ro_ n remaining next 0 0 R X Y
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i) postFlags := by
    exact ⟨_, hFinalMem, hfull, h15Send.trans h15St, h16Send, h17Send, h18Send⟩
  have hLoopContinue : L3LoopState snormal sb po no vo ro_ n remaining next 0 0 R X Y
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i) postFlags := by
    exact ⟨_, hnormalFinalMem, hfull, h15Normal, h16Normal, h17Normal, h18Normal⟩
  rcases hOutputEmit with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hKLen⟩
  have hOutLocalStatus : rsend.locals 2 = some (.ptr ob 0) := by
    calc
      rsend.locals 2 = r2.locals 2 := hsendLocalFrame 2 (by decide) (by decide) (by decide) (by decide)
      _ = st.locals 2 := congrArg (fun locals => locals 2) hlocals
      _ = s1.locals 2 := hlocSt 2 (by decide)
      _ = some (.ptr ob 0) := hOutLocal
  have hOutMemStatus : rsend.mem ob = some out := by
    calc
      rsend.mem ob = r2.mem ob := congrArg (fun mem => mem ob) hsendMemEq
      _ = st.mem ob := hmemFrame ob hObScratch
      _ = s1.mem ob := hmemSt ob hObScratch
      _ = some out := hOutMem
  have hCounterStatus : rsend.mem 1004 = encodeLE 4 kOut := by
    calc
      rsend.mem 1004 = r2.mem 1004 := congrArg (fun mem => mem 1004) hsendMemEq
      _ = st.mem 1004 := hmemFrame 1004 hCounterScratch
      _ = s1.mem 1004 := hmemSt 1004 hCounterScratch
      _ = encodeLE 4 kOut := hCounter
  have hOutputStatus : L3OutputState rsend ob kOut tsOut :=
    ⟨hOutLocalStatus, ⟨out, hOutMemStatus, hOutCells⟩, hCounterStatus, hKLen⟩
  have hOutLocalContinue : snormal.locals 2 = some (.ptr ob 0) := by
    calc
      snormal.locals 2 = r2.locals 2 := hnormalFrame 2 (by decide) (by decide) (by decide)
      _ = st.locals 2 := congrArg (fun locals => locals 2) hlocals
      _ = s1.locals 2 := hlocSt 2 (by decide)
      _ = some (.ptr ob 0) := hOutLocal
  have hOutMemContinue : snormal.mem ob = some out := by
    calc
      snormal.mem ob = r2.mem ob := hnormalMem ▸ rfl
      _ = st.mem ob := hmemFrame ob hObScratch
      _ = s1.mem ob := hmemSt ob hObScratch
      _ = some out := hOutMem
  have hCounterContinue : snormal.mem 1004 = encodeLE 4 kOut := by
    calc
      snormal.mem 1004 = r2.mem 1004 := hnormalMem ▸ rfl
      _ = st.mem 1004 := hmemFrame 1004 hCounterScratch
      _ = s1.mem 1004 := hmemSt 1004 hCounterScratch
      _ = encodeLE 4 kOut := hCounter
  have hOutputContinue : L3OutputState snormal ob kOut tsOut :=
    ⟨hOutLocalContinue, ⟨out, hOutMemContinue, hOutCells⟩, hCounterContinue, hKLen⟩
  have hStatusMem : rsend.mem ob = s1.mem ob := by
    calc
      rsend.mem ob = some out := hOutMemStatus
      _ = s1.mem ob := hOutMem.symm
  have hContinueMem : snormal.mem ob = s1.mem ob := by
    calc
      snormal.mem ob = some out := hOutMemContinue
      _ = s1.mem ob := hOutMem.symm
  have hStatusFrame : ∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → rsend.mem b = s1.mem b := by
    intro b hbo hbc hbs
    calc
      rsend.mem b = r2.mem b := congrArg (fun m => m b) hsendMemEq
      _ = st.mem b := hmemFrame b hbs
      _ = s1.mem b := hmemSt b hbs
  have hContinueFrame : ∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → snormal.mem b = s1.mem b := by
    intro b hbo hbc hbs
    calc
      snormal.mem b = r2.mem b := hnormalMem ▸ rfl
      _ = st.mem b := hmemFrame b hbs
      _ = s1.mem b := hmemSt b hbs
  exact ⟨rsend, hbranch, h14, snormal, hnormal, _, hfull, hLayoutFinalRef,
    hFinalMem, hnormalFinalMem, hLoopStatus, hLoopContinue,
    hOutputStatus, hOutputContinue, hStatusMem, hContinueMem, hStatusFrame,
    hContinueFrame⟩

/-- Execute both generated clip status tails from the loop state, emitted
    output capacity, and work layout. This branch-independent form is shared
    by ordinary clipping and the exhausted-relax forced clip. -/
theorem l3Clip_status_from_loopstate_exs
    (src : State) (sb po no vo ro n remaining cur guard relax ob k prev next wd ed : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block) (hState : L3LoopState src sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : src.mem sb = some blk) (hOutput : L3OutputState src ob k ts)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hro : src.ro = false) (h0 : src.locals 0 = some (.ptr sb 0))
    (h19 : src.locals 19 = some (.int u32 prev))
    (h16 : src.locals 16 = some (.int u32 cur))
    (h20 : src.locals 20 = some (.int u32 next))
    (h8src : src.locals 8 = some (.f64 wd)) (h6src : src.locals 6 = some (.f64 ed))
    (hprev : prev = PV cur) (hnext : next = NX cur)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, src.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining) (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hprevP : (if prev = next then prev else PV prev) < n)
    (hnextN : (if next = prev then next else NX next) < n) :
    (∃ rsend, ExS Gen.prog src
      (l3ClipStoreTo 2 1004 19 16 20 l3ClipReflexStatusTail) .normal rsend ∧
      rsend.locals 14 = some (.int u32 1) ∧
      L3LoopState rsend sb po no vo ro n (remaining - 1) next 0 0 (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
      (∃ b, rsend.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      L3OutputState rsend ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      (∃ outBefore outAfter, src.mem ob = some outBefore ∧
        rsend.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → rsend.mem b = src.mem b)) ∧
    (∃ snormal, ExS Gen.prog src
      (l3ClipStoreTo 2 1004 19 16 20 l3ClipReflexTail) .cont snormal ∧
      L3LoopState snormal sb po no vo ro n (remaining - 1) next 0 0 (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
      (∃ b, snormal.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      L3OutputState snormal ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      (∃ outBefore outAfter, src.mem ob = some outBefore ∧
        snormal.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → snormal.mem b = src.mem b)) := by
  obtain ⟨sEmit, sNext, sf, sl, finalBlk, hEmit, hLocalsEmit, hROEmit,
      hOutputEmit, hNxt, hOutputNext, hPrv, hDec, hmemFinal, hFinalShape,
      hFinalLayout, hFullFinal, h15Final, hroFinal, hlocalsFinal, hframeFinal,
      hOutputLengthFinal, hEmitFrame⟩ :=
    l3Clip_store_from_loopstate_exs src sb po no vo ro n remaining cur guard relax
      ob k prev next ts R X Y NX PV F blk hState hblk hOutput hLayout hro h0 h19 h16 h20
      hprev hnext hk hlen hob hObScratch hCounterScratch hsep hnSigned hactive hsb
      hPointN hPointV hNoBitmap hVoBitmap hNo
  have hStore : ∃ st sl blk',
      ExS Gen.prog sNext
        (.store (.int u32) (.index (.load .ptr (.field (.var 0) 16)) (.var 20) 4)
          (.var 19)) .normal sl ∧
      ExS Gen.prog sl
        (.set 15 (.cast u32 (.bin .sub (some u32) (.cast u32 (.var 15))
          (.const (.int u32 1))))) .normal st ∧
      st.mem sb = some blk' ∧ st.locals 15 = some (.int u32 (remaining - 1)) ∧
      L3FullState blk' po no vo ro n (remaining - 1) next (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) F ∧
      L3WorkLayout blk' sb po no vo ro n ∧
      po + 16 * n ≤ blk'.length ∧ no + 4 * n ≤ blk'.length ∧
      vo + 4 * n ≤ blk'.length ∧ ro + (n + 7) / 8 ≤ blk'.length ∧
      st.mem sb = some finalBlk ∧ st.ro = sEmit.ro ∧
      (∀ i, i ≠ 15 → st.locals i = sEmit.locals i) ∧
      (∀ b, b ≠ sb → st.mem b = sEmit.mem b) ∧
      (∃ outBefore outAfter, src.mem ob = some outBefore ∧
        st.mem ob = some outAfter ∧ outAfter.length = outBefore.length) := by
    rcases hOutputLengthFinal with
      ⟨outBefore, outAfter, hOutBefore, hOutAfter, hOutLength⟩
    refine ⟨sf, sl, finalBlk, hPrv, hDec, hmemFinal, h15Final, hFullFinal, hFinalLayout,
      hFinalLayout.pointsExtent, hFinalLayout.nextExtent, hFinalLayout.prevExtent,
      hFinalLayout.reflexExtent, hmemFinal, ?_, ?_, hframeFinal, ?_⟩
    · exact hroFinal.trans hROEmit.symm
    · intro i hi
      exact (hlocalsFinal i hi).trans
        (congrArg (fun locals => locals i) hLocalsEmit.symm)
    · exact ⟨outBefore, outAfter, hOutBefore, hOutAfter, hOutLength⟩
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, _, _⟩
  have hRingOriginal := hRing
  have hdata := RingInv_data hRing (by omega)
  have hcurMem : cur ∈ R := by rw [hdata]; simp
  rcases hRing with ⟨_, _, hBound, _, hPmem, _, _⟩
  have hprevLt : prev < n := by
    rw [hprev]
    exact hBound (PV cur) (hPmem cur hcurMem)
  let ring : RingInv NX PV n cur R := hRingOriginal
  have hnextLt : next < n := by
    rw [hnext]
    exact hBound (NX cur) (RingInv.succ_mem ring (by omega) cur hcurMem)
  have hResult := l3ClipBodyStatus_from_store_snapshot_exs
      src sEmit sNext 2 1004 19 16 20 sb sb po no vo ro n prev next wd ed
      (remaining - 1) finalBlk ob (k + 1) (ts ++ [(prev, cur, next)])
      X Y NX PV (unlink R) F
      rfl rfl rfl rfl rfl hEmit hOutputEmit hNxt hStore
      (by rw [hLocalsEmit]; exact h0)
      (by rw [hLocalsEmit]; exact h8src)
      (by rw [hLocalsEmit]; exact h6src)
      (by rw [hLocalsEmit]; exact h19) (by rw [hLocalsEmit]; exact h20)
      (hROEmit.trans hro) hObScratch hCounterScratch
      hFinalLayout.pointsPtr hFinalLayout.nextPtr
      hFinalLayout.prevPtr hFinalLayout.reflexPtr hFinalLayout.workLength hsb
      hFinalLayout.pointsOffset hFinalLayout.nextOffset hFinalLayout.prevOffset
      hFinalLayout.reflexOffset hPointsBefore hNxtBefore hPrvBefore hnSigned
      (by omega) hprevLt hnextLt hprevP hnextLt hprevLt hnextN hxy hwd hed
  rcases hResult with ⟨rsend, hstatusRun, hstatusOne, snormal, hnormal,
    postBlk, hPostFull, hPostLayout, hFinalMem, hNormalMem,
    hLoopStatus, hLoopContinue, hOutputStatus, hOutputContinue,
    hStatusMem, hContinueMem, hStatusFrame, hContinueFrame⟩
  have hLayoutStatus : ∃ b, rsend.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n :=
    ⟨postBlk, hFinalMem, hPostLayout⟩
  have hLayoutContinue : ∃ b, snormal.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n :=
    ⟨postBlk, hNormalMem, hPostLayout⟩
  rcases hOutputLengthFinal with
    ⟨outBefore, outAfter, hOutBefore, hOutAfter, hOutLength⟩
  have hStatusMemStore : rsend.mem ob = sf.mem ob := by
    calc
      rsend.mem ob = sEmit.mem ob := hStatusMem
      _ = sf.mem ob := (hframeFinal ob hObScratch).symm
  have hContinueMemStore : snormal.mem ob = sf.mem ob := by
    calc
      snormal.mem ob = sEmit.mem ob := hContinueMem
      _ = sf.mem ob := (hframeFinal ob hObScratch).symm
  have hStatusCapacity : ∃ outBefore outAfter, src.mem ob = some outBefore ∧
      rsend.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    refine ⟨outBefore, outAfter, hOutBefore, ?_, hOutLength⟩
    calc
      rsend.mem ob = sf.mem ob := hStatusMemStore
      _ = some outAfter := hOutAfter
  have hContinueCapacity : ∃ outBefore outAfter, src.mem ob = some outBefore ∧
      snormal.mem ob = some outAfter ∧ outAfter.length = outBefore.length := by
    refine ⟨outBefore, outAfter, hOutBefore, ?_, hOutLength⟩
    calc
      snormal.mem ob = sf.mem ob := hContinueMemStore
      _ = some outAfter := hOutAfter
  exact ⟨⟨rsend, hstatusRun, hstatusOne, hLoopStatus, hLayoutStatus, hOutputStatus,
      hStatusCapacity,
      fun b hbo hbc hbs => (hStatusFrame b hbo hbc hbs).trans (hEmitFrame b hbo hbc hbs)⟩,
    ⟨snormal, hnormal, hLoopContinue, hLayoutContinue, hOutputContinue,
      hContinueCapacity,
      fun b hbo hbc hbs => (hContinueFrame b hbo hbc hbs).trans (hEmitFrame b hbo hbc hbs)⟩⟩

/-- The ordinary clip continuation selects the `.cont` result of the shared
    status bridge using local 27. -/
theorem l3Clip_continue_from_loopstate_exs
    (src : State) (sb po no vo ro n remaining cur guard relax ob k prev next wd ed : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block) (hState : L3LoopState src sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : src.mem sb = some blk) (hOutput : L3OutputState src ob k ts)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hro : src.ro = false) (h0 : src.locals 0 = some (.ptr sb 0))
    (h19 : src.locals 19 = some (.int u32 prev))
    (h16 : src.locals 16 = some (.int u32 cur))
    (h20 : src.locals 20 = some (.int u32 next))
    (h27 : src.locals 27 = some (.int IntTy.i32 1))
    (h8src : src.locals 8 = some (.f64 wd)) (h6src : src.locals 6 = some (.f64 ed))
    (hprev : prev = PV cur) (hnext : next = NX cur)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, src.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining) (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hprevP : (if prev = next then prev else PV prev) < n)
    (hnextN : (if next = prev then next else NX next) < n) :
    ∃ sn, ExS Gen.prog src l3ClipIte .cont sn ∧
      L3LoopState sn sb po no vo ro n (remaining - 1) next 0 0 (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
      (∃ b, sn.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      L3OutputState sn ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      (∃ outBefore outAfter, src.mem ob = some outBefore ∧
        sn.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sn.mem b = src.mem b) := by
  obtain ⟨_, ⟨snormal, hnormal, hLoopContinue, hLayoutContinue, hOutputContinue, hCapacityContinue, hFrameContinue⟩⟩ :=
    l3Clip_status_from_loopstate_exs src sb po no vo ro n remaining cur guard relax ob k
      prev next wd ed ts R X Y NX PV F blk hState hblk hOutput hLayout hro h0 h19 h16 h20
      h8src h6src hprev hnext hk hlen hob hObScratch hCounterScratch hsep hnSigned
      hactive hsb hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore hNxtBefore
      hPrvBefore hxy hwd hed hprevP hnextN
  have hnormalClip : ExS Gen.prog src l3ClipIte .cont snormal :=
    l3ClipIte_clip_exs src snormal h27 (by
      simpa [l3ClipBody_parts] using hnormal)
  exact ⟨snormal, hnormalClip, hLoopContinue, hLayoutContinue, hOutputContinue, hCapacityContinue,
    hFrameContinue⟩

/-- A degenerate turn now completes a measured generated body iteration from
    the caller's output invariant and work layout. The emitted triple, both
    ring-link writes, decrement, and paired reflex refresh are derived rather
    than supplied as a clip-continuation premise. -/
theorem l3Body_deg_clip_status_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hDegTrue : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hGuardBound : guard ≤ remaining)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hprevP : (if PV cur = NX cur then PV cur else PV (PV cur)) < n)
    (hnextN : (if NX cur = PV cur then NX cur else NX (NX cur)) < n) :
    ∃ sf, ExS Gen.prog st l3Body .cont sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0 (unlink R) X Y
        (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) (PV cur) (NX cur) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧
      L3OutputState sf ob (k + 1) (ts ++ [(PV cur, cur, NX cur)]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, h24, h25, h26, _h27zero, hState9, h0s9, h8s9,
      h19s9, h20s9, _h21, _h22, _h23, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  rcases hFrames9 with ⟨hLocal2Pre, hROPre, hLocal6Pre⟩
  rcases hOutput with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hKLen⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hKLen⟩
    · rw [hLocal2Pre]
      exact hOutLocal
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  have hle : EvE Gen.prog s9 l3Le (boolVal true) := by
    simpa [raw, hDegTrue] using
      l3Le_eval s9 raw (F64.mulBits ed (l3EpsSel relax)) h24 h26
  obtain ⟨s10, hDecision, h27, hmemDecision, hroDecision, hlocal2Decision,
      hState10, hOutput10, hDecisionFrames⟩ :=
    l3S9_deg_outputstate_exs s9 sb po no vo ro n remaining cur guard relax ob k R
      X Y NX PV F ts hState9 hOutput9 hle
  have hlen10 : ∀ out, s10.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length := by
    intro out hout hcells
    apply hlen out ?_ hcells
    calc
      st.mem ob = s10.mem ob :=
        (congrArg (fun mem => mem ob) (hmemDecision.trans hmemPre)).symm
      _ = some out := hout
  have hblk10 : s10.mem sb = some blk := by
    rw [hmemDecision, hmemPre]
    exact hblk
  have hro10 : s10.ro = false := by
    exact hroDecision.trans (hROPre.trans hro)
  have hFrame (i : Nat) (hi14 : i ≠ 14) (hi27 : i ≠ 27) :
      s10.locals i = s9.locals i := hDecisionFrames i hi14 hi27
  have h0s10 : s10.locals 0 = some (.ptr sb 0) := by
    rw [hFrame 0 (by decide) (by decide)]
    exact h0s9
  have h6s10 : s10.locals 6 = some (.f64 ed) := by
    rw [hFrame 6 (by decide) (by decide), hLocal6Pre]
    exact l6
  have h8s10 : s10.locals 8 = some (.f64 wd) := by
    rw [hFrame 8 (by decide) (by decide)]
    exact h8s9
  have h19s10 : s10.locals 19 = some (.int u32 (PV cur)) := by
    rw [hFrame 19 (by decide) (by decide)]
    exact h19s9
  have h20s10 : s10.locals 20 = some (.int u32 (NX cur)) := by
    rw [hFrame 20 (by decide) (by decide)]
    exact h20s9
  have h16s10 : s10.locals 16 = some (.int u32 cur) := by
    rcases hState10 with ⟨_, _, _, _, h16s10, _, _⟩
    exact h16s10
  obtain ⟨sf, hClip, hPost, hLayoutPost, hOutputPost, hOutputCapacity, hClipFrame⟩ := l3Clip_continue_from_loopstate_exs
    s10 sb po no vo ro n remaining cur guard relax ob k (PV cur) (NX cur) wd ed ts R
    X Y NX PV F blk hState10 hblk10 hOutput10 hLayout hro10 h0s10 h19s10 h16s10
    h20s10 h27 h8s10 h6s10 rfl rfl hk hlen10 hob hObScratch hCounterScratch hsep
    hnSigned hactive hbase hPointN hPointV hNoBitmap hVoBitmap hNo
    hPointsBefore hNxtBefore hPrvBefore hcoordBound hwd hed hprevP hnextN
  have hBody : ExS Gen.prog st l3Body .cont sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont sf :=
      ExS.seq hDecision (ExS.seq_cont hClip)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  have hRank := l3LoopRank_clip_of_count NX PV n relax remaining cur guard R
    hCount hactive (by omega) hGuardBound
  rcases hOutputCapacity with ⟨outBefore, outAfter, hOutBefore, hOutAfter, hOutLength⟩
  have hOutputCapacityStart : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length := by
    refine ⟨outBefore, outAfter, ?_, hOutAfter, hOutLength⟩
    calc
      st.mem ob = s10.mem ob := (congrArg (fun mem => mem ob) (hmemDecision.trans hmemPre)).symm
      _ = some outBefore := hOutBefore
  exact ⟨sf, hBody, hPost, hLayoutPost, hRank, hOutputPost, hOutputCapacityStart,
    fun b hbo hbc hbs => (hClipFrame b hbo hbc hbs).trans
      (congrArg (fun mem => mem b) (hmemDecision.trans hmemPre))⟩

/-- A clear concrete convex predecessor search now completes the generated
    clip and paired-reflex continuation from output accounting. This removes
    the abstract clip-continuation premise from the convex branch and proves
    the unlink step decreases the loop rank. -/
theorem l3Body_conv_clear_clip_status_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvTrue : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hClear : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      ∀ t, t < T → predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
        (F64.mulBits ed (l3EpsSel relax))
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur))) = false)
    (hGuardBound : guard ≤ remaining)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hprevP : (if PV cur = NX cur then PV cur else PV (PV cur)) < n)
    (hnextN : (if NX cur = PV cur then NX cur else NX (NX cur)) < n) :
    ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog st l3Body .cont sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0 (unlink R) X Y
        (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) (PV cur) (NX cur) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧
      L3OutputState sf ob (k + 1) (ts ++ [(PV cur, cur, NX cur)]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, h24, h25, h26, h27zero, hState9, l0s9, l8s9,
      l19s9, l20s9, _l21, _l22, _l23, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  rcases hFrames9 with ⟨hLocal2Pre, hROPre, hLocal6Pre⟩
  rcases hOutput with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hKLen⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hKLen⟩
    · rw [hLocal2Pre]
      exact hOutLocal
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have hDecisionResult := l3S9_conv_from_loopstate_exs st s9 sb po no vo ro n
    remaining cur guard relax R X Y NX PV F blk hPrefix hState9 h27zero hblk9
    hLayout hbase hnSigned hactive hcoordBound hNXBound wd raw orient eps hwd hep
    l0s9 l8s9 l19s9 l20s9 _l21 _l22 _l23 h24 h25 h26 hDegFalse hConvTrue
  have hClear' : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      ∀ t, t < T → predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd eps
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur))) = false := by
    simpa [eps] using hClear
  obtain ⟨T, s10, hT, hChain, hDecision, hFlagOne, hState10,
      h20Frame, h2Frame, h0Frame, h6Frame, h8Frame, h19Frame, hmemDecision, hroDecision⟩ :=
    l3S9_conv_unblocked_flag_exs st s9 sb po no vo ro n remaining cur guard relax R
      X Y NX PV F blk wd eps hDecisionResult hClear'
  have hOutput10 : L3OutputState s10 ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hKLen⟩
    · rw [h2Frame, hLocal2Pre]
      exact hOutLocal
    · rw [hmemDecision, hmemPre]
      exact hOutMem
    · rw [hmemDecision, hmemPre]
      exact hCounter
  have hlen10 : ∀ out, s10.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length := by
    intro out hout hcells
    apply hlen out ?_ hcells
    calc
      st.mem ob = s10.mem ob :=
        (congrArg (fun mem => mem ob) (hmemDecision.trans hmemPre)).symm
      _ = some out := hout
  have hblk10 : s10.mem sb = some blk := by rw [hmemDecision, hmemPre]; exact hblk
  have hro10 : s10.ro = false := by exact hroDecision.trans (hROPre.trans hro)
  have h0s10 : s10.locals 0 = some (.ptr sb 0) := by rw [h0Frame]; exact l0s9
  have h6s10 : s10.locals 6 = some (.f64 ed) := by
    rw [h6Frame, hLocal6Pre]
    exact l6
  have h8s10 : s10.locals 8 = some (.f64 wd) := by rw [h8Frame]; exact l8s9
  have h19s10 : s10.locals 19 = some (.int u32 (PV cur)) := by
    rw [h19Frame]
    exact l19s9
  have h20s10 : s10.locals 20 = some (.int u32 (NX cur)) := by
    rw [h20Frame]
    exact l20s9
  have h16s10 : s10.locals 16 = some (.int u32 cur) := by
    rcases hState10 with ⟨_, _, _, _, h16s10, _, _⟩
    exact h16s10
  obtain ⟨sf, hClip, hPost, hLayoutPost, hOutputPost, hOutputCapacity, hClipFrame⟩ := l3Clip_continue_from_loopstate_exs
    s10 sb po no vo ro n remaining cur guard relax ob k (PV cur) (NX cur) wd ed ts R
    X Y NX PV F blk hState10 hblk10 hOutput10 hLayout hro10 h0s10 h19s10 h16s10
    h20s10 hFlagOne h8s10 h6s10 rfl rfl hk hlen10 hob hObScratch hCounterScratch hsep
    hnSigned hactive hbase hPointN hPointV hNoBitmap hVoBitmap hNo
    hPointsBefore hNxtBefore hPrvBefore hcoordBound hwd hed hprevP hnextN
  have hBody : ExS Gen.prog st l3Body .cont sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont sf :=
      ExS.seq hDecision (ExS.seq_cont hClip)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .cont
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  have hRank := l3LoopRank_clip_of_count NX PV n relax remaining cur guard R
    hCount hactive (by omega) hGuardBound
  rcases hOutputCapacity with ⟨outBefore, outAfter, hOutBefore, hOutAfter, hOutLength⟩
  have hOutputCapacityStart : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length := by
    refine ⟨outBefore, outAfter, ?_, hOutAfter, hOutLength⟩
    calc
      st.mem ob = s10.mem ob := (congrArg (fun mem => mem ob) (hmemDecision.trans hmemPre)).symm
      _ = some outBefore := hOutBefore
  exact ⟨T, sf, hT, hChain, hBody, hPost, hLayoutPost, hRank, hOutputPost, hOutputCapacityStart,
    fun b hbo hbc hbs => (hClipFrame b hbo hbc hbs).trans
      (congrArg (fun mem => mem b) (hmemDecision.trans hmemPre))⟩

/-- Search outcome predicate used to dispatch the concrete convex arm. -/
def L3ConvSearchClear (blk : Block) (ro : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (cur wd ep : Nat) : Prop :=
  ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
    (List.range T).any (fun t =>
      predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur)))) = false

def L3ConvSearchBlocked (blk : Block) (ro : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (cur wd ep : Nat) : Prop :=
  ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
    (List.range T).any (fun t =>
      predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd ep
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur)))) = true

/-- A state classifier for the generated Loop3 body: convex turns split by
    the concrete predecessor search, while the guard/relax counters choose
    advance, retry, or forced clipping. -/
def L3Loop3DecisionCase (blk : Block) (ro : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (cur wd ed remaining guard relax : Nat) : Prop :=
  (l3Deg (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = true) ∨
  (l3Deg (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false ∧
    l3Conv (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = true ∧
    (L3ConvSearchClear blk ro R X Y NX PV cur wd (F64.mulBits ed (l3EpsSel relax)) ∨
      (L3ConvSearchBlocked blk ro R X Y NX PV cur wd
        (F64.mulBits ed (l3EpsSel relax)) ∧
        ((guard + 1 ≤ remaining) ∨
          (remaining < guard + 1 ∧ relax < 2) ∨
          (remaining < guard + 1 ∧ 2 ≤ relax))))) ∨
  (l3Deg (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false ∧
    l3Conv (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
      (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = false ∧
    ((guard + 1 ≤ remaining) ∨ (remaining < guard + 1 ∧ relax < 2) ∨
      (remaining < guard + 1 ∧ 2 ≤ relax)))

/-- Two positions below one ring cycle cannot hit the same endpoint unless
    their scan lengths agree. This is the uniqueness fact needed to lift the
    concrete finite-search Boolean to the universal clear/blocked predicates. -/
theorem l3RingIter_endpoint_unique {S P : Nat → Nat} {n cur : Nat} {R : List Nat}
    (hRing : RingInv S P n cur R) (hLen : 2 ≤ R.length)
    {start target : Nat} {T U : Nat}
    (hStart : start ∈ R) (hT : T < R.length) (hU : U < R.length)
    (hHitT : iterNX S T start = target) (hHitU : iterNX S U start = target) :
    T = U := by
  have hStartCycle : start ∈ CycleFrom S R.length cur := by
    rw [hRing.1]
    exact hStart
  obtain ⟨k, hk, hStartEq⟩ := mem_cycleFrom S R.length cur start hStartCycle
  subst start
  have hRot := RingInv_rotateBy hRing hLen k
  have hRotCycle : CycleFrom S R.length (iterNX S k cur) = rotateBy k R := by
    simpa [rotateBy_length] using hRot.1
  have hNodup : (CycleFrom S R.length (iterNX S k cur)).Nodup := by
    rw [hRotCycle]
    exact hRot.2.1
  have hIdx : (CycleFrom S R.length (iterNX S k cur))[T]? =
      (CycleFrom S R.length (iterNX S k cur))[U]? := by
    rw [cycleFrom_getElem S R.length (iterNX S k cur) T hT,
      cycleFrom_getElem S R.length (iterNX S k cur) U hU, hHitT, hHitU]
  have hTpos : T < (CycleFrom S R.length (iterNX S k cur)).length := by
    rw [cycleFrom_length]
    exact hT
  have := (List.Nodup.getElem?_inj
    (xs := CycleFrom S R.length (iterNX S k cur)) (i := T) (j := U)
    hTpos hNodup).mp hIdx
  exact this

/-- Derive the complete geometry/search/counter classification from the
    current ring state. The finite search outcome is propagated to every
    predecessor endpoint using one-cycle hit uniqueness. -/
theorem l3Loop3DecisionCase_of_state (st : State)
    (sb po no vo ro n remaining cur guard relax : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (wd ed : Nat) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hactive : 3 < remaining) :
    L3Loop3DecisionCase blk ro R X Y NX PV cur wd ed remaining guard relax := by
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  by_cases hdeg : l3Deg raw eps = true
  · exact Or.inl (by simpa [raw, eps] using hdeg)
  · have hdegFalse : l3Deg raw eps = false := Bool.eq_false_iff.mpr hdeg
    by_cases hconv : l3Conv orient eps = true
    · rcases hState with ⟨_, _, hFull, _, _, _, _⟩
      rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
      rcases hCount with ⟨hRing, hRemainingEq, _⟩
      rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
      let ring : RingInv NX PV n cur R :=
        ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
      have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
      have hCurMem : cur ∈ R := by
        have hs := RingInv_data ring (by omega)
        rw [hs]
        simp
      have hNextMem : NX cur ∈ R := RingInv.succ_mem ring hLen cur hCurMem
      have hStartMem : NX (NX cur) ∈ R := RingInv.succ_mem ring hLen (NX cur) hNextMem
      have hTargetMem : PV cur ∈ R := hPmem cur hCurMem
      obtain ⟨T, hT, hHit, _, _⟩ :=
        RingInv.chain_between ring hLen hStartMem hTargetMem
      let scan := (List.range T).any (fun t =>
        predGv (fun v => bt blk (ro + v / 8)) X Y wd eps
          (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
          (iter NX t (NX (NX cur))))
      have hUnique : ∀ U, U < R.length → iter NX U (NX (NX cur)) = PV cur → U = T := by
        intro U hU hHitU
        have hHitU' : iterNX NX U (NX (NX cur)) = PV cur := by
          simpa [iter_eq_iterNX] using hHitU
        have hUnique' := l3RingIter_endpoint_unique ring hLen hStartMem hT hU hHit hHitU'
        exact hUnique'.symm
      by_cases hScan : scan = true
      · right
        left
        refine ⟨by simpa [raw, eps] using hdegFalse,
          by simpa [raw, orient, eps] using hconv, ?_⟩
        apply Or.inr
        refine ⟨?_, ?_⟩
        · intro U hU hHitU
          have hUT : U = T := hUnique U hU hHitU
          subst U
          simpa [scan] using hScan
        · by_cases hAdvance : guard + 1 ≤ remaining
          · exact Or.inl hAdvance
          · have hForce : remaining < guard + 1 := by omega
            by_cases hRelax : relax < 2
            · exact Or.inr (Or.inl ⟨hForce, hRelax⟩)
            · exact Or.inr (Or.inr ⟨hForce, by omega⟩)
      · right
        left
        refine ⟨by simpa [raw, eps] using hdegFalse,
          by simpa [raw, orient, eps] using hconv, ?_⟩
        apply Or.inl
        intro U hU hHitU
        have hUT : U = T := hUnique U hU hHitU
        subst U
        have hFalse : scan = false := Bool.eq_false_iff.mpr hScan
        simpa [scan] using hFalse
    · have hconvFalse : l3Conv orient eps = false := Bool.eq_false_iff.mpr hconv
      have hTail : (guard + 1 ≤ remaining) ∨
          (remaining < guard + 1 ∧ relax < 2) ∨
          (remaining < guard + 1 ∧ 2 ≤ relax) := by
        by_cases hAdvance : guard + 1 ≤ remaining
        · exact Or.inl hAdvance
        · have hForce : remaining < guard + 1 := by omega
          by_cases hRelax : relax < 2
          · exact Or.inr (Or.inl ⟨hForce, hRelax⟩)
          · exact Or.inr (Or.inr ⟨hForce, by omega⟩)
      exact Or.inr (Or.inr ⟨by simpa [raw, eps] using hdegFalse,
        by simpa [raw, orient, eps] using hconvFalse, hTail⟩)

/-- Compose the forced-clip dispatch with the full-state clip snapshot. The
    generated branch now returns the same post-unlink/refreshed package that
    the clip theorem established for its normal status-one result. -/
theorem l3S13_force_fullstate_exs
    (s s0 s1 sf : State) (sb po no vo ro n remaining next : Nat)
    (R : List Nat) (postBlk : Block) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (hgt : EvE Gen.prog s (.bin .gt (some u32) (.var 17) (.var 15))
      (boolVal true))
    (hlt : EvE Gen.prog s (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal false))
    (h0 : ExS Gen.prog s l3S0 .normal s0)
    (h1 : ExS Gen.prog s0 l3S1 .normal s1)
    (hClip : ExS Gen.prog s1
      (l3ClipStoreTo 2 1004 19 16 20 l3ClipReflexStatusTail) .normal sf)
    (hStatus : sf.locals 14 = some (.int u32 1))
    (hMem : sf.mem sb = some postBlk)
    (hLoopState : L3LoopState sf sb po no vo ro n remaining next 0 0 R X Y NX PV F) :
    ExS Gen.prog s l3S13 .normal sf ∧
      sf.locals 14 = some (.int u32 1) ∧ sf.mem sb = some postBlk ∧
      L3LoopState sf sb po no vo ro n remaining next 0 0 R X Y NX PV F := by
  have hforce : ExS Gen.prog s l3TailForceBranch .normal sf := by
    simpa [l3TailForceBranch] using ExS.seq h0 (ExS.seq h1 hClip)
  exact ⟨l3S13_force_exs s sf hgt hlt hforce, hStatus, hMem, hLoopState⟩

/- The forced tail calls the clip body directly after loading its advanced
   cursor neighbors. This adapter derives the clip status execution and
   post-unlink invariant from that loaded runtime/output snapshot. -/
theorem l3S13_force_from_loaded_state_exs
    (s s0 s1 : State) (sb po no vo ro n remaining cur guard relax ob k prev next wd ed : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block)
    (hgt : EvE Gen.prog s (.bin .gt (some u32) (.var 17) (.var 15))
      (boolVal true))
    (hlt : EvE Gen.prog s (.bin .lt (some IntTy.i32) (.var 18)
      (.const (.int IntTy.i32 2))) (boolVal false))
    (h0run : ExS Gen.prog s l3S0 .normal s0)
    (h1run : ExS Gen.prog s0 l3S1 .normal s1)
    (hState : L3LoopState s1 sb po no vo ro n remaining cur (guard + 1) relax R X Y NX PV F)
    (hblk : s1.mem sb = some blk) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState s1 ob k ts)
    (hro : s1.ro = false) (h0 : s1.locals 0 = some (.ptr sb 0))
    (h19 : s1.locals 19 = some (.int u32 prev))
    (h16 : s1.locals 16 = some (.int u32 cur))
    (h20 : s1.locals 20 = some (.int u32 next))
    (h8src : s1.locals 8 = some (.f64 wd)) (h6src : s1.locals 6 = some (.f64 ed))
    (hprev : prev = PV cur) (hnext : next = NX cur)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, s1.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining) (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hprevP : (if prev = next then prev else PV prev) < n)
    (hnextN : (if next = prev then next else NX next) < n) :
    ∃ sf, ExS Gen.prog s l3S13 .normal sf ∧
      sf.locals 14 = some (.int u32 1) ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) next 0 0 (unlink R) X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = prev then next else NX i)
          (fun i => if i = next then prev else PV i) prev next F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      L3OutputState sf ob (k + 1) (ts ++ [(prev, cur, next)]) ∧
      (∃ outBefore outAfter, s1.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s1.mem b) := by
  have hRaw := l3Clip_status_from_loopstate_exs s1 sb po no vo ro n remaining cur
      (guard + 1) relax ob k prev next wd ed ts R X Y NX PV F blk hState hblk
      hOutput hLayout hro h0 h19 h16 h20 h8src h6src hprev hnext hk hlen hob
      hObScratch hCounterScratch hsep hnSigned hactive hsb hPointN hPointV
      hNoBitmap hVoBitmap hNo hPointsBefore hNxtBefore hPrvBefore hxy hwd hed
      hprevP hnextN
  rcases hRaw with ⟨⟨rsend, hClip, hStatus, hPost, hLayoutPost, hOutputPost⟩, _⟩
  rcases hOutputPost with ⟨hOutputStatePost, hOutputCapacityPost, hFramePost⟩
  have hPostCopy := hPost
  rcases hPostCopy with ⟨postBlk, hPostMem, _, _, _, _, _⟩
  have hForced := l3S13_force_fullstate_exs s s0 s1 rsend sb po no vo ro n
      (remaining - 1) next (unlink R) postBlk X Y
      (fun i => if i = prev then next else NX i)
      (fun i => if i = next then prev else PV i)
      (l3ReflexPairFlags wd ed X Y
        (fun i => if i = prev then next else NX i)
        (fun i => if i = next then prev else PV i) prev next F)
      hgt hlt h0run h1run hClip hStatus hPostMem hPost
  rcases hForced with ⟨hRun, hStatusFinal, _, hLoopFinal⟩
  exact ⟨rsend, hRun, hStatusFinal, hLoopFinal, hLayoutPost, hOutputStatePost,
    hOutputCapacityPost, hFramePost⟩

/-- Compose the advanced tail invariant with its generated neighbor loads and
    the forced clip. The ordinary `guard + 1 ≤ remaining` scan premise is not
    needed: the exhausted condition selects forced clipping directly. -/
theorem l3S13_force_from_advanced_state_exs
    (st : State) (sb po no vo ro n remaining cur guard relax ob k wd ed : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur (guard + 1) relax R X Y NX PV F)
    (hblk : st.mem sb = some blk) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining) (hForce : remaining < guard + 1)
    (hRelax : 2 ≤ relax) (hRelax32 : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed)) (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hprevP : (if PV cur = NX cur then PV cur else PV (PV cur)) < n)
    (hnextN : (if NX cur = PV cur then NX cur else NX (NX cur)) < n) :
    ∃ sf, ExS Gen.prog st l3S13 .normal sf ∧
      sf.locals 14 = some (.int u32 1) ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0 (unlink R) X Y
        (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) (PV cur) (NX cur) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      L3OutputState sf ob (k + 1) (ts ++ [(PV cur, cur, NX cur)]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) := by
  obtain ⟨s1, s2, hfirst, hsecond, h19, h20, h19Frame, h16Frame, _, _, _, hStateLoaded,
      hOutputLoaded, hLocal0Frame, hLocal6Frame, hLocal8Frame, hROFrame, hMemFrame⟩ :=
    l3Pre_ring_head_outputstate_exs st sb po no vo ro n remaining cur (guard + 1)
      relax ob k wd ed R X Y NX PV F ts blk hState hblk hLayout hOutput hbase
      (by omega) hactive l0 l6 l8
  have h15 := hState.choose_spec.2.2.1
  have h17 := hState.choose_spec.2.2.2.2.1
  have h18 := hState.choose_spec.2.2.2.2.2
  have ⟨hgt, hlt⟩ := l3S13_force_guards st remaining guard relax h15 h17 h18
    hRelax hRelax32 hForce
  have hblkLoaded : s2.mem sb = some blk := by rw [hMemFrame]; exact hblk
  have h0Loaded : s2.locals 0 = some (.ptr sb 0) := by
    rw [hLocal0Frame]
    exact l0
  have h6Loaded : s2.locals 6 = some (.f64 ed) := by
    rw [hLocal6Frame]
    exact l6
  have h8Loaded : s2.locals 8 = some (.f64 wd) := by
    rw [hLocal8Frame]
    exact l8
  have hroLoaded : s2.ro = false := by rw [hROFrame]; exact hro
  have h19Loaded : s2.locals 19 = some (.int u32 (PV cur)) := by
    rw [h19Frame, h19]
  have h16Loaded : s2.locals 16 = some (.int u32 cur) := by
    rw [h16Frame]
    exact hState.choose_spec.2.2.2.1
  have hlenLoaded : ∀ out, s2.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length := by
    intro out hOutMem hCells
    apply hlen out _ hCells
    rw [← hMemFrame]
    exact hOutMem
  obtain ⟨sf, hRun, hStatus, hPost, hLayoutPost, hOutputPost, hOutputCapacity, hFrameS13⟩ :=
    l3S13_force_from_loaded_state_exs st s1 s2 sb po no vo ro n remaining cur guard
    relax ob k (PV cur) (NX cur) wd ed ts R X Y NX PV F blk hgt hlt hfirst hsecond
    hStateLoaded hblkLoaded hLayout hOutputLoaded hroLoaded h0Loaded h19Loaded h16Loaded
    h20 h8Loaded h6Loaded rfl rfl hk hlenLoaded hob hObScratch hCounterScratch hsep
    hnSigned hactive hsb hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore
    hNxtBefore hPrvBefore hxy hwd hed hprevP hnextN
  rcases hOutputCapacity with ⟨outBefore, outAfter, hOutS2, hOutSf, hOutLength⟩
  have hOutputCapacityStart : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length := by
    refine ⟨outBefore, outAfter, ?_, hOutSf, hOutLength⟩
    calc
      st.mem ob = s2.mem ob := (congrArg (fun mem => mem ob) hMemFrame).symm
      _ = some outBefore := hOutS2
  exact ⟨sf, hRun, hStatus, hPost, hLayoutPost, hOutputPost, hOutputCapacityStart,
    fun b hbo hbc hbs => (hFrameS13 b hbo hbc hbs).trans
      (congrArg (fun mem => mem b) hMemFrame)⟩

/-- Execute and measure the entire exhausted-relax tail: advance to the next
    cursor, rotate the ring invariant, load that cursor's neighbors, and run
    the generated forced clip through `l3S13`. -/
theorem l3Tail_force_rank_from_loopstate_exs
    (st : State) (sb po no vo ro n remaining cur guard relax ob k wd ed : Nat)
    (ts : List Tri) (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool)
    (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining) (hGuardBound : guard ≤ remaining)
    (hForce : remaining < guard + 1) (hRelax : 2 ≤ relax)
    (hRelax32 : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed)) (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (h20 : st.locals 20 = some (.int u32 (NX cur)))
    (h20lt : NX cur < 4294967296) (hGuardLt : guard < 4294967296)
    (hGuardStepLt : guard + 1 < 4294967296) (hRingLen : 2 ≤ R.length)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hprevP : (if PV cur = NX cur then PV cur else PV (PV cur)) < n)
    (hnextN : (if NX cur = PV cur then NX cur else NX (NX cur)) < n) :
    ∃ sf, ExS Gen.prog st l3Tail .normal sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX (NX cur)) 0 0
        (unlink (rotate R)) X Y
        (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
        (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
          (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
          (PV (NX cur)) (NX (NX cur)) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3Measure n relax (remaining - 1) 0 + 1 ≤
        l3Measure n relax remaining guard ∧
      L3OutputState sf ob (k + 1)
        (ts ++ [(PV (NX cur), NX cur, NX (NX cur))]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) := by
  obtain ⟨s1, s2, hset16, hset17, _, hs1, hs2, hStateAdv, hMemAdv, hROAdv⟩ :=
    l3Tail_advance_prefix_fullstate_exs st sb po no vo ro n remaining cur
      (NX cur) guard relax NX PV R X Y F hState hRingLen rfl h20 h20lt hGuardLt
      hGuardStepLt
  have hOutputAdv : L3OutputState s2 ob k ts := by
    rcases hOutput with ⟨hLocal2, ⟨out, hOutMem, hOutCells⟩, hCounter, hLength⟩
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hLength⟩
    · simpa [hs2, hs1, Locals.upd] using hLocal2
    · simpa [hs2, hs1] using hOutMem
    · simpa [hs2, hs1] using hCounter
  have h0Adv : s2.locals 0 = some (.ptr sb 0) := by
    simpa [hs2, hs1, Locals.upd] using l0
  have h6Adv : s2.locals 6 = some (.f64 ed) := by
    simpa [hs2, hs1, Locals.upd] using l6
  have h8Adv : s2.locals 8 = some (.f64 wd) := by
    simpa [hs2, hs1, Locals.upd] using l8
  have hroAdv : s2.ro = false := by simpa [hs2, hs1] using hro
  have hblkAdv : s2.mem sb = some blk := by rw [hMemAdv]; exact hblk
  have hlenAdv : ∀ out, s2.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length := by
    intro out hOutMem hCells
    apply hlen out _ hCells
    rw [← hMemAdv]
    exact hOutMem
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, _, _⟩
  let ring : RingInv NX PV n cur R := hRing
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hNextMem : NX cur ∈ R := RingInv.succ_mem ring hRingLen cur hCurMem
  have hStartMem : NX (NX cur) ∈ R := RingInv.succ_mem ring hRingLen (NX cur) hNextMem
  have hRingCopy := hRing
  rcases hRingCopy with ⟨_, _, hRingBound, _, hPmem, _, _⟩
  have hPrevNextMem : PV (NX cur) ∈ R := hPmem (NX cur) hNextMem
  have hPrevPrevNextMem : PV (PV (NX cur)) ∈ R := hPmem (PV (NX cur)) hPrevNextMem
  have hNextStartMem : NX (NX (NX cur)) ∈ R :=
    RingInv.succ_mem ring hRingLen (NX (NX cur)) hStartMem
  have hprevPAdv : (if PV (NX cur) = NX (NX cur) then PV (NX cur)
      else PV (PV (NX cur))) < n := by
    by_cases heq : PV (NX cur) = NX (NX cur)
    · simp [heq]
      exact hRingBound _ hStartMem
    · simp [heq]
      exact hRingBound _ hPrevPrevNextMem
  have hnextNAdv : (if NX (NX cur) = PV (NX cur) then NX (NX cur)
      else NX (NX (NX cur))) < n := by
    by_cases heq : NX (NX cur) = PV (NX cur)
    · simp [heq]
      exact hRingBound _ hPrevNextMem
    · simp [heq]
      exact hRingBound _ hNextStartMem
  have hForceRun := l3S13_force_from_advanced_state_exs s2 sb po no vo ro n
      remaining (NX cur) guard relax ob k wd ed ts (rotate R) X Y NX PV F blk
      hStateAdv hblkAdv hLayout hOutputAdv hbase hnSigned hactive hForce hRelax
      hRelax32 h0Adv h6Adv h8Adv hroAdv hk hlenAdv hob hObScratch hCounterScratch
      hsep hsb hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore hNxtBefore
      hPrvBefore hxy hwd hed hprevPAdv hnextNAdv
  let sf := hForceRun.choose
  have hForceFields := hForceRun.choose_spec
  have hS13 : ExS Gen.prog s2 l3S13 .normal sf := hForceFields.1
  have hPost : L3LoopState sf sb po no vo ro n (remaining - 1) (NX (NX cur))
      0 0 (unlink (rotate R)) X Y
      (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
      (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
      (l3ReflexPairFlags wd ed X Y
        (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
        (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
        (PV (NX cur)) (NX (NX cur)) F) := hForceFields.2.2.1
  have hLayoutPost := hForceFields.2.2.2.1
  have hOutputPost := hForceFields.2.2.2.2
  rcases hOutputPost with ⟨hOutputPost, hOutputCapacity, hFrameS2⟩
  rcases hOutputCapacity with ⟨outBefore, outAfter, hOutS2, hOutSf, hOutLength⟩
  have hOutputCapacityStart : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length := by
    refine ⟨outBefore, outAfter, ?_, hOutSf, hOutLength⟩
    calc
      st.mem ob = s2.mem ob := (congrArg (fun mem => mem ob) hMemAdv).symm
      _ = some outBefore := hOutS2
  have hTail : ExS Gen.prog st l3Tail .normal sf := by
    rw [l3Tail_eq]
    exact ExS.seq hset16 (ExS.seq hset17 hS13)
  have hCount : RingCountInv NX PV n remaining cur R :=
    hState.choose_spec.2.1.1.2.2
  have hRankForce := l3Measure_force_clip_of_count NX PV n relax remaining cur guard R
    hCount (by omega) hGuardBound hForce
  have hAdvanceRank := l3Measure_advance n relax remaining guard hGuardBound
  have hRank : l3Measure n relax (remaining - 1) 0 + 1 ≤
      l3Measure n relax remaining guard := by omega
  exact ⟨sf, hTail, hPost, hLayoutPost, hRank, hOutputPost, hOutputCapacityStart,
    fun b hbo hbc hbs => (hFrameS2 b hbo hbc hbs).trans
      (congrArg (fun mem => mem b) hMemAdv)⟩

theorem l3Body_skip_force_clip_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed)) (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvFalse : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hGuardBound : guard ≤ remaining) (hForce : remaining < guard + 1)
    (hRelax : 2 ≤ relax) (hGuardLt : guard < 4294967296)
    (hGuardStepLt : guard + 1 < 4294967296)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hsb : sb < 4294967295)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no) (hPointsBefore : po + 16 * n ≤ ro)
    (hNxtBefore : no + 4 * n ≤ ro) (hPrvBefore : vo + 4 * n ≤ ro)
    (hxy : ∀ i, i < n → X i < 2 ^ 64 ∧ Y i < 2 ^ 64)
    (hprevP : (if PV cur = NX cur then PV cur else PV (PV cur)) < n)
    (hnextN : (if NX cur = PV cur then NX cur else NX (NX cur)) < n) :
    ∃ sf, ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX (NX cur)) 0 0
        (unlink (rotate R)) X Y
        (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
        (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
          (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
          (PV (NX cur)) (NX (NX cur)) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧
      L3OutputState sf ob (k + 1)
        (ts ++ [(PV (NX cur), NX cur, NX (NX cur))]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, _hPrefix, hRaw, hOrient, hEps, hFlag, hState9, h0, h8,
      h19, h20, _h21, _h22, _h23, hmemStages, _hframes⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hle : EvE Gen.prog s9 l3Le (boolVal false) := by
    simpa [raw, eps, hDegFalse] using l3Le_eval s9 raw eps hRaw hEps
  have hgt : EvE Gen.prog s9 l3Gt (boolVal false) := by
    simpa [raw, orient, eps, hConvFalse] using l3Gt_eval s9 orient eps hOrient hEps
  have hDecision := l3S9_skip_exs s9 hle hgt
  have hClip := l3ClipIte_skip_exs s9 hFlag
  have hOutput9 : L3OutputState s9 ob k ts := by
    rcases hOutput with ⟨hLoc2, ⟨out, hOutMem, hCells⟩, hCounter, hLen⟩
    refine ⟨?_, ⟨out, ?_, hCells⟩, ?_, hLen⟩
    · rw [_hframes.1]
      exact hLoc2
    · simpa [hmemPre] using hOutMem
    · simpa [hmemPre] using hCounter
  have hlen9 : ∀ out, s9.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length := by
    intro out hmem hcells
    exact hlen out (by rw [← hmemPre]; exact hmem) hcells
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have h0s9 : s9.locals 0 = some (.ptr sb 0) := h0
  have h6s9 : s9.locals 6 = some (.f64 ed) := _hframes.2.2.trans l6
  have h8s9 : s9.locals 8 = some (.f64 wd) := h8
  have hro9 : s9.ro = false := _hframes.2.1.trans hro
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  have hlenRing : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  let ring : RingInv NX PV n cur R := hRing
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  obtain ⟨sf, hTail, hPost, hLayoutPost, hRank, hOutputPost⟩ :=
    l3Tail_force_rank_from_loopstate_exs s9 sb po no vo ro n remaining cur guard relax
      ob k wd ed ts R X Y NX PV F blk hState9 hblk9 hLayout hOutput9 hbase hnSigned
      hactive hGuardBound hForce hRelax hRelaxBound h0s9 h6s9 h8s9 hro9 h20
      (hNXBound cur (hRing.2.2.1 cur (by rw [hsplit]; simp)))
      hGuardLt hGuardStepLt hlenRing hk hlen9 hob hObScratch hCounterScratch
      hsep hsb hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore hNxtBefore
      hPrvBefore hxy hwd hed hprevP hnextN
  rcases hOutputPost with ⟨hOutputPost, hOutputCapacity, hFrameTail⟩
  rcases hOutputCapacity with ⟨outBefore, outAfter, hOutS9, hOutSf, hOutLength⟩
  have hOutputCapacityStart : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length := by
    refine ⟨outBefore, outAfter, ?_, hOutSf, hOutLength⟩
    calc
      st.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hmemPre.symm
      _ = some outBefore := hOutS9
  have hBody : ExS Gen.prog st l3Body .normal sf := by
    have hSuffix : ExS Gen.prog s9
        (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal sf :=
      ExS.seq hDecision (ExS.seq hClip hTail)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
      h0', h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hStages
    have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal
      h0' h1' h2' h3' h4' h5' h6' h7' h8' hSuffix
    simpa [l3Body] using hbody
  have hRankLoop : l3LoopRank n relax (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining guard := by
    by_cases hnew : remaining - 1 ≤ 3
    · have hold : ¬ remaining ≤ 3 := by omega
      simp [l3LoopRank, hnew, hold]
      omega
    · have hold : ¬ remaining ≤ 3 := by omega
      simpa [l3LoopRank, hnew, hold] using hRank
  exact ⟨sf, hBody, hPost, hLayoutPost, hRankLoop, hOutputPost, hOutputCapacityStart,
    fun b hbo hbc hbs => (hFrameTail b hbo hbc hbs).trans
      (congrArg (fun mem => mem b) hmemPre)⟩


theorem l3Body_normal_suffix_from_prefix_exs
    (st s9 s10 sf : State)
    (hStages : ∃ s1 s2 s3 s4 s5 s6 s7 s8,
      ExS Gen.prog st l3S0 .normal s1 ∧ ExS Gen.prog s1 l3S1 .normal s2 ∧
      ExS Gen.prog s2 l3S2 .normal s3 ∧ ExS Gen.prog s3 l3S3 .normal s4 ∧
      ExS Gen.prog s4 l3S4 .normal s5 ∧ ExS Gen.prog s5 l3S5 .normal s6 ∧
      ExS Gen.prog s6 l3S6 .normal s7 ∧ ExS Gen.prog s7 l3S7 .normal s8 ∧
      ExS Gen.prog s8 l3S8 .normal s9)
    (hDecision : ExS Gen.prog s9 l3Decision .normal s10)
    (hClip : ExS Gen.prog s10 l3ClipIte .normal s10)
    (hTail : ExS Gen.prog s10 l3Tail .normal sf) :
    ExS Gen.prog st l3Body .normal sf := by
  have hSuffix : ExS Gen.prog s9
      (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal sf :=
    ExS.seq hDecision (ExS.seq hClip hTail)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8,
    h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hStages
  have hbody := l3PreTo_exs st s1 s2 s3 s4 s5 s6 s7 s8 s9 sf
    (.seq l3Decision (.seq l3ClipIte l3Tail)) .normal
    h0 h1 h2 h3 h4 h5 h6 h7 h8 hSuffix
  simpa [l3Body] using hbody

/-- The blocked-convex branch keeps flag 27 clear, then the exhausted tail
    forces the clip. The search chain and output-accounting invariant are both
    derived from the generated decision and carried into the forced tail. -/
theorem l3Body_conv_blocked_force_clip_rank_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk) (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed)) (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hDegFalse : l3Deg
      (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur))) (F64.mulBits ed (l3EpsSel relax)) = false)
    (hConvTrue : l3Conv
      (F64.mulBits wd (orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
        (X (NX cur)) (Y (NX cur)))) (F64.mulBits ed (l3EpsSel relax)) = true)
    (hBlocked : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
      (List.range T).any (fun t =>
        predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
          (F64.mulBits ed (l3EpsSel relax))
          (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
          (iter NX t (NX (NX cur)))) = true)
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hGuardBound : guard ≤ remaining) (hForce : remaining < guard + 1)
    (hRelax : 2 ≤ relax)
    (hk : 3 * (k + 1) < 4294967296)
    (hlen : ∀ out, st.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo) (hPointN : po + 16 * n ≤ no)
    (hPointV : po + 16 * n ≤ vo) (hNoBitmap : no + 4 * n ≤ ro)
    (hVoBitmap : vo + 4 * n ≤ ro) (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro)
    (hprevP : (if PV cur = NX cur then PV cur else PV (PV cur)) < n)
    (hnextN : (if NX cur = PV cur then NX cur else NX (NX cur)) < n) :
    ∃ T sf, T < R.length ∧ iter NX T (NX (NX cur)) = PV cur ∧
      ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX (NX cur)) 0 0
        (unlink (rotate R)) X Y
        (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
        (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
          (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
          (PV (NX cur)) (NX (NX cur)) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧
      L3OutputState sf ob (k + 1)
        (ts ++ [(PV (NX cur), NX cur, NX (NX cur))]) ∧
      (∃ outBefore outAfter, st.mem ob = some outBefore ∧
        sf.mem ob = some outAfter ∧ outAfter.length = outBefore.length) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) := by
  have hLayouts : ∀ b, st.mem sb = some b → L3WorkLayout b sb po no vo ro n := by
    intro b hb
    have hEq : b = blk := Option.some.inj (hb.symm.trans hblk)
    subst b
    exact hLayout
  obtain ⟨s9, hPrefix, hRaw, hOrient, hEps, hFlag, hState9, h0s9, h8s9,
      h19s9, h20s9, h21s9, h22s9, h23s9, hmemStages, hFrames9⟩ :=
    l3Pre_points_exs st sb po no vo ro n remaining cur guard relax R X Y NX PV F
      hState hLayouts hbase hnSigned hactive hcoordBound wd ed hRelaxBound l8 l6 l0
  rcases hmemStages with ⟨hmemPre, hStages⟩
  rcases hFrames9 with ⟨hLocal2Pre, hROPre, hLocal6Pre⟩
  rcases hOutput with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hKLen⟩
  have hOutput9 : L3OutputState s9 ob k ts := by
    refine ⟨?_, ⟨out, ?_, hOutCells⟩, ?_, hKLen⟩
    · rw [hLocal2Pre]
      exact hOutLocal
    · rw [hmemPre]
      exact hOutMem
    · rw [hmemPre]
      exact hCounter
  let raw := orient2dGen (X (PV cur)) (Y (PV cur)) (X cur) (Y cur)
    (X (NX cur)) (Y (NX cur))
  let orient := F64.mulBits wd raw
  let eps := F64.mulBits ed (l3EpsSel relax)
  have hblk9 : s9.mem sb = some blk := by rw [hmemPre]; exact hblk
  have hDecisionResult := l3S9_conv_from_loopstate_exs st s9 sb po no vo ro n
    remaining cur guard relax R X Y NX PV F blk hPrefix hState9 hFlag hblk9 hLayout
    hbase hnSigned hactive hcoordBound hNXBound wd raw orient eps hwd hep
    h0s9 h8s9 h19s9 h20s9 h21s9 h22s9 h23s9 hRaw hOrient hEps hDegFalse hConvTrue
  obtain ⟨T, s10, hT, hChain, hDecision, h27, hState10, hFrames10⟩ := hDecisionResult
  have hBlockers := hBlocked T hT hChain
  have hBlockers' : (List.range T).any (fun t =>
      predGv (fun v => bt blk (ro + v / 8)) X Y wd eps
        (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
        (iter NX t (NX (NX cur)))) = true := by
    simpa [eps] using hBlockers
  have hFlagZero : s10.locals 27 = some (.int IntTy.i32 0) := by
    calc
      s10.locals 27 = (if (List.range T).any (fun t =>
          predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd eps
            (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
            (iter NX t (NX (NX cur)))) then s9.locals 27
            else some (.int IntTy.i32 1)) := h27
      _ = some (.int IntTy.i32 0) := by rw [if_pos hBlockers']; exact hFlag
  have hClip : ExS Gen.prog s10 l3ClipIte .normal s10 :=
    l3ClipIte_skip_exs s10 hFlagZero
  rcases hFrames10 with ⟨h20Frame, h2Frame, h0Frame, h6Frame,
      h8Frame, _h19Frame, hmemFrame, hroFrame⟩
  have hOutput10 : L3OutputState s10 ob k ts := by
    refine ⟨h2Frame.trans (by rw [hLocal2Pre]; exact hOutLocal),
      ?_, ?_, hKLen⟩
    · refine ⟨out, ?_, hOutCells⟩
      rw [hmemFrame, hmemPre]
      exact hOutMem
    · rw [hmemFrame, hmemPre]
      exact hCounter
  have hlen10 : ∀ out, s10.mem ob = some out → OutCells out 0 ts →
      12 * (k + 1) ≤ out.length := by
    intro out hmem hcells
    apply hlen out ?_ hcells
    calc
      st.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hmemPre.symm
      _ = s10.mem ob := congrArg (fun mem => mem ob) hmemFrame.symm
      _ = some out := hmem
  have hblk10 : s10.mem sb = some blk := by rw [hmemFrame, hmemPre]; exact hblk
  have h0s10 : s10.locals 0 = some (.ptr sb 0) := by rw [h0Frame, h0s9]
  have h6s10 : s10.locals 6 = some (.f64 ed) := by
    rw [h6Frame, hLocal6Pre]
    exact l6
  have h8s10 : s10.locals 8 = some (.f64 wd) := by rw [h8Frame, h8s9]
  have hro10 : s10.ro = false := by rw [hroFrame, hROPre]; exact hro
  have hStateCopy := hState
  rcases hStateCopy with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCount⟩⟩, _⟩
  rcases hCount with ⟨hRing, hRemainingEq, _⟩
  rcases hRing with ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  let ring : RingInv NX PV n cur R :=
    ⟨hCycle, hNodup, hBound, hClose, hPmem, hPS, hSP⟩
  have hLen : 2 ≤ R.length := by rw [← hRemainingEq]; omega
  have hsplit := RingInv_data ring (by omega)
  have hCurMem : cur ∈ R := by rw [hsplit]; simp
  have hCurLt : cur < n := hBound cur hCurMem
  have h20' : s10.locals 20 = some (.int u32 (NX cur)) := by
    rw [h20Frame]
    exact h20s9
  obtain ⟨sf, hTail, hPost, hLayoutPost, hRank, hOutputPost⟩ :=
    l3Tail_force_rank_from_loopstate_exs s10 sb po no vo ro n remaining cur guard relax
      ob k wd ed ts R X Y NX PV F blk hState10 hblk10 hLayout hOutput10 hbase hnSigned
      hactive hGuardBound hForce hRelax hRelaxBound h0s10 h6s10 h8s10 hro10 h20'
      (hNXBound cur hCurLt) hGuardLt hGuardStepLt hLen hk hlen10 hob hObScratch
      hCounterScratch hsep hbase hPointN hPointV hNoBitmap hVoBitmap hNo
      hPointsBefore hNxtBefore hPrvBefore hcoordBound hwd hed hprevP hnextN
  rcases hOutputPost with ⟨hOutputPost, hOutputCapacity, hFrameTail⟩
  rcases hOutputCapacity with ⟨outBefore, outAfter, hOutS10, hOutSf, hOutLength⟩
  have hOutputCapacityStart : ∃ before after, st.mem ob = some before ∧
      sf.mem ob = some after ∧ after.length = before.length := by
    refine ⟨outBefore, outAfter, ?_, hOutSf, hOutLength⟩
    calc
      st.mem ob = s9.mem ob := congrArg (fun mem => mem ob) hmemPre.symm
      _ = s10.mem ob := congrArg (fun mem => mem ob) hmemFrame.symm
      _ = some outBefore := hOutS10
  have hBody : ExS Gen.prog st l3Body .normal sf :=
    l3Body_normal_suffix_from_prefix_exs st s9 s10 sf hStages hDecision hClip hTail
  have hRankLoop : l3LoopRank n relax (remaining - 1) 0 + 1 ≤
      l3LoopRank n relax remaining guard := by
    by_cases hnew : remaining - 1 ≤ 3
    · have hold : ¬ remaining ≤ 3 := by omega
      simp [l3LoopRank, hnew, hold]
      omega
    · have hold : ¬ remaining ≤ 3 := by omega
      simpa [l3LoopRank, hnew, hold] using hRank
  exact ⟨T, sf, hT, hChain, hBody, hPost, hLayoutPost, hRankLoop, hOutputPost,
    hOutputCapacityStart,
    fun b hbo hbc hbs => (hFrameTail b hbo hbc hbs).trans
      ((congrArg (fun mem => mem b) hmemFrame).trans
        (congrArg (fun mem => mem b) hmemPre))⟩

/-- The generated loop body leaves the work pointer and geometric tolerances
    in their caller locals. These are the stable environment facts needed by
    the next classifier step. -/
theorem l3Body_environment_frame (s sf : State) (o : Outcome)
    (hRun : ExS Gen.prog s l3Body o sf) :
    sf.locals 0 = s.locals 0 ∧ sf.locals 6 = s.locals 6 ∧
    sf.locals 8 = s.locals 8 ∧ sf.ro = s.ro := by
  have h0 : l3Body.writesLocal 0 = false := by decide
  have h6 : l3Body.writesLocal 6 = false := by decide
  have h8 : l3Body.writesLocal 8 = false := by decide
  exact ⟨ExS.frame hRun 0 h0, ExS.frame hRun 6 h6, ExS.frame hRun 8 h8,
    ExS.ro_frame hRun⟩

/-- Compose the measured Loop3 branch proofs with the generated decision
    classification. Besides ordinary clipping, clear/blocked convex search,
    skip, and relax retry, the non-convex double-false branch now includes the
    exhausted-relax forced clip and its post-unlink loop invariant. -/
theorem l3Body_measured_iteration_exs (st : State)
    (sb po no vo ro n remaining cur guard relax ob k : Nat) (ts : List Tri)
    (R : List Nat) (X Y NX PV : Nat → Nat) (F : Nat → Bool) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n remaining cur guard relax R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputState st ob k ts)
    (hBudget : L3OutputBudgetState st ob n remaining k ts)
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hactive : 3 < remaining)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296)
    (wd ed : Nat) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hep : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64)
    (hRelaxBound : relax < 2147483648)
    (l0 : st.locals 0 = some (.ptr sb 0))
    (l6 : st.locals 6 = some (.f64 ed))
    (l8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false)
    (hGuardLt : guard < 4294967296) (hGuardStepLt : guard + 1 < 4294967296)
    (hRemLt : remaining < 4294967296) (hGuardBound : guard ≤ remaining)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro) :
    (∃ sf, ExS Gen.prog st l3Body .cont sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX cur) 0 0 (unlink R) X Y
        (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) (PV cur) (NX cur) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤ l3LoopRank n relax remaining guard ∧
      L3OutputBudgetState sf ob n (remaining - 1) (k + 1)
        (ts ++ [(PV cur, cur, NX cur)])
      ∧ (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b)) ∨
    (∃ sf, ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining (NX cur) (guard + 1) relax
        (rotate R) X Y NX PV F ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      guard + 1 ≤ remaining ∧
      l3LoopRank n relax remaining (guard + 1) + 1 =
        l3LoopRank n relax remaining guard ∧
        L3OutputBudgetState sf ob n remaining k ts
      ∧ (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b)) ∨
    (∃ sf, ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n remaining (NX cur) 0 (relax + 1)
        (rotate R) X Y NX PV F ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      relax < 2 ∧
      l3LoopRank n (relax + 1) remaining 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧
        L3OutputBudgetState sf ob n remaining k ts
      ∧ (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b)) ∨
    (∃ sf, ExS Gen.prog st l3Body .normal sf ∧
      L3LoopState sf sb po no vo ro n (remaining - 1) (NX (NX cur)) 0 0
        (unlink (rotate R)) X Y
        (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
        (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
          (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
          (PV (NX cur)) (NX (NX cur)) F) ∧
      (∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n) ∧
      l3LoopRank n relax (remaining - 1) 0 + 1 ≤
        l3LoopRank n relax remaining guard ∧
        L3OutputBudgetState sf ob n (remaining - 1) (k + 1)
          (ts ++ [(PV (NX cur), NX cur, NX (NX cur))])
      ∧ (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b)) := by
  have hBodyBounds := l3OutputBudgetState_body_bounds st ob n remaining k ts
    hBudget hactive hIndexBudget
  rcases hBodyBounds with ⟨hk, hlen⟩
  have hClipBudget (sf : State) (outTs : List Tri)
      (hOut : L3OutputState sf ob (k + 1) outTs)
      (hCapacity : ∃ before after, st.mem ob = some before ∧
        sf.mem ob = some after ∧ after.length = before.length) :
      L3OutputBudgetState sf ob n (remaining - 1) (k + 1) outTs := by
    exact ⟨hOut, l3OutputBudget_clip_step k remaining n hBudget.2.1 (by omega),
      l3OutputCapacity_transport st sf ob n hBudget.2.2 hCapacity⟩
  have hScanBudget (sf : State)
      (hOut : L3OutputState sf ob k ts)
      (hCapacity : ∃ before after, st.mem ob = some before ∧
        sf.mem ob = some after ∧ after.length = before.length) :
      L3OutputBudgetState sf ob n remaining k ts := by
    exact ⟨hOut, l3OutputBudget_scan_step k remaining n hBudget.2.1,
      l3OutputCapacity_transport st sf ob n hBudget.2.2 hCapacity⟩
  rcases l3LoopState_neighbor_bounds st sb po no vo ro n remaining cur guard relax
      R X Y NX PV F hState hactive with ⟨hprevP, hnextN⟩
  have hCase := l3Loop3DecisionCase_of_state st sb po no vo ro n remaining cur guard
    relax R X Y NX PV F wd ed blk hState hactive
  rcases hCase with hDeg | ⟨hDeg, hConv, hConvCase⟩ | ⟨hDeg, hConv, hTail⟩
  · obtain ⟨sf, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ := l3Body_deg_clip_status_rank_exs
      st sb po no vo ro n remaining cur guard relax ob k ts R X Y NX PV F blk
      hState hblk hLayout hOutput hbase hnSigned hactive hcoordBound wd ed hwd hed
      hRelaxBound l0 l6 l8 hro hDeg hGuardBound hk hlen hob hObScratch
      hCounterScratch hsep hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore
      hNxtBefore hPrvBefore hprevP hnextN
    exact Or.inl ⟨sf, hRun, hPost, hLayoutPost, hRank,
      hClipBudget sf _ hOutputPost.1 hOutputPost.2.1,
        hOutputPost.2.2⟩
  · rcases hConvCase with hClear | ⟨hBlocked, hTail⟩
    · have hClearPoints : ∀ T, T < R.length → iter NX T (NX (NX cur)) = PV cur →
          ∀ t, t < T → predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
            (F64.mulBits ed (l3EpsSel relax))
            (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
            (iter NX t (NX (NX cur))) = false := by
        intro T hT hchain t ht
        have hany := hClear T hT hchain
        rw [List.any_eq_false] at hany
        have hnot := hany t (List.mem_range.mpr ht)
        cases hv : predGv (fun v => bt blk (ro + v / 2 ^ 3)) X Y wd
            (F64.mulBits ed (l3EpsSel relax))
            (X (PV cur)) (Y (PV cur)) (X cur) (Y cur) (X (NX cur)) (Y (NX cur))
            (iter NX t (NX (NX cur))) <;> simp_all
      obtain ⟨_T, sf, _hT, _hChain, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ :=
        l3Body_conv_clear_clip_status_rank_exs st sb po no vo ro n remaining cur guard relax ob k ts
          R X Y NX PV F blk hState hblk hLayout hOutput hbase hnSigned hactive hcoordBound
          hNXBound wd ed hwd hed hep hRelaxBound l0 l6 l8 hro hDeg hConv hClearPoints hGuardBound
          hk hlen hob hObScratch hCounterScratch hsep hPointN hPointV hNoBitmap hVoBitmap
          hNo hPointsBefore hNxtBefore hPrvBefore hprevP hnextN
      exact Or.inl ⟨sf, hRun, hPost, hLayoutPost, hRank,
        hClipBudget sf _ hOutputPost.1 hOutputPost.2.1,
        hOutputPost.2.2⟩
    · rcases hTail with hAdvance | hRetry | hForced
      · obtain ⟨T, sf, hT, hChain, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ :=
          l3Body_conv_blocked_advance_rank_exs st sb po no vo ro n remaining cur guard relax ob k ts
            R X Y NX PV F blk hState hblk hLayout hOutput hbase hnSigned hactive hcoordBound hNXBound
            wd ed hwd hep hRelaxBound l0 l6 l8 hDeg hConv hBlocked hGuardLt hRemLt
            hGuardBound hAdvance
        exact Or.inr (Or.inl ⟨sf, hRun, hPost, hLayoutPost, hAdvance, hRank,
          hScanBudget sf hOutputPost.1 hOutputPost.2.1,
          fun b _ _ _ => congrArg (fun mem => mem b) hOutputPost.2.2⟩)
      · rcases hRetry with ⟨hForce, hRelax⟩
        obtain ⟨T, sf, hT, hChain, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ :=
          l3Body_conv_blocked_relax_rank_exs st sb po no vo ro n remaining cur guard relax ob k ts
            R X Y NX PV F blk hState hblk hLayout hOutput hbase hnSigned hactive hcoordBound hNXBound
            wd ed hwd hep hRelaxBound l0 l6 l8 hDeg hConv hBlocked hGuardLt hGuardStepLt
            hRemLt hGuardBound hForce hRelax
        exact Or.inr (Or.inr (Or.inl ⟨sf, hRun, hPost, hLayoutPost, hRelax, hRank,
          hScanBudget sf hOutputPost.1 hOutputPost.2.1,
          fun b _ _ _ => congrArg (fun mem => mem b) hOutputPost.2.2⟩))
      · rcases hForced with ⟨hForce, hRelax⟩
        obtain ⟨T, sf, hT, hChain, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ :=
          l3Body_conv_blocked_force_clip_rank_exs st sb po no vo ro n remaining
            cur guard relax ob k ts R X Y NX PV F blk hState hblk hLayout hOutput
            hbase hnSigned hactive hcoordBound hNXBound wd ed hwd hed hep
            hRelaxBound l0 l6 l8 hro hDeg hConv hBlocked hGuardLt hGuardStepLt
            hGuardBound hForce hRelax hk hlen hob hObScratch hCounterScratch hsep
            hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore hNxtBefore
            hPrvBefore hprevP hnextN
        exact Or.inr (Or.inr (Or.inr ⟨sf, hRun, hPost, hLayoutPost, hRank,
          hClipBudget sf _ hOutputPost.1 hOutputPost.2.1,
        hOutputPost.2.2⟩))
  · rcases hTail with hAdvance | hRetry | hForced
    · obtain ⟨sf, hRun, hPost, hLayoutPost, hAdvancePost, hRank, hOutputPost⟩ := l3Body_skip_advance_rank_exs
        st sb po no vo ro n remaining cur guard relax ob k ts R X Y NX PV F blk
        hState hblk hLayout hOutput
        hbase hnSigned hactive hcoordBound hNXBound wd ed hRelaxBound l0 l6 l8 hro
        hDeg hConv hGuardLt hRemLt hGuardBound hAdvance
      exact Or.inr (Or.inl ⟨sf, hRun, hPost, hLayoutPost, hAdvancePost, hRank,
        hScanBudget sf hOutputPost.1 hOutputPost.2.1,
          fun b _ _ _ => congrArg (fun mem => mem b) hOutputPost.2.2⟩)
    · rcases hRetry with ⟨hForce, hRelax⟩
      obtain ⟨sf, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ := l3Body_skip_relax_rank_exs
        st sb po no vo ro n remaining cur guard relax ob k ts R X Y NX PV F blk
        hState hblk hLayout hOutput hbase hnSigned hactive hcoordBound hNXBound
        wd ed hRelaxBound l0 l6 l8 hDeg hConv
        hGuardLt hGuardStepLt hRemLt hGuardBound hForce hRelax
      exact Or.inr (Or.inr (Or.inl ⟨sf, hRun, hPost, hLayoutPost, hRelax, hRank,
        hScanBudget sf hOutputPost.1 hOutputPost.2.1,
          fun b _ _ _ => congrArg (fun mem => mem b) hOutputPost.2.2⟩))
    · rcases hForced with ⟨hForce, hRelax⟩
      obtain ⟨sf, hRun, hPost, hLayoutPost, hRank, hOutputPost⟩ := l3Body_skip_force_clip_rank_exs
        st sb po no vo ro n remaining cur guard relax ob k ts R X Y NX PV F blk
        hState hblk hLayout hOutput hbase hnSigned hactive hcoordBound hNXBound
        wd ed hwd hed hRelaxBound l0 l6 l8 hro hDeg hConv hGuardBound hForce hRelax
        hGuardLt hGuardStepLt hk hlen hob hObScratch hCounterScratch hsep hbase
        hPointN hPointV hNoBitmap hVoBitmap hNo hPointsBefore hNxtBefore hPrvBefore
        hcoordBound hprevP hnextN
      exact Or.inr (Or.inr (Or.inr ⟨sf, hRun, hPost, hLayoutPost, hRank,
        hClipBudget sf _ hOutputPost.1 hOutputPost.2.1,
        hOutputPost.2.2⟩))

/-- The complete inductive state for loop3 termination: ring semantics and
    runtime locals, work-object layout, output accounting/capacity, and the
    stable environment values consumed by the next measured body.

    -/
def L3Loop3OuterInvariant (sb po no vo ro n ob : Nat)
    (X Y NX PV : Nat → Nat) (rank : Nat) (s : State) : Prop :=
  ∃ remaining cur guard relax k ts R F wd ed blk,
    L3LoopState s sb po no vo ro n remaining cur guard relax R X Y NX PV F ∧
    s.mem sb = some blk ∧ L3WorkLayout blk sb po no vo ro n ∧
    L3OutputBudgetState s ob n remaining k ts ∧
    (∃ v, s.locals 14 = some v) ∧
    3 ≤ remaining ∧
    s.locals 0 = some (.ptr sb 0) ∧ s.locals 6 = some (.f64 ed) ∧
    s.locals 8 = some (.f64 wd) ∧ s.ro = false ∧
    guard ≤ remaining ∧ relax ≤ 2 ∧ wd < 2 ^ 64 ∧ ed < 2 ^ 64 ∧
    (∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64) ∧
    (∀ v, v < n → NX v < 4294967296) ∧
    l3LoopRank n relax remaining guard = rank ∧
    L3TriangleCornersValid n ts

/-- At loop exit the surviving ring has exactly three vertices, and the
    emitted prefix accounts for the other `n - 3` vertices. This is the
    output boundary needed by the caller's final-triangle emission. -/
theorem l3Loop3_outerInvariant_exit_output (sb po no vo ro n ob : Nat)
    (X Y : Nat → Nat) (s : State)
    (hExit : ∃ NX PV : Nat → Nat,
      L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV 0 s) :
    ∃ NX PV : Nat → Nat, ∃ k ts, L3OutputBudgetState s ob n 3 k ts ∧
      k + 3 = n ∧ k = ts.length ∧ L3TriangleCornersValid n ts := by
  rcases hExit with ⟨NX, PV, hOuter⟩
  rcases hOuter with ⟨remaining, cur, guard, relax, k, ts, R, F, wd, ed, blk,
    hState, _, _, hBudget, _, hRemainingMin, _, _, _, _, _, _, _, _, _, _, hRankAndTriangles⟩
  have hRankEq := hRankAndTriangles.1
  have hTriangles := hRankAndTriangles.2
  have hRemainingMax : remaining ≤ 3 := l3LoopRank_zero_exit n relax remaining guard hRankEq
  have hRemainingEq : remaining = 3 := by omega
  rcases hBudget with ⟨hOutput, hCount, hCapacity⟩
  subst remaining
  have hOutputCopy := hOutput
  rcases hOutputCopy with ⟨_, _, _, hLength⟩
  exact ⟨NX, PV, k, ts, ⟨hOutput, hCount, hCapacity⟩, hCount, hLength, hTriangles⟩

/-- Package the initialized loop3 state as the complete outer invariant.
    This is the boundary used after setup has built the ring, reflex bitmap,
    and empty output allocation. -/
theorem l3Loop3_outerInvariant_init (sb po no vo ro n ob : Nat)
    (X Y NX PV : Nat → Nat) (st : State) (R : List Nat)
    (F : Nat → Bool) (wd ed : Nat) (blk : Block)
    (hState : L3LoopState st sb po no vo ro n n 0 0 0 R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hBudget : L3OutputBudgetState st ob n n 0 [])
    (hStatusDefined : ∃ v, st.locals 14 = some v)
    (hn3 : 3 ≤ n)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h6 : st.locals 6 = some (.f64 ed))
    (h8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hEps : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296) :
    L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV
      (l3LoopRank n 0 n 0) st := by
  refine ⟨n, 0, 0, 0, 0, [], R, F, wd, ed, blk, hState, hblk, hLayout,
    hBudget, hStatusDefined, hn3, h0, h6, h8, hro, ?_, ?_, hwd, hed, hEps,
    hNXBound, rfl, by simp [L3TriangleCornersValid]⟩
  · omega
  · omega

/-- The generated `run2d` assignments between the nonzero-reflex check and
    Loop3. -/
def l3Run2dLoop3EntryInit : Stmt :=
  .seq (.set 14 (.cast u32 (.const (.int IntTy.i32 0))))
    (.seq (.set 15 (.var 1))
      (.seq (.set 16 (.cast u32 (.const (.int IntTy.i32 0))))
        (.seq (.set 17 (.cast u32 (.const (.int IntTy.i32 0))))
          (.set 18 (.const (.int IntTy.i32 0))))))

/-- Execute the actual caller assignments that initialize Loop3's runtime
    locals. Given the shared scratch, ring, bitmap, and empty-output facts at
    the end of Loop1, this produces the complete rank-initialized outer
    invariant consumed by the termination theorem. -/
theorem l3Run2d_loop3_entry_init_exs (st : State)
    (sb po no vo ro n ob : Nat) (R : List Nat)
    (X Y NX PV : Nat → Nat) (F : Nat → Bool) (wd ed : Nat) (blk : Block)
    (hFull : L3FullState blk po no vo ro n n 0 R X Y NX PV F)
    (hblk : st.mem sb = some blk)
    (hLayout : L3WorkLayout blk sb po no vo ro n)
    (hOutput : L3OutputBudgetState st ob n n 0 [])
    (hn3 : 3 ≤ n)
    (h0 : st.locals 0 = some (.ptr sb 0))
    (h1 : st.locals 1 = some (.int u32 n))
    (h6 : st.locals 6 = some (.f64 ed))
    (h8 : st.locals 8 = some (.f64 wd))
    (hro : st.ro = false) (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hEps : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64)
    (hNXBound : ∀ v, v < n → NX v < 4294967296) :
    ∃ s14 s15 s16 s17 s18,
      ExS Gen.prog st (.set 14 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s14 ∧
      ExS Gen.prog s14 (.set 15 (.var 1)) .normal s15 ∧
      ExS Gen.prog s15 (.set 16 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s16 ∧
      ExS Gen.prog s16 (.set 17 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s17 ∧
      ExS Gen.prog s17 (.set 18 (.const (.int IntTy.i32 0))) .normal s18 ∧
      L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV
        (l3LoopRank n 0 n 0) s18 ∧
      s18.locals 14 = some (.int u32 0) := by
  let s14 : State := { st with locals := st.locals.upd 14 (.int u32 0) }
  let s15 : State := { s14 with locals := s14.locals.upd 15 (.int u32 n) }
  let s16 : State := { s15 with locals := s15.locals.upd 16 (.int u32 0) }
  let s17 : State := { s16 with locals := s16.locals.upd 17 (.int u32 0) }
  let s18 : State := { s17 with locals := s17.locals.upd 18 (.int IntTy.i32 0) }
  have h14Eval : EvE Gen.prog st
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have h14 : ExS Gen.prog st
      (.set 14 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s14 := by
    exact ExS.set h14Eval
  have h1_14 : s14.locals 1 = some (.int u32 n) := by
    simpa [s14, Locals.upd] using h1
  have h15 : ExS Gen.prog s14 (.set 15 (.var 1)) .normal s15 := by
    apply ExS.set
    exact EvE.var h1_14
  have h16Eval : EvE Gen.prog s15
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have h16 : ExS Gen.prog s15
      (.set 16 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s16 :=
    ExS.set h16Eval
  have h17Eval : EvE Gen.prog s16
      (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) (cast_u32_i32_const 0 (by decide))
  have h17 : ExS Gen.prog s16
      (.set 17 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s17 :=
    ExS.set h17Eval
  have h18 : ExS Gen.prog s17 (.set 18 (.const (.int IntTy.i32 0)))
      .normal s18 := ExS.set (EvE.const _)
  have hState : L3LoopState s18 sb po no vo ro n n 0 0 0 R X Y NX PV F := by
    refine ⟨blk, ?_, hFull, ?_, ?_, ?_, ?_⟩
    · simpa [s18, s17, s16, s15, s14] using hblk
    · simp [s18, s17, s16, s15, s14, Locals.upd]
    · simp [s18, s17, s16, s15, s14, Locals.upd]
    · simp [s18, s17, s16, s15, s14, Locals.upd]
    · simp [s18, s17, s16, s15, s14, Locals.upd]
  have hOutput18 : L3OutputBudgetState s18 ob n n 0 [] := by
    rcases hOutput with ⟨hOut, hCount, hCap⟩
    rcases hOut with ⟨hLocal2, hCells, hCounter, hLen⟩
    refine ⟨⟨?_, ?_, ?_, hLen⟩, hCount, ?_⟩
    · simpa [s18, s17, s16, s15, s14, Locals.upd] using hLocal2
    · rcases hCells with ⟨out, hOutMem, hOutCells⟩
      exact ⟨out, by simpa [s18, s17, s16, s15, s14] using hOutMem, hOutCells⟩
    · simpa [s18, s17, s16, s15, s14] using hCounter
    · intro out hMem
      apply hCap out
      simpa [s18, s17, s16, s15, s14] using hMem
  have hInit := l3Loop3_outerInvariant_init sb po no vo ro n ob X Y NX PV
    s18 R F wd ed blk hState (by simpa [s18, s17, s16, s15, s14] using hblk)
    hLayout hOutput18
    ⟨.int u32 0, by simp [s18, s17, s16, s15, s14, Locals.upd]⟩
    hn3 (by simpa [s18, s17, s16, s15, s14, Locals.upd] using h0)
    (by simpa [s18, s17, s16, s15, s14, Locals.upd] using h6)
    (by simpa [s18, s17, s16, s15, s14, Locals.upd] using h8) hro hwd hed hEps hNXBound
  exact ⟨s14, s15, s16, s17, s18, h14, h15, h16, h17, h18, hInit,
    by simp [s18, s17, s16, s15, s14, Locals.upd]⟩

/-- Generated `run2d` branch after Loop1: a zero reflex count returns early;
    the nonzero case skips the return and enters Loop3 initialization. -/
def l3Run2dReflexCountGuard : Stmt :=
  .ite
    (.bin .eq (some u32) (.var 9) (.cast u32 (.const (.int IntTy.i32 0))))
    (.seq (.call none 48 [.var 1, .var 2, .const (.ptr 1004 0)])
      (.ret (some (.cast u32
        (.cond (.bin .le none (.call 41 [.var 7]) (.var 6))
          (.const (.int IntTy.i32 1)) (.const (.int IntTy.i32 0)))))))
    .skip

/-- Common generated setup before the reflex-count dispatch. It initializes
    both ring-link arrays and the reflex bitmap, and carries the caller's empty
    output budget through Loop0 and Loop1. Both dispatch cases consume this
    exact post-Loop1 state. -/
theorem l3Run2d_shared_loops_before_reflex_guard_exs (st : State)
    (sb po no vo ro n ob : Nat) (X Y : Nat → Nat) (F : Nat → Bool)
    (blk : Block) (wd ed : Nat)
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
    (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hro : st.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j))) :
    ∃ s9 s0 s1 blkF,
      ExS Gen.prog st (.set 9 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s9 ∧
      ExS Gen.prog s9
        (.seq (.set 10 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop0) .normal s0 ∧
      ExS Gen.prog s0
        (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop1) .normal s1 ∧
      s1.mem sb = some blkF ∧ L3WorkLayout blkF sb po no vo ro n ∧
      L3FullState blkF po no vo ro n n 0 (List.range n) X Y
        (nxtVal n) (prvVal n) F ∧
      s1.locals 9 = some (.int u32 (cntN F n)) ∧
      s1.locals 11 = some (.int u32 n) ∧
      L3OutputBudgetState s1 ob n n 0 [] ∧
      s1.locals 0 = some (.ptr sb 0) ∧
      s1.locals 1 = some (.int u32 n) ∧
      s1.locals 6 = some (.f64 ed) ∧ s1.locals 8 = some (.f64 wd) ∧
      s1.locals 7 = st.locals 7 ∧ s1.ro = false ∧
      (∀ b, b ≠ sb → s1.mem b = st.mem b) := by
  let B0 : Nat → Bool := fun i => (bt blk (ro + i / 8)).testBit (i &&& 7)
  have hBits : ReflexBits blk ro n B0 := by
    intro i hi
    rfl
  have hZero : EvE Gen.prog st (.cast u32 (.const (.int IntTy.i32 0)))
      (.int u32 0) := EvE.cast (EvE.const _) cast_u32_i32_zero
  let s9 : State := { st with locals := st.locals.upd 9 (.int u32 0) }
  have hSet9 : ExS Gen.prog st
      (.set 9 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s9 := by
    simpa [s9] using ExS.set hZero
  have s9l0 : s9.locals 0 = some (.ptr sb 0) := by
    simpa [s9, Locals.upd] using h0
  have s9l1 : s9.locals 1 = some (.int u32 n) := by
    simpa [s9, Locals.upd] using h1
  have s9l6 : s9.locals 6 = some (.f64 ed) := by
    simpa [s9, Locals.upd] using h6
  have s9l8 : s9.locals 8 = some (.f64 wd) := by
    simpa [s9, Locals.upd] using h8
  let s10 : State := { s9 with locals := s9.locals.upd 10 (.int u32 0) }
  have hZero9 : EvE Gen.prog s9 (.cast u32 (.const (.int IntTy.i32 0)))
      (.int u32 0) := EvE.cast (EvE.const _) cast_u32_i32_zero
  have hSet10 : ExS Gen.prog s9
      (.set 10 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s10 := by
    simpa [s10] using ExS.set hZero9
  have s10l0 : s10.locals 0 = some (.ptr sb 0) := by
    simpa [s10, s9, Locals.upd] using s9l0
  have s10l1 : s10.locals 1 = some (.int u32 n) := by
    simpa [s10, s9, Locals.upd] using s9l1
  have s10l6 : s10.locals 6 = some (.f64 ed) := by
    simpa [s10, s9, Locals.upd] using s9l6
  have s10l8 : s10.locals 8 = some (.f64 wd) := by
    simpa [s10, s9, Locals.upd] using s9l8
  have h9 : s10.locals 9 = some (.int u32 0) := by simp [s10, s9, Locals.upd]
  have h10 : s10.locals 10 = some (.int u32 0) := by simp [s10, Locals.upd]
  have hOutput0 : L3OutputBudgetState s10 ob n n 0 [] := by
    rcases hOutput with ⟨⟨hLocalOut, hCellsOut, hCounter, hLen⟩, hCount, hCap⟩
    refine ⟨⟨?_, hCellsOut, hCounter, hLen⟩, hCount, hCap⟩
    simpa [s10, s9, Locals.upd] using hLocalOut
  have hLoops := run2d_init_reflex_loops_shared_exs s10 sb po no vo ro n
    (List.range n) X Y F B0 blk wd ed hLayout hPoints hBits hblk hsb hNoHeader
    hn3 hnSigned hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap
    hPrevBitmap s10l0 s10l1 s10l6 s10l8 h9 h10 hro hXY hwd hed hF
  rcases hLoops with ⟨si0, si1, sf, blkF, hRun0, hSet11, hExec1, hmemF,
    hLayoutF, hFullF, hCountF, hIndexF, hFrameF⟩
  have h10Loop0 : ExS Gen.prog s9
      (.seq (.set 10 (.cast u32 (.const (.int IntTy.i32 0))))
        Gen.tobj_tess_run2d_loop0) .normal si0 := ExS.seq hSet10 hRun0
  have h11Loop1 : ExS Gen.prog si0
      (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
        Gen.tobj_tess_run2d_loop1) .normal sf := ExS.seq hSet11 hExec1
  have hExecLoops : ExS Gen.prog s10
      (.seq Gen.tobj_tess_run2d_loop0
        (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop1)) .normal sf :=
    ExS.seq hRun0 (ExS.seq hSet11 hExec1)
  have hLocal0 : sf.locals 0 = some (.ptr sb 0) := by
    exact (ExS.frame hExecLoops 0 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l0
  have hLocal1 : sf.locals 1 = some (.int u32 n) := by
    exact (ExS.frame hExecLoops 1 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l1
  have hLocal6 : sf.locals 6 = some (.f64 ed) := by
    exact (ExS.frame hExecLoops 6 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l6
  have hLocal8 : sf.locals 8 = some (.f64 wd) := by
    exact (ExS.frame hExecLoops 8 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l8
  have hroFinal : sf.ro = false := (ExS.ro_frame hExecLoops).trans hro
  have hLocal7 : sf.locals 7 = st.locals 7 := by
    exact (ExS.frame hExecLoops 7 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans rfl
  have hOutputFinal : L3OutputBudgetState sf ob n n 0 [] := by
    rcases hOutput0 with ⟨⟨hLocalOut, hCellsOut, hCounter, hLen⟩, hCount, hCap⟩
    have hMemOb : sf.mem ob = st.mem ob := hFrameF ob hObScratch
    have hMemCounter : sf.mem 1004 = st.mem 1004 := hFrameF 1004 hCounterScratch
    refine ⟨⟨?_, ?_, ?_, hLen⟩, hCount, ?_⟩
    · rw [ExS.frame hExecLoops 2 (by
        simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
          Stmt.writesLocal])]
      exact hLocalOut
    · rcases hCellsOut with ⟨out, hMem, hOutCells⟩
      exact ⟨out, hMemOb.trans hMem, hOutCells⟩
    · exact hMemCounter.trans hCounter
    · intro out hMem
      apply hCap out
      exact hMemOb.symm.trans hMem
  exact ⟨s9, si0, sf, blkF, hSet9, h10Loop0, h11Loop1, hmemF, hLayoutF,
    hFullF, hCountF, hIndexF, hOutputFinal, hLocal0, hLocal1, hLocal6,
    hLocal8, hLocal7, hroFinal, hFrameF⟩

/-- Execute the shared-block Loop0 and Loop1 setup, preserve the caller's empty
    output budget outside the scratch allocation, and run the generated
    assignments that establish Loop3's outer invariant. -/
theorem l3Run2d_shared_setup_entry_replay_exs (st : State)
    (sb po no vo ro n ob : Nat) (X Y : Nat → Nat) (F : Nat → Bool)
    (blk : Block) (wd ed : Nat)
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
    (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hReflexNonzero : 0 < cntN F n)
    (hro : st.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)))
    (hEps : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64) :
    ∃ s9 s0 s1 s14 s15 s16 s17 s18,
      ExS Gen.prog st (.set 9 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s9 ∧
      ExS Gen.prog s9
        (.seq (.set 10 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop0) .normal s0 ∧
      ExS Gen.prog s0
        (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop1) .normal s1 ∧
      ExS Gen.prog s1 l3Run2dReflexCountGuard .normal s1 ∧
      ExS Gen.prog s1 (.set 14 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s14 ∧
      ExS Gen.prog s14 (.set 15 (.var 1)) .normal s15 ∧
      ExS Gen.prog s15 (.set 16 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s16 ∧
      ExS Gen.prog s16 (.set 17 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s17 ∧
      ExS Gen.prog s17 (.set 18 (.const (.int IntTy.i32 0))) .normal s18 ∧
      L3Loop3OuterInvariant sb po no vo ro n ob X Y (nxtVal n) (prvVal n)
        (l3LoopRank n 0 n 0) s18 := by
  let B0 : Nat → Bool := fun i => (bt blk (ro + i / 8)).testBit (i &&& 7)
  have hBits : ReflexBits blk ro n B0 := by
    intro i hi
    rfl
  have hZero : EvE Gen.prog st (.cast u32 (.const (.int IntTy.i32 0))) (.int u32 0) :=
    EvE.cast (EvE.const _) cast_u32_i32_zero
  let s9 : State := { st with locals := st.locals.upd 9 (.int u32 0) }
  have hSet9 : ExS Gen.prog st
      (.set 9 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s9 := by
    simpa [s9] using ExS.set hZero
  have s9l0 : s9.locals 0 = some (.ptr sb 0) := by simpa [s9, Locals.upd] using h0
  have s9l1 : s9.locals 1 = some (.int u32 n) := by simpa [s9, Locals.upd] using h1
  have s9l6 : s9.locals 6 = some (.f64 ed) := by simpa [s9, Locals.upd] using h6
  have s9l8 : s9.locals 8 = some (.f64 wd) := by simpa [s9, Locals.upd] using h8
  let s10 : State := { s9 with locals := s9.locals.upd 10 (.int u32 0) }
  have hZero9 : EvE Gen.prog s9 (.cast u32 (.const (.int IntTy.i32 0)))
      (.int u32 0) := EvE.cast (EvE.const _) cast_u32_i32_zero
  have hSet10 : ExS Gen.prog s9
      (.set 10 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s10 := by
    simpa [s10] using ExS.set hZero9
  have s10l0 : s10.locals 0 = some (.ptr sb 0) := by simpa [s10, s9, Locals.upd] using s9l0
  have s10l1 : s10.locals 1 = some (.int u32 n) := by simpa [s10, s9, Locals.upd] using s9l1
  have s10l6 : s10.locals 6 = some (.f64 ed) := by simpa [s10, s9, Locals.upd] using s9l6
  have s10l8 : s10.locals 8 = some (.f64 wd) := by simpa [s10, s9, Locals.upd] using s9l8
  have h9 : s10.locals 9 = some (.int u32 0) := by simp [s10, s9, Locals.upd]
  have h10 : s10.locals 10 = some (.int u32 0) := by simp [s10, Locals.upd]
  have hOutput0 : L3OutputBudgetState s10 ob n n 0 [] := by
    rcases hOutput with ⟨⟨hLocalOut, hCellsOut, hCounter, hLen⟩, hCount, hCap⟩
    refine ⟨⟨?_, hCellsOut, hCounter, hLen⟩, hCount, hCap⟩
    simpa [s10, s9, Locals.upd] using hLocalOut
  have hLoops := run2d_init_reflex_loops_shared_exs s10 sb po no vo ro n
    (List.range n) X Y F B0 blk wd ed hLayout hPoints hBits hblk hsb hNoHeader
    hn3 hnSigned hPointNext hPointPrev hNextPrev hPointBitmap hNextBitmap
    hPrevBitmap s10l0 s10l1 s10l6 s10l8 h9 h10 hro hXY hwd hed hF
  rcases hLoops with ⟨s0, s0', s1, blkF, hRun0, hSet11, hExec1, hmemF, hLayoutF, hFullF,
    hCountF, hIndexF, hFrameF⟩
  have h10Loop0 : ExS Gen.prog s9
      (.seq (.set 10 (.cast u32 (.const (.int IntTy.i32 0))))
        Gen.tobj_tess_run2d_loop0) .normal s0 := ExS.seq hSet10 hRun0
  have h11Loop1 : ExS Gen.prog s0
      (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
        Gen.tobj_tess_run2d_loop1) .normal s1 := ExS.seq hSet11 hExec1
  have hExecLoops : ExS Gen.prog s10
      (.seq Gen.tobj_tess_run2d_loop0
        (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop1)) .normal s1 :=
    ExS.seq hRun0 (ExS.seq hSet11 hExec1)
  have hCountGuard : EvE Gen.prog s1
      (.bin .eq (some u32) (.var 9) (.cast u32 (.const (.int IntTy.i32 0))))
      (boolVal false) := by
    have hZeroEval : EvE Gen.prog s1 (.cast u32 (.const (.int IntTy.i32 0)))
        (.int u32 0) := EvE.cast (EvE.const _) cast_u32_i32_zero
    have hEval : EvE Gen.prog s1
        (.bin .eq (some u32) (.var 9)
          (.cast u32 (.const (.int IntTy.i32 0))))
        (boolVal (decide (cntN F n = 0))) :=
      EvE.bin (EvE.var hCountF) hZeroEval (eq_u32 (cntN F n) 0)
    have hDecide : decide (cntN F n = 0) = false := by
      apply decide_eq_false_iff_not.mpr
      omega
    rw [hDecide] at hEval
    exact hEval
  have hGuardExec : ExS Gen.prog s1 l3Run2dReflexCountGuard .normal s1 := by
    unfold l3Run2dReflexCountGuard
    exact ExS.ite hCountGuard (bc := false) (truthy_boolVal false) (ExS.skip)
  have hLocal0 : s1.locals 0 = some (.ptr sb 0) := by
    exact (ExS.frame hExecLoops 0 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l0
  have hLocal1 : s1.locals 1 = some (.int u32 n) := by
    exact (ExS.frame hExecLoops 1 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l1
  have hLocal6 : s1.locals 6 = some (.f64 ed) := by
    exact (ExS.frame hExecLoops 6 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l6
  have hLocal8 : s1.locals 8 = some (.f64 wd) := by
    exact (ExS.frame hExecLoops 8 (by
      simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
        Stmt.writesLocal])).trans s10l8
  have hro1 : s1.ro = false := (ExS.ro_frame hExecLoops).trans hro
  have hOutput1 : L3OutputBudgetState s1 ob n n 0 [] := by
    rcases hOutput0 with ⟨⟨hLocalOut, hCellsOut, hCounter, hLen⟩, hCount, hCap⟩
    have hMemOb : s1.mem ob = st.mem ob := hFrameF ob hObScratch
    have hMemCounter : s1.mem 1004 = st.mem 1004 := hFrameF 1004 hCounterScratch
    refine ⟨⟨?_, ?_, ?_, hLen⟩, hCount, ?_⟩
    · rw [ExS.frame hExecLoops 2 (by
        simp [Gen.tobj_tess_run2d_loop0, Gen.tobj_tess_run2d_loop1,
          Stmt.writesLocal])]
      exact hLocalOut
    · rcases hCellsOut with ⟨out, hMem, hOutCells⟩
      exact ⟨out, hMemOb.trans hMem, hOutCells⟩
    · exact hMemCounter.trans hCounter
    · intro out hMem
      apply hCap out
      exact hMemOb.symm.trans hMem
  have hEntry := l3Run2d_loop3_entry_init_exs s1 sb po no vo ro n ob
    (List.range n) X Y (nxtVal n) (prvVal n) F wd ed blkF hFullF hmemF
    hLayoutF hOutput1 hn3 hLocal0 hLocal1 hLocal6 hLocal8 hro1 hwd hed hEps
    (by intro v hv; change (v + 1) % n < 4294967296
        exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega))
  rcases hEntry with ⟨s14, s15, s16, s17, s18, h14, h15, h16, h17, h18, hOuter, _⟩
  exact ⟨s9, s0, s1, s14, s15, s16, s17, s18, hSet9, h10Loop0, h11Loop1,
    hGuardExec, h14, h15, h16, h17, h18, hOuter⟩

/-- Consume the shared post-Loop1 result and select the positive-reflex case,
    then initialize the Loop3 outer invariant. -/
theorem l3Run2d_shared_setup_entry_exs (st : State)
    (sb po no vo ro n ob : Nat) (X Y : Nat → Nat) (F : Nat → Bool)
    (blk : Block) (wd ed : Nat)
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
    (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hReflexNonzero : 0 < cntN F n)
    (hro : st.ro = false)
    (hXY : ∀ j, j < n → X j < 2 ^ 64 ∧ Y j < 2 ^ 64)
    (hwd : wd < 2 ^ 64) (hed : ed < 2 ^ 64)
    (hF : ∀ j, j < n →
      F j = reflexFlag wd ed (X (prvVal n j)) (Y (prvVal n j))
        (X j) (Y j) (X (nxtVal n j)) (Y (nxtVal n j)))
    (hEps : ∀ r, r ≤ 2 → F64.mulBits ed (l3EpsSel r) < 2 ^ 64) :
    ∃ s9 s0 s1 s14 s15 s16 s17 s18,
      ExS Gen.prog st (.set 9 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s9 ∧
      ExS Gen.prog s9
        (.seq (.set 10 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop0) .normal s0 ∧
      ExS Gen.prog s0
        (.seq (.set 11 (.cast u32 (.const (.int IntTy.i32 0))))
          Gen.tobj_tess_run2d_loop1) .normal s1 ∧
      ExS Gen.prog s1 l3Run2dReflexCountGuard .normal s1 ∧
      ExS Gen.prog s1 (.set 14 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s14 ∧
      ExS Gen.prog s14 (.set 15 (.var 1)) .normal s15 ∧
      ExS Gen.prog s15 (.set 16 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s16 ∧
      ExS Gen.prog s16 (.set 17 (.cast u32 (.const (.int IntTy.i32 0)))) .normal s17 ∧
      ExS Gen.prog s17 (.set 18 (.const (.int IntTy.i32 0))) .normal s18 ∧
      L3Loop3OuterInvariant sb po no vo ro n ob X Y (nxtVal n) (prvVal n)
        (l3LoopRank n 0 n 0) s18 ∧
      (∀ b, b ≠ sb → s18.mem b = st.mem b) ∧
      s18.locals 14 = some (.int u32 0) := by
  obtain ⟨s9, s0, s1, blkF, hSet9, h10Loop0, h11Loop1, hmemF, hLayoutF,
    hFullF, hCountF, _hIndexF, hOutput1, hLocal0, hLocal1, hLocal6,
    hLocal8, _hLocal7, hro1, hFrameF⟩ :=
    l3Run2d_shared_loops_before_reflex_guard_exs st sb po no vo ro n ob X Y F
      blk wd ed hLayout hPoints hblk hsb hNoHeader hn3 hnSigned hPointNext
      hPointPrev hNextPrev hPointBitmap hNextBitmap hPrevBitmap h0 h1 h6 h8
      hOutput hObScratch hCounterScratch hro hXY hwd hed hF
  have hCountGuard : EvE Gen.prog s1
      (.bin .eq (some u32) (.var 9) (.cast u32 (.const (.int IntTy.i32 0))))
      (boolVal false) := by
    have hZeroEval : EvE Gen.prog s1 (.cast u32 (.const (.int IntTy.i32 0)))
        (.int u32 0) := EvE.cast (EvE.const _) cast_u32_i32_zero
    have hEval : EvE Gen.prog s1
        (.bin .eq (some u32) (.var 9)
          (.cast u32 (.const (.int IntTy.i32 0))))
        (boolVal (decide (cntN F n = 0))) :=
      EvE.bin (EvE.var hCountF) hZeroEval (eq_u32 (cntN F n) 0)
    have hDecide : decide (cntN F n = 0) = false := by
      apply decide_eq_false_iff_not.mpr
      omega
    rw [hDecide] at hEval
    exact hEval
  have hGuardExec : ExS Gen.prog s1 l3Run2dReflexCountGuard .normal s1 := by
    unfold l3Run2dReflexCountGuard
    exact ExS.ite hCountGuard (bc := false) (truthy_boolVal false) ExS.skip
  have hEntry := l3Run2d_loop3_entry_init_exs s1 sb po no vo ro n ob
    (List.range n) X Y (nxtVal n) (prvVal n) F wd ed blkF hFullF hmemF
    hLayoutF hOutput1 hn3 hLocal0 hLocal1 hLocal6 hLocal8 hro1 hwd hed hEps
    (by intro v hv; change (v + 1) % n < 4294967296
        exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega))
  rcases hEntry with ⟨s14, s15, s16, s17, s18, h14, h15, h16, h17, h18,
    hOuter, h14v⟩
  have hMem18 : s18.mem = s1.mem := by
    rw [ExS.mem_pure h18 (by decide), ExS.mem_pure h17 (by decide),
      ExS.mem_pure h16 (by decide), ExS.mem_pure h15 (by decide),
      ExS.mem_pure h14 (by decide)]
  exact ⟨s9, s0, s1, s14, s15, s16, s17, s18, hSet9, h10Loop0,
    h11Loop1, hGuardExec, h14, h15, h16, h17, h18, hOuter,
    fun b hb => (congrArg (fun mem => mem b) hMem18).trans (hFrameF b hb), h14v⟩

/-- Close the generated loop3 execution from the complete measured outer
    invariant. Each classifier arm supplies its next layout and output budget;
    the branch rank inequality gives the strict decrease consumed by the
    generic Loop3 termination rule. -/
theorem l3Loop3_terminate_from_outer_invariant_frame
    (sb po no vo ro n ob : Nat) (X Y NX PV : Nat → Nat)
    (st : State) (hInit : L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV
      (l3LoopRank n 0 n 0) st)
    (hStatus0 : (∃ m, m < 4294967296 ∧ st.locals 14 = some (.int u32 m)))
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hcoordBound : ∀ v, v < n → X v < 2 ^ 64 ∧ Y v < 2 ^ 64)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hob : ob ≠ 1004) (hObScratch : ob ≠ sb) (hCounterScratch : 1004 ≠ sb)
    (hsep : no + 4 * n ≤ vo)
    (hPointN : po + 16 * n ≤ no) (hPointV : po + 16 * n ≤ vo)
    (hNoBitmap : no + 4 * n ≤ ro) (hVoBitmap : vo + 4 * n ≤ ro)
    (hNo : 32 ≤ no)
    (hPointsBefore : po + 16 * n ≤ ro) (hNxtBefore : no + 4 * n ≤ ro)
    (hPrvBefore : vo + 4 * n ≤ ro) :
    ∃ sf, ExS Gen.prog st Gen.tobj_tess_run2d_loop3 .normal sf ∧
      (∃ NX' PV', L3Loop3OuterInvariant sb po no vo ro n ob X Y NX' PV' 0 sf) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) ∧
      (∃ m, m < 4294967296 ∧ sf.locals 14 = some (.int u32 m)) := by
  let P := fun rank (s : State) => (∃ nextSucc nextPred,
    L3Loop3OuterInvariant sb po no vo ro n ob X Y nextSucc nextPred rank s) ∧
    (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → s.mem b = st.mem b) ∧
    (∃ m, m < 4294967296 ∧ s.locals 14 = some (.int u32 m))
  have hInitP : P (l3LoopRank n 0 n 0) st := ⟨⟨NX, PV, hInit⟩, fun _ _ _ _ => rfl, hStatus0⟩
  have hstep : ∀ rank s, P (rank + 1) s →
      ∃ rank' sf o, EvE Gen.prog s l3Guard (boolVal true) ∧
        ExS Gen.prog s l3Body o sf ∧ (o = .normal ∨ o = .cont) ∧
        P rank' sf ∧ rank' < rank + 1 := by
    intro rank s hInv
    rcases hInv with ⟨⟨NX, PV, hOuter⟩, hFrameInv, hStatusInv⟩
    rcases hOuter with ⟨remaining, cur, guard, relax, k, ts, R, F, wd, ed, blk,
      hState, hblk, hLayout, hBudget, hStatusDefined, hRemainingMin, h0, h6, h8, hro,
      hGuardBound, hRelaxSmall, hwd, hed, hEpsAll, hNXMapBound, hRankAndTriangles⟩
    have hRankEq := hRankAndTriangles.1
    have hTriangles := hRankAndTriangles.2
    have hCount : k + remaining = n := hBudget.2.1
    have hRemainingLt : remaining < 2147483648 := by omega
    have hGuardLt : guard < 4294967296 := by omega
    have hGuardStepLt : guard + 1 < 4294967296 := by omega
    have hRemLt : remaining < 4294967296 := by omega
    have hRelaxBound : relax < 2147483648 := by omega
    have hEps : F64.mulBits ed (l3EpsSel relax) < 2 ^ 64 := hEpsAll relax hRelaxSmall
    have hRankPositive : 0 < l3LoopRank n relax remaining guard := by
      rw [hRankEq]
      omega
    have hactive : 3 < remaining := by
      by_cases hsmall : remaining ≤ 3
      · have hZero : l3LoopRank n relax remaining guard = 0 := by
          simp [l3LoopRank, hsmall]
        rw [hRankEq] at hZero
        omega
      · omega
    have hCurrentBounds : cur < n ∧ NX cur < n ∧ NX (NX cur) < n := by
      rcases hState with ⟨_, _, hFull, _, _, _, _⟩
      rcases hFull with ⟨⟨_, ⟨_, hCountState⟩⟩, _⟩
      rcases hCountState with ⟨hRing, hRemainingEq, _⟩
      rcases hRing with ⟨hCycle, hNodup, hRingBound, hClose, hPmem, hPS, hSP⟩
      let ring : RingInv NX PV n cur R :=
        ⟨hCycle, hNodup, hRingBound, hClose, hPmem, hPS, hSP⟩
      have hRingLen : 2 ≤ R.length := by
        have hLen : 3 < R.length := by rw [← hRemainingEq]; exact hactive
        omega
      have hData := RingInv_data ring (by omega)
      have hCurMem : cur ∈ R := by rw [hData]; simp
      have hNextMem := RingInv.succ_mem ring hRingLen cur hCurMem
      have hNextNextMem := RingInv.succ_mem ring hRingLen (NX cur) hNextMem
      exact ⟨hRingBound cur hCurMem, hRingBound (NX cur) hNextMem,
        hRingBound (NX (NX cur)) hNextNextMem⟩
    have hStateFor15 := hState
    rcases hStateFor15 with ⟨_, _, _, h15, _, _, _⟩
    have hGuardTrue := l3LoopRank_guard_true_exs s n relax remaining guard
      hRankPositive h15
    have hBuildNext
        (sf : State) (o : Outcome) (remaining' cur' guard' relax' k' : Nat)
        (ts' : List Tri) (R' : List Nat)
        (nextSucc nextPred : Nat → Nat) (F' : Nat → Bool)
        (hRun : ExS Gen.prog s l3Body o sf)
        (hPost : L3LoopState sf sb po no vo ro n remaining' cur' guard' relax' R' X Y nextSucc nextPred F')
        (hLayoutPost : ∃ b, sf.mem sb = some b ∧ L3WorkLayout b sb po no vo ro n)
        (hBudgetPost : L3OutputBudgetState sf ob n remaining' k' ts')
        (hFramePost : (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s.mem b))
        (hTrianglesPost : L3TriangleCornersValid n ts')
        (hRemainingMin' : 3 ≤ remaining')
        (hNXMapBound' : ∀ v, v < n → nextSucc v < 4294967296)
        (hGuardBound' : guard' ≤ remaining') (hRelaxBound' : relax' ≤ 2)
        (hDecrease : l3LoopRank n relax' remaining' guard' + 1 ≤
          l3LoopRank n relax remaining guard) :
        ∃ rank', P rank' sf ∧ rank' < rank + 1 := by
      let rank' := l3LoopRank n relax' remaining' guard'
      have hEnv := l3Body_environment_frame s sf o hRun
      rcases hEnv with ⟨h0Env, h6Env, h8Env, hroEnv⟩
      have hStatusDefinedPost := hRun.local_defined 14 hStatusDefined
      rcases hPost with ⟨blkPost, hmemPost, hFullPost, h15Post, h16Post, h17Post, h18Post⟩
      rcases hLayoutPost with ⟨blkLayout, hmemLayout, hLayoutPost⟩
      have hBlockEq : blkPost = blkLayout := Option.some.inj (hmemPost.symm.trans hmemLayout)
      subst blkLayout
      have hRankPost : l3LoopRank n relax' remaining' guard' = rank' := rfl
      have hStrict : rank' < rank + 1 := by
        dsimp [rank']
        rw [← hRankEq]
        omega
      refine ⟨rank', ⟨⟨nextSucc, nextPred,
        ⟨remaining', cur', guard', relax', k', ts', R', F', wd, ed, blkPost,
          ?_⟩⟩, fun b hbo hbc hbs => (hFramePost b hbo hbc hbs).trans
            (hFrameInv b hbo hbc hbs),
          ExS.writesU32Only_shape_lt hRun (by decide) hStatusInv⟩, hStrict⟩
      exact ⟨⟨blkPost, hmemPost, hFullPost, h15Post, h16Post, h17Post, h18Post⟩,
        hmemPost, hLayoutPost, hBudgetPost, hStatusDefinedPost, hRemainingMin',
        h0Env.trans h0, h6Env.trans h6, h8Env.trans h8, hroEnv.trans hro,
        hGuardBound', hRelaxBound', hwd, hed, hEpsAll, hNXMapBound',
        hRankPost, hTrianglesPost⟩
    have hMeasured := l3Body_measured_iteration_exs s sb po no vo ro n remaining cur
      guard relax ob k ts R X Y NX PV F blk hState hblk hLayout hBudget.1 hBudget
      hbase hnSigned hactive hcoordBound hNXMapBound wd ed hwd hed hEps hRelaxBound
      h0 h6 h8 hro hGuardLt hGuardStepLt hRemLt hGuardBound hIndexBudget
      hob hObScratch hCounterScratch hsep hPointN hPointV hNoBitmap hVoBitmap
      hNo hPointsBefore hNxtBefore hPrvBefore
    rcases hMeasured with hClip | hScan | hRetry | hForced
    · rcases hClip with ⟨sf, hRun, hPost, hLayoutPost, hDecrease, hBudgetPost⟩
      have hMapBound : ∀ v, v < n → (if v = PV cur then NX cur else NX v) < 4294967296 := by
        intro v hv
        split
        · exact hNXMapBound cur hCurrentBounds.1
        · exact hNXMapBound v hv
      have hCandidateEars := l3LoopState_candidate_ears_in_bounds s sb po no vo ro n
        remaining cur guard relax R X Y NX PV F hState hactive
      have hTrianglesPost : L3TriangleCornersValid n
          (ts ++ [(PV cur, cur, NX cur)]) := by
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact hTriangles t ht
        · exact hCandidateEars.1
      have hNext := hBuildNext sf .cont (remaining - 1) (NX cur) 0 0 (k + 1)
        (ts ++ [(PV cur, cur, NX cur)]) (unlink R)
        (fun i => if i = PV cur then NX cur else NX i)
        (fun i => if i = NX cur then PV cur else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV cur then NX cur else NX i)
          (fun i => if i = NX cur then PV cur else PV i) (PV cur) (NX cur) F)
        hRun hPost hLayoutPost hBudgetPost.1 hBudgetPost.2 hTrianglesPost (by omega) hMapBound (by omega) (by omega)
        (l3LoopRank_clip_drop n relax remaining guard (by omega) hRelaxSmall
          hGuardBound hactive)
      rcases hNext with ⟨rank', hNextInv, hStrict⟩
      exact ⟨rank', sf, .cont, hGuardTrue, hRun, Or.inr rfl, hNextInv, hStrict⟩
    · rcases hScan with ⟨sf, hRun, hPost, hLayoutPost, hAdvance, hRankEqPost, hBudgetPost⟩
      have hNext := hBuildNext sf .normal remaining (NX cur) (guard + 1) relax k ts
        (rotate R) NX PV F hRun hPost hLayoutPost hBudgetPost.1 hBudgetPost.2 hTriangles hRemainingMin
        hNXMapBound hAdvance hRelaxSmall
        (by omega)
      rcases hNext with ⟨rank', hNextInv, hStrict⟩
      exact ⟨rank', sf, .normal, hGuardTrue, hRun, Or.inl rfl, hNextInv, hStrict⟩
    · rcases hRetry with ⟨sf, hRun, hPost, hLayoutPost, hRetryBound, hDecrease, hBudgetPost⟩
      have hNext := hBuildNext sf .normal remaining (NX cur) 0 (relax + 1) k ts
        (rotate R) NX PV F hRun hPost hLayoutPost hBudgetPost.1 hBudgetPost.2 hTriangles hRemainingMin
        hNXMapBound (by omega)
        (by omega)
        hDecrease
      rcases hNext with ⟨rank', hNextInv, hStrict⟩
      exact ⟨rank', sf, .normal, hGuardTrue, hRun, Or.inl rfl, hNextInv, hStrict⟩
    · rcases hForced with ⟨sf, hRun, hPost, hLayoutPost, hDecrease, hBudgetPost⟩
      have hMapBound : ∀ v, v < n → (if v = PV (NX cur) then NX (NX cur) else NX v) < 4294967296 := by
        intro v hv
        split
        · exact hNXMapBound (NX cur) hCurrentBounds.2.1
        · exact hNXMapBound v hv
      have hCandidateEars := l3LoopState_candidate_ears_in_bounds s sb po no vo ro n
        remaining cur guard relax R X Y NX PV F hState hactive
      have hTrianglesPost : L3TriangleCornersValid n
          (ts ++ [(PV (NX cur), NX cur, NX (NX cur))]) := by
        intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with ht | rfl
        · exact hTriangles t ht
        · exact hCandidateEars.2
      have hNext := hBuildNext sf .normal (remaining - 1) (NX (NX cur)) 0 0 (k + 1)
        (ts ++ [(PV (NX cur), NX cur, NX (NX cur))]) (unlink (rotate R))
        (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
        (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
        (l3ReflexPairFlags wd ed X Y
          (fun i => if i = PV (NX cur) then NX (NX cur) else NX i)
          (fun i => if i = NX (NX cur) then PV (NX cur) else PV i)
          (PV (NX cur)) (NX (NX cur)) F)
        hRun hPost hLayoutPost hBudgetPost.1 hBudgetPost.2 hTrianglesPost (by omega) hMapBound (by omega) (by omega)
        (l3LoopRank_clip_drop n relax remaining guard (by omega) hRelaxSmall
          hGuardBound hactive)
      rcases hNext with ⟨rank', hNextInv, hStrict⟩
      exact ⟨rank', sf, .normal, hGuardTrue, hRun, Or.inl rfl, hNextInv, hStrict⟩
  have hexit : ∀ s, P 0 s → ∃ remaining relax guard,
      s.locals 15 = some (.int u32 remaining) ∧
      l3LoopRank n relax remaining guard = 0 := by
    intro s hInv
    rcases hInv with ⟨⟨_, _, hOuter⟩, _, _⟩
    rcases hOuter with ⟨remaining, cur, guard, relax, k, ts, R, F, wd, ed, blk,
      hState, _, _, _, _, hRemainingMin, _, _, _, _, _, _, _, _, _, _, hRankAndTriangles⟩
    rcases hState with ⟨_, _, _, h15, _, _, _⟩
    exact ⟨remaining, relax, guard, h15, hRankAndTriangles.1⟩
  have hTerm := l3Loop3_terminate_of_strictly_decreasing_body n hInitP hstep hexit
  rcases hTerm with ⟨sf, hRun, hInvExit⟩
  exact ⟨sf, hRun, hInvExit.1, hInvExit.2.1, hInvExit.2.2⟩

/-- Compose the loop's rank-zero invariant with the generated caller tail. The
    final call emits the three surviving vertices and fills the last slot of
    the `n - 2` triangle output. The caller supplies the already-established
    status local, which the tail preserves and returns. -/
theorem l3Loop3_exit_run2d_tail_exs
    (sb po no vo ro n ob : Nat) (X Y : Nat → Nat) (st : State)
    (hExit : ∃ NX PV : Nat → Nat,
      L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV 0 st)
    (hStatusU32 : (∃ m, m < 4294967296 ∧ st.locals 14 = some (.int u32 m)))
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) :
    ∃ sf status k ts cur, ∃ NX : Nat → Nat,
      ExS Gen.prog st l3Run2dFinalEmitRet
        (.ret (some status)) sf ∧
      L3OutputState sf ob (k + 1) (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      k + 1 = n - 2 ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ x, x ≠ ob → x ≠ 1004 → sf.mem x = st.mem x) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  rcases hExit with ⟨NX, PV, hOuter⟩
  rcases hOuter with ⟨remaining, cur, guard, relax, k, ts, R, F, wd, ed, blk,
    hState, hblk, hLayout, hBudget, hStatusDefined, hRemainingMin, h0, _h6, _h8, hro,
    _hGuardBound, _hRelaxSmall, _hwd, _hed, _hEpsAll, hNXBound, hRankAndTriangles⟩
  have hRankEq := hRankAndTriangles.1
  have hTriangles := hRankAndTriangles.2
  have hRemainingMax : remaining ≤ 3 :=
    l3LoopRank_zero_exit n relax remaining guard hRankEq
  have hRemainingEq : remaining = 3 := by omega
  rcases hStatusDefined with ⟨status, hStatus⟩
  rcases hBudget with ⟨hOutput, hCountBudget, hCapacity⟩
  subst remaining
  have hBudget3 : L3OutputBudgetState st ob n 3 k ts :=
    ⟨hOutput, hCountBudget, hCapacity⟩
  obtain ⟨sf, hTail, hOutputFinal, _hStatusFrame, _hroFinal, hTailReturn, hFrameEmit⟩ :=
    l3Run2dFinalEmit_exs st sb po no vo ro n ob X Y NX PV R cur guard relax k ts
      F blk wd ed status hState hblk hLayout hBudget3 h0 hStatus hro hNXBound
      hbase hnSigned hIndexBudget hObCounter hObScratch hCounterScratch
  have hFinalCount : k + 1 = n - 2 := by omega
  rcases hState with ⟨_, _, hFull, _, _, _, _⟩
  rcases hFull with ⟨⟨_, ⟨_, hCountState⟩⟩, _⟩
  rcases hCountState with ⟨hRing, hRemainingState, _⟩
  have hRingLen : 2 ≤ R.length := by rw [← hRemainingState]; omega
  have hRingData := RingInv_data hRing (by omega)
  have hCurMem : cur ∈ R := by rw [hRingData]; simp
  have hNextMem : NX cur ∈ R := RingInv.succ_mem hRing hRingLen cur hCurMem
  have hNextNextMem : NX (NX cur) ∈ R :=
    RingInv.succ_mem hRing hRingLen (NX cur) hNextMem
  rcases hRing with ⟨_, _, hBound, _, _, _, _⟩
  have hFinalCorners :
      cur < n ∧ NX cur < n ∧ NX (NX cur) < n :=
    ⟨hBound _ hCurMem, hBound _ hNextMem, hBound _ hNextNextMem⟩
  have hAllTriangles : L3TriangleCornersValid n
      (ts ++ [(cur, NX cur, NX (NX cur))]) := by
    intro t ht
    simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hTriangles t ht
    · exact hFinalCorners
  have hTess : TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) := by
    unfold TessValid
    rcases hOutputFinal with ⟨_, _, _, hkLen⟩
    exact ⟨by rw [← hkLen]; exact hFinalCount, hAllTriangles⟩
  exact ⟨sf, status, k, ts, cur, NX, hTailReturn, hOutputFinal, hFinalCount, hTess, hFrameEmit,
    by
      rcases hStatusU32 with ⟨m, hlt, hm⟩
      exact ⟨m, hlt, Option.some.inj (hStatus.symm.trans hm)⟩⟩

/-- Compose strict Loop3 termination with the actual generated caller tail.
    The complete execution emits exactly `n - 2` triangles and returns the
    status value retained in local 14. -/
theorem l3Loop3_terminate_and_run2d_tail_exs
    (sb po no vo ro n ob : Nat) (X Y : Nat → Nat) (st : State)
    (hLoop : ∃ sl, ExS Gen.prog st Gen.tobj_tess_run2d_loop3 .normal sl ∧
      (∃ NX PV : Nat → Nat,
        L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV 0 sl) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sl.mem b = st.mem b) ∧
      (∃ m, m < 4294967296 ∧ sl.locals 14 = some (.int u32 m)))
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) :
    ∃ sf status k ts cur, ∃ NX : Nat → Nat,
      ExS Gen.prog st
        (.seq Gen.tobj_tess_run2d_loop3 l3Run2dFinalEmitRet)
        (.ret (some status)) sf ∧
      L3OutputState sf ob (k + 1) (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      k + 1 = n - 2 ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  rcases hLoop with ⟨sl, hLoopRun, hLoopExit, hLoopFrame, hLoopStatus⟩
  obtain ⟨sf, status, k, ts, cur, NX, hTail, hOutput, hCount⟩ :=
    l3Loop3_exit_run2d_tail_exs sb po no vo ro n ob X Y sl hLoopExit hLoopStatus
      hbase hnSigned hIndexBudget hObCounter hObScratch hCounterScratch
  exact ⟨sf, status, k, ts, cur, NX, ExS.seq hLoopRun hTail,
    hOutput, hCount.1, hCount.2.1,
    fun b hbo hbc hbs => (hCount.2.2.1 b hbo hbc).trans (hLoopFrame b hbo hbc hbs),
    hCount.2.2.2⟩

/-- The `run2d` status local keeps its `u32` shape: every write to local 14 in
    the generated `run2d` body is a `(.cast u32 _)` assignment (kernel-checked
    by `decide`), so a `u32`-shaped entry value stays `u32`-shaped on return.
    This is the bridge from the outer invariant's definedness field to the
    concrete `.int u32` shape the `core_d` epilogue consumes. -/
theorem l3Run2d_local14_shape (st sf : State) (v : Val)
    (hExec : ExS Gen.prog st Gen.tobj_tess_run2d.body (.ret (some v)) sf)
    (hEntry : ∃ m, st.locals 14 = some (.int u32 m)) :
    ∃ m, sf.locals 14 = some (.int u32 m) := by
  have hw : Gen.tobj_tess_run2d.body.writesU32Only 14 = true := by decide
  exact ExS.writesU32Only_shape hExec hw hEntry

/-- Byte-level caller result: after Loop3 and the generated final-triangle
    tail, every slot in the `n - 2` output prefix contains the corresponding
    triangle indices in little-endian `u32` cells. This exposes the memory
    refinement directly instead of requiring callers to unpack
    `L3OutputState`. -/
theorem l3Loop3_terminate_and_run2d_tail_out_cells
    (sb po no vo ro n ob : Nat) (X Y : Nat → Nat) (st : State)
    (hLoop : ∃ sl, ExS Gen.prog st Gen.tobj_tess_run2d_loop3 .normal sl ∧
      (∃ NX PV : Nat → Nat,
        L3Loop3OuterInvariant sb po no vo ro n ob X Y NX PV 0 sl) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sl.mem b = st.mem b) ∧
      (∃ m, m < 4294967296 ∧ sl.locals 14 = some (.int u32 m)))
    (hbase : sb < 4294967295) (hnSigned : n < 2147483648)
    (hIndexBudget : 3 * (n - 2) < 4294967296)
    (hObCounter : ob ≠ 1004) (hObScratch : ob ≠ sb)
    (hCounterScratch : 1004 ≠ sb) :
    ∃ (sf : State) (status : Val) (k : Nat) (ts : List Tri)
      (cur : Nat) (out : Block) (NX : Nat → Nat),
      ExS Gen.prog st
        (.seq Gen.tobj_tess_run2d_loop3 l3Run2dFinalEmitRet)
        (.ret (some status)) sf ∧
      sf.locals 2 = some (.ptr ob 0) ∧
      sf.mem ob = some out ∧
      (∀ i, i < n - 2 →
        (out.drop (12 * i)).take 4 = encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).1 ∧
        (out.drop (12 * i + 4)).take 4 = encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.1 ∧
        (out.drop (12 * i + 8)).take 4 = encodeLE 4 ((ts ++ [(cur, NX cur, NX (NX cur))]).getD i (0, 0, 0)).2.2) ∧
      sf.mem 1004 = some (encodeLE 4 (n - 2)) ∧
      TessValid n (ts ++ [(cur, NX cur, NX (NX cur))]) ∧
      (∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = st.mem b) ∧
      (∃ m, m < 4294967296 ∧ status = .int u32 m) := by
  obtain ⟨sf, status, k, ts, cur, NX, hRun, hOutput, hCount, hTessF⟩ :=
    l3Loop3_terminate_and_run2d_tail_exs sb po no vo ro n ob X Y st hLoop
      hbase hnSigned hIndexBudget hObCounter hObScratch hCounterScratch
  rcases hOutput with ⟨hOutLocal, ⟨out, hOutMem, hOutCells⟩, hCounter, hKLen⟩
  have hkts : k = ts.length := by
    simpa using hKLen
  have hLen : (ts ++ [(cur, NX cur, NX (NX cur))]).length = n - 2 := by
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨sf, status, k, ts, cur, out, NX, hRun, hOutLocal, hOutMem, ?_, ?_,
    hTessF.1, hTessF.2.1, hTessF.2.2⟩
  · intro i hi
    simpa [Nat.zero_add] using hOutCells i (by rw [hLen]; exact hi)
  · rw [hCounter, hCount]


/-- **`l3Body` preserves the result block.**  Every memory write in the loop body
    happens inside the two clip blocks, which only touch `ob`, `1004` and the
    scratch allocation `sb` (their `nxt`/`prv` arrays are `sb + off`, per
    `L3WorkLayout`).  So any block distinct from all three survives a full
    iteration — which is exactly the frame the ring path needs for `rb`. -/
theorem l3Body_frame (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 sf : State)
    (o : Outcome) (sb : Nat)
    (h0 : ExS Gen.prog s0 l3S0 .normal s1) (h1 : ExS Gen.prog s1 l3S1 .normal s2)
    (h2 : ExS Gen.prog s2 l3S2 .normal s3) (h3 : ExS Gen.prog s3 l3S3 .normal s4)
    (h4 : ExS Gen.prog s4 l3S4 .normal s5) (h5 : ExS Gen.prog s5 l3S5 .normal s6)
    (h6 : ExS Gen.prog s6 l3S6 .normal s7) (h7 : ExS Gen.prog s7 l3S7 .normal s8)
    (h8 : ExS Gen.prog s8 l3S8 .normal s9)
    (hDecision : ExS Gen.prog s9 l3Decision .normal s10)
    (hClip : ExS Gen.prog s10 l3ClipIte .normal s11)
    (hTail : ExS Gen.prog s11 l3Tail o sf)
    (hClipM : ∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → s11.mem b = s10.mem b)
    (hTailM : ∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s11.mem b) :
    ∀ b, b ≠ ob → b ≠ 1004 → b ≠ sb → sf.mem b = s0.mem b := by
  intro b hbo hbc hbs
  have e0 := ExS.mem_pure h0 (st := l3S0) (by decide)
  have e1 := ExS.mem_pure h1 (st := l3S1) (by decide)
  have e2 := ExS.mem_pure h2 (st := l3S2) (by decide)
  have e3 := ExS.mem_pure h3 (st := l3S3) (by decide)
  have e4 := ExS.mem_pure h4 (st := l3S4) (by decide)
  have e5 := ExS.mem_pure h5 (st := l3S5) (by decide)
  have e6 := ExS.mem_pure h6 (st := l3S6) (by decide)
  have e7 := ExS.mem_pure h7 (st := l3S7) (by decide)
  have e8 := ExS.mem_pure h8 (st := l3S8) (by decide)
  have eD := ExS.mem_pure hDecision (st := l3Decision) (by decide)
  rw [hTailM b hbo hbc hbs, hClipM b hbo hbc hbs, eD, e8, e7, e6, e5, e4, e3, e2, e1, e0]

end Obj.C.Proofs
