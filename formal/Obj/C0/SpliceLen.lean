import Obj.C0.EarMemStep
namespace Obj.C0
theorem splice3_length (blk : Block) (o1 o2 o3 : Nat) (b1 b2 b3 : Block)
    (h1 : o1 + b1.length ≤ blk.length)
    (h2 : o2 + b2.length ≤ blk.length)
    (h3 : o3 + b3.length ≤ blk.length) :
    (splice (splice (splice blk o1 b1) o2 b2) o3 b3).length = blk.length := by
  have hl1 : (splice blk o1 b1).length = blk.length := splice_length blk o1 b1 h1
  have hl2 : (splice (splice blk o1 b1) o2 b2).length = blk.length := by
    rw [splice_length _ _ _ (by simpa [hl1] using h2)]
    exact hl1
  rw [splice_length _ _ _ (by simpa [hl2] using h3)]
  exact hl2
example (O : Block) (oo k prev cur next : Nat)
    (hb0 : oo + emitI k * 4 + 4 ≤ O.length)
    (hb1 : oo + emitI1 k * 4 + 4 ≤ O.length)
    (hb2 : oo + emitI2 k * 4 + 4 ≤ O.length) :
    (splice (splice (splice O (oo + emitI k * 4) (encodeLE 4 prev))
      (oo + emitI1 k * 4) (encodeLE 4 cur))
      (oo + emitI2 k * 4) (encodeLE 4 next)).length = O.length := by
  apply splice3_length
  · simpa [encodeLE_length] using hb0
  · simpa [encodeLE_length] using hb1
  · simpa [encodeLE_length] using hb2
end Obj.C0
