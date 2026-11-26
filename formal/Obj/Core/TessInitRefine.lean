import Obj.Core.Rec
import Obj.Core.Parse
/-!
# Refinement of `tobj_tess_result_init_f`

The full `tobj_tess_polygon` initialises its result through this helper. Its
MiniC body is four stores at offsets 0/8/12/16 into a caller-provided result
block.  The growing-prefix store lemmas in `Obj.Core.Rec` compose these into a
single `splice`, so the postcondition is stated without nested `take`/`drop`.
-/
namespace Obj.Core
open Obj.C

theorem tobj_tess_result_init_f_refines
    (m : Mem) (rb : Nat) (rblk : Block)
    (hrb : m rb = some rblk) (hrl : rblk.length = 64)
    (hrb32 : rb < 4294967295) :
    let L := frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0]
    let bytes := encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2
    ∃ s', ExS Gen.prog ⟨L, m, false⟩ Gen.tobj_tess_result_init_f.body .normal s' ∧
      s'.locals = L ∧ s'.mem = m.upd rb (splice rblk 0 bytes) ∧ s'.ro = false := by
  dsimp only

  let L := frameLocals Gen.tobj_tess_result_init_f.params [.ptr rb 0]
  let X0 := splice rblk 0 (encodeLE 8 0)
  let X1 := splice rblk 0 (encodeLE 8 0 ++ encodeLE 4 0)
  let X2 := splice rblk 0 (encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0)
  let X3 := splice rblk 0 (encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2)
  have l0 : L 0 = some (.ptr rb 0) := by simp [L, frameLocals, Gen.tobj_tess_result_init_f, List.idxOf?, List.findIdx?, List.findIdx?.go]
  have hptr0 : store m .ptr (.ptr rb 0) .null = .ok (m.upd rb X0) := by
    have h := store_ptr_cell m rb 0 .null rblk hrb (by simp [hrl])
    simpa [X0, Obj.C.ptrPack] using h
  have hs2 :
      store (m.upd rb X0) (Ty.int IntTy.u32) (.ptr rb 8) (.int IntTy.u32 0) =
        .ok (m.upd rb X1) := by
    simpa [X0, X1, IntTy.u32, IntTy.bytes] using
      (store_int_splice m rb 0 8 IntTy.u32 0 rblk (encodeLE 8 0) rfl
        (by simp [hrl, IntTy.u32, IntTy.bytes]))
  have hs3 :
      store (m.upd rb X1) (Ty.int IntTy.i32) (.ptr rb 12) (.int IntTy.i32 0) =
        .ok (m.upd rb X2) := by
    simpa [X1, X2, IntTy.i32, IntTy.bytes] using
      (store_int_splice m rb 0 12 IntTy.i32 0 rblk
        (encodeLE 8 0 ++ encodeLE 4 0) (by simp)
        (by simp [hrl, IntTy.i32, IntTy.bytes]))
  have hs4 :
      store (m.upd rb X2) (Ty.int IntTy.u32) (.ptr rb 16) (.int IntTy.u32 2) =
        .ok (m.upd rb X3) := by
    simpa [X2, X3, IntTy.u32, IntTy.bytes] using
      (store_int_splice m rb 0 16 IntTy.u32 2 rblk
        (encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0) (by simp)
        (by simp [hrl, IntTy.u32, IntTy.bytes]))
  have hlen0 : X0.length = 64 := by simp [X0, splice_length, hrl]
  have hlen1 : X1.length = 64 := by simp [X1, splice_length, hrl]
  have hlen2 : X2.length = 64 := by simp [X2, splice_length, hrl]
  have ha0 : EvE Gen.prog ⟨L, m, false⟩ (.field (.var 0) 0) (.ptr rb 0) := by
    apply EvE.field (EvE.var l0)
    simp [ptrAddN, hrb]
  have ha8 : EvE Gen.prog ⟨L, m.upd rb X0, false⟩ (.field (.var 0) 8) (.ptr rb 8) := by
    apply EvE.field (EvE.var l0)
    simp [ptrAddN_upd, hlen0]
  have ha12 : EvE Gen.prog ⟨L, m.upd rb X1, false⟩ (.field (.var 0) 12) (.ptr rb 12) := by
    apply EvE.field (EvE.var l0)
    simp [ptrAddN_upd, hlen1]
  have ha16 : EvE Gen.prog ⟨L, m.upd rb X2, false⟩ (.field (.var 0) 16) (.ptr rb 16) := by
    apply EvE.field (EvE.var l0)
    simp [ptrAddN_upd, hlen2]
  have e0 : ExS Gen.prog ⟨L, m, false⟩
      (.store .ptr (.field (.var 0) 0) (.const .null)) .normal ⟨L, m.upd rb X0, false⟩ :=
    ExS.store ha0 (EvE.const .null) rfl hptr0
  have e2 : ExS Gen.prog ⟨L, m.upd rb X0, false⟩
      (.store (Ty.int IntTy.u32) (.field (.var 0) 8) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
      .normal ⟨L, m.upd rb X1, false⟩ := by
    simpa using ExS.store ha8 (EvE.cast (EvE.const (.int IntTy.i32 0)) (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus])) rfl hs2
  have e3 : ExS Gen.prog ⟨L, m.upd rb X1, false⟩
      (.store (Ty.int IntTy.i32) (.field (.var 0) 12) (.const (.int IntTy.i32 0)))
      .normal ⟨L, m.upd rb X2, false⟩ :=
    ExS.store ha12 (EvE.const (.int IntTy.i32 0)) rfl hs3
  have e4 : ExS Gen.prog ⟨L, m.upd rb X2, false⟩
      (.store (Ty.int IntTy.u32) (.field (.var 0) 16) (.cast IntTy.u32 (.const (.int IntTy.i32 2))))
      .normal ⟨L, m.upd rb X3, false⟩ := by
    simpa using ExS.store ha16 (EvE.cast (EvE.const (.int IntTy.i32 2)) (by simp [evalCast, IntTy.u32, IntTy.i32, IntTy.wrap, IntTy.toInt, IntTy.modulus])) rfl hs4
  have hbody : ExS Gen.prog ⟨L, m, false⟩ Gen.tobj_tess_result_init_f.body
      .normal ⟨L, m.upd rb X3, false⟩ := by
    rw [show Gen.tobj_tess_result_init_f.body =
      (.seq (.store .ptr (.field (.var 0) 0) (.const .null))
        (.seq (.store (Ty.int IntTy.u32) (.field (.var 0) 8) (.cast IntTy.u32 (.const (.int IntTy.i32 0))))
          (.seq (.store (Ty.int IntTy.i32) (.field (.var 0) 12) (.const (.int IntTy.i32 0)))
            (.store (Ty.int IntTy.u32) (.field (.var 0) 16) (.cast IntTy.u32 (.const (.int IntTy.i32 2))))))) by
      unfold Gen.tobj_tess_result_init_f; rfl]
    exact ExS.seq e0 (ExS.seq e2 (ExS.seq e3 e4))
  refine ⟨⟨L, m.upd rb X3, false⟩, hbody, rfl, ?_, rfl⟩
  simp [X3]

end Obj.Core
