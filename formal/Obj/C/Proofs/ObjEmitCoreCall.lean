import Obj.C.Proofs.ObjEmitFace
import Obj.C.Proofs.ObjAccessors
import Obj.Core.Mem
open Obj.C Obj
namespace Obj.C.Proofs

/-! The `emit_face_core_f` call site of `emit_face_f`: the output counter is
    the builder's `count` field at offset 8, hence the generalized core theorem
    with `cntOff`. -/
theorem emit_face_core_call_refines
    (s : State) (b cb tb ob : Nat) (ntri count0 outcap co to oo : Nat)
    (bblk cblk tblk oblk : Block) (triIdx : Nat → Nat → Nat)
    (tab : EfTab cblk tblk co to triIdx ntri)
    (l0 : s.locals 0 = some (.ptr b 0))
    (l2 : s.locals 2 = some (.ptr cb co))
    (l9 : s.locals 9 = some (.int u32 ntri))
    (l10 : s.locals 10 = some (.ptr tb to))
    (hm : s.mem b = some bblk) (hblen : 520 ≤ bblk.length)
    (hdataCell : (bblk.drop 496).take 8 = encodeLE 8 (ptrPack (.ptr ob oo)))
    (hcountCell : (bblk.drop 504).take 8 = encodeLE 8 count0)
    (hcapCell : (bblk.drop 512).take 8 = encodeLE 8 outcap)
    (hcb : s.mem cb = some cblk) (htb : s.mem tb = some tblk)
    (hob : s.mem ob = some oblk)
    (hne1 : ob ≠ cb) (hne2 : ob ≠ tb) (hne3 : ob ≠ b) (hne4 : cb ≠ b) (hne5 : tb ≠ b)
    (hn3 : 3 * ntri < 4294967296) (hfits : count0 + 3 * ntri ≤ outcap)
    (hcap64 : outcap < 18446744073709551616)
    (hout : oo + 12 * (count0 + 3 * ntri) ≤ oblk.length)
    (hoo32 : oo < 4294967296) (hpack : ptrPack (.ptr ob oo) < 18446744073709551616)
    (hro : s.ro = false) :
    ∃ st', ExS Gen.prog s
      (.call (some 26) Gen.fid_emit_face_core_f
        [.var 2, .var 10, .var 9, .load .ptr (.field (.field (.var 0) 496) 0),
         .field (.field (.var 0) 496) 8, .load (Ty.int u64) (.field (.field (.var 0) 496) 16)])
      .normal st' ∧ st'.locals 26 = some (.int ⟨8, false⟩ 1) := by
  have hb496 : EvE Gen.prog s (.field (.var 0) 496) (.ptr b 496) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 496) (r := .ptr b 496)
    · exact EvE.var l0
    · simp [ptrAddN, hm]; omega
  have hf0 : EvE Gen.prog s (.field (.field (.var 0) 496) 0) (.ptr b 496) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 0) (r := .ptr b 496)
    · exact hb496
    · simp [ptrAddN, hm]; omega
  have hload : EvE Gen.prog s (.load .ptr (.field (.field (.var 0) 496) 0)) (.ptr ob oo) := by
    apply EvE.load (p := Gen.prog) (s := s) (a := .field (.field (.var 0) 496) 0)
      (pa := .ptr b 496) hf0
    have hc : Obj.Core.Cell bblk 496 8 (ptrPack (.ptr ob oo)) :=
      ⟨by omega, hdataCell, by simpa using hpack⟩
    simpa [Obj.Core.ptrUnpack_pack ob oo hoo32] using
      (Obj.Core.load_ptr_cell s.mem b 496 (.ptr ob oo) bblk hm hc)
  have hf8 : EvE Gen.prog s (.field (.field (.var 0) 496) 8) (.ptr b 504) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 8) (r := .ptr b 504)
    · exact hb496
    · simp [ptrAddN, hm]; omega
  have hf16 : EvE Gen.prog s (.field (.field (.var 0) 496) 16) (.ptr b 512) := by
    apply EvE.field (p := Gen.prog) (s := s) (off := 16) (r := .ptr b 512)
    · exact hb496
    · simp [ptrAddN, hm]; omega
  have hloadcap : EvE Gen.prog s (.load (Ty.int u64) (.field (.field (.var 0) 496) 16))
      (.int u64 outcap) := by
    apply EvE.load (p := Gen.prog) (s := s) (a := .field (.field (.var 0) 496) 16)
      (pa := .ptr b 512) hf16
    have hc : Obj.Core.Cell bblk 512 8 outcap := ⟨by omega, hcapCell, by omega⟩
    simpa using (Obj.Core.load_int_cell s.mem b 512 outcap u64 bblk hm hc)
  have hcnt : ∃ cblkCnt, s.mem b = some cblkCnt ∧ 504 + 8 ≤ cblkCnt.length ∧
      (cblkCnt.drop 504).take 8 = encodeLE 8 count0 :=
    ⟨bblk, hm, by omega, hcountCell⟩
  obtain ⟨stCore, hCore, _⟩ := emit_face_core_f_exs s.mem cb tb ob b 504 co to oo count0 ntri outcap
    cblk tblk oblk triIdx tab hne1 hne2 hne3 hne4 hne5 hcb htb hob hcnt hn3 hfits hcap64 hout
  let st' : State := ⟨s.locals.upd 26 (.int ⟨8, false⟩ 1), stCore.mem, s.ro⟩
  have hCall : ExS Gen.prog s
      (.call (some 26) Gen.fid_emit_face_core_f
        [.var 2, .var 10, .var 9, .load .ptr (.field (.field (.var 0) 496) 0),
         .field (.field (.var 0) 496) 8, .load (Ty.int u64) (.field (.field (.var 0) 496) 16)])
      .normal st' := by
    apply ExS.call_dst (p := Gen.prog) (s := s) (f := Gen.fid_emit_face_core_f)
      (vs := [.ptr cb co, .ptr tb to, .int u32 ntri, .ptr ob oo, .ptr b 504, .int u64 outcap])
      (fn := Gen.emit_face_core_f) (v := .int ⟨8, false⟩ 1) (d := 26) (s' := stCore)
    · apply EvArgs.cons (EvE.var l2)
      apply EvArgs.cons (EvE.var l10)
      apply EvArgs.cons (EvE.var l9)
      apply EvArgs.cons hload
      apply EvArgs.cons hf8
      exact EvArgs.cons hloadcap EvArgs.nil
    · rfl
    · simp [Gen.emit_face_core_f]
    · change ExS Gen.prog
        ⟨frameLocals Gen.emit_face_core_f.params
          [.ptr cb co, .ptr tb to, .int u32 ntri, .ptr ob oo, .ptr b 504, .int u64 outcap], s.mem, s.ro⟩
        Gen.emit_face_core_f.body (.ret (some (.int ⟨8, false⟩ 1))) stCore
      simpa [hro] using hCore
  exact ⟨st', hCall, by simp [st']⟩

end Obj.C.Proofs
