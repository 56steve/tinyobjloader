import Obj.Core.Glue
/-!
# Refinement of the flat face-input forwarding entry point
-/
namespace Obj.Core
open Obj.C

theorem tobj_core_faces_flat_run (m : Mem) (rb cb ab qb : Nat) (RB C A Q : Block)
    (rs : List Rec)
    (hR : m rb = some RB) (hRl : 112 * rs.length ≤ RB.length)
    (hrec : ∀ j (hj : j < rs.length), (RB.drop (112 * j)).take 112 = encRec rs[j])
    (hC : m cb = some C) (hA : m ab = some A) (hQ : m qb = some Q)
    (hCl : 12 * (gRun rs).ic ≤ C.length) (hAl : 4 * (gRun rs).jf ≤ A.length)
    (hQl : (gRun rs).jf ≤ Q.length)
    (hd : rb ≠ cb ∧ rb ≠ ab ∧ rb ≠ qb) (hd2 : cb ≠ ab ∧ cb ≠ qb ∧ ab ≠ qb)
    (hn : rs.length < 2 ^ 40) :
    ∃ K s', (∀ f, K ≤ f → execStmt Gen.prog f
      ⟨frameLocals [0, 1, 2, 3, 4]
        [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0], m, false⟩
        Gen.tobj_core_faces_flat.body = .ok (.normal, s')) ∧
      s'.mem = ((m.upd cb (spliceB C (gRun rs).cw)).upd ab (spliceB A (gRun rs).aw)).upd qb (spliceB Q (gRun rs).pw) := by
  let s0 : State := ⟨frameLocals [0, 1, 2, 3, 4]
    [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0], m, false⟩
  obtain ⟨K1, s1, hbody, hmem1⟩ := face_input_run m rb cb ab qb RB C A Q rs
    hR hRl hrec hC hA hQ hCl hAl hQl hd hd2 hn
  have hcall : ExS Gen.prog s0 (.call none 163 [.var 0, .var 1, .var 2, .var 3, .var 4]) .normal ⟨s0.locals, s1.mem, false⟩ := by
    apply ExS.call (p := Gen.prog) (f := 163)
      (vs := [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0])
    · exact EvArgs.cons (EvE.var (v := .ptr rb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .int u64 rs.length) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr cb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr ab 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        (EvArgs.cons (EvE.var (v := .ptr qb 0) (by dsimp [s0]; simp [frameLocals, List.idxOf?, List.findIdx?, List.findIdx?.go]))
        EvArgs.nil))))
    · rfl
    · rfl
    · simpa only [Gen.tobj_core_face_input] using (show ExS Gen.prog
        ⟨frameLocals Gen.tobj_core_face_input.params
          [.ptr rb 0, .int u64 rs.length, .ptr cb 0, .ptr ab 0, .ptr qb 0], m, false⟩
        Gen.tobj_core_face_input.body .normal s1 from ⟨K1, hbody⟩)
    · exact Or.inl rfl
  obtain ⟨Kcall, hcallf⟩ := hcall
  refine ⟨Kcall, (⟨s0.locals, s1.mem, false⟩ : State), ?_, ?_⟩
  · intro f hf
    simpa only [Gen.tobj_core_faces_flat, s0] using hcallf f hf
  · exact hmem1

end Obj.Core
