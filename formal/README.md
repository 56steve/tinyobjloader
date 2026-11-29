# tinyobjloader Lean formalization

This directory contains the AST-light Lean 4 formalization of the OBJ
topology pipeline.  It replaces the old generated-MiniC proof stack, which
became OOM-prone when generated `Stmt.seq` trees were unfolded by `simp`.

## What is proved

Open fidelity/integration gaps are tracked in [`tasks.md`](tasks.md).

| Module | Contents |
|---|---|
| `Obj/Spec.lean` | byte scanners, saturating integer scan, OBJ index resolution, CR/LF handling |
| `Obj/Tess.lean` | `TessValid`, fan/quad/poly triangulation contracts |
| `Obj/Mesh.lean` | pure OBJ tokenizer/parser, `parseObj`, `Shape.WF`, triangulated face counts |
| `Obj/ParseStream.lean` | tail-recursive streaming parser and `parseObjF_eq` |
| `Obj/LoaderSpec.lean` | pure loader entry contract and `loadObjSpec_eq_parseObj` |
| `Obj/Records.lean` | 112-byte record stream, `decodeFullScene`, `loadObjSpecFull` |
| `Obj/RecordBridge.lean` | parser topology → canonical corner/face record stream |
| `Obj/Mtl.lean` | pure MTL grouping: `newmtl`, params, latest-value lookup |
| `Obj/FlatC.lean` | flat C0 IR, atomic instructions, `Step`/`Runs`/`Runs.append_normal`, structured `SRuns` |
| `Obj/CMem.lean` | little-endian cells, `readBytes`/`writeBytes`, `splice`, frame lemmas, `bAt_cell` |
| `Obj/CFull.lean` | typed loads/stores, pointer offsets, indexing, integer arithmetic, casts, branch/jump `StepF`/`RunsF` with `append_normal`, basic-block `BlockRuns` |
| `Obj/CCall.lean` | nested direct/indirect calls, `readArgs`, `frameLocals`, `StepCall`/`RunsCall`/`BlockRunsCall`, `RunsF.toRunsCall`, `BlockRuns.toCall` |
| `Obj/CExec.lean` | executable C0 `execInstr`/`runList`, `StepF.exec` soundness |
| `Obj/EmitFace.lean` | `emit_face_f` pure model: non-triangulated, triangulated, fan fallback |
| `Obj/Polygon.lean` | `tobj_tess_polygon_f` status/result model: invalid, OOM, success, `TessValid` |
| `Obj/Alloc.lean` | pure polygon buffer resolution, allocator/free calls, OOM and cleanup model |
| `Obj/Extras.lean` | pure `l`/`p` topology extraction with BOM/CRLF and corner forms |
| `Obj/C0/Generated.lean` | generated FlatC for result-init, `tobj_size_to_int`, loop `tobj_strlen`, `tobj_tess_align`, and call-shaped `tobj_tess_scratch_size` |
| `Obj/C0/ResultInit.lean` | raw `tobj_tess_result_init_f_refines` over the generated C0 body |
| `Obj/C0/SizeToInt.lean` | raw `tobj_size_to_int_refines` over generated branch/jump blocks |
| `Obj/C0/Strlen.lean` | raw `tobj_strlen_refines` over the generated NUL-scan loop |
| `Obj/C0/Align.lean` | raw `tobj_tess_align_refines` and `tobj_tess_align_call_summary` |
| `Obj/C0/Scratch.lean` | raw `tobj_tess_scratch_size_refines` composing five align calls |
| `Obj/C0/Pt.lean` | raw `tobj_tess_pt_refines` over member load, index arithmetic, and pointer add |
| `Obj/C0/WorkBind.lean` | raw `tobj_tess_work_bind_refines` over scratch-size check, call, and four struct pointer stores |
| `Obj/C0/Emit.lean` | raw `tobj_tess_emit_refines` over three output stores and the `k` increment |
| `Obj/C0/Dabs.lean` | raw `tobj_dabs_refines` over the new f64 compare/neg semantics |
| `Obj/C0/IsFinite.lean` | raw `tobj_is_finite_refines` with a dabs call and f64 compare |
| `Obj/C0/FiniteScan.lean` | generated `3*n` finite scan plus raw per-iteration block refinements |
| `Obj/C0/FiniteScanLoop.lean` | `ScanLoop` runner and full finite-scan success completion |
| `Obj/C0/FiniteScanFail.lean` | `ScanFail` relation, first-non-finite witness, and failure call summary |
| `Obj/C0/ProjectPrefix.lean` | first projection fragment: load/cast `pts[0..2]`, initialise `coordmax` |
| `Obj/C0/ProjectPrefixMax.lean` | project prefix composed with the `tobj_tess_coordmax` call |
| `Obj/C0/NormalGiven.lean` | `NORMAL_GIVEN` flag dispatch fragment |
| `Obj/C0/Newell.lean` | Newell loop initialization, bound test, `j=(k+1)%n`, and `3k`/`3j` index computation |
| `Obj/C0/CoordMax.lean` | coordinate-max loop translation, branches, and parameterized `fmax`/`cmMax` lemmas |
| `Obj/C0/CoordMaxLoop.lean` | `CoordMaxLoop` relation, soundness, completion returning `cmMax`, memory preservation, and generated call summary |
| `Obj/C0/PolygonValidate.lean` | raw polygon-entry validation slices plus the caller-buffer selection chain up to the core-entry block |
| `Obj/C0/PolygonCore.lean` | core-prefix early returns, scratch/bind setup, projection arguments, plus a scan-inserted core variant and success/failure dispatch |
| `Obj/C0/ProjectionBasis.lean` | full in-plane basis refinement (normal, axis selection, `u`/`v`) |
| `Obj/C0/ProjectionLoop.lean` | projection iteration and full loop with `p2d` writes |
| `Obj/C0/NormalSelect.lean` | normal-selection proof for `tobj_tess_project_f` |
| `Obj/C0/BBoxFallback.lean` | bbox min/max update and full loop, span value |
| `Obj/C0/BBoxFallback2.lean` | span/compare/ref call summaries and drop-axis selection refinement |
| `Obj/C0/FallbackWrite.lean` | fallback `p2d` write iteration (all three drop axes) |
| `Obj/C0/PolyCore3.lean` | polygon core `n == 3`: emit call summary and status write |
| `Obj/C0/PolyCore4.lean` | polygon core `n == 4`: split-dispatch function |
| `Obj/C0/PolyCore4Proof.lean` | polygon core `n == 4`: two-emit refinement and status write |
| `Obj/C0/Run2d.lean` | run2d fan-path emit step refinement |
| `Obj/C0/Orient2d.lean` | full `tobj_orient2d` block and call-summary refinement |
| `Obj/C0/Run2dLoop.lean` | full run2d fan loop with `fanFold`/`kFold` invariants |
| `Obj/C0/Scale2d.lean` | `fmax` helper and full six-value `scale2d` (n=3) call summary |
| `Obj/C0/N3Prepare.lean` | six-value `w->p2d` load block for n3 arithmetic |
| `Obj/C0/N3Full.lean` | combined-program full n==3 `ar`/`thresh` computation |
| `Obj/C0/N3Compose.lean` | full n==3 emit+status with computed `ar`/`thresh` (no parameters) |
| `Obj/C0/N4Decision.lean` | `gt`, branch-free combine, and `d02` decision call summaries |
| `Obj/C0/N4Split.lean` | n==4 split/status decision with corrected arithmetic |
| `Obj/C0/N4Bridge.lean` | n==4 packed split/status bridge into emit core |
| `Obj/C0/N4Top.lean` | top-level n==4 four-orient2d computation prefix |\n| `Obj/C0/EarProgress.lean` | run2d ear-clipping clip/guard/relax progress invariant |\n| `Obj/C0/EarFlat.lean` | FlatC refinement of ear-clip emit + nxt/prv relink + remaining decrement |\n| `Obj/C0/EarFinal.lean` | FlatC refinement of the final survivor-triangle emit |\n| `Obj/C0/EarRing.lean` | FlatC refinement of one ring/reflex-init step with u32 mod arithmetic |\n| `Obj/C0/EarReflex.lean` | reflex-bit mask lemmas for `set_reflex` |\n| `Obj/C0/EarGuard.lean` | guard/relax escalation outcome spec for run2d ear clipping |\n| `Obj/C0/EarGuardFlat.lean` | FlatC refinement of guard escalation signals (over/under/forcedClip) |\n| `Obj/C0/EarGuardCounter.lean` | FlatC guard/relax counter update with bit arithmetic |\n| `Obj/C0/EarLoopGuard.lean` | FlatC refinement of the while(remaining > 3) loop guard |\n| `Obj/C0/EarFinish.lean` | FlatC loop-exit guard composed with final survivor emit |\n| `Obj/C0/EarOneIter.lean` | FlatC one ear-clipping iteration composed with the clip step |\n| `Obj/C0/Run2dDispatch.lean` | run2d fan-vs-ear flag dispatch refinement |\n| `Obj/C0/Run2dFull.lean` | end-to-end run2d_refines over one canonical program; memory context bundled in `Run2dCtx` |\n| `Obj/C0/PolyDispatch.lean` | polygon-core n-dispatch control (n<3, n=3, n=4, n>=5) |\n| `Obj/C0/PolyTop.lean` | outer polygon dispatch; n>=5 branch calls run2dTopFunc and runs run2d_refines; memory context bundled in `PolyMemCtx` |\n| `Obj/C0/N3Callable.lean` | callable callNone form of the n==3 refinement |\n| `Obj/C0/PolyN3Wire.lean` | n==3 branch wired to n3_full_call via a real call |\n| `Obj/C0/N4Callable.lean` | callable callNone form of the n==4 refinement |\n| `Obj/C0/PolyN4Wire.lean` | n==4 branch wired to n4_full_call via a real call |\n| `Obj/C0/EarMemStep.lean` | memory-bearing ear loop body step (emit+relink+remaining--) |\n| `Obj/C0/EarMemFinish.lean` | inlined final-triangle emit for the memory-bearing ear loop |\n| `Obj/C0/EarMemGuard.lean` | guard of the memory-bearing ear loop |\n| `Obj/C0/EarMemLoop.lean` | concrete induction folding guard/body/finish into one BlockRunsCall, with advanced-k postcondition |\n| `Obj/C0/EarDecision.lean` | geometric clip-decision spec (dabs/orient2d compare + blocked) |\n| `Obj/C0/EarFlatDecision.lean` | FlatC branch-free clip/status decision refinement |
| `Obj/C0/DiagTie.lean` | n==4 diagonal-length tiebreak (`s02`/`s13`) computation |
| `Obj/C0/Weaken.lean` | program-extension weakening for `StepCall`/`RunsCall`/`BlockRunsCall` |
| `Obj/C0/SpliceLen.lean` | nested-splice length and locals-preservation helpers for the ear loop |
| `Obj/C0/EarGuardCounterCanonical.lean` | guard/relax counter chain proved directly in the canonical ear-loop program (GAP 4 slice) |
| `Obj/C0/EarGuardCounterRun.lean` | remapped guard-counter chain over guard-state registers 60-63 |
| `Obj/C0/EarGuardCanon.lean` | canonical ear-loop guard: counter chain followed by the `remaining > 3` branch |
| `Obj/C0/FallbackLoop.lean` | full fallback `p2d` fill loop over `k = 0..n-1` |
| `Obj/Tests.lean` | kernel-checked parser, record, face, polygon, and `Runs` examples |
| `ObjDiff.lean` | differential dump driver against `tests/obj_dump.c` |

The tree deliberately does **not** contain the old raw-C MiniC semantics,
generated `Gen.lean`, `ExS`/`Hoare` proof stack, or `c2lean.py` integration.
The C implementation remains in the repository and is tested separately with
`make -C tests check_c` and the differential `objdiff` driver.

## Build

```sh
cd formal
export PATH="$HOME/.elan/bin:$PATH"

systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 \
  sh -c 'LEAN_NUM_THREADS=1 lake build && lake build objdiff'
```

Measured on this checkout:

- 128 build jobs including the `objdiff` executable;
- about 11 s wall clock;
- about 0.83 GiB peak RSS under the 4 GiB cap;
- no swap.

A lower cap can be used after per-module profiling; the current tree does not
need more than the cap above.

## Checks

```sh
grep -R -n -w 'sorry\|admit' Obj --include='*.lean'
grep -R -n 'mc_simp\|maxHeartbeats\|maxRecDepth\|native_decide\|bv_decide' Obj --include='*.lean'
formal/tools/check.sh
formal/tools/objdiff.sh test.obj
python3 tools/c2flat.py --check
```

`formal/tools/check.sh` rejects:

- `sorry` / `admit`;
- `mc_simp`, `maxHeartbeats`, `maxRecDepth`, `native_decide`, `bv_decide`;
- generated-AST simplification/unfolding.

## Axiom check

```lean
#print axioms Obj.parseObj_wf
#print axioms Obj.parseObjF_eq
#print axioms Obj.emit_face_f_refines
#print axioms Obj.tobj_tess_polygon_f_refines
#print axioms Obj.decodeFullScene_faces
#print axioms Obj.C0.Runs.step_singleton
#print axioms Obj.C0.tobj_tess_result_init_f_refines
#print axioms Obj.C0.tobj_size_to_int_refines
#print axioms Obj.C0.tobj_strlen_refines
#print axioms Obj.C0.tobj_tess_align_refines
#print axioms Obj.C0.tobj_tess_scratch_size_refines
#print axioms Obj.C0.tobj_tess_pt_refines
#print axioms Obj.C0.tobj_tess_work_bind_refines
#print axioms Obj.C0.tobj_tess_emit_refines
#print axioms Obj.C0.polygon_validate_desc_null_refines
#print axioms Obj.C0.polygon_validate_points_null_refines
#print axioms Obj.C0.polygon_validate_n_lt_refines
#print axioms Obj.C0.polygon_select_core_entry_refines
#print axioms Obj.C0.polygon_core_prefix_n_lt_refines
#print axioms Obj.C0.polygon_core_prefix_out_missing_refines
#print axioms Obj.C0.polygon_core_prefix_scratch_missing_refines
#print axioms Obj.C0.polygon_core_prefix_out_cap_refines
#print axioms Obj.C0.polygon_core_prefix_scratch_size_refines
#print axioms Obj.C0.polygon_core_prefix_scratch_setup_refines
#print axioms Obj.C0.polygon_core_project_args_refines
#print axioms Obj.C0.tobj_dabs_refines
#print axioms Obj.C0.tobj_is_finite_refines
#print axioms Obj.C0.scan_block1_jump2
#print axioms Obj.C0.scan_block2_jump5
#print axioms Obj.C0.scan_block5_jump1
#print axioms Obj.C0.scan_loop_sound
#print axioms Obj.C0.tobj_tess_finite_scan_refines
#print axioms Obj.C0.polygon_core_finite_scan_call
#print axioms Obj.C0.polygon_core_scan_dispatch_success
#print axioms Obj.C0.polygon_core_scan_dispatch_failure
#print axioms Obj.C0.tobj_tess_finite_scan_fail_refines
#print axioms Obj.C0.polygon_core_scan_failure_dispatch_refines
#print axioms Obj.C0.project_prefix_refines
#print axioms Obj.C0.project_prefix_max_refines
#print axioms Obj.C0.normal_given_refines
#print axioms Obj.C0.newell_j_refines
#print axioms Obj.C0.newell_indices_refines\n#print axioms Obj.C0.newell_loads_refines\n#print axioms Obj.C0.newell_arithmetic_refines\n#print axioms Obj.C0.newell_loop_sound\n#print axioms Obj.C0.newell_loop_complete
#print axioms Obj.C0.coordmax_block1_jump2
#print axioms Obj.C0.coordmax_block2_jump4
#print axioms Obj.C0.coordmax_block4_jump5
#print axioms Obj.C0.coordmax_block5_jump1
#print axioms Obj.C0.coordmax_block2_jump5
#print axioms Obj.C0.cmMax_ge
#print axioms Obj.C0.coordmax_loop_sound
#print axioms Obj.C0.coordmax_loop_complete
#print axioms Obj.C0.tobj_tess_coordmax_call_summary
#print axioms Obj.C0.tobj_tess_work_bind_call_summary
```

Observed: standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`, or none), and no `sorryAx`.

## Proof rules

The rewrite keeps proving cheap by construction:

- no generated AST is imported or unfolded;
- C0 code is flat basic blocks over atomic instructions;
- execution is an inductive `Runs` relation with small `Step` rules;
- pure specification, parser, memory, and C0 are separate modules;
- byte-memory lemmas are local to `CMem`;
- no heartbeat or recursion-limit escalation is used.

## Scope

This tree proves the pure OBJ parser/topology/tessellation contracts and a
compact C0 semantics foundation.  Raw refinement of the production C functions
`tobj_core_load_flat_*`, `emit_face_f`, and `tobj_tess_polygon_f` is **not**
part of this tree.  The old C-refinement proof stack was intentionally removed
to eliminate the repeated Lean OOM/segfault failure mode.
