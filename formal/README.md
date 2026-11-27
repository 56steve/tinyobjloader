# tinyobjloader — formal specification and verification (Lean 4)

This directory holds the Lean 4 formalization for the tinyobjloader C11 OBJ
parser in `tiny_obj_c.c` / `tobj_tess.c` and the shared translation unit
`tiny_obj_verified.c`.

1. **MiniC**, a small operational semantics for the C subset used by the
   "verified core" of the loader (`Obj/C/Semantics.lean`), derived proof
   rules (`Obj/C/Logic.lean`, `Hoare.lean`), byte-splice algebra
   (`Splice.lean`), arithmetic lemmas (`Lemmas.lean`);
2. a translator `tools/c2lean.py` (clang AST → MiniC, rejecting anything
   outside the subset) whose output is `Obj/C/Gen.lean` (**generated**, do
   not edit);
3. the **verified core** of the OBJ tessellator and mesh builder: memory,
   size-arithmetic, cursor, index and tessellation helpers translated to
   MiniC (94 functions in `Gen.lean`, including `tobj_size_mul`,
   `tobj_next_token`, `tobj_tess_signed_area`, `tobj_tess_project_f/d`,
   `tobj_tess_run2d`, `tobj_tess_polygon_core_f/d` and `emit_face_core_f/d`);
4. **proofs** that the translated code has no undefined behaviour and matches
   the C intent, plus kernel-checked regression tests.

> Note: the format-specific model modules (`Validate`, `Glb`, `Model`,
> `B64`, `Safety`) and the old `CDiff.lean` tooling were carried over from an
> earlier formal library. They do not describe the OBJ loader. The model
> modules remain available as regression examples, while `Obj/Tests.lean`
> combines those examples with the ObjMiniC tests. The tinyobjloader
> specification (OBJ grammar, mesh well-formedness) is **not yet written**.

Everything builds with `lake build`; there is no `sorry`. Every theorem
depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). Mathlib is a dependency (some writer /
`ofRat` proofs use its tactics); no `native_decide`, no `bv_decide`.

## Build and check

```sh
cd formal
lake build                                  # spec, tests, MiniC, all proofs
python3 tools/c2lean.py --check             # Obj/C/Gen.lean matches tiny_obj_verified.c
```

`tools/c2lean.py` needs `clang` (it reads `clang -Xclang -ast-dump=json`).
`tools/cdiff.py` is legacy tooling for a different C source and is not part
of the OBJ verification workflow.

`./tiny_obj_verified.c` (`#include tiny_obj_c.c` + `tobj_tess.c`) is the
translator input; keep it a valid single translation unit.

## Status

**Summary (2026-11-25) — flat-loader end-to-end capstone.** This supersedes the
2026-11-23 table below wherever they differ on the loader track.

| Stage | Key theorem | File |
|---|---|---|
| Full-scene pure spec | `FullScene`, `decodeFullScene`, `loadObjSpecFull` — 13 record kinds (vertices, texcoords, normals, corners, face metadata, lines, points, segments, material events, warnings, joints, skins) | `Obj/FullScene.lean` |
| Record indices | `cornerToIdx`, `cornerToIdx_none` (absent index `0xFFFFFFFF` ↦ `Idx.none`) | `Obj/FullScene.lean` |
| Flat loader (float build) | `tobj_core_load_flat_f_run` — `tobj_core_parse` → `tobj_core_face_input` → `tobj_core_point_input_f` in one verified entry; postcondition exposes the whole record stream and the four output arrays | `Obj/Core/LoadFlat.lean` |
| Flat loader (double build) | `tobj_core_load_flat_d_run` (same, with `tobj_core_point_input_d`) | `Obj/Core/LoadFlat.lean` |
| Full-scene projections | `gRun_eq_fsGS`, `pRun_eq_fsPts` — the flat tessellator inputs are pure functions of `decodeFullScene` | `Obj/Core/FullSceneProjection.lean` |
| **E2E capstone** | `tobj_core_load_flat_{f,d}_capstone` — verified execution of the flat entry point yields the complete record stream (`OutAt`, so `cap ≥ nrec`) and the derived arrays of `loadObjSpecFull rs true = .ok (decodeFullScene rs)` | `Obj/Core/LoadFlatCapstone.lean` |
| **Topology-strengthened E2E capstone** | `tobj_core_load_flat_{f,d}_topology` — adds `(decodeFullScene rs).toShapes = parseObjCR` for the BOM-skipped input, under the accepted-line, counter-bound, and successful-parse hypotheses; no CRLF-only assumption | `Obj/Core/LoadFlatCapstone.lean` |
| **Full-scene topology theorem (CR-aware)** | `parseM_topo_eq_parseObjCR` — the ordered record stream decoded by `decodeFullScene` has exactly the `Shape` list of `Obj.parseObjCR` (CR, CRLF and LF line endings); the parse-loop fold uses `RecTopoRel`, `lineM_topo`, `parseLoop_topo`, and the CR line-index bridge `lineIndexAux_fold_cr` | `Obj/Core/TopologyBridge.lean` |
| **Plan capstone name** | `tobj_load_obj_from_memory_refines` — the same full-scene refinement, stated for the public allocation-free `tobj_core_load_flat_f` entry that replaces the arena-backed loader | `Obj/Core/LoadFlatCapstone.lean` |
| Ordered topology bridge | `TopoLineOK`, `LineTopoOKAt`, `toks_slash_cond_of_tokens`, `lineM_topo`, `parseLoop_topo` — all core directives (`v`, `vt`, `vn`, all `f` corner forms including `v//vn`, `l`, `p`, `vw`, `g`/`o`, bare and non-bare `s`, `usemtl`, `mtllib`, unknown directives and comments) preserve the interpreter | `Obj/Core/TopologyBridge.lean` |
| Input-length / success-code topology corollaries | `parseM_topo_eq_parseObjCR_of_len`, `_all`, `_of_code` — replace the derived line-count bound with `len < 2^31`; `bomSkip_le` discharges the BOM bound; `parseLoop_ok_of_parseM_zero` replaces the Boolean success premise with public `parseM` code `0` | `Obj/Core/TopologyBridge.lean` |
| MTL pure loader core | `MtlMaterial`, `mtlStmt`, `mtlStep`, `decodeMtl`, `parseMtlBytes`, `parseMtlBytesCR` — `newmtl` grouping, parameter append, ignored comments/blank/prelude lines, and latest-value lookup (`get?_append`); payloads stay abstract | `Obj/Mtl.lean` |
| **MTL C-core bridge** | `mtl_lineIndex_materials`, `mtl_buffer_bridge` — the material grouping produced by the C line loop (`tobj_build_line_index_core` ↦ `lineIndexAux`) is exactly the pure CR/LF-aware `parseMtlBytesCR`; composes `tobj_build_line_index_core_count` with `lineIndexAux_fold_cr` | `Obj/Core/MtlBridge.lean` |
| **MTL typed-field model** | `MtlFields`, `ScalarVal`, `TextureSpec`, `parseTexopt`, `fieldKind`/`applyField`, `readReals`, `applyKdDefault`, `typedStep`, `decodeMtlTyped`, `decodeMtlTyped_grouping` — models `read_reals` for `Ka/Kd/Ks/Ke/Kt/Tf/Ns/Ni/d/Pr/Pm/Ps/Pc/Pcr/aniso/anisor`, `Tr` complement, `illum`, texture option scanning, and the `Kd` fallback; float parsing is a pluggable edge decoder | `Obj/MtlTyped.lean` |
| **No-grow reserve refinement** | `tobj_vec_reserve_nogrow` — when `want ≤ cap` the generated `tobj_vec_reserve` returns true without touching memory or locals | `Obj/C/Proofs/ObjVecReserveNoGrow.lean` |
| **Full emit_face refinement** | `emit_face_f_full_refines` — single theorem covering the entire generated body, dispatching to non-triangulated and 14-step triangulated branches | `Obj/C/Proofs/ObjEmitFaceFinalIntegration.lean` |
| **Triangulated branch composition** | `emit_face_f_tri_branch_refines` — composes all 14 generated branch steps under per-step success hypotheses | `Obj/C/Proofs/ObjEmitFaceTriBranchFull.lean` |
| **Full-body dispatch** | `emit_face_f_full_dispatch_refines` — covers the entire generated `emit_face_f.body`, with the triangulated branch supplied as a refinement hypothesis | `Obj/C/Proofs/ObjEmitFaceFullDispatch.lean` |
| **Polygon allocator branch** | `tess_polygon_alloc_oom_branch_refines` — the full allocator branch of `tobj_tess_polygon_f` when the callback returns null | `Obj/C/Proofs/ObjTessPolygonAllocBranch.lean` |
| **Polygon free calls** | `poly_free_call_refines`, `poly_free_call_dst_refines` — indirect `free` calls in `tobj_tess_polygon_f` under `FreeOK` | `Obj/C/Proofs/ObjPolyFreeCall.lean` |
| **Polygon OOM branch** | `poly_alloc_oom_branch_refines` — composes the allocator call with `poly_alloc_fail_tail_refines` for the null-result branch (status 3, return 3) | `Obj/C/Proofs/ObjPolyAllocOOMBranch.lean` |
| **Polygon allocator call** | `poly_alloc_call_refines` / `AllocOK` / `FreeOK` — indirect allocator/free call in `tobj_tess_polygon_f` under explicit success hypotheses | `Obj/C/Proofs/ObjPolyAllocCall.lean` |
| **Polygon allocator-failure suffix** | `poly_alloc_fail_tail_refines` — the status store and `return 3` suffix used by the allocator/OOM branches of `tobj_tess_polygon_f` | `Obj/C/Proofs/ObjPolyAllocFail.lean` |
| **Metadata-loop iteration** | `emit_face_f_meta_iter_refines` — one guarded iteration of `emit_face_f_loop3`: scratch store and the three result-appending calls, composed into `emitFaceMetaBody` | `Obj/C/Proofs/ObjEmitFaceMetaInstant.lean` |
| **Metadata scratch store** | `emit_face_f_meta_scratch_store` — the `fv = 3` store into scratch block 1029 at each metadata-loop iteration, with exact `encodeLE 4 3` postcondition | `Obj/C/Proofs/ObjEmitFaceMetaIter.lean` |
| **Core-to-suffix phase** | `emit_face_f_core_to_suffix_refines` — composes the checked core call through the metadata loop and success suffix | `Obj/C/Proofs/ObjEmitFaceCoreToSuffix.lean` |
| **Zero-triangle guard** | `emit_face_f_ntri_zero_guard` — the `ntri > 0` guard around reserve/core copy when `ntri = 0` | `Obj/C/Proofs/ObjEmitFaceNtriGuard.lean` |
| **Metadata suffix** | `emit_face_f_metadata_suffix_refines` — composes the metadata loop with the success suffix | `Obj/C/Proofs/ObjEmitFaceMetadataSuffix.lean` |
| **Core-call check** | `emit_face_f_core_call_checked_refines` — composes the core call with its success check | `Obj/C/Proofs/ObjEmitFaceCoreChecked.lean` |
| **Reserve call** | `emit_face_f_reserve_call_refines` — the `tobj_vec_reserve` call before the core copy | `Obj/C/Proofs/ObjEmitFaceReserveCall.lean` |
| **Core capacity guard** | `emit_face_f_core_cap_guard` — the `count + ntri*3 > cap` guard before the core copy | `Obj/C/Proofs/ObjEmitFaceCoreCapGuard.lean` |
| **Fan phase** | `emit_face_f_fan_phase_refines` — composes result-count set, triangle-pointer load, fan counter init and the fan loop | `Obj/C/Proofs/ObjEmitFaceFanPhase.lean` |
| **Success suffix** | `emit_face_f_success_suffix_refines` — composes the `cur_has_prims` store with the final `return 1` | `Obj/C/Proofs/ObjEmitFaceSuffix.lean` |
| **Final return** | `emit_face_f_final_ret_refines` — the `return 1` expression used by both success branches | `Obj/C/Proofs/ObjEmitFaceFinalRet.lean` |
| **Fan-loop init** | `emit_face_f_set25_refines` — initializes the fan-fallback loop counter (local 25) to zero | `Obj/C/Proofs/ObjEmitFaceSet25.lean` |
| **Warning call** | `emit_face_f_warn_call_refines` — the diagnostic-only `b_warn_f` call in `emit_face_f` | `Obj/C/Proofs/ObjEmitFaceWarnCall.lean` |
| **Result ntri set** | `emit_face_f_result_ntri_set_refines` — composes the result-block load with `set 13` for the triangulated triangle count | `Obj/C/Proofs/ObjEmitFaceResultSet.lean` |
| **Prefix + polygon call** | `emit_face_f_tri_prefix7_refines` — extends the composed prefix through the `tobj_tess_polygon_f` call | `Obj/C/Proofs/ObjEmitFacePrefix7.lean` |
| **Prefix + all metadata appends** | `emit_face_f_tri_prefix6_refines` — extends the prefix through `m_mid` and `m_sg` appends and their success checks | `Obj/C/Proofs/ObjEmitFacePrefix6.lean` |
| **Prefix + m_fv append** | `emit_face_f_tri_prefix5_refines` — extends the prefix through the `m_fv` append and its success check | `Obj/C/Proofs/ObjEmitFacePrefix5.lean` |
| **Prefix + append check** | `emit_face_f_tri_prefix4_refines` — extends the composed prefix through the append-success guard | `Obj/C/Proofs/ObjEmitFacePrefix4.lean` |
| **Triangulated prefix + append** | `emit_face_f_tri_prefix3_refines` — extends the composed prefix through the index-vector append call | `Obj/C/Proofs/ObjEmitFacePrefix3.lean` |
| **Triangulated prefix** | `emit_face_f_tri_prefix2_refines` — composes prefix, capacity guard and scratch-arity store into one contiguous refinement | `Obj/C/Proofs/ObjEmitFacePrefix2.lean` |
| **Function prefix** | `emit_face_f_prefix_refines` — composes the `set 2` corners load with the `set 3` `do_tri` computation | `Obj/C/Proofs/ObjEmitFacePrefix.lean` |
| **Corners load** | `emit_face_f_corners_load_refines` — the `set 2` step loading `b->corners.data` at builder offset 720 | `Obj/C/Proofs/ObjEmitFaceCornersLoad.lean` |
| **do_tri step** | `emit_face_f_set_do_tri_refines` — composes the `do_tri` guard with the `set 3` step that records it | `Obj/C/Proofs/ObjEmitFaceSetDoTri.lean` |
| **Ring pointer load** | `emit_face_f_ring_ptr_load` — loads the ring-buffer pointer at builder offset 752 as local 17 | `Obj/C/Proofs/ObjEmitFaceRingPtrLoad.lean` |
| **Projected-scratch pointer load** | `emit_face_f_proj_ptr_load` — loads `b->proj2d.data` at offset 120 as local 18 for the ring-fill loop | `Obj/C/Proofs/ObjEmitFaceProjPtrLoad.lean` |
| **Triangle-scratch pointer load** | `emit_face_f_tri_ptr_load` — loads `b->tri` at offset 784 as local 15 for the fan-fallback loop | `Obj/C/Proofs/ObjEmitFaceTriPtrLoad.lean` |
| **Result ntri load** | `emit_face_f_result_ntri_load` — reads `num_triangles` from polygon result block 1024 after the call | `Obj/C/Proofs/ObjEmitFaceResultLoad.lean` |
| **Failure call** | `emit_face_f_fail_call_refines` — `callW` bridge for the `b_fail_f` calls in `emit_face_f` failure branches | `Obj/C/Proofs/ObjEmitFaceFailCall.lean` |
| **Index append call** | `emit_face_f_index_append_call_refines` — the `tobj_vec_append` call that appends corners to `m_idx` at the head of the triangulated branch | `Obj/C/Proofs/ObjEmitFaceIndexAppend.lean` |
| **has-prims store** | `emit_face_f_cur_has_prims_store` — the `cur_has_prims = true` byte store shared by both success branches | `Obj/C/Proofs/ObjEmitFaceHasPrims.lean` |
| **`m_mid` / `m_sg` appends** | `emit_face_f_mid_append_refines`, `emit_face_f_sg_append_refines` — `emit_meta_append` instantiated for the remaining two triangulated metadata appends | `Obj/C/Proofs/ObjEmitFaceMidSgAppend.lean` |
| **`m_fv` append** | `emit_face_f_fv_append_refines` — `emit_meta_append` instantiated for the triangulated `m_fv` append with scratch source 1005 | `Obj/C/Proofs/ObjEmitFaceFvAppend.lean` |
| **Triangulated capacity guard** | `emit_face_f_tri_cap_guard` — the `count + arity > cap` guard at the head of the triangulated branch, skipped under `hlim` | `Obj/C/Proofs/ObjEmitFaceCapGuard.lean` |
| **Scratch arity store** | `emit_face_f_scratch_arity_store` — `tobj_size_to_int` writing call followed by the `u32` store into scratch cell 1005 | `Obj/C/Proofs/ObjEmitFaceScratchStore.lean` |
| **Polygon call site** | `emit_face_f_polygon_call_refines` — the `call none` to `tobj_tess_polygon_f` inside `emit_face_f`, with `ExS.call_ignore` for discarded return values | `Obj/C/Proofs/ObjEmitFacePolygonCall.lean` |
| **Ring-fill loop** | `emit_face_f_loop1_all_valid` — loop control flow for the three `f32` ring-position copies, with an explicit per-iteration success hypothesis | `Obj/C/Proofs/ObjEmitFaceRingLoop.lean` |
| **Metadata loop (all appends)** | `emit_face_f_loop3_all_appends` — composes `emit_face_f_meta_iter_refines` with `ExS.loop_decreasing_post` to run the metadata loop to completion | `Obj/C/Proofs/ObjEmitFaceMetaLoopAll.lean` |
| **Validation loop (all valid)** | `emit_face_f_loop0_all_valid` — `emit_face_f_loop0` runs all `arity` corner checks when every corner index is valid, leaving `idx10=1`, `idx11=arity` | `Obj/C/Proofs/ObjEmitFaceTriLoopAll.lean` |
| **Core-copy call site** | `emit_face_core_call_refines` — the `emit_face_core_f` call in `emit_face_f`, with the counter at builder offset 504 (generalized `emit_face_core_f_exs` via `cntOff`) | `Obj/C/Proofs/ObjEmitCoreCall.lean` |
| **Metadata-append loop rule** | `emit_face_f_loop3_refines` — decreasing-loop rule with early return/break for the generated metadata-append loop `emit_face_f_loop3`, ready for `emit_meta_append` instantiation | `Obj/C/Proofs/ObjEmitFaceFanLoop.lean` |
| **Instantiated fan-fallback loop refinement** | `emit_face_f_loop2_fan` — instantiates `emit_face_f_loop2_refines` with the `fanBlock` invariant: the generated fan loop terminates normally and leaves the output block equal to `fanBlock triBlk 0 ntri` with local 25 set to `ntri` | `Obj/C/Proofs/ObjEmitFaceFanFull.lean` |
| **Fan-fallback store bound** | `emit_face_f_fan_store_bound` — `12*k + 4*q + 4 ≤ blk.length` whenever `12*ntri ≤ blk.length`, `k < ntri`, `q < 3`; the arithmetic obligation for each of the three fan stores | `Obj/C/Proofs/ObjEmitFaceFanInst.lean` |
| **Fan-fallback address lemma** | `emit_face_f_fan_addr` — the generated array-index expression of `emit_face_f_loop2` evaluates to `ptr tri (12*k + 4*q)` for `q < 3`, with the `fanBlock` length bound | `Obj/C/Proofs/ObjEmitFaceFanInst.lean` |
| **Fan-fallback loop rule** | `emit_face_f_loop2_refines` + `loop_decreasing_or_brk_post` — a decreasing-loop rule with early break and postcondition for the generated fan-fallback loop `emit_face_f_loop2`, ready to be instantiated with a `fanBlock` invariant | `Obj/C/Proofs/ObjEmitFaceFanLoop.lean` |
| **Triangulated-path guard** | `emit_face_f_tri_guard` — the `triangulate && arity > 3` condition of `emit_face_f` evaluates to true for a builder byte `1` and `arity > 3` | `Obj/C/Proofs/ObjEmitFaceTriGuard.lean` |
| **Triangulated-path loop building block** | `emit_face_f_loop0_invalid_first` — the vertex-validation loop of `emit_face_f` breaks in one iteration with `pos_ok = false` when the first corner has an out-of-range non-negative vertex index | `Obj/C/Proofs/ObjEmitFaceTriLoop.lean` |
| **Full face-emission refinement** | `emit_face_f_refines` — complete MiniC execution of `emit_face_f` on the non-triangulated success path: corners load, `do_tri=false` guard, index-limit check, four statement-position appends (`m_idx`, `m_fv`, `m_mid`, `m_sg`) with propagated vector-header writes, `tobj_size_to_int` scratch store, `cur_has_prims` store and true return | `Obj/C/Proofs/ObjEmitFaceFull.lean` |
| **Metadata-append helper** | `emit_meta_append` — one-element statement-position append into a vector held at an arbitrary builder-block field offset, with a frame condition; reusable for the `m_fv`/`m_mid`/`m_sg` appends in `emit_face_f` | `Obj/C/Proofs/ObjEmitMetaAppend.lean` |
| **Offset-generalized vector refinements** | `tobj_vec_reserve_nogrow_at` and `tobj_vec_append_nogrow_nonnull_at` — the header may sit at any offset `vo` inside a block; cell hypotheses replace the `VecHeader`-at-zero assumption, and the append theorem includes a frame condition for all other blocks | `Obj/C/Proofs/ObjVecReserveNoGrowAt.lean`, `ObjVecAppendNoGrowNonnullAt.lean` |
| **Vector-append refinements (no-grow)** | `tobj_vec_append_nogrow_null` and `tobj_vec_append_nogrow_nonnull` — compose `tobj_size_add`, no-grow reserve, optional `tobj_size_mul`/`tobj_memcpy`, and the final count store; both return true and leave the vector header with `count := count + n` | `Obj/C/Proofs/ObjVecAppendNoGrowNull.lean`, `ObjVecAppendNoGrowNonnull.lean` |
| **Full polygon result-init refinement** | `tobj_tess_result_init_f_refines` — the generated `tobj_tess_result_init_f` body is four growing-prefix stores into a caller block; proven equal to one `splice rblk 0 (encodeLE 8 0 ++ encodeLE 4 0 ++ encodeLE 4 0 ++ encodeLE 4 2)`, with frame and locals postconditions | `Obj/Core/TessInitRefine.lean` |
| **Polygon `TessValid` postcondition** | `tobj_tess_polygon_f_refines` now additionally concludes, for `4 ≤ n`, the existence of triangles `ts` and an output block `out` with `OutCells out 0 ts` and `TessValid n ts`; the caller refinement exposes `s'.mem = sc'.mem` to carry the core's output through the full body | `Obj/Core/PolygonCallerFull.lean`, `Obj/Core/PolygonCallerRefine.lean` |
| **Self-contained full polygon refinement** | `tobj_tess_polygon_f_refines` — applies `core_f_polygon_refines` to discharge the core execution of `tobj_tess_polygon_f_caller_refines`; yields the full-body status and `st < 2^32` for the caller-provided out/scratch path | `Obj/Core/PolygonCallerFull.lean` |
| **Full polygon caller-buffer refinement** | `tobj_tess_polygon_f_caller_refines` — composes the generated prefix (init helper, descriptor guards, field loads, scratch-size call, caller-buffer guard) with a supplied core execution proof; the `hcore` hypothesis is discharged by `core_f_polygon_refines` for each n branch | `Obj/Core/PolygonCallerRefine.lean` |
| **Full polygon invalid-branch refinements** | `tobj_tess_polygon_f_invalid_refines` (null `points`) and `tobj_tess_polygon_f_invalid_n_refines` (`n < 3`) — compose the init-helper call with the generated early-return guards; scope is the invalid branches only, not the caller-buffer/allocator/tessellation paths | `Obj/Core/PolygonFullRefine.lean` |
| **MTL typed C-core bridge** | `mtl_lineIndex_typed_grouping`, `mtl_lineIndex_typed_refines` — the typed fold over the C line index equals the typed fold over `splitLinesCR` and the pure `decodeMtl` grouping | `Obj/Core/MtlBridge.lean` |
| Legacy raw topology projection | `FullScene.toShape` + `splitCorners` (raw `fv`/`idx`/`mid`/`sg` projection; no group/material resolution) | `Obj/Core/FullSceneTopology.lean` |
| Token bridge foundation | `bytesOf`, `tokens_dropWhile_space`, `tokens_cons_nonspace` — first layer relating C byte spans to the pure `tokens` model | `Obj/Core/TokenBridge.lean` |

The capstone's output is the full record stream plus the four derived arrays;
`decodeFullScene` reconstructs every full-scene field from those records.  All
theorems have standard axioms `[propext, Classical.choice, Quot.sound]` (the
projection `gRun_eq_fsGS` needs only `[propext, Quot.sound]`).  The topology
bridge is now proved: `parseM_topo_eq_parseObj` gives the exact
`FullScene.toShapes`/`Obj.parseObj` equality, and
`tobj_core_load_flat_{f,d}_topology` add that equality to both E2E capstones.
The CR-aware theorem `parseM_topo_eq_parseObjCR` uses `parseObjCR` and the
`lineIndexAux_fold_cr` bridge, so it covers bare CR and CRLF with no CRLF-only
hypothesis.  Remaining hypotheses are explicit: accepted lines (`LineTopoOKAt`,
now just `TopoLineOK`: every core directive and corner form is accepted), input
length below `2^31`, and `parseM` success code `0`.  The pure `.mtl`
grouping/loading core is proved in `Obj/Mtl.lean`; `Obj/Core/MtlBridge.lean`
composes the verified C line-index refinement with `lineIndexAux_fold_cr`, so
the C line loop's material grouping is exactly `parseMtlBytesCR`.  The typed
dispatch (`Kd/Ka/Ks/Ke/Kt/Tf/Ns/Ni/d/...`, `Tr`, `illum`, `map_*` options, and
the `Kd` fallback) is modelled in `Obj/MtlTyped.lean`, with numeric payloads
kept as tokens and a pluggable float decoder at the edge; the typed fold over
the C line index is proved equal to the pure grouping.

**Agreed MTL scope (2026-11-26).** The proof obligation is narrowed, by explicit
sign-off, to the token-level grouping/typed core.  The C-refined primitives are
`tobj_core_scan_double` (`scan_double_run`), `tobj_core_reals` (`reals_run`,
which is `read_reals`), `tobj_next_token` (`next_token_some`/`next_token_none`),
and `tobj_build_line_index_core` (`tobj_build_line_index_core_count`); these
compose into `mtl_lineIndex_*`.  The production `parse_mtl_buffer` /
`tobj_parse_mtl_from_memory` bytecode, its arena allocator, dynamic vectors, and
the concrete IEEE float lexer are explicitly out of scope: `c2lean.py` rejects
the pointer subtraction in `intern_rest` and the arena/vector calls, so they are
not in the translated MiniC subset.  The C wrapper that allocates buffers and calls
the flat entry point and the `#ifdef TOBJ_CORRECTLY_ROUNDED` dispatch remain
outside the translated subset.  The old allocator-backed
`tobj_load_obj_from_memory_{f,d}` symbols are no longer public; the
allocation-free `tobj_core_load_flat_{f,d}` entries declared in
`tiny_obj_c.h` are the public API.

Checking: `lake build` (6856 jobs), `python3 tools/c2lean.py --check` = 0, no
`sorry`/`admit`, C suites green, `#print axioms` on the capstones and
`parseM_topo_eq_parseObj` gives the standard three axioms.

**Summary (2026-11-23) — end-to-end parse + tessellation.** This supersedes the
2026-11-20 table below wherever they differ.

| Stage | Key theorem | File |
|---|---|---|
| Parse: `tobj_core_parse` (v/vt/vn/f/l/p/g/o/s/usemtl/mtllib/`vw`) | `parse_run` — result code, record list = `parseM` model, `*nrec`, `*err_line`, output array cells | `Obj/Core/ParseTop.lean` |
| Batch tessellation, float build | `FCtx.faces_capstone` — `tobj_tess_faces_f` returns 0 ⇒ every face's triangles / count / status written as specified (`FacesOK`: triangle `[0,1,2]`, fan, or the polygon core's output) and **every polygon face is a valid tessellation** (`OutCells … ∧ TessValid n`); otherwise −1 | `Obj/Core/TessFinal.lean` |
| Batch tessellation, double build | `FCtx.faces_capstone_d` (same statement for `tobj_tess_faces_d`) | `Obj/Core/TessFinalD.lean` |
| Polygon core (both precisions) | `core_f_polygon_refines`, `core_d_polygon_refines2` — status (< 2³²), frame, and for n ≥ 4 the output cells + `TessValid` | `ObjTessCoreF5.lean`, `ObjTessCoreD5.lean` |
| Satisfiability | `polyNum_pentagon` — the numeric preconditions hold for a concrete pentagon (kernel evaluation of the IEEE-754 model) | `Obj/Core/Witness.lean` |
| Glue: records → tessellator inputs | `face_input_run` (`tobj_core_face_input`: corners / arities / pos-ok), `point_input_run_f`/`_d` (`tobj_core_point_input_{f,d}`), `glue_cells` (the written arrays are the `hAc`/`hQc`/`hCc` cells) | `Obj/Core/Glue.lean`, `Obj/Core/GlueCells.lean` |
| Pipeline | `parse_then_glue` — `tobj_core_parse` then both glue functions, run on each other's output memory; `glue_cells_for_faces` (glue output discharges the tessellator's cell hypotheses, so they are not vacuous for parsed input); `pipeline_faces` | `Obj/Core/Pipeline.lean` |
| Correctly rounded float parser (opt-in, M2b) | `tobj_parse_real_bits_refines` — the C bignum parser refines the model `crParse` (reject / syntax error / `*pend` / `*bits`); `tobj_parse_real_bits_correct` — for an in-range decimal the stored bits are `F64.ofRat (±M·10^e)` (nearest binary64, ties to even); helpers `tobj_cr_convert_run`, `tobj_cr_digit_run`, `tobj_cr_pack_run`, `tobj_cr_quot_run`, `tobj_bn_bitlen_rep`, `tobj_bn_low64_run` | `Obj/Core/CrModel.lean`, `CrScan.lean`, `CrRun.lean`, `CrParseRun.lean`, `CrParseMain.lean` |

What the end-to-end theorems assume (`CapHyp` / `BaseHyp`): the caller's
buffers exist with the documented sizes and are pairwise distinct; all point
coordinates are finite floats and the ring buffer starts with finite cells
(e.g. zeroed); each face fits the ring capacity; scratch ≥ `scratchRef n`;
and `PolyNum` — the core's floating-point intermediates are not NaN — for each
polygon face (stated over the whole ring contents; it depends only on the
face's 3n coordinates, which is not separately proved). The glue that copies
parse records into the tessellator's input arrays is now two verified core
functions (`tobj_core_face_input`, `tobj_core_point_input_{f,d}`); the loader
wrapper in `tiny_obj_c_impl.inc` that allocates the buffers and calls the
verified functions in sequence is not itself verified.

**Floats.** The default build parses numbers bit-exactly as the historical
`tobj_scan_double` (proved against `scanDoubleModel`). Compiling with
`-DTOBJ_CORRECTLY_ROUNDED` routes the numeric part through the proved
correctly rounded parser `tobj_parse_real_bits` (inputs it rejects — more than
200 significant digits — fall back to the default scanner, so the accepted
syntax and cursor are unchanged). The Lean development verifies the default
build (`Gen.lean` is translated without the macro) and, separately, the
correctly rounded parser; the one-line `#ifdef` dispatch is not translated.
A differential test (300k random decimals) shows the flagged build matches
glibc `strtod` bit for bit; `tests/` has a `tester_c_cr` build in `check_c`.

**Two vacuity bugs fixed (2026-11-23).** Before this date the polygon-core
theorems were vacuously true, so earlier rows claiming n ≥ 5 `TessValid`
were not meaningful: (1) `PtsLoad`/`PtsLoadF` demanded an in-bounds load at
`t = ⌊len/elem⌋`, which always fails (fixed to `t*elem + elem ≤ len`);
(2) the f theorems also assumed raw f32 cells = widened f64 values
(`hcell`/`hgb`/`hgb32`, only satisfiable by zeros) — unused, now removed. The
capstones above derive every hypothesis from a concrete memory state, and
`Witness.lean` exhibits satisfying data.

Checking: `lake build` (6792 jobs), `python3 tools/c2lean.py --check`,
`python3 tools/gen_face_arms.py` (regenerates `Obj/Core/TessFacesArms.lean`;
its `rfl` theorems fail if `Gen.lean` drifts), and `#print axioms` on the
capstones gives `[propext, Classical.choice, Quot.sound]`.

Open: none of the planned milestones; remaining trust is listed under
"What is trusted" (translator, MiniC semantics, Lean kernel) plus the
unverified loader wrapper and the `TOBJ_CORRECTLY_ROUNDED` dispatch line.

**Summary (2026-11-20).** This supersedes any older "pending"/"todo" rows below that it contradicts.

| Area | Result | Key theorem(s) / file |
|---|---|---|
| Tessellation `_d`, all n | ring-path memory frame closed; n ≥ 5 proved end to end with `TessValid` output | `core_d_n5_refines` (`ObjTessCoreN5Run.lean`) |
| Tessellation `_f`, all n | n = 3 / 4 / ≥ 5 proved; unified theorem (n ≥ 5 gives `TessValid`) | `core_f_n3_path_full` (`ObjTessCoreF3.lean`), `core_f_n4_path_full`, `core_f_n5_refines`, `core_f_polygon_refines` (`ObjTessCoreF5.lean`) |
| Writer (all 20 bignum/format functions) | C ↔ pure-model refinement: bignum ops, `divmod`, `dec_exp`, `round_digits`, `w2_byte`, `w2_emit`, and the entry point (snprintf contract: returns the full length, writes the first `cap` bytes) | `tobj_bn_divmod_rep`, `tobj_round_digits_rep`, `tobj_w2_emit_rep` (`emitModel`), `tobj_fmt_real_bits_rep` (`fmtOut`), and the `RoundsToStrict` writer bridge `fmtOut_rounds` / `tobj_fmt_real_bits_rounds` — `ObjBn*.lean`, `ObjW2*.lean`, `ObjFmtRealBits.lean`, `ObjFmtRealBridge.lean`, `ObjFmtRealOut.lean` |
| Float round trip | **unconditional**: the 17-digit decimal of any finite binary64 reads back (via `ofRat`) to the same value | `parse_round_trip'`, `ofRat_grid` (`ObjRoundTrip.lean`) |
| Small helpers | `tobj_size_mul/add/to_int`, `tobj_memset`, `tobj_strlen`, `tobj_memcmp`, `tobj_strcmp`; `tobj_skip_bom`, `tobj_next_eol`, `tobj_slice_eq`, `tobj_match_ci`, `ff_reset_elem_{f,d}`, `tobj_material_get_param_{f,d}`; `tobj_arena_block_data`, `tobj_vec_at`, `b_fail_{f,d}`, `cnt_{v,vt,vn}_{f,d}` | `ObjSmallHelpers.lean`, `ObjSkipBom.lean`, `ObjNextEol.lean`, `ObjSliceEq.lean`, `ObjMatchCi.lean`, `ObjFFReset.lean`, `ObjMaterialMain.lean`, `ObjAccessors.lean` |
| C cleanups | `tobj_material_get_param` now calls `tobj_strcmp` instead of an inline copy; `tobj_write.c` no longer uses `<string.h>` (in freestanding builds no object file references `memset`/`memcpy`/`memcmp`/`strcmp`/`strlen`) | `tiny_obj_c_impl.inc`, `tobj_write.c` |

Loader track (approved plan `~/.commandcode/plans/loader-e2e-remaining-proofs.md`):
L0 done (`Obj/LoaderSpec.lean`: `LoadCfg`, `SceneTopology`, `loadObjSpec`,
`loadObjSpec_eq_parseObj`); L2 pure model done (`Obj/C/Proofs/ObjLineIndex.lean`:
`lineIndexAux`, length/entry-bounds/sortedness lemmas); L1 started
(`tobj_vec_init_refines`, `tobj_vec_push_core_refines`).  P6 audit: P6.1 `scanInt_refines_model_at` and P6.2
`core_f_polygon_refines` were already complete; P6.3's naive
`parse_round_trip_strict` is false (binade-boundary counterexample); the
corrected fine-grid form **`parse_round_trip_fine`** is proved in
`Obj/C/Proofs/ObjRoundTrip.lean`: a decimal within `step/2` of a finite binary64
value, where `step ≤ ulp/2`, reads back to that value (covers the writer carry
branch). The integer-level nearestness lemma **`roundRat_min`**
(`Obj/C/Proofs/ObjOfRat.lean`) shows `roundRat p q` is a nearest integer to
`p/q`, the core of the correctly-rounded parser's tie-to-even rule.

All items of the approved P1-P5 plan are complete.  The end-to-end loader
C refinement is **excluded by the approved scope decision** (plan decision 2:
"End-to-end loader: deferred, with precise follow-up scope recorded (P5.3)");
it is not an unfinished plan item.  The delivered loader evidence is the
whole-corpus differential check against the real C loader (64/64 models,
including both 55/74 MB models compared whole) plus the refined line helpers
(`tobj_skip_bom_refines`, `tobj_next_eol_refines`) and the refined face path
(`parse_corner_n_*`, `tess_polygon_core_*`, `emit_face_core_*`).

Recorded loader follow-up scope (plan P5.3; out of scope by decision): the entry point is
`tobj_load_obj_from_memory` (`tiny_obj_c_impl.inc:1544`).  Stage 1 is
`tobj_build_line_index_core` against a pure line-index model (needs
`tobj_skip_bom_refines` / `tobj_next_eol_refines`); stage 2 is an
allocation-free `handle_f`/`emit_face` core whose callees are all proved
(`parse_corner_n_*`, `tobj_tess_polygon_core_*`, `emit_face_core_*`), with
`Obj.parseObj` topology as the output spec; stage 3 needs new semantics
(allocator/arena/`oom`, `tobj_scan_double`, the struct-chasing builder, mtl,
lines/points, free-form, caps, multithreading), so a full E2E statement is a
semantics project.

Gates: `lake build` green (6642 jobs), `c2lean.py --check` 0, no `sorry`/`admit`, standard axioms only; `make -C tests check_c`, `write_tester` and `objdiff` (64 match, 0 differ, 0 skipped) all pass.  `Obj/ParseStream.lean` has its own clean check: `lake env lean Obj/ParseStream.lean` exits 0 with no errors.


| Tier | C code | What is proven | Status |
|---|---|---|---|
| Translator | 94 functions across builder, cursor, index, size, tessellation helpers | c2lean translates the subset it understands and **verifies**; anything outside raises an error rather than guessing | in progress (more helpers need translation) |
| MiniC examples | `tobj_is_space`, `tobj_is_digit`, `tobj_is_pow2`, `fix_index_f`, `emit_face_core_f`, `tobj_size_mul`, `tobj_size_add` | kernel-checked `callFunc` examples (`decide +kernel`), including store-writing functions | done (`Obj/Tests.lean`, `Obj.Tests.ObjMiniC`...`ObjMiniC26`) |
| Invariant proofs | `tobj_is_space` | `tobj_is_space_space` / `tobj_is_space_tab` / `tobj_is_space_other`: for any input in the i8 range the translated code returns 1 iff c is `' '` or `'\t'`, 0 otherwise; no UB, terminates, no state change (`Obj/C/Proofs/ObjIsSpace.lean`, incl. `toInt_i32_wrap_i8` sign-extension helper and `evCast_i8_i32`) | done |
| Invariant proofs | `tobj_is_digit` | `tobj_is_digit_ge` (48 ≤ c ≤ 57 → 1), `tobj_is_digit_lo` (c < 48 → 0), `tobj_is_digit_hi` (57 < c → 0): for any i8-range input the translated code returns 1 iff c is in '0'..'9'; no UB, terminates, no state change (`Obj/C/Proofs/ObjIsDigit.lean`) | done |
| Invariant proofs | `tobj_is_pow2` | `tobj_is_pow2_zero` (0 → 0), `tobj_is_pow2_eight` (8 → 1), `tobj_is_pow2_six` (non-power of two → 0) (`Obj/C/Proofs/ObjIsPow2.lean`) | done |
| Invariant proofs | `fix_index_f` (store-writing control-flow) | `fix_index_f_pos`: for any i32 index `idx > 0`, the translated function stores `idx - 1` at `*out` (little-endian i32), never hits UB, returns 1; `fix_index_f_neg`: for `idx < 0` with `n + idx >= 0` (vertex counts below 2^31), stores `n + idx` (OBJ relative-index semantics), returns 1 (`Obj/C/Proofs/ObjFixIndex.lean`, incl. `toInt_i32_wrap`, `toInt_i64_wrap`, `toInt_i64_wrap_u64` helpers). Together: the translated code computes the correct relative OBJ index for every record of the `*out` buffer. | done |
| Spec ↔ C refinement | `fix_index_f` vs `Obj.resolveIndex` / `storedIndex` (pure spec in `Obj/Spec.lean`) | `fix_index_f_refines` (`Obj/C/Proofs/FixIndexRefines.lean`): for every i32 index and element count below 2^31, the function returns 1 iff the index resolves, and stores `storedIndex` at `*out`; the four case lemmas cover `idx > 0`, `idx = 0`, and negative in/out of range | done |
| Index semantics decision | Positive OBJ indices | `resolveIndex` follows `fix_index`: every positive i32 index resolves to `idx - 1`, even when that value is at least `n`; downstream access validation is responsible for bounds checking | decided |
| Scanner specification | `tobj_scan_int` | Pure `scanInt` / `scanDigits` model in `Obj/Spec.lean`: leading space and tab, optional sign, decimal digits, positive magnitude saturation at `INT_MAX`, and exact success/failure cursor behavior; digit/nondigit step lemmas, exact maximal digit-prefix count, folded magnitude, accumulator/count bounds, and whole-scanner exact value-fold/range/cursor plus failure value/cursor contracts support the loop; `scanInt_delimiter_failure` and its indexed form prove the pure `(false, 0, whitespace-count)` result for a first nonspace non-sign nondigit, regardless of trailing bytes; `scanInt_delimiter_refines_model` pairs that result with the translated `callFunc` failure result for the same buffer, including high bytes, and preserves a valid separate output block while committing only the whitespace cursor. The abstract C `(value, saturated)` update preserves the cap invariant and its fold over a maximal digit prefix computes the same value as the pure saturating fold (`scanCLoopStep_*`, `scanCLoopFold_*`); `scanCLoopFold_scanDigits` connects its initial state `(0, false)` directly to the recursive scanner. Translated `callFunc` results are kernel checked against the model for signed input, tabs, offsets, saturation, empty input, and non-digit failure (`Obj.Tests.ObjMiniC25`). The generated loop body is checked for every digit at accumulator 12, at `214748364` (with results compared directly to `scanCLoopStep`), and after saturation at `INT_MAX`. Range-proved typed i64 multiply/add and ASCII cast/subtract lemmas compose into an `EvE` proof of the generated accumulator expression and an `ExS` proof of its local assignment; `scanLoop_ast_factor` confirms the factored expression is definitionally the one in `Gen.tobj_scan_int_loop0`. `scanLoopStateAt` models an arbitrary byte block and cursor; `scanLoop_load_byte_at` proves an indexed byte loads from that state, and `scanLoop_digit_guard_at` proves the generated short-circuit guard succeeds for an ASCII digit at any cursor below its endpoint. `scanAccumulatorExpr_eval_at`, `scanAccumulatorAssign_exs_at`, and `scanLoop_accumulate_and_saturate_at` lift the arithmetic/cap transition to arbitrary buffers. These compose in `scanLoop_digit_iteration_at`, which proves one complete generated body iteration for any in-range scanner state and ASCII digit, including saturated and unsaturated cases. `scanLoop_takeWhile_digits` and `scanLoop_takeWhile_boundary` connect the explicit invariant to the pure maximal `takeWhile scanDigit` prefix; `scanLoop_takeWhile_count` proves this prefix length is the count returned by pure `scanDigits`. The postcondition form of the decreasing-loop proof preserves the break state. `scanLoop_terminates_takeWhile` proves termination and the final cursor/count relation for arbitrary byte buffers, including signed i8 exits at 128–255; its fold invariant also identifies the final `(value, saturated)` pair with `scanCLoopFold`. The zero-initial-state corollary `scanLoop_terminates_takeWhile_zero` proves the translated digit loop's final value and cursor equal `scanDigits`'s result. The new `scanLoop_digit_guard_state_at`, `scanAccumulatorExpr_eval_state_at`, `scanLoop_accumulate_and_saturate_state_at`, and `scanLoop_digit_iteration_state_at` preserve arbitrary scanner-frame locals through each digit transition. `scanLoopFrameAt`, `scanLoop_terminates_prefix_in_frame`, and `scanLoop_terminates_takeWhile_in_frame` prove termination from a real scanner frame at the maximal digit boundary, with the pure digit count and folded magnitude while retaining caller parameters and sign. `scanInt_successValue_eval_state` proves that the signed i64 magnitude selected after the loop casts to the corresponding wrapped i32 output value. `scanInt_successStores_exs` proves the generated output store, caller-pointer store, and true return compose when given the two store results; `scanInt_successRest_exs` composes those stores with the generated loop and preceding scratch-local initialization statements. The generated leading-space loop has the parallel `scanSkipSpace_terminates_takeWhile` proof, which reaches the maximal space/tab prefix boundary for arbitrary byte buffers (high bytes exit as non-space under signed i8 promotion). `scanIntSuccessPacked_load` and `skipSpacePacked_store_with_output` prove the helper’s packed cursor load and store in the scanner’s two-block layout. `skipSpacePacked_body_with_output` composes those with `scanSkipSpace_terminates_takeWhile`, whose state now accepts a memory frame, proving the full helper body while preserving output block 21. `scanInt_setup_after_whitespace_exs` composes that body with the scanner call and reload of `*pp`, proving local 3 points at the first non-space byte. The newer `scanIntActualPackedMem` layout treats block 20 as the complete packed buffer: `scanInt_actual_output_store` and `scanInt_actual_cursor_store` prove that both success stores are defined and that committing the cursor retains bytes after the pointer cell. `scanInt_successRest_actual_packed_exs`, `scanInt_success_after_framed_loop_actual_packed_exs`, `scanInt_success_after_digit_check_actual_packed_exs`, and `scanInt_success_no_sign_from_cursor_actual_packed_exs` compose a real no-sign success path with no contradictory memory premises. `skipSpacePackedBlock_drop` relates the helper’s packed buffer after the pointer cell to the raw input suffix. `scanInt_success_body_ast` identifies the factored success path with the generated scanner AST, and `scanInt_success_no_sign_after_whitespace_exs` now composes helper call, cursor reload, initial checks, no-sign branch, digit loop, and stores for a raw input whose first non-space byte is a digit. This proves the full no-sign success path, including the committed cursor and output memory. The corresponding signed success path is composed below; the remaining scanner work is to unify the success and failure contracts and extend failure calls to arbitrary starting offsets. Older `scanIntSuccessPackedMem` suffix lemmas still conflate raw and packed buffers and should be retired or repaired before reuse. `Obj.Tests.ObjMiniC28` executes the complete translated `tobj_skip_space` on finite inputs. `Obj.Tests.ObjMiniC29.skipSpacePacked_refines` proves its full body and `callFunc` result symbolically for arbitrary byte buffers under the MiniC 32-bit pointer-offset bound, using one block with the pointer cell at offset 0 and the scanned bytes after it; the body proof is exposed for reuse. `scanInt_whitespaceOnly_fails` composes the symbolic helper body proof into the scanner's all-whitespace early-failure branch from any valid starting offset in the original buffer: it returns false, advances the pointer cell to the endpoint, and preserves a valid separate output block; its pure tuple uses the absolute endpoint cursor. `scanInt_signGuard_at` evaluates the generated optional-sign guard and exposes the individual plus/minus comparisons for any ASCII byte at an arbitrary in-bounds scanner state; `scanInt_signGuard_any_at` extends this to every `UInt8`, including high bytes after signed i8 promotion. `scanInt_signBranch_ast` proves that the modeled branch is definitionally the branch selected from `Gen.tobj_scan_int.body`; `scanInt_signBranch_at` proves a `+` or `-` updates the sign local correctly, advances the cursor, and preserves memory. `scanInt_delimiter_fails` composes the guard at both sign-check points to prove the adjacent non-sign, non-digit failure path for every `UInt8` that is neither `+` nor `-` nor a decimal digit at the first non-space position, including bytes 128–255: sign handling leaves the cursor in place, the translated digit predicate rejects it, the scanner returns false, only the whitespace cursor is committed, and a valid separate output block is preserved. `scanInt_signOnly_end_failure_at` proves that a lone sign at the endpoint takes the generated short-circuit failure check while preserving memory and leaving the output untouched. `scanInt_loneSign_fails` composes this with the symbolic whitespace helper for any all-space/tab prefix followed by `+` or `-`: it returns false and commits the caller pointer just past the whitespace prefix, preserves a valid output block, and includes the pure tuple from `scanInt_lone_sign_failure`; the sign is consumed only by the scanner's local cursor. `scanInt_signDelimiter_fails` covers either optional sign followed by a non-digit byte and any trailing suffix under the MiniC pointer-offset bound: the generated sign branch advances its local cursor, the translated digit predicate rejects the next byte, the failure return leaves `*pp` at the post-whitespace position, a valid output block is preserved, and the theorem includes the pure tuple from `scanInt_sign_nondigit_failure`, confirming the trailing suffix is irrelevant. The actual packed-buffer success proofs now compose the whitespace helper and cursor reload through both no-sign and signed paths from raw bytes, including the digit loop and output/caller-pointer stores (`scanInt_success_no_sign_after_whitespace_exs`, `scanInt_success_sign_after_whitespace_exs`). Each theorem also establishes the corresponding pure `scanInt` success tuple for that input shape (`scanInt_no_sign_success_spec_from_bytes`, `scanInt_signed_success_spec_from_bytes`), now from an arbitrary valid input offset. `scanInt_success_no_sign_after_whitespace_callFunc` and `scanInt_success_sign_after_whitespace_callFunc` lift both body proofs through `callFunc`, including return value and final memory. The success contract is established for every successful input shape, and the failure contract now covers every input whose pure scan fails. `scanInt_delimiter_refines_model` connects the translated and pure results for the first-nonspace delimiter failure. `scanIntFailureShape` classifies the four concrete failure shapes; `scanInt_pure_failure_has_shape` proves every pure failure has one of them, and `scanInt_failure_refines_model` composes the classification with all translated branches to prove the failure `callFunc` result and pure tuple for arbitrary byte inputs under the valid output-block and pointer-offset bounds. `scanInt_failure_refines_model_of_failure` accepts an arbitrary pure false-result tuple and derives its canonical zero value and whitespace cursor. `scanInt_pure_failure_has_shape_at` classifies the suffix after any pure-model starting offset. `scanInt_whitespaceOnly_fails` now proves the translated all-whitespace failure from a nonzero pointer in the original backing block; the sign and delimiter failure branches still need that offset generalization. | success paths by input shape and arbitrary-input failure refinement proved; unified outcome theorem and arbitrary failure offsets remain |
| Spec ↔ C refinement | `tobj_tess_emit`, `tobj_tess_fan` vs `Obj.fanTris` | `emit_exs` (`Obj/C/Proofs/ObjTessEmit.lean`): the translated emit writes one `(a,b,c)` triple at slot `k` of a `u32` array and increments the counter cell, for any block layout satisfying the stated bounds. `tess_fan_refines_spec` (`Obj/C/Proofs/ObjTessFan.lean`): for any `n ≥ 3` the translated fan leaves the output block equal to the original with `triBytes` of every `fanTris n` triangle written from slot `k0` (`fanBlock_eq`), advances the counter by `n-2`, terminates without UB, and leaves all other blocks untouched | done (symbolic, arbitrary buffers) |
| Spec ↔ C refinement | `tobj_memcpy`, `emit_face_core_f` | `memcpy_exs` (`Obj/C/Proofs/ObjMemcpy.lean`): byte loop copies `n` bytes between distinct blocks (`splice dblk doff ((sblk.drop soff).take n)`), returns `dst`, touches nothing else. `emit_face_core_f_exs` (`Obj/C/Proofs/ObjEmitFace.lean`): for any layout satisfying the table/bounds hypotheses (`EfTab`), the translated function returns 1, writes `efBytes` (the selected 12-byte corner records) at `oo + 12*count0`, advances `*out_count` by `3*ntri`, no UB, other blocks untouched; `efBytes_eq_emitTris` identifies the bytes with the pure `Obj.emitTris`; `emit_face_core_f_cap_fail`: capacity overflow returns 0 with memory unchanged. The production `emit_face` now routes its triangulated corner copy through this core | done (symbolic, arbitrary buffers; `_d` variant is textually identical) |
| Spec ↔ C refinement | `tobj_fmt_uint` (writer core, `tobj_write_core.inc`) vs `Obj.decDigits` | `fmt_uint_exs` (`Obj/C/Proofs/ObjFmtUint.lean`): when the digits fit, the translated formatter returns the digit count, writes exactly `decBytes v` (= `decDigits v`) at the buffer offset and touches nothing else; `fmt_uint_fail`: too-small capacity returns 0, memory unchanged; `fmt_uint_scanInt`: the written bytes scan back to the same number through the pure scanner model. `tobj_write.c` uses this core for all integers | done (both digit loops, arbitrary buffers) |
| Spec ↔ C refinement | `tobj_scan_int` in the cursor layout; `parse_corner_n_f` vs `Obj.parseCornerN` | `Obj/C/Proofs/ObjScanIntCursor.lean`: `scan_int_cursor_failure` / `scan_int_cursor_success` (every input and offset agrees with pure `Obj.scanInt`: flag, committed `*pp`, i32 value stored to `*out`, other memory untouched; includes the saturating digit loop `sd_loop` and sign handling). `Obj/C/Proofs/ObjParseCorner.lean`: `parse_corner_n_f_refines` — for counts below 2^31 the C function returns the pure `ok` flag and writes exactly the pure `(vertex, normal, texcoord)` indices (all four forms `v`, `v/vt`, `v//vn`, `v/vt/vn`, malformed and out-of-range included); composes `tobj_cur_init`, the scanner, `fix_index_f_refines` and the optional `/vt`, `/vn` scans. **Both proofs are slice-general:** the cursor end is an arbitrary `e ≤ bytes.length` and the pure scanner/parser read `(bytes.take e)`, so a token held inside a larger input block (not just a dedicated block) is covered; passing `e = bytes.length` recovers the whole-buffer statement | done |
| Differential check | Lean parse model vs C loader | `formal/tools/objdiff.sh` runs `formal/ObjDiff.lean` (now `Obj.parseObjF`) and `tests/obj_dump.c` (tiny_obj_c, no triangulation) on `models/*.obj` and diffs face/index/smoothing-group/shape-name dumps. `Obj/ParseStream.lean` is the executable parser (tail-recursive splitter, payload counts, reversed accumulators) and `parseObjF_eq` proves it produces exactly the `Obj.parseObj` shapes. Result: **64 match, 0 differ, 0 skipped**, including `living_room.obj` (53 MB) and `dragon.obj` (71 MB) compared whole | done (whole corpus) |
| Writer float formatting | `tobj_write_real.inc` | libc-free, allocation-free `double` formatter: exact big-integer scaling, 17 significant digits (the classical binary64 round-trip bound), `%g` layout. Replaces `snprintf("%.17g")`. **Now inside the verified translation unit**: the formatter core was refactored to the established translation shape (no struct assignment, no `(void)` calls, no libc — the `double`-taking wrappers live in `tobj_write.c`), so `c2lean.py` emits all 20 formatter functions (`tobj_bn_zero` … `tobj_fmt_real_bits`, fids 60–79, +71 defs). Also fixed a translator bug found on the way: local-array decay emitted a `Val` where an `Expr` was required. First refinement landed: `tobj_bn_is_zero_refines` (`Obj/C/Proofs/ObjBnIsZero.lean`) — the translated body returns exactly the pure `bnIsZero n d0` on the struct's `n`/`d[0]` cells, pinning the `tobj_bn` layout the rest of the chain uses. Validation: refactor is byte-identical (300 000-double output checksum unchanged), `write_tester` + the other C suites green, 0 round-trip failures | validation done; C↔spec refinement in progress |
| `ofRat` / parser-rounding verification | `Obj/C/Proofs/ObjOfRat.lean` (new, Mathlib) | The C model's rational→binary64 rounding is being verified. Proved: `leShift_spec`/`search_spec`/`floorLog2_spec` (the binary search computes `⌊log₂(p/q)⌋` exactly); `div_rat_eq` + `roundRat_spec_abs` (`|roundRat p q − p/q| ≤ 1/2`, ties to even via `roundRat_tie_even`); pattern decoders `f64Parts_normal`/`f64Rat_normal_pattern`/`f64Parts_sub`/`f64Rat_sub`; and a **complete encode characterization** — `encode_norm_nonneg`, `encode_norm_neg`, `encode_norm_971`, `encode_sub`, `encode_inf_ge`, `encode_inf_carry` decide `F64.encode` on every `ofRat` input range (finite for `E ≤ 970`, finite at `E = 971` iff the significand did not carry, `infBits` for `E ≥ 972`; subnormal `E = −1074` decodes exactly), i.e. IEEE round-to-nearest-even with overflow. Related fix: `F64.encode` now normalizes the `m = 2^53` rounding carry (kernel regression vectors added). Remaining: the `ofRat` assembly (sign/magnitude dispatch) and the nearest-value/`parse_round_trip` theorem | in progress |
| Writer formatting model | `Obj/Real.lean`, `Obj/RealFmt.lean` | pure `f64Parts`/`f64Rat` decode, `DecLit`/`DecLit.value`, `RoundsTo`; kernel-checked decomposition against the C behaviour in `Obj.Tests.FmtReal`. **`RoundsTo.unique`** (strict-separation form; the non-strict form is false — a 17-digit decimal can sit exactly on a binary64 midpoint). **`Obj/RealFmt.lean` (Mathlib-based) proves the 17-digit round-trip theorem end to end**: `ratPow2`/`ratPow10` (`zpow`) positivity/monotonicity, `ulpBits` + `ulpBits_pos`, binade bound `f64Rat_ulp_bound` (any binary64 magnitude ≤ (2^53−1)·ulp), decimal exponent **existence** (`decExp_exists`, via `Nat.log 10 ⌊|v|⌋`) and **uniqueness** (`decExp_unique`), strict uniqueness `RoundsToStrict.unique`, and **`fmtRealModel_rounds`: the nearest 17-digit decimal is strictly within half an ulp** — the binade/decade interaction reduces to the single numeral `2^53 < 10^16`. Zero `sorry` | spec-level round-trip **proved**; the C↔spec link for the 1280-bit bignum formatter stays empirical (`tests/write_tester`) |
| Writer validation | `tobj_write.c` | `tests/write_tester.c` loads, writes, reloads and compares scenes (raw and triangulated, all four corner forms, relative indices, corpus models), checks write idempotence and the Lean example byte-for-byte; build line in the file header; passes under ASan+UBSan | done |
| Unified scanner theorem | `tobj_scan_int` | `scanInt_success_shape` and `scanInt_refines_model` (end of `Obj/Tests.lean`): for any input at offset 0, a single theorem split on the pure `scanInt` flag gives value 0 + whitespace cursor + exact final memory on failure, and the wrapped i32 value + cursor-in-pointer-cell on success | done; `scanInt_refines_model_at` extends it to every start offset (all four failure shapes ported) |
| Spec ↔ C refinement | `tobj_skip_space`, `tobj_next_token` in the loader's cursor-struct layout vs `Obj.nextToken` | `Obj/C/Proofs/ObjNextToken.lean`: `skip_space_exs` (cursor cell ends at `skipStop`), `next_token_none` / `next_token_some` (return value, stored token start/length, cursor at token end, other blocks untouched) and `nextToken_eq` (the offsets are exactly `Obj.nextToken`) for arbitrary byte buffers and start offsets; the cursor end is an arbitrary `e ≤ bytes.length` and the pure side reads `(bytes.take e)` (slice-general); reusable `isSpace_call`, packed-pointer cell load/store lemmas, `tw_inside`/`tw_boundary` | done |
| Token scanner refinement (earlier, finite) | `tobj_next_token` | Pure `nextToken` / `nextTokenBytes` models leading spaces/tabs, maximal non-space run, length, cursor at token end, and no token output on failure; success contracts prove nonempty output, returned start after the leading whitespace prefix, cursor equals start plus length, returned length equals the slice length, and token bytes contain no whitespace. `nextTokenBytes_boundary` proves that when the token ends before the suffix, its next byte is whitespace. Translated executions are kernel checked against the spec for token, whitespace-only input, and nonzero start (`Obj.Tests.ObjMiniC26`). MiniC pointer subtraction models same-block `ptrdiff_t` results and rejects cross-block subtraction; both cases have kernel checks | spec properties and finite examples done; general refinement proof pending |
| Kernel tests | `parse_corner_n_f` (the `v[/vt][/vn]` corner parser) | `Obj.Tests.ObjMiniC24`: eight kernel-checked tokens (`1`, `1/2/3`, `1/2`, `1//3`, `-1/-2/-3`, `0`, out-of-range `5` and `-5`) checked against `Obj.storedIndex` for the stored indices and the return flag | done (tests, not a general proof) |
| Invariant proofs | `fix_index_f` zero and out-of-range cases | `fix_index_f_zero` (0 → stores -1, returns 0), `fix_index_f_oob` (negative index before array start → stores -1, returns 0) (`Obj/C/Proofs/ObjFixIndex.lean`) | done |
| Spec ↔ C refinement | `tobj_orient2d` (float arithmetic) | `tobj_orient2d_refines` (`Obj/C/Proofs/ObjOrient2d.lean`): for any three `double[2]` points held as 16-byte records, the translated body returns exactly the pure bit-level `orient2dGen` = `add(mul(b0-a0, c1-a1), neg(mul(b1-a1, c0-a0)))`, using the correctly-rounded `F64` model. First complete floating-point refinement in the development; the n=3/n=4 branches of `tobj_tess_polygon_core` call this function. Supporting lemmas: `load_f64_at`/`load_f64_splice` (double loads), `index_const0`/`index_const1` (double-array indexing), `evalBin_f64_{add,sub,mul}`, `evalUn_f64_neg` | done (symbolic, arbitrary bit patterns) |
| Spec ↔ C refinement | `tobj_dabs`, `tobj_tess_scale2d` | `tobj_dabs_refines` (`Obj/C/Proofs/ObjDabs.lean`): the translated `x < 0.0 ? -x : x` returns the pure bit-level `dabsBits` for any bit pattern, incl. `dabs(-0.0) = -0.0`. **`tobj_tess_scale2d_refines`** (`Obj/C/Proofs/ObjScale2d.lean`): the translated scan returns `scaleFold g 0 n` (the fold of `f64Max` over `|p2d|`) for a `double[2n]` array, via `ScaleInv` + `ExS.loop_decreasing_post`, and never writes memory; `tobj_tess_scale2d_refines_off` generalises it to arrays at an arbitrary `(block, offset)` (the shape `tobj_tess_polygon_core` passes as `w->p2d`) | done |
| Spec ↔ C refinement | `tobj_tess_project_d` (n=3 projection) | `tobj_tess_project_d_refines` (`Obj/C/Proofs/ObjTessProject.lean`): the whole translated body — centroid, `coordmax` scan (loop 0), Newell normal (loop 1, or the given-normal branch), bbox (loop 3), basis/uv construction, the `is_finite` guard — returns `1` writing `ipBlock` (good normal) or `0` writing `fbBlock` (fallback drop/axis selection), memory otherwise untouched. Composed from per-loop refinements `proj0/1/2/3/4_loop*` | done (symbolic; `_d` family — see the f32 caveat above) |
| Spec ↔ C refinement | `tobj_tess_polygon_core_d` n=3 branch | `n3_then_exs` + `n3_guard_true/false_exs` (`ObjTessProject.lean`): the `n == 3` ite refines — emit `(0,1,2)` at slot `k` (counter cell → `k+1`), then `ar = dabs(orient2d(p0,p1,p2))` (statement-level call, local 14), `scale = tobj_tess_scale2d(w->p2d, n)` (local 15), and the degeneracy status `ar <= scale^2*REL ? 1 : 0` (local 12, `triDegenerate`); guards evaluate `n == 3` via `eq_u32`. Requires `w`/`p2d` blocks disjoint from the out block and from the `&k` cell (1013) | done (branch content; the shared function prefix and `tobj_tess_run2d` remain) |
| Spec ↔ C refinement | `tobj_tess_polygon_core_d` n=4 branch, front half | `n4_pts4_exs`, `n4_orient4_exs`, `n4_d02_d13_exs`, `n4_set17_eps_exs`, `n4_status0_exs` (`ObjTessProject.lean`): the four point pointers, the four `orient2d` diagonal calls (`o012/o023/o123/o130`), the two diagonal tests `d02/d13` (pure spec `quadD`: `|oa|>eps && |ob|>eps && (oa>0)==(ob>0)` on the `f64Key` order), `eps = scale^2*REL`, and `status = 0` | done; the split02 selection chain, the edge/s02/s13 fallback block, and the two-triangle emit selection remain |
| Spec ↔ C refinement | `tobj_tess_polygon_core_d`, all n ≥ 3 | **`core_d_polygon_refines`** (`Obj/C/Proofs/ObjTessCorePolygonFull.lean`): the single theorem covering the three generated branch shapes — dispatch on `n = 3` / `n = 4` / `5 ≤ n` to `core_d_n3_path_full`, `core_d_n4_path_full`, `core_d_n5_path_full`. It takes the union of the three premise sets (they share 65 premises verbatim) and reconciles the returned status expression per branch | done |
| Spec ↔ C refinement | `tobj_tess_polygon_core_d` n ≥ 5 path | **`core_d_n5_path_full`** (`Obj/C/Proofs/ObjTessCoreFinal5Full.lean`): the n-generic prefix through the projection call with the `hP` continuation discharged by `proj_call_scratch` (so the projected point block `projPt gp n1 n2 n3 n B` is real, exactly as in `core_d_n4_path_full`). The `run2d` dispatch stays an explicit `hRun` continuation; the two fan branches instantiate it (`l3_force_fan_core_d_tail_exs`, `l3_projected_zero_reflex_core_d_tail_exs`). Supporting: `scratchRef_ge` (`ObjTessAlign.lean`) — the scratch allocation covers the 32-byte header plus the point region, which the projection needs as a capacity bound | done for the fan dispatch; the ring-clipping branch needs the Loop3 result-block memory frame (see `resume.md`, W1.2) |
| Spec ↔ C refinement | `tobj_tess_run2d` (function 54) | **`tobj_tess_run2d_refines`** (`Obj/C/Proofs/ObjRun2dCallerBridge.lean`): from a caller state holding the projected work block, output allocation, zeroed triangle counter and descriptor/flags cell, the generated function-54 body terminates and writes a `TessValid` triangle list of length `n-2` into the output block (`OutCells out 0 ts`) with the counter left at `n-2`. Covers all three generated dispatch cases: force-fan (low flag bits set), zero-reflex fan, and positive-reflex ear-clipping (via the Loop3 measured classifier + outer invariant); returned status is a `Val` in local 12 | done (semantic triangulation contract for all branches); the local-12 status shape lemma `l3Run2d_local14_shape` is now proved, so the epilogue no longer blocks on it — the remaining `polygon_core_d` n≥5 gap is the ring path's memory frame (see the next row) |
| Semantics | fma (MiniC model) | `Expr.fma` + `F64.fmaBits` in `Obj/C/Semantics.lean`: IEEE-754 `fusedMultiplyAdd` (exact `a*b + c`, one rounding). x86-64 FMA3 `vfmadd*sd` and AArch64 `fmadd` implement the same IEEE operation, so a single model covers both. `c2lean.py` maps `fma`/`__builtin_fma` to `(.fma ...)` and passes `-ffp-contract=off` (clang otherwise contracts on AArch64 but not x86-64). C: `TOBJ_TESS_FMA` (default off) in `tobj_orient2d`/`tobj_tess_signed_area`; default-off path is bit-identical to the original expression. `Obj.Tests.ObjF64` pins ~17 `math.fma` vectors | done (model + opt-in C use) |
| Semantics | `double` arithmetic (MiniC model) | `namespace F64` in `Obj/C/Semantics.lean`: correctly-rounded IEEE-754 binary64 add/sub/mul/div/neg on bit patterns, via exact `Rat` decoding and ties-to-even rounding; IEEE NaN/±inf/±0 rules. `encode` normalizes a rounding carry (`m = 2^53 → 2^52` at `E+1`) so ties at the binade boundary encode the correct value (fixed 2026-11-18; regression vectors `encode false (2^53) 100/970/971`, `ofRat` of `2^153`, `∓2^153`, half-min-subnormal ties). `binF64` and `evalUn .neg` use it; `evalBinInt` dispatches float ops on operand type. `Obj.Tests.ObjF64` pins ~35 vectors by `decide +kernel` (incl. `0.1+0.2`, `1/3`, `2^53+1`, subnormals, overflow, signed zero, the encode boundary, and 10 `tobj_orient2d` corpus values) | done (4 ops + neg; no `fma`/`sqrt`, which the C core does not use) |
| Semantics | `float` arithmetic (binary32 model) | `namespace F32` in `Obj/C/Semantics.lean`: IEEE-754 binary32 decode/round/ops (`addBits`/`subBits`/`mulBits`/`divBits`/`fmaBits`/`negBits`), NaN/±inf/±0 rules, plus exact widening `toF64` and correctly-rounded narrowing `ofF64`. `Ty.f32` (4-byte) with `.f32` load (widens to a `.f64`-carried value) and `.f32` store (narrows). `c2lean.py` maps C `float` to `.f32`; `Gen.lean` is regenerated, so the `_f` loads are real 4-byte reads. `Obj.Tests.ObjF32` pins vectors by `decide +kernel` (`0.1f+0.2f`, `1/3`, `2^24+1` ties-to-even, subnormals, overflow, signed zero, inf/NaN, widening/narrowing, `.f32` load/store) | model + translator + `Gen.lean` done; **the `_f` projection family is now proved end to end** in `Obj/C/Proofs/ObjTessProjectF.lean`: `load_f32_at`/`PtsLoadF`, loops 1–4 (`proj{1,2,3,4}_bodyF_exs`, `proj{1,2,3,4}_loopF`, `proj1_loopF_gen` against the generated `Gen.tobj_tess_project_f_loop1`), the prefix/branch mirrors, the good/fallback bodies, **`tobj_tess_project_f_refines`** and `proj_call_f_exs`, plus `tobj_tess_project_f_body_eq` (`rfl`). Remaining: the `_f` *polygon-core* paths. `tobj_tess_run2d` needs no `_f` twin — its `w->p2d` is `double` in both families |
| Invariant proofs | the rest of the verified core | largely proved as of 2026-11-17: scanner/cursor/index helpers, memcpy/emit/fmt_uint/dabs/scale2d/orient2d/is_finite/project loops 0–4, polygon-core n=3/n=4 branch content and end-to-end paths (`core_d_n4_path_full`, `core_d_n3_path_full`), writer core, and the ear-clipping loop machinery (ring algebra, measured classifier, outer invariant). Remaining: full loader pipeline, complete end-to-end triangulation correspondence, and the `_f` family (see the f32 caveat) | in progress |
| Spec layers | mesh construction, triangulation contract, writer | pure specs and theorems in `Obj/Mesh.lean`, `Obj/Tess.lean`, `Obj/Write.lean` (above), no `sorry`. `Obj/Tess.lean` also specifies the polygon-core small-polygon branches: `polyTri` (n=3), `quadTris split02` (n=4), `polyTris`, with `TessValid` proofs, `polyTris_length`/`polyTris_corners`, and the emission lemmas `emitTris_polyTri`/`emitTris_quad02`/`emitTris_quad13`; kernel-checked tests in `Obj.Tests.ObjTessEmitK` confirm the translated `tobj_tess_emit` writes exactly these bytes | done at spec level; `emit_face_core_f` done; MiniC refinement of `tobj_tess_polygon_core_f` n=3/n=4 is now *unblocked* (f64 arithmetic is modelled) and remains proof work |
| End-to-end | full parser (`tiny_obj_load_*`) & tessellation refine the spec | blocked on spec + on verified-core coverage (allocation-heavy functions still translated only after refactoring into allocation-free cores) | todo |

Alignment with the C source matters: `c2lean.py --check` fails if
`Obj/C/Gen.lean` drifts from `tiny_obj_verified.c`. After changing any of
the 94 C functions, re-run `python3 tools/c2lean.py` and `lake build`.

## Verification-friendly refactorings in C

* `tobj_tess_scratch_size` now includes `tobj_tess_align(sizeof(tobj_tess_work), 16)` in the total so the bound it passes to callers covers the work-struct prefix.
* `tobj_dabs` compares with `0.0` (avoids an unused `IntegralToFloating` path in the translator).
* `tobj_tess_run2d` splits `++guard` into `guard += 1;` for translation.
* `emit_face_core_f/d` (new, `tiny_obj_c_impl.inc`) copies mapped triangle
  corners into a caller-provided output array without allocation or builder
  mutation — same output as the triangulating path of `emit_face`, but a
  translation-sized step.
* `tobj_tess_polygon_core_f/d` (new, `tobj_tess_impl.inc`) is an
  allocation-free variant of `tobj_tess_polygon` taking pre-resolved output
  and scratch buffers; the tessellation pipeline itself remains verified only
  via the pure helpers it calls.
* `tobj_tess_project_f/d` no longer uses a local array for `mn`/`mx`/`span`
  (individual locals instead).
* Full `emit_face_f` / `tobj_tess_polygon_f` remain blocked for MiniC:
  allocation, struct aggregates, address-of locals, function pointers and
  floating-point conversion still require larger translator extensions or
  hand-verified proofs.

## Layout

| File | Contents |
|---|---|
| `Obj/Basic.lean` | `F64` (IEEE-754 doubles as bit patterns, with C comparison semantics), byte strings, index helpers |
| `Obj/Model.lean`, `Validate.lean`, `Safety.lean`, `Glb.lean`, `B64.lean` | **inherited** glTF spec and proofs (kept; still build; not the OBJ loader spec) |
| `Obj/Tess.lean` | pure triangulation contract: `fanTris`, `TessValid` (exactly `n-2` triangles, indices `< n`), `emitTris`; fan validity/distinctness theorems |
| `Obj/Mesh.lean` | pure parse + mesh-construction model: `parseCornerN` (all `v`, `v/vt`, `v//vn`, `v/vt/vn` forms, with relative/out-of-range handling), `tokens`/`splitLines`, `parseTokens`/`parseObj` (v/vt/vn/f/g/o/s/usemtl, `finalize_shape`, optional triangulation). Theorems: `parseCornerN_ok`, `parseCornerN_neg_vertex`, `parseObj_wf` (every emitted shape has `fv.sum = idx.length`, equal per-face array lengths, every face ≥ 3 corners, indices ≥ -1), `emitFace_triangulates` (a valid tessellator turns an n-gon into exactly `n-2` triangle faces). Abstractions (documented in the file): float payloads are raw tokens, no allocator/caps/MT, tessellator is a parameter |
| `Obj/Write.lean` | pure `.obj` writer `writeObj` and its round trip. `decDigits`/`scanInt_decDigits` (decimal formatting reads back through the scanner), `parseCornerN_fmt` (corner formatting round-trips for every writable corner), `parse_write`: `parseObj tess mats false (writeObj mats vs vts vns shapes) = shapes` under explicit well-formedness hypotheses (`ShapeOk`, token validity, material-lookup consistency `MatOk`, indices and smoothing groups below `INT_MAX`). The C writer `tobj_write.c` follows this format (see `tests/write_tester.c`) |
| `Obj/Tests.lean` | kernel-checked regression tests (inherited glTF examples + `Obj.Tests.ObjMiniC`) |
| `Obj/C/Semantics.lean` | MiniC: syntax, values, byte-addressed memory, executable big-step semantics with explicit UB |
| `Obj/C/Gen.lean` | **generated** from `tiny_obj_verified.c` by `tools/c2lean.py` — do not edit |
| `Obj/C/Logic.lean`, `Hoare.lean` | proof rules (`EvE`, `ExS`, total-correctness triples), all derived from the semantics |
| `Obj/C/Lemmas.lean` | arithmetic / byte-encoding lemmas for symbolic execution |
| `Obj/C/Splice.lean` | byte-range rewrite algebra used by the writer (`splice*`, `read_*`, `store_int`) |
| `Obj/C/Proofs/*.lean` | invariant proofs (`ObjIsSpace`: space/tab/other incl. `toInt_i32_wrap_i8`, `evCast_i8_i32`; `ObjIsDigit`: ge/lo/hi; `ObjIsPow2`: zero/eight/six; `ObjFixIndex`: fix_index_f_pos/neg/zero/oob); `FixIndexRefines`: spec refinement; `Obj/Spec.lean`: pure OBJ index spec |
| `CDiff.lean`, `tools/cdiff*.{py,c}` | **inherited** three-way differential driver (glTF-specific; does not apply here) |

## What is trusted

A proof here is a statement about the MiniC semantics of the C source, so
the trusted base is:

* **the Lean kernel**;
* **the MiniC semantics** (`Obj/C/Semantics.lean`). Every operation that is
  undefined in C11 and can occur in the subset is `ub`: signed overflow,
  division by zero, oversized shifts, out-of-object loads, stores and pointer
  arithmetic, reading an uninitialised local. Memory is little-endian and byte
  addressed. Not modelled: strict aliasing, alignment, `volatile`, concurrency;
* **32-bit floats are modelled, but the `_f` family is not proved end to end.**
  `Ty` now has `f32`; `c2lean.py` maps C `float` to `.f32`, so a `_f` load such
  as `(double)pts[i]` is a genuine **4-byte** `.load .f32` that reads a binary32
  value and widens it (`F32.toF64`) to a `.f64`-carried value. `load`/`store`
  handle `.f32` (4 bytes; store narrows via `F32.ofF64`). `float -> double`
  (`FloatingCast`) is still dropped, which is faithful here because the value is
  already widened at the load and the verified core does **no** single-precision
  arithmetic (all `_f` math is `double`, per `tobj_tess.c`). What remains is
  proof work: only the `_f` loop-0 refinement (`proj0_loopF`) and the
  `projNBodyF_ast` AST-identity lemmas are proved against `.f32`; the loops 1–4
  refinements and the end-to-end `tobj_tess_project_f` /
  `tobj_tess_polygon_core_f` theorems are **not** proved (the `_d` family is the
  end-to-end-verified one). `float -> float` narrowing casts and single-precision
  arithmetic would need `FloatingCast`/`evalCast` support;

* **the translator** `tools/c2lean.py` and **clang's front end** (types and
  implicit conversions come from clang's AST; record layouts are measured by
  compiling a probe with the same compiler). The translator rejects anything
  outside the subset instead of guessing;
* **the target**: proofs assume an LP64, little-endian ABI (x86-64,
  AArch64, RISC-V 64 in practice) — the layout the probe measured;
* **the C compiler**: there is no link to compiled machine code.

There is no differential test runner for the OBJ core yet; `lake build`
(kernel-checked examples and proofs) plus `c2lean.py --check` are the
Lean-side validation. The C side is validated by the project's own suites,
which exercise the refactored verified-core code paths:

* `tests/tester_c` (pure C11 loader, acutest) — **SUCCESS: All unit tests have passed.**
* `tests/tess_tester` (tessellator unit/property tests, incl. ASan/UBSan) — **SUCCESS: All unit tests have passed.**
* `tests/tester_c_freestanding` (-ffreestanding, TOBJ_NO_LIBC) — links and exits 0.

### Scanner success-path progress

The packed success store path now has symbolic memory proofs for both writes:
`scanInt_success_output_store` writes the i32 value in block 21 while
preserving block 20, and `scanInt_success_cursor_store` commits the cursor to
the pointer cell in block 20 while preserving the output. The fold lemmas
`scanIntFold_le_cap` and `scanCLoopFold_zero_le_cap` bound the loop accumulator
from its zero initial state. `scanInt_sign_negative_eval_state` evaluates the
generated sign comparison, and `scanInt_successRest_packed_exs` combines the
loop and both stores in the exact success suffix. The framed-loop composition
`scanInt_success_after_framed_loop_packed_exs` derives the final cursor,
magnitude bound, sign/value locals, and packed-memory stores from the general
digit-loop termination theorem. The full wrapper success paths are now composed for both optional-sign
branches and connected to their pure scan tuples. `scanLoop_digit_call_true_at` proves the translated
digit predicate returns true for an in-range ASCII digit;
`scanInt_success_after_digit_check_packed_exs` composes that result with the
false failure guard and the framed loop. `scanInt_success_no_sign_packed_exs`
and `scanInt_success_after_sign_packed_exs` cover the no-sign and consumed-sign
branches through the same success suffix. `scanInt_success_no_sign_from_cursor_packed_exs`
also composes the initial cursor-at-end check and `sign = +1` initialization
with the no-sign success path. The complete whitespace/call setup and the
`scanInt_success_sign_from_cursor_packed_exs` does the same for a consumed `+`
or `-` followed by a digit. The complete failure refinement now covers the
all-whitespace, lone-sign, sign-delimiter, and generic delimiter cases for
arbitrary bytes; the success/failure theorems are not yet unified into one
result theorem.

## Design notes

* Doubles are bit patterns (`F64`) with comparison defined on the bits
  (`F64.key`), so comparisons are decidable and NaN fails every range check,
  exactly as in C.
* Loops in translated functions are hoisted into named `Stmt` definitions
  (`…_loopN`) so proofs can reason about them separately.
* `memcmp`/`strlen` are modelled by `Expr.memcmp`/`Expr.strlen` with their
  C-standard semantics.
* Pointers stored in memory are modelled as the packed pair
  `(block, offset)` in 8 bytes (`ptrPack`/`ptrUnpack`); the verified core
  never round-trips a pointer through integer representation.
* Expression-level calls run in a read-only mode (stores are UB); the
  translator only emits them for functions that do not write memory, and the
  semantics enforces it.

## Capstone status (final)

Verified modular results are complete for the triangulated-path building blocks
and partial prefixes through the polygon call, fan phase, core copy and metadata
suffix. The following named full-function capstones are **not** established:

- `emit_face_f_refines` — covers only the non-triangulated success path. A new
  theorem `emit_face_f_full_refines` covers the entire generated body (both
  branches, with per-step triangulated success hypotheses), but the named
  `emit_face_f_refines` itself has not been replaced by that full theorem.
- `tobj_tess_polygon_f_refines` — covers caller/stack-buffer status and
  `TessValid`; allocator/OOM branches are verified as standalone `AllocOK` /
  `FreeOK` bridges, not composed into the named theorem.

All committed theorems are axiom-clean: `[propext, Classical.choice, Quot.sound]`.

