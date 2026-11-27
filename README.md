# tinyobjloader with Lean 4 formalization

This checkout contains the tinyobjloader C11 source and a Lean 4 formalization
of the OBJ topology pipeline.

## C library

The production C sources remain unchanged:

- `tiny_obj_c.c`, `tiny_obj_c_impl.inc`
- `tobj_tess.c`, `tobj_tess_impl.inc`
- `tobj_write.c`, `tobj_write_core.inc`, `tobj_write_real.inc`
- `tiny_obj_verified.c`

The C test suites and differential loader checks are:

```sh
make -C tests check_c
./tests/write_tester
```

## Lean formalization

`formal/` is an AST-light Lean 4 tree.  It replaces the previous generated
MiniC proof stack, whose deeply nested generated `Stmt.seq` terms caused Lean
OOMs and segfaults during elaboration.

The new tree uses:

- a compact pure OBJ specification;
- a streaming tokenizer/parser with `parseObjF_eq`;
- a full-scene record decoder;
- flat C0 basic blocks with an inductive `Runs` relation;
- explicit byte-memory cell/frame lemmas;
- pure `emit_face_f` and `tobj_tess_polygon_f` contracts.

It does **not** contain the old `Obj/C/Gen.lean` generated AST, `c2lean.py`,
`ExS`/`Hoare` proof stack, or raw-C refinement proofs.  Those were removed by
design to eliminate the repeated OOM failure mode.  Raw C refinement is future
work; the C implementation itself is untouched.

See [`formal/README.md`](formal/README.md) for the module map, proof scope, and
axiom checks.

## Build the Lean formalization

```sh
cd formal
export PATH="$HOME/.elan/bin:$PATH"

systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 \
  sh -c 'LEAN_NUM_THREADS=1 lake build && lake build objdiff'
```

Measured on this checkout:

- 122 jobs including `objdiff`;
- about 11 s wall clock;
- about 0.83 GiB peak RSS;
- no swap, exit 0.

## Formal checks

```sh
cd formal
formal/tools/check.sh
formal/tools/objdiff.sh test.obj
```

`check.sh` builds under the memory cap and rejects:

- `sorry` / `admit`;
- `mc_simp`, `maxHeartbeats`, `maxRecDepth`;
- `native_decide`, `bv_decide`;
- generated-AST unfolding.

`objdiff.sh` compares the pure Lean parser against the C loader dump
(`tests/obj_dump.c`) on an OBJ file.

## Differential model check

The pure Lean parser (`Obj.parseObjF`) and C loader can be compared directly:

```sh
formal/tools/objdiff.sh test.obj
formal/tools/objdiff.sh models/*.obj
```

The C loader retains its existing behavior and tests.
