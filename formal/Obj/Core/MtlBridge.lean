import Obj.Mtl
import Obj.MtlTyped
import Obj.Core.LineCR
import Obj.Core.TopologyBridge
import Obj.Core.Reals
import Obj.C.Proofs.ObjLineIndex
/-!
# Explicit `.mtl` C-core bridge

The production `.mtl` parser (`parse_mtl_buffer`) is not itself in the
translated MiniC subset: it allocates through the arena, maintains dynamic
vectors, scans floats, and parses texture options.  The part that determines
*material grouping* (which material owns which `key value` line) is, however,
exactly the C line loop:

* build the line index with `tobj_build_line_index_core`;
* tokenize each line with `tobj_next_token`;
* skip blank/comment lines;
* `newmtl` finalizes the current material and starts a new one;
* every other `key value` line is attached to the current material.

The verified `tobj_build_line_index_core_count` already produces precisely
`lineIndexAux blk (skipBomVal ...) len`.  `lineIndexAux_fold_cr` then aligns
those line spans with the CR-aware splitter (`CRLF` is one separator, a lone
`CR` is a separator).  This module composes the two facts into an explicit
bridge: the grouping computed by the C line loop is the pure
`parseMtlBytesCR` model, with no CRLF-only assumption.

Typed fields (`Kd`, `Ns`, ...) and texture filenames remain abstract, matching
the pure `Obj.Mtl` core.

## Agreed scope (2026-11-26)

By explicit sign-off the MTL obligation is narrowed to this token-level
grouping/typed core.  The translated C primitives are `tobj_core_scan_double`
(`scan_double_run`), `tobj_core_reals` (`reals_run`, the `read_reals` loop),
`tobj_next_token` (`next_token_some`/`next_token_none`), and
`tobj_build_line_index_core` (`tobj_build_line_index_core_count`).  Full
`parse_mtl_buffer`/`tobj_parse_mtl_from_memory` bytecode refinement is out of
scope because `c2lean.py` rejects the pointer subtraction in `intern_rest` and
the arena/vector machinery; those are not in the translated MiniC subset.
-/
namespace Obj

/-- CR/LF-aware raw `.mtl` decoder. -/
def parseMtlBytesCR (input : RawBytes) : List MtlMaterial :=
  decodeMtl ((splitLinesCR input).map tokens)

end Obj

namespace Obj.Core
open Obj Obj.C.Proofs

/-- Folding the `.mtl` grouping step over the C line index is the same as
    folding it over the CR-aware splitter. -/
theorem mtl_lineIndex_fold (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length) :
    ((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl mtlStep MtlState.empty =
      (((splitLinesCR (bytesOf blk i len)).map tokens).foldl mtlStep MtlState.empty) :=
  lineIndexAux_fold_cr blk i len hi he mtlStep (by intro s; exact mtlStep_empty s)
    MtlState.empty

/-- **Explicit `.mtl` core bridge.**  The material grouping produced by the C
    line loop (whose line index is `lineIndexAux`, as proved by
    `Obj.C.Proofs.tobj_build_line_index_core_count`) is exactly the pure
    CR/LF-aware `parseMtlBytesCR` model. -/
theorem mtl_lineIndex_materials (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length) :
    decodeMtl ((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))) =
      parseMtlBytesCR (bytesOf blk i len) := by
  unfold decodeMtl parseMtlBytesCR
  exact congrArg MtlState.materials (mtl_lineIndex_fold blk i len hi he)

/-- The C `tobj_core_reals` loop (`reals_run`) writes at most its requested
    count.  This is the arity used by the typed numeric fields. -/
theorem mtl_read_reals_c_arity (blk : Obj.C.Block) (n q e : Nat) :
    (realsM blk n q e).1.length ≤ n :=
  realsM_len blk n q e

theorem typedStep_nil (s : TypedState) : typedStep s [] = s := by
  simp [typedStep, mtlStmt]

/-- **Typed `.mtl` C-core bridge.**  The typed material fold over the C line
    index matches the typed fold over the CR-aware splitter, so the typed
    field model inherits the same line-boundary semantics. -/
theorem mtl_lineIndex_typed_grouping (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length) :
    ((((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl typedStep TypedState.empty).grouping) =
      ((((splitLinesCR (bytesOf blk i len)).map tokens).foldl typedStep TypedState.empty).grouping) :=
  congrArg TypedState.grouping
    (lineIndexAux_fold_cr blk i len hi he typedStep typedStep_nil TypedState.empty)

/-- The typed fold over the C line index has the pure grouping of `decodeMtl`. -/
theorem mtl_lineIndex_typed_refines (blk : Obj.C.Block) (i len : Nat) (hi : i ≤ len)
    (he : len ≤ blk.length) :
    ((((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))).foldl typedStep TypedState.empty).grouping) =
      decodeMtl ((lineIndexAux blk i len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))) :=
  typed_grouping_eq_decodeMtl _

/-- The bridge specialised to the production BOM-skipped MTL buffer. -/
theorem mtl_buffer_bridge (blk : Obj.C.Block) (len : Nat) (he : len ≤ blk.length) :
    decodeMtl ((lineIndexAux blk (bomSkip blk len) len).map
        (fun p => tokens (bytesOf blk p.1 (p.1 + p.2)))) =
      parseMtlBytesCR (bytesOf blk (bomSkip blk len) len) :=
  mtl_lineIndex_materials blk (bomSkip blk len) len (bomSkip_le blk len) he

end Obj.Core
