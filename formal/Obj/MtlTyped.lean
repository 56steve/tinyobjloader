import Obj.Mtl
/-!
# Typed `.mtl` field model

This module models the typed part of the C `parse_mtl_buffer` loop that the
pure `Obj.Mtl` core deliberately leaves abstract:

* `read_reals` for `Ka/Kd/Ks/Ke/Kt/Tf` (three values) and
  `Ns/Ni/d/Pr/Pm/Ps/Pc/Pcr/aniso/anisor` (one value);
* `Tr` as the complement of `d`;
* `illum` as an integer scan;
* `parse_texopt` for `map_*`, `bump`, `disp`, `refl`, `norm` (leading
  `-option` flags with their argument tokens, then the filename);
* `kd_seen` and the `apply_kd_default` (diffuse `0.6`) fallback.

Numeric payloads are kept as raw tokens; a pluggable `parseFloat`/`parseInt`
decoder is supplied at the edge, so IEEE float lexing is not hard-coded in the
proof.  The grouping projection (`TypedState.grouping`) is proved equal to the
pure `decodeMtl`, so the typed model refines the verified grouping core rather
than replacing it.
-/
namespace Obj

/-! ### Scalar and texture payloads -/

/-- A scalar payload.  `Tr` stores the complement so the C `1 - tr` rule is
    explicit and can be discharged by the numeric decoder. -/
inductive ScalarVal where
  | raw (t : RawBytes)
  | complement (t : RawBytes)
  deriving DecidableEq, Repr

/-- A texture reference: the leading option flags (with their argument
    tokens) and the filename.  Mirrors the C `parse_texopt` result. -/
structure TextureSpec where
  options : List (RawBytes × List RawBytes)
  filename : RawBytes
  deriving DecidableEq, Repr

/-- Typed material fields as filled by the C dispatch. -/
structure MtlFields where
  ambient : List RawBytes := []
  diffuse : List RawBytes := []
  specular : List RawBytes := []
  emission : List RawBytes := []
  transmittance : List RawBytes := []
  shininess : Option RawBytes := none
  ior : Option RawBytes := none
  dissolve : Option ScalarVal := none
  illum : Option RawBytes := none
  roughness : Option RawBytes := none
  metallic : Option RawBytes := none
  sheen : Option RawBytes := none
  clearcoatThickness : Option RawBytes := none
  clearcoatRoughness : Option RawBytes := none
  anisotropy : Option RawBytes := none
  anisotropyRotation : Option RawBytes := none
  textures : List (RawBytes × TextureSpec) := []
  deriving DecidableEq, Repr

/-! ### Texture options (`parse_texopt`) -/

/-- Number of following tokens consumed by a texture option flag, matching the
    C `parse_texopt` argument handling. -/
def texOptArity (flag : RawBytes) : Nat :=
  if flag = kw "-o" ∨ flag = kw "-s" ∨ flag = kw "-t" then 3
  else if flag = kw "-mm" then 2
  else if flag = kw "-blendu" ∨ flag = kw "-blendv" ∨ flag = kw "-clamp" then 1
  else if flag = kw "-bm" ∨ flag = kw "-boost" ∨ flag = kw "-texres" then 1
  else if flag = kw "-imfchan" ∨ flag = kw "-type" ∨ flag = kw "-colorspace" then 1
  else 0

def isOptFlag (t : RawBytes) : Bool := t.head? = some 45

/-- Consume leading `-option` tokens (and their fixed argument count), then the
    remaining tokens are the filename (trimmed and re-joined as `mtlRest`).
    `fuel` is the token count, so the recursion is structural. -/
def parseTexoptGo : Nat → List (RawBytes × List RawBytes) → List RawBytes →
    List (RawBytes × List RawBytes) × RawBytes
  | 0, acc, ts => (acc, mtlRest ts)
  | _ + 1, acc, [] => (acc, [])
  | n + 1, acc, t :: rest =>
      if isOptFlag t then
        parseTexoptGo n (acc ++ [(t, rest.take (texOptArity t))])
          (rest.drop (texOptArity t))
      else (acc, mtlRest (t :: rest))

/-- Parse `[-options ...] filename`. -/
def parseTexopt (ts : List RawBytes) : TextureSpec :=
  let r := parseTexoptGo ts.length [] ts
  { options := r.1, filename := r.2 }

@[simp] theorem parseTexopt_nil : parseTexopt [] = ⟨[], []⟩ := rfl

/-- A non-option leading token is the filename. -/
theorem parseTexopt_filename (t : RawBytes) (rest : List RawBytes) (h : isOptFlag t = false) :
    parseTexopt (t :: rest) = ⟨[], mtlRest (t :: rest)⟩ := by
  simp [parseTexopt, parseTexoptGo, h]

/-- An unknown option flag consumes no arguments and continues. -/
theorem parseTexoptGo_unknown (n : Nat) (acc : List (RawBytes × List RawBytes))
    (flag : RawBytes) (rest : List RawBytes)
    (hflag : isOptFlag flag = true) (h0 : texOptArity flag = 0) :
    parseTexoptGo (n + 1) acc (flag :: rest) =
      parseTexoptGo n (acc ++ [(flag, [])]) rest := by
  simp [parseTexoptGo, hflag, h0]

example :
    parseTexopt [kw "-s", kw "1", kw "1", kw "1", kw "tex.png"] =
      ⟨[(kw "-s", [kw "1", kw "1", kw "1"])], kw "tex.png"⟩ := by decide

example :
    parseTexopt [kw "-clamp", kw "on", kw "wood.png"] =
      ⟨[(kw "-clamp", [kw "on"])], kw "wood.png"⟩ := by decide

/-! ### Field classification and update -/

inductive MtlFieldKind where
  | ka | kd | ks | ke | kt | ns | ni | d | tr | illum
  | pr | pm | ps | pc | pcr | aniso | anisor
  | mapKa | mapKd | mapKs | mapNs | mapD | bump | disp | refl | norm
  | mapPr | mapPm | mapPs | mapKe
  | other
  deriving DecidableEq, Repr

/-- Classify an `.mtl` key exactly as the C dispatch chain does. -/
def fieldKind (k : RawBytes) : MtlFieldKind :=
  if k = kw "Ka" then .ka
  else if k = kw "Kd" then .kd
  else if k = kw "Ks" then .ks
  else if k = kw "Ke" then .ke
  else if k = kw "Kt" ∨ k = kw "Tf" then .kt
  else if k = kw "Ns" then .ns
  else if k = kw "Ni" then .ni
  else if k = kw "d" then .d
  else if k = kw "Tr" then .tr
  else if k = kw "illum" then .illum
  else if k = kw "Pr" then .pr
  else if k = kw "Pm" then .pm
  else if k = kw "Ps" then .ps
  else if k = kw "Pc" then .pc
  else if k = kw "Pcr" then .pcr
  else if k = kw "aniso" then .aniso
  else if k = kw "anisor" then .anisor
  else if k = kw "map_Ka" then .mapKa
  else if k = kw "map_Kd" then .mapKd
  else if k = kw "map_Ks" then .mapKs
  else if k = kw "map_Ns" then .mapNs
  else if k = kw "map_d" then .mapD
  else if k = kw "map_bump" ∨ k = kw "map_Bump" ∨ k = kw "bump" then .bump
  else if k = kw "disp" then .disp
  else if k = kw "refl" then .refl
  else if k = kw "norm" then .norm
  else if k = kw "map_Pr" then .mapPr
  else if k = kw "map_Pm" then .mapPm
  else if k = kw "map_Ps" then .mapPs
  else if k = kw "map_Ke" then .mapKe
  else .other

/-- Apply one typed field update.  Vector fields take up to three tokens,
    scalar fields take the first token. -/
def applyFieldKind (f : MtlFields) : MtlFieldKind → List RawBytes → MtlFields
  | .ka, args => { f with ambient := args.take 3 }
  | .kd, args => { f with diffuse := args.take 3 }
  | .ks, args => { f with specular := args.take 3 }
  | .ke, args => { f with emission := args.take 3 }
  | .kt, args => { f with transmittance := args.take 3 }
  | .ns, args => { f with shininess := args.head? }
  | .ni, args => { f with ior := args.head? }
  | .d, args => { f with dissolve := (args.head?).map ScalarVal.raw }
  | .tr, args => { f with dissolve := (args.head?).map ScalarVal.complement }
  | .illum, args => { f with illum := args.head? }
  | .pr, args => { f with roughness := args.head? }
  | .pm, args => { f with metallic := args.head? }
  | .ps, args => { f with sheen := args.head? }
  | .pc, args => { f with clearcoatThickness := args.head? }
  | .pcr, args => { f with clearcoatRoughness := args.head? }
  | .aniso, args => { f with anisotropy := args.head? }
  | .anisor, args => { f with anisotropyRotation := args.head? }
  | .mapKa, args => { f with textures := f.textures ++ [(kw "map_Ka", parseTexopt args)] }
  | .mapKd, args => { f with textures := f.textures ++ [(kw "map_Kd", parseTexopt args)] }
  | .mapKs, args => { f with textures := f.textures ++ [(kw "map_Ks", parseTexopt args)] }
  | .mapNs, args => { f with textures := f.textures ++ [(kw "map_Ns", parseTexopt args)] }
  | .mapD, args => { f with textures := f.textures ++ [(kw "map_d", parseTexopt args)] }
  | .bump, args => { f with textures := f.textures ++ [(kw "bump", parseTexopt args)] }
  | .disp, args => { f with textures := f.textures ++ [(kw "disp", parseTexopt args)] }
  | .refl, args => { f with textures := f.textures ++ [(kw "refl", parseTexopt args)] }
  | .norm, args => { f with textures := f.textures ++ [(kw "norm", parseTexopt args)] }
  | .mapPr, args => { f with textures := f.textures ++ [(kw "map_Pr", parseTexopt args)] }
  | .mapPm, args => { f with textures := f.textures ++ [(kw "map_Pm", parseTexopt args)] }
  | .mapPs, args => { f with textures := f.textures ++ [(kw "map_Ps", parseTexopt args)] }
  | .mapKe, args => { f with textures := f.textures ++ [(kw "map_Ke", parseTexopt args)] }
  | .other, _ => f

@[simp] theorem fieldKind_ka : fieldKind (kw "Ka") = MtlFieldKind.ka := by decide
@[simp] theorem fieldKind_kd : fieldKind (kw "Kd") = MtlFieldKind.kd := by decide
@[simp] theorem fieldKind_ks : fieldKind (kw "Ks") = MtlFieldKind.ks := by decide
@[simp] theorem fieldKind_ke : fieldKind (kw "Ke") = MtlFieldKind.ke := by decide
@[simp] theorem fieldKind_kt : fieldKind (kw "Kt") = MtlFieldKind.kt := by decide
@[simp] theorem fieldKind_tf : fieldKind (kw "Tf") = MtlFieldKind.kt := by decide
@[simp] theorem fieldKind_ns : fieldKind (kw "Ns") = MtlFieldKind.ns := by decide
@[simp] theorem fieldKind_ni : fieldKind (kw "Ni") = MtlFieldKind.ni := by decide
@[simp] theorem fieldKind_d : fieldKind (kw "d") = MtlFieldKind.d := by decide
@[simp] theorem fieldKind_tr : fieldKind (kw "Tr") = MtlFieldKind.tr := by decide
@[simp] theorem fieldKind_illum : fieldKind (kw "illum") = MtlFieldKind.illum := by decide
@[simp] theorem fieldKind_mapKd : fieldKind (kw "map_Kd") = MtlFieldKind.mapKd := by decide

def applyField (f : MtlFields) (k : RawBytes) (args : List RawBytes) : MtlFields :=
  applyFieldKind f (fieldKind k) args

@[simp] theorem applyField_ka (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Ka") args = { f with ambient := args.take 3 } := by
  unfold applyField
  rw [fieldKind_ka]
  rfl

@[simp] theorem applyField_kd (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Kd") args = { f with diffuse := args.take 3 } := by
  unfold applyField
  rw [fieldKind_kd]
  rfl

@[simp] theorem applyField_ks (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Ks") args = { f with specular := args.take 3 } := by
  unfold applyField
  rw [fieldKind_ks]
  rfl

@[simp] theorem applyField_ke (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Ke") args = { f with emission := args.take 3 } := by
  unfold applyField
  rw [fieldKind_ke]
  rfl

@[simp] theorem applyField_kt (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Kt") args = { f with transmittance := args.take 3 } := by
  unfold applyField
  rw [fieldKind_kt]
  rfl

@[simp] theorem applyField_tf (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Tf") args = { f with transmittance := args.take 3 } := by
  unfold applyField
  rw [fieldKind_tf]
  rfl

@[simp] theorem applyField_ns (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Ns") args = { f with shininess := args.head? } := by
  unfold applyField
  rw [fieldKind_ns]
  rfl

@[simp] theorem applyField_ni (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Ni") args = { f with ior := args.head? } := by
  unfold applyField
  rw [fieldKind_ni]
  rfl

@[simp] theorem applyField_d (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "d") args = { f with dissolve := (args.head?).map ScalarVal.raw } := by
  unfold applyField
  rw [fieldKind_d]
  rfl

@[simp] theorem applyField_tr (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "Tr") args =
      { f with dissolve := (args.head?).map ScalarVal.complement } := by
  unfold applyField
  rw [fieldKind_tr]
  rfl

@[simp] theorem applyField_illum (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "illum") args = { f with illum := args.head? } := by
  unfold applyField
  rw [fieldKind_illum]
  rfl

@[simp] theorem applyField_mapKd (f : MtlFields) (args : List RawBytes) :
    applyField f (kw "map_Kd") args =
      { f with textures := f.textures ++ [(kw "map_Kd", parseTexopt args)] } := by
  unfold applyField
  rw [fieldKind_mapKd]
  rfl

@[simp] theorem applyField_unknown (f : MtlFields) (k : RawBytes) (args : List RawBytes)
    (h : fieldKind k = .other) : applyField f k args = f := by
  unfold applyField
  rw [h]
  rfl

/-- Typed `Kd` keeps at most three value tokens and leaves the other fields
    untouched. -/
theorem applyField_kd_preserves_textures (f : MtlFields) (args : List RawBytes) :
    (applyField f (kw "Kd") args).textures = f.textures := by
  simp

/-- Numeric arity used by the C `read_reals` calls: three for colour /
    transmittance vectors, one for scalar fields, zero for texture/unknown. -/
def fieldArity : MtlFieldKind → Nat
  | .ka => 3 | .kd => 3 | .ks => 3 | .ke => 3 | .kt => 3
  | .ns => 1 | .ni => 1 | .d => 1 | .tr => 1 | .illum => 1
  | .pr => 1 | .pm => 1 | .ps => 1 | .pc => 1 | .pcr => 1 | .aniso => 1 | .anisor => 1
  | _ => 0

theorem head?_take_one (args : List RawBytes) : (args.take 1).head? = args.head? := by
  cases args <;> rfl

/-- A numeric field update reads exactly `fieldArity` tokens, matching the C
    `read_reals(c, dst, n)` loop. -/
theorem applyFieldKind_numeric_take (f : MtlFields) (k : MtlFieldKind)
    (args : List RawBytes) (h : fieldArity k ≠ 0) :
    applyFieldKind f k args = applyFieldKind f k (args.take (fieldArity k)) := by
  cases k <;> simp_all [fieldArity, applyFieldKind, List.take_take, head?_take_one]

/-! ### Numeric decoding at the edge -/

/-- Decode a scalar payload with a pluggable float parser. -/
def ScalarVal.decode (parse : RawBytes → Option Float) : ScalarVal → Option Float
  | .raw t => parse t
  | .complement t => (parse t).map (fun x => 1 - x)

theorem ScalarVal.decode_complement (parse : RawBytes → Option Float) (t : RawBytes) :
    ScalarVal.decode parse (.complement t) = (parse t).map (fun x => 1 - x) := rfl

/-- `read_reals`: take at most `n` tokens and decode the ones present. -/
def readReals (parse : RawBytes → Option Float) (n : Nat) (args : List RawBytes) :
    List Float :=
  ((args.take n).map parse).filterMap id

theorem readReals_length_le (parse : RawBytes → Option Float) (n : Nat)
    (args : List RawBytes) : (readReals parse n args).length ≤ n := by
  unfold readReals
  have h1 : ((args.take n).map parse).length ≤ n := by
    rw [List.length_map, List.length_take]; omega
  have h2 : (List.filterMap id ((args.take n).map parse)).length ≤
      ((args.take n).map parse).length := List.length_filterMap_le _ _
  omega

/-- `readReals` only inspects the first `n` tokens. -/
theorem readReals_take (parse : RawBytes → Option Float) (n : Nat) (args : List RawBytes) :
    readReals parse n args = readReals parse n (args.take n) := by
  simp [readReals, List.take_take]

/-! ### Typed materials and grouping -/

/-- A typed material pairs the pure grouping payload with decoded fields. -/
structure TypedMaterial where
  base : MtlMaterial
  fields : MtlFields
  deriving DecidableEq, Repr

/-- The `apply_kd_default` fallback: with a diffuse texture but no `Kd`, C sets
    diffuse to `0.6 0.6 0.6` at the finalization boundary. -/
def MtlFields.applyKdDefault (f : MtlFields) (kdSeen : Bool) : MtlFields :=
  if kdSeen = false ∧ f.textures.any (fun kv => kv.1 = kw "map_Kd") then
    { f with diffuse := [kw "0.6", kw "0.6", kw "0.6"] }
  else f

def TypedMaterial.applyKdDefault (m : TypedMaterial) (kdSeen : Bool) : TypedMaterial :=
  { m with fields := m.fields.applyKdDefault kdSeen }

@[simp] theorem TypedMaterial.applyKdDefault_base (m : TypedMaterial) (kdSeen : Bool) :
    (m.applyKdDefault kdSeen).base = m.base := rfl

structure TypedState where
  done : List TypedMaterial
  current : Option TypedMaterial
  kdSeen : Bool
  deriving Repr

def TypedState.empty : TypedState := ⟨[], none, false⟩

/-- The pure grouping state underlying a typed state. -/
def TypedState.toMtl (s : TypedState) : MtlState :=
  ⟨s.done.map TypedMaterial.base, s.current.map TypedMaterial.base⟩

/-- Raw grouping projection: the list of `(name, raw params)` materials. -/
def TypedState.grouping (s : TypedState) : List MtlMaterial := s.toMtl.materials

/-- Auxiliary tokens after a directive key. -/
def argTokens (ts : List RawBytes) : List RawBytes :=
  match ts with
  | [] => []
  | _ :: rest => rest

/-- One typed step, sharing the exact classification of `mtlStep`. -/
def typedStep (s : TypedState) (ts : List RawBytes) : TypedState :=
  match mtlStmt ts with
  | .ignore => s
  | .newmtl n =>
      { done := s.done ++ (s.current.map (fun m => m.applyKdDefault s.kdSeen)).toList
        current := some { base := { name := n, params := [] }, fields := {} }
        kdSeen := false }
  | .param k v =>
      match s.current with
      | none => s
      | some m =>
          { s with current := some { m with
              base := { m.base with params := m.base.params ++ [(k, v)] }
              fields := applyField m.fields k (argTokens ts) } }

/-- Finalize the last material with the same `apply_kd_default` rule. -/
def TypedState.finalize (s : TypedState) : TypedState :=
  { done := s.done ++ (s.current.map (fun m => m.applyKdDefault s.kdSeen)).toList
    current := none
    kdSeen := s.kdSeen }

/-- Typed decode of a tokenized `.mtl` file. -/
def decodeMtlTyped (lines : List (List RawBytes)) : List TypedMaterial :=
  (lines.foldl typedStep TypedState.empty).finalize.done

theorem TypedState.grouping_eq_materials (s : TypedState) :
    s.grouping = s.toMtl.materials := rfl

/-- A typed step has exactly the grouping of the pure step. -/
theorem typedStep_toMtl (s : TypedState) (ts : List RawBytes) :
    (typedStep s ts).toMtl = mtlStep s.toMtl ts := by
  unfold typedStep mtlStep
  cases h : mtlStmt ts with
  | ignore => simp [h]
  | newmtl n =>
      simp [h, TypedState.toMtl, TypedMaterial.applyKdDefault_base, List.map_append,
        Option.toList_map]
  | param k v =>
      simp only [h]
      cases hc : s.current with
      | none => simp [hc, TypedState.toMtl]
      | some m =>
          simp [hc, TypedState.toMtl, Option.toList_map]

/-- Folding typed steps projects to folding pure steps. -/
theorem foldl_typed_toMtl (lines : List (List RawBytes)) (s : TypedState) :
    (lines.foldl typedStep s).toMtl = lines.foldl mtlStep s.toMtl := by
  induction lines generalizing s with
  | nil => rfl
  | cons ts rest ih =>
      simp only [List.foldl_cons]
      rw [ih, typedStep_toMtl]

theorem finalize_toMtl (s : TypedState) :
    s.finalize.toMtl = ⟨s.toMtl.materials, none⟩ := by
  unfold TypedState.finalize TypedState.toMtl MtlState.materials
  simp [List.map_append, Option.toList_map]

theorem finalize_done_map (s : TypedState) :
    s.finalize.done.map TypedMaterial.base = s.toMtl.materials := by
  unfold TypedState.finalize TypedState.toMtl MtlState.materials
  simp [List.map_append, Option.toList_map]

/-- **Typed model preserves the pure grouping core.**  Projecting each typed
    material to its `(name, raw params)` pair recovers `decodeMtl` exactly,
    for every tokenized `.mtl` file. -/
theorem decodeMtlTyped_grouping (lines : List (List RawBytes)) :
    (decodeMtlTyped lines).map TypedMaterial.base = decodeMtl lines := by
  unfold decodeMtlTyped decodeMtl
  have hfold := foldl_typed_toMtl lines TypedState.empty
  rw [show TypedState.empty.toMtl = (MtlState.empty : MtlState) from rfl] at hfold
  rw [← hfold]
  exact finalize_done_map (lines.foldl typedStep TypedState.empty)

/-- The typed fold's grouping projection is the pure `decodeMtl` grouping. -/
theorem typed_grouping_eq_decodeMtl (lines : List (List RawBytes)) :
    (lines.foldl typedStep TypedState.empty).grouping = decodeMtl lines := by
  unfold decodeMtl
  have h := foldl_typed_toMtl lines TypedState.empty
  rw [show TypedState.empty.toMtl = (MtlState.empty : MtlState) from rfl] at h
  rw [← h]
  rfl

/-! ### Concrete typed decoding examples -/

example :
    (decodeMtlTyped ((splitLines (kw "newmtl red\nKd 0.1 0.2 0.3\nNs 10\n")).map tokens)).map
        (fun m => (m.base.name, m.fields.diffuse, m.fields.shininess)) =
      [(kw "red", [kw "0.1", kw "0.2", kw "0.3"], some (kw "10"))] := by decide

example :
    (decodeMtlTyped ((splitLines (kw "newmtl m\nTr 0.25\n")).map tokens)).map
        (fun m => m.fields.dissolve) =
      [some (ScalarVal.complement (kw "0.25"))] := by decide

example :
    (decodeMtlTyped ((splitLines (kw "newmtl m\nmap_Kd tex.png\n")).map tokens)).map
        (fun m => (m.fields.diffuse, m.fields.textures)) =
      [([kw "0.6", kw "0.6", kw "0.6"],
        [(kw "map_Kd", ⟨[], kw "tex.png"⟩)])] := by decide

example :
    (decodeMtlTyped ((splitLines (kw "newmtl m\nTf 1 2 3\n")).map tokens)).map
        (fun m => m.fields.transmittance) = [[kw "1", kw "2", kw "3"]] := by decide

end Obj
