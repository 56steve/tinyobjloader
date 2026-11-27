import Lake
open Lake DSL

package «obj» where
  leanOptions := #[]

@[default_target]
lean_lib «Obj» where
  srcDir := "."

/-- Differential driver: pure Lean parse model vs the C loader. -/
lean_exe «objdiff» where
  root := `ObjDiff
