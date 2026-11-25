import Obj.Mesh
/-!
# CR-aware line splitting

The legacy pure `Obj.splitLines` splits on LF and strips one trailing CR.  The
verified C core instead treats every CR as a line ending and consumes CRLF as a
single separator.  `splitLinesCR` below is the direct recursive specification
used by the next line-index bridge; it preserves the trailing empty line before
normalization, matching `splitBy`/`splitByTR` convention.
-/
namespace Obj

/-- Accumulator version of CR-aware splitting.  CRLF is consumed as one
    separator; a lone CR is a separator; LF is a separator. -/
def splitLinesCRGo : RawBytes → RawBytes → List RawBytes → List RawBytes
  | [], cur, acc => cur.reverse :: acc
  | 13 :: 10 :: rest, cur, acc => splitLinesCRGo rest [] (cur.reverse :: acc)
  | 13 :: rest, cur, acc => splitLinesCRGo rest [] (cur.reverse :: acc)
  | 10 :: rest, cur, acc => splitLinesCRGo rest [] (cur.reverse :: acc)
  | c :: rest, cur, acc => splitLinesCRGo rest (c :: cur) acc

/-- CR-aware line splitting: every CR is an EOL, CRLF is one separator. -/
def splitLinesCR (bs : RawBytes) : List RawBytes :=
  (splitLinesCRGo bs [] []).reverse

@[simp] theorem splitLinesCR_nil : splitLinesCR [] = [[]] := rfl

example : splitLinesCR [97, 10, 98, 10] = [[97], [98], []] := by decide
example : splitLinesCR [97, 13, 10, 98, 10] = [[97], [98], []] := by decide
example : splitLinesCR [97, 13, 98, 10] = [[97], [98], []] := by decide
example : splitLinesCR [97, 13, 13, 10, 98] = [[97], [], [98]] := by decide

end Obj
