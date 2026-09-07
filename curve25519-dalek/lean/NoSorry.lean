import TopLevelTheorems

/-!
# The build's `sorry` check

`lake build` builds this module last, and elaborating it fails — and so fails the build — if any
declaration in this project's own modules is proved or defined with `sorry`.

## What counts

The check walks every declaration of every module under `Curve25519`, `ExtractedRustSerial`, `Proof` and
`TopLevelTheorems`, and flags the ones whose type or value mentions `sorryAx`. That is exactly
the set of `sorry`s written in this project's source.

`sorry`s in the dependencies are deliberately not flagged. The Aeneas Lean backend defines some
of its builtins with `sorry` — `Aeneas.Std.Slice` and `Aeneas.Std.StringIter` both do, and their
`declaration uses 'sorry'` warnings scroll past on every build — and nothing here can fix those.
A declaration of ours that merely *calls* one of them is therefore not flagged either: only a
`sorry` in our own text is. Whether the extracted code reaches an Aeneas builtin that is `sorry`
is a separate question, and one `#print axioms` answers; see `TopLevelTheorems`.

The scope is what `lake build` builds, which is `TopLevelTheorems` and its import closure. The
known-answer tests are built by `lake test`, not by this, so a `sorry` in `Curve25519.Tests` or
`KnownAnswerTests` would not be caught here.
-/

open Lean

namespace NoSorry

/-- The module roots that count as this project's own source, as opposed to a dependency's. -/
def ownRoots : Array Name := #[`Curve25519, `ExtractedRustSerial, `Proof, `TopLevelTheorems, `NoSorry]

/-- Is `m` a module of this project rather than of one of its dependencies? -/
def isOwnModule (m : Name) : Bool :=
  ownRoots.any fun root => root == m || root.isPrefixOf m

/-- Every declaration in this project's own modules whose type or value mentions `sorryAx`,
paired with the module it is declared in. A declaration that only *references* a `sorry`ed
constant from a dependency does not mention `sorryAx` itself, and so is not listed. -/
def ownSorries (env : Environment) : Array (Name × Name) := Id.run do
  let mut out := #[]
  for i in [0 : env.header.moduleNames.size] do
    let some mod := env.header.moduleNames[i]? | continue
    unless isOwnModule mod do continue
    let some data := env.header.moduleData[i]? | continue
    for c in data.constNames do
      let some ci := env.find? c | continue
      if ci.type.hasSorry || ((ci.value? (allowOpaque := true)).map Expr.hasSorry).getD false then
        out := out.push (mod, c)
  return out

end NoSorry

run_cmd do
  let offenders := NoSorry.ownSorries (← Lean.getEnv)
  unless offenders.isEmpty do
    let listing := offenders.toList.map fun (mod, c) => m!"\n  {c}  ({mod})"
    Lean.throwError m!"this project's own source uses `sorry` in {offenders.size} \
      declaration(s):{MessageData.joinSep listing ""}\n\n\
      `sorry`s in the Aeneas builtins are not counted; these are ours. Prove them, or drop the \
      declaration, or — if the gap is meant to stand — say so in `NoSorry.lean` and exempt it \
      there explicitly."
