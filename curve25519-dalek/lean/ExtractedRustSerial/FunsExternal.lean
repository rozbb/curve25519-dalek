import Aeneas
import ExtractedRustSerial.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

/-!
# The foreign functions of the extraction

**This file is hand-written and trusted.** Everything else under `ExtractedRustSerial.` comes
out of `../../extract_rust_to_lean.sh` verbatim; this is the file Aeneas leaves to the user, and
each definition here is an assumption about Rust that a reviewer has to check for themselves.
Aeneas generates a `FunsExternal_Template.lean` next to it with the signatures it expects; the
extraction script deletes it once this file covers them, and `lake build` fails if it stops
covering them.

There is exactly one entry.
-/

open RustDalekSerial

/-- [subtle::black_box]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/subtle-2.6.1/src/lib.rs', lines 224:0-224:36
    Name pattern: [subtle::black_box]

`subtle::black_box` is the identity function. What it actually does is

```rust
unsafe { core::ptr::read_volatile(&input) }
```

— it copies `input` to the stack and reads it back through a raw pointer. The read is
`volatile` so that the compiler may not see through it and specialise on the value; that is the
entire point of the function, and it is why `subtle` uses it to stop `Choice`'s `u8` being
inferred back into a `bool`. It is also why Charon cannot translate it: raw pointers are outside
what it models.

None of that changes the value. `read_volatile` of a freshly written, properly aligned, live
`T: Copy` returns what was written, so the function returns its argument, and it cannot fail.

Modelling it as the identity therefore keeps the value semantics of the Rust exactly, and drops
the part that has no value semantics at all — the optimisation barrier. Nothing proved on top of
this model says anything about the timing of the extracted code. -/
@[rust_fun "subtle::black_box"]
def subtle.black_box {T : Type} (_coremarkerCopyInst : core.marker.Copy T) (input : T) :
    Result T :=
  ok input
