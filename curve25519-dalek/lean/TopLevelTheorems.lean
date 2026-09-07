import Curve25519
import ExtractedRustSerial

/-!
# X25519: the extracted Rust against the specification

This module is the audit surface. It states the correspondence between `curve25519_dalek`'s
`x25519` function — as `charon`/`aeneas` extracted it into `ExtractedRustSerial`, with no hand
editing — and `scalarMul`, the RFC 7748 specification in `Curve25519.Basic`.

The two sides speak different byte types: the extracted code passes Rust's `[u8; 32]`, which
Aeneas models as `Aeneas.Std.Array Aeneas.Std.U8 32#usize`, while the specification takes
`Vector UInt8 32`. `ofRustBytes` and `toRustBytes` below are the (mutually inverse) translations,
and they are part of what a reviewer has to check: a wrong translation would make the theorem
say something other than what it appears to say.

## What is not yet true

`x25519_eq_scalarMul` is `sorry`, and that is now the only thing standing here.

The extraction underneath it is complete: every function on `x25519`'s path — the Montgomery
ladder included — came out of Aeneas with a body, and `RustDalekSerial.x25519` uses no axiom
beyond Lean's own. What the theorem says about the Rust is therefore a real claim about the
Rust; it is simply unproved.

Two things around the extraction are trusted rather than proved, and a reviewer has to check
both.

`ExtractedRustSerial.FunsExternal` defines `subtle::black_box`, the one function Charon leaves
foreign, as the identity. That file argues the case.

`../extract_rust_to_lean.sh` extracts the crate with `--no-default-features`, so the `zeroize`
scrub of the ladder's last scalar bit — the one default feature that reaches `x25519` — is not
in the extracted code. It writes to a local that is about to be dropped and does not touch the
returned bytes, so what is proved here holds of the default build too.
-/

open Aeneas.Std

namespace TopLevelTheorems

/-- A 32-byte Rust array, read as the byte vector the specification takes. -/
def ofRustBytes (a : Aeneas.Std.Array Aeneas.Std.U8 32#usize) : Vector UInt8 32 :=
  Vector.ofFn fun i => (a.val.map fun b => UInt8.ofNat b.val).getD i.val 0

/-- A specification byte vector, written back as the 32-byte Rust array the extracted code
returns. -/
def toRustBytes (v : Vector UInt8 32) : Aeneas.Std.Array Aeneas.Std.U8 32#usize :=
  Aeneas.Std.Array.make 32#usize (v.toList.map fun b => ⟨b.toBitVec⟩) (by simp)

/-- **`curve25519_dalek::x25519` computes X25519 as RFC 7748 specifies it.**

`x25519 k u` never fails, and the 32 bytes it returns are exactly the ones `scalarMul` gives for
the same u-coordinate and scalar. Note the argument order: the Rust function takes the scalar
first and the u-coordinate second, `scalarMul` the other way round. -/
theorem x25519_eq_scalarMul (k u : Aeneas.Std.Array Aeneas.Std.U8 32#usize) :
    RustDalekSerial.x25519 k u = .ok (toRustBytes (scalarMul (ofRustBytes u) (ofRustBytes k))) := by
  sorry

end TopLevelTheorems
