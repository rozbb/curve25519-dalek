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

`x25519_eq_scalarMul` is `sorry`. So, today, is the extraction it is about — and that second
gap is the one that has to close first. Aeneas cannot translate

    impl Mul<&Scalar> for &MontgomeryPoint

("Can't copy a mutable borrow", `montgomery.rs:488`) and writes `sorry` for its body, and it
does the same for `subtle::ConditionallySelectable::conditional_swap`'s default. Both are on
`x25519`'s path — `x25519 → mul_clamped → Scalar * MontgomeryPoint` is the ladder itself — so
`RustDalekSerial.x25519` currently has no body to prove anything about below `mul_clamped`.
Proving this theorem means first getting a faithful extraction of those two functions; until
then the statement is a placeholder for the claim, not a claim about the Rust.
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
