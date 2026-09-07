import Proof

/-!
# X25519: the extracted Rust against the specification

This module is the audit surface. It states the correspondence between `curve25519_dalek`'s
`x25519` function — as `charon`/`aeneas` extracted it into `ExtractedRustSerial`, with no hand
editing — and `scalarMul`, the RFC 7748 specification in `Curve25519.Basic`.

Reading the statement takes one more file. The two sides speak different byte types, and
`ofRustBytes` and `toRustBytes`, defined in `Proof.Translation`, are the translations between
them; they are as much a part of what a reviewer has to check as the theorem below, because a
wrong translation would make it say something other than what it appears to say. That file
checks them against `decodeUCoordinate`, `decodeScalar` and `encodeUCoordinate`. The proof
proper is under `Proof/`, and `Proof.lean` describes its layout.

## What is trusted

Two things around the extraction are trusted rather than proved, and a reviewer has to check
both.

`ExtractedRustSerial.FunsExternal` defines `subtle::black_box`, the one function Charon leaves
foreign, as the identity. That file argues the case.

`../extract_rust_to_lean.sh` extracts the crate with `--no-default-features`, so the `zeroize`
scrub of the ladder's last scalar bit — the one default feature that reaches `x25519` — is not
in the extracted code. It writes to a local that is about to be dropped and does not touch the
returned bytes, so what is proved here holds of the default build too.

Beyond those, `Curve25519.TwistIndependence` is not built: the specification fixes the twisting
parameter to `2`, and that any other nonresidue gives the same function — Theorem 2.1 of
Bernstein's Curve25519 paper — is not needed for the statement below.
-/

open Aeneas.Std

namespace TopLevelTheorems

/-- **`curve25519_dalek::x25519` computes X25519 as RFC 7748 specifies it.**

`x25519 k u` never fails, and the 32 bytes it returns are exactly the ones `scalarMul` gives for
the same u-coordinate and scalar. Note the argument order: the Rust function takes the scalar
first and the u-coordinate second, `scalarMul` the other way round. -/
theorem x25519_eq_scalarMul (k u : Aeneas.Std.Array Aeneas.Std.U8 32#usize) :
    RustDalekSerial.x25519 k u = .ok (toRustBytes (scalarMul (ofRustBytes u) (ofRustBytes k))) := by
  obtain ⟨r, hr, c, hc, hval⟩ := eq_ok_of_spec (Field.x25519_spec k u)
  exact hr.trans
    (congrArg _ (Field.bytesVal_inj (hval.trans (ladder_eq_scalarMul u k c hc))))

end TopLevelTheorems
