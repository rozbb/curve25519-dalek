import Proof.Limbs
import Proof.Field
import Proof.FieldMul
import Proof.FieldSquare
import Proof.FieldPow
import Proof.FieldBytes
import Proof.FieldToBytes
import Proof.Swap
import Proof.Ladder
import Proof.LadderLoop
import Proof.Constants
import Proof.Bits
import Proof.Kummer
import Proof.LadderMath
import Proof.LadderSpec
import Proof.X25519
import Proof.ScalarMul

/-!
# The proof of `TopLevelTheorems.x25519_eq_scalarMul`

Everything under `Proof.` is the correspondence proof, built bottom-up from the extracted Rust.
It is **not finished**: what is here reduces `curve25519_dalek::x25519` to an explicit
computation in `BaseField`, and what is missing is the mathematics that identifies that
computation with `scalarMul`.

## The field layer

| Module | |
| --- | --- |
| `Proof.Limbs` | the radix-2^51 limb representation `FieldElement51` uses, and its invariants |
| `Proof.Field` | `reduce`, `+`, `-` |
| `Proof.FieldMul` | `mul` |
| `Proof.FieldSquare` | `square_limbs` |
| `Proof.FieldPow` | `square`, `pow2k`, `pow22501`, `invert` |
| `Proof.FieldBytes` | `from_bytes` |
| `Proof.FieldToBytes` | `to_bytes` |
| `Proof.Swap` | `subtle`'s constant-time conditional swap, on `u64`, `FieldElement51` and `ProjectivePoint` |
| `Proof.Ladder` | `differential_add_and_double` and `ladder_step` |
| `Proof.LadderLoop` | `Scalar::bit`, and the 255-step ladder loop |
| `Proof.Constants` | `ZERO`, `ONE`, the projective identity, and `clamp_integer` |
| `Proof.Bits` | bytes against bits: `Scalar::bit` is a bit of the little-endian value |

## The curve layer

| Module | |
| --- | --- |
| `Proof.Kummer` | the x-line of a Montgomery-shaped Weierstrass curve: the doubling and differential-addition identities, and the u-line where curve and twist coincide |
| `Proof.LadderMath` | `xStep` against those identities, and where it can degenerate |
| `Proof.LadderSpec` | the ladder loop's invariant: representatives of `m • P₀` and `(m+1) • P₀` |
| `Proof.X25519` | `as_affine`, `&Scalar * &MontgomeryPoint`, and `x25519` itself |
| `Proof.ScalarMul` | the loop's answer against RFC 7748's `n • P`, on the curve and on the twist |

Everything in the field layer is stated the same way: the represented element (`fp`, the value
in `BaseField`) is what it should be, and the limbs are still small enough (`Bnd k`) for
whatever operation comes next. The size discipline is the crate's own: a reduced limb is
`< 2^52`, `+` of two such is `< 2^53`, and `mul`/`square` assert their inputs are `< 2^54`.
`2^255 = 19` is used in exactly three places — the carry out of the top limb in `reduce`, the
ten high partial products in `mul`, and the same two in `square_limbs`.

## What is missing

The plumbing above the ladder: `as_affine`, `&Scalar * &MontgomeryPoint`, `x25519` itself, and
the translation between the extracted byte arrays and the specification's `Vector UInt8 32`.

The mathematics is done. `Proof.LadderSpec.ladderLoop_affine` says the loop computes the
u-coordinate of `m • P₀` for the base point `P₀` on the twist by `d` — and Curve25519 itself is
the twist by `1`, so the same statement covers both sides of the curve/twist split. The
exceptional cases are all handled: the point at infinity and the points of order two go through
`kap`'s projective `(1 : 0)`, and the one genuinely degenerate base point, `u = 0`, is treated
separately in `ladderLoop_flat`. No cofactor or point-counting argument was needed — the
ladder's exceptional set turns out to be pinned down by an elementary order-four argument.
-/
