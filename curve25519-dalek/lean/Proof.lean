import Proof.Limbs
import Proof.Field
import Proof.FieldMul
import Proof.FieldSquare
import Proof.FieldPow
import Proof.FieldBytes
import Proof.Swap
import Proof.Ladder
import Proof.LadderLoop
import Proof.Constants
import Proof.Kummer
import Proof.LadderMath
import Proof.LadderSpec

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
| `Proof.Swap` | `subtle`'s constant-time conditional swap, on `u64`, `FieldElement51` and `ProjectivePoint` |
| `Proof.Ladder` | `differential_add_and_double` and `ladder_step` |
| `Proof.LadderLoop` | `Scalar::bit`, and the 255-step ladder loop |
| `Proof.Constants` | `ZERO`, `ONE`, the projective identity, and `clamp_integer` |

## The curve layer

| Module | |
| --- | --- |
| `Proof.Kummer` | the x-line of a Montgomery-shaped Weierstrass curve: the doubling and differential-addition identities, and the u-line where curve and twist coincide |
| `Proof.LadderMath` | `xStep` against those identities, and where it can degenerate |
| `Proof.LadderSpec` | the ladder loop's invariant: representatives of `m • P₀` and `(m+1) • P₀` |

Everything in the field layer is stated the same way: the represented element (`fp`, the value
in `BaseField`) is what it should be, and the limbs are still small enough (`Bnd k`) for
whatever operation comes next. The size discipline is the crate's own: a reduced limb is
`< 2^52`, `+` of two such is `< 2^53`, and `mul`/`square` assert their inputs are `< 2^54`.
`2^255 = 19` is used in exactly three places — the carry out of the top limb in `reduce`, the
ten high partial products in `mul`, and the same two in `square_limbs`.

## What is missing

Two things, one small and one large.

**`FieldElement51::to_bytes`.** Proved, but parked in `Proof/FieldToBytes.lean.wip` because the
assembled proof does not build in a reasonable time; that file says what to try. Everything
above the ladder — `as_affine`, `&Scalar * &MontgomeryPoint`, `x25519` itself — waits on it,
but only as plumbing.

**The mathematics.** `Proof.LadderLoop.ladderLoop` is the ladder as arithmetic in `BaseField`.
What has to be shown is that it computes the u-coordinate of `n • P`, where `P` is the point
with the given u-coordinate on Curve25519 *or* on its quadratic twist, and `n` is the clamped
scalar — including the exceptional cases (`u = 0`, points of order 2, a vanishing `W`). That is
Bernstein's Theorem 2.1, and against mathlib's `WeierstrassCurve.Affine.Point` it means
building x-only arithmetic from scratch: projective `xDBL`/`xADD`, their correctness relative
to the group law, the ladder invariant, and the cofactor argument that the clamping supports.
This is by far the largest remaining piece, and it is not a small addition to what is here.
-/
