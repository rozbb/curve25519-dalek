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

/-!
# The proof of `TopLevelTheorems.x25519_eq_scalarMul`

Everything under `Proof.` is the correspondence proof, built bottom-up from the extracted Rust.

## The field layer

| Module | |
| --- | --- |
| `Proof.Limbs` | the radix-2^51 limb representation `FieldElement51` uses, and its invariants |
| `Proof.Field` | `reduce`, `+`, `-` |
| `Proof.FieldMul` | `mul` |
| `Proof.FieldSquare` | `square_limbs` |
| `Proof.FieldPow` | `square`, `pow2k`, `pow22501`, `invert` |
| `Proof.FieldBytes` | `from_bytes` and `to_bytes` |
| `Proof.Swap` | `subtle`'s constant-time conditional swap |
| `Proof.Ladder` | the combined double-and-differential-add |
| `Proof.LadderLoop` | scalar bits, and the 255-step ladder loop |
| `Proof.Constants` | `ZERO`, `ONE`, the projective identity, and `clamp_integer` |

Everything in the field layer is stated the same way: the represented element (`fp`, the value in
`BaseField`) is what it should be, and the limbs are still small enough (`Bnd k`) for whatever
operation comes next. The size discipline is the crate's own: a reduced limb is `< 2^52`, `+`
of two such is `< 2^53`, and `mul`/`square` assert their inputs are `< 2^54`.

## What is still missing

The ladder itself — `differential_add_and_double`, `ladder_step`, the 255-iteration loop,
`as_affine`, the scalar clamping — and, underneath it, the mathematics: that the Montgomery
ladder computes the u-coordinate of `n • P` for the point with that u-coordinate on the curve
*or* on its quadratic twist. That last part is Bernstein's Theorem 2.1 and is by far the
largest remaining piece.
-/
