import Proof.Limbs
import Proof.Field
import Proof.FieldMul
import Proof.FieldSquare
import Proof.FieldPow
import Proof.FieldBytes

/-!
# The proof of `TopLevelTheorems.x25519_eq_scalarMul`

Everything under `Proof.` is the correspondence proof itself, built bottom-up:

| Module | |
| --- | --- |
| `Proof.Limbs` | the radix-2^51 limb representation `FieldElement51` uses, and its invariants |
| `Proof.Field` | the extracted field arithmetic: `reduce`, `+`, `-` |
| `Proof.FieldMul` | the extracted field multiplication |
| `Proof.FieldSquare` | the extracted field squaring |
| `Proof.FieldPow` | `pow2k`, `square` and `invert` |
| `Proof.FieldBytes` | `from_bytes` and `to_bytes` |
-/
