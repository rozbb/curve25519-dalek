import Proof.FieldToBytes
import Proof.Bits

/-!
# From the ladder loop to `x25519`

The plumbing above the loop: `as_affine` dehomogenises and writes the bytes, `&Scalar *
&MontgomeryPoint` sets the loop up and undoes its last conditional swap, and `x25519` clamps the
scalar first. After this module the whole extracted function is one statement about `BaseField`
arithmetic, with no `Result` monad left in it.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Field

/-- The value a `FieldElement51` stands for, as a natural number in `[0, p)`. -/
theorem fp_val (a : FieldElement51) : (fp a).val = eval a % p := by
  rw [fp]; exact ZMod.val_natCast p (eval a)

/-- `as_affine` divides out the projective factor and writes the result. -/
theorem as_affine_spec (P : montgomery.ProjectivePoint) (hU : Bnd 52 P.U) (hW : Bnd 52 P.W) :
    montgomery.ProjectivePoint.as_affine P
      ⦃ r => bytesVal r = (fp P.U * (fp P.W)⁻¹).val ⦄ := by
  unfold montgomery.ProjectivePoint.as_affine
  step with invert_spec P.W (Bnd.to54 hW) as ⟨ w, hw, hwb ⟩
  step with mul_spec P.U w (Bnd.to54 hU) (Bnd.to54 hwb) as ⟨ u, hu, hub ⟩
  step with to_bytes_spec u hub as ⟨ a, ha ⟩
  rw [ha, ← fp_val u, hu, hw]

/-- The base field element the extracted code reads 32 little-endian bytes into: the top bit is
masked off, as RFC 7748's `decodeUCoordinate` also does. -/
noncomputable def uOf (b : Std.Array Std.U8 32#usize) : BaseField :=
  ((bytesVal b % 2 ^ 255 : Nat) : BaseField)

/-- `&Scalar * &MontgomeryPoint`: run the ladder over the scalar's bits, undo the last
conditional swap, and dehomogenise. -/
theorem mont_mul_spec (self : montgomery.MontgomeryPoint) (n : scalar.Scalar) :
    Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul self n
      ⦃ r => bytesVal r = (Kummer.readout (ladderLoop (bitAt n.bytes) (uOf self) 255
          ((1, 0), (uOf self, 1)) false)).val ⦄ := by
  unfold Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul
  step with from_bytes_spec self as ⟨ au, hau, haub ⟩
  have hfau : fp au = uOf self := by rw [fp, hau, uOf]
  have haub' : Bnd 52 au := haub.mono (by norm_num)
  step with identity_spec as ⟨ x0, hx0U, hx0W, bx0U, bx0W ⟩
  step with one_spec as ⟨ one, hone, bone ⟩
  step with mul_loop_spec 255 n au x0 ⟨au, one⟩ false 255#usize rfl (by norm_num)
    bx0U bx0W haub' bone haub' as ⟨ y0, y1, pb, heq, b0, b1, b2, b3 ⟩
  rw [hx0U, hx0W, hone, hfau] at heq
  rw [← heq]
  simp only [Kummer.readout]
  cases pb with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    step as ⟨ i, hi ⟩
    rw [Std.UScalar.eq_imp i 0#u8 (by rw [hi]; rfl)]
    step with choice_from0 as ⟨ c, hc ⟩
    rw [hc]
    step with pp_cswap0 y0 y1 as ⟨ q0, q1, hq0, hq1 ⟩
    rw [hq0]
    exact as_affine_spec y0 b0 b1
  | true =>
    simp only [if_true]
    step as ⟨ i, hi ⟩
    rw [Std.UScalar.eq_imp i 1#u8 (by rw [hi]; rfl)]
    step with choice_from1 as ⟨ c, hc ⟩
    rw [hc]
    step with pp_cswap1 y0 y1 as ⟨ q0, q1, hq0, hq1 ⟩
    rw [hq0]
    exact as_affine_spec y1 b2 b3

/-- The little-endian value of the clamped scalar: the low three bits of the first byte
cleared, the top bit of the last byte cleared and the next one set. -/
def clampedVal (b : Std.Array Std.U8 32#usize) : Nat :=
  (byteAt b 0 &&& 248) + byteAt b 1 * 2 ^ 8 + byteAt b 2 * 2 ^ 16 + byteAt b 3 * 2 ^ 24 +
  byteAt b 4 * 2 ^ 32 + byteAt b 5 * 2 ^ 40 + byteAt b 6 * 2 ^ 48 + byteAt b 7 * 2 ^ 56 +
  byteAt b 8 * 2 ^ 64 + byteAt b 9 * 2 ^ 72 + byteAt b 10 * 2 ^ 80 + byteAt b 11 * 2 ^ 88 +
  byteAt b 12 * 2 ^ 96 + byteAt b 13 * 2 ^ 104 + byteAt b 14 * 2 ^ 112 + byteAt b 15 * 2 ^ 120 +
  byteAt b 16 * 2 ^ 128 + byteAt b 17 * 2 ^ 136 + byteAt b 18 * 2 ^ 144 + byteAt b 19 * 2 ^ 152 +
  byteAt b 20 * 2 ^ 160 + byteAt b 21 * 2 ^ 168 + byteAt b 22 * 2 ^ 176 + byteAt b 23 * 2 ^ 184 +
  byteAt b 24 * 2 ^ 192 + byteAt b 25 * 2 ^ 200 + byteAt b 26 * 2 ^ 208 + byteAt b 27 * 2 ^ 216 +
  byteAt b 28 * 2 ^ 224 + byteAt b 29 * 2 ^ 232 + byteAt b 30 * 2 ^ 240 +
  ((byteAt b 31 &&& 127) ||| 64) * 2 ^ 248

/-- `clamp_integer` produces exactly that value. -/
theorem clamp_val (b : Std.Array Std.U8 32#usize) :
    scalar.clamp_integer b ⦃ r => bytesVal r = clampedVal b ⦄ := by
  refine WP.spec_mono (clamp_spec b) ?_
  intro r hr
  simp only [bytesVal, clampedVal,
    hr 0 (by norm_num),
    hr 1 (by norm_num),
    hr 2 (by norm_num),
    hr 3 (by norm_num),
    hr 4 (by norm_num),
    hr 5 (by norm_num),
    hr 6 (by norm_num),
    hr 7 (by norm_num),
    hr 8 (by norm_num),
    hr 9 (by norm_num),
    hr 10 (by norm_num),
    hr 11 (by norm_num),
    hr 12 (by norm_num),
    hr 13 (by norm_num),
    hr 14 (by norm_num),
    hr 15 (by norm_num),
    hr 16 (by norm_num),
    hr 17 (by norm_num),
    hr 18 (by norm_num),
    hr 19 (by norm_num),
    hr 20 (by norm_num),
    hr 21 (by norm_num),
    hr 22 (by norm_num),
    hr 23 (by norm_num),
    hr 24 (by norm_num),
    hr 25 (by norm_num),
    hr 26 (by norm_num),
    hr 27 (by norm_num),
    hr 28 (by norm_num),
    hr 29 (by norm_num),
    hr 30 (by norm_num),
    hr 31 (by norm_num),
    if_true]
  norm_num

/-- Clamping clears the low three bits. -/
theorem and248_mod_eight (x : Nat) : (x &&& 248) % 8 = 0 := by
  rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.and_two_pow_sub_one_eq_mod,
    show (2 : Nat) ^ 3 - 1 = 7 from rfl, Nat.and_assoc, show (248 : Nat) &&& 7 = 0 from rfl,
    Nat.and_zero]

/-- Clamping clears the top bit and sets the next one, so the value is a 255-bit number. -/
theorem clampedVal_top (x : Nat) : (x &&& 127) ||| 64 < 128 :=
  Nat.or_lt_two_pow (n := 7)
    (by rw [show (127 : Nat) = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by norm_num))
    (by norm_num)

theorem clampedVal_lt (b : Std.Array Std.U8 32#usize) : clampedVal b < 2 ^ 255 := by
  have h0 : byteAt b 0 &&& 248 ≤ 248 := Nat.and_le_right
  have h31 := clampedVal_top (byteAt b 31)
  have b1 := byteAt_lt b 1
  have b2 := byteAt_lt b 2
  have b3 := byteAt_lt b 3
  have b4 := byteAt_lt b 4
  have b5 := byteAt_lt b 5
  have b6 := byteAt_lt b 6
  have b7 := byteAt_lt b 7
  have b8 := byteAt_lt b 8
  have b9 := byteAt_lt b 9
  have b10 := byteAt_lt b 10
  have b11 := byteAt_lt b 11
  have b12 := byteAt_lt b 12
  have b13 := byteAt_lt b 13
  have b14 := byteAt_lt b 14
  have b15 := byteAt_lt b 15
  have b16 := byteAt_lt b 16
  have b17 := byteAt_lt b 17
  have b18 := byteAt_lt b 18
  have b19 := byteAt_lt b 19
  have b20 := byteAt_lt b 20
  have b21 := byteAt_lt b 21
  have b22 := byteAt_lt b 22
  have b23 := byteAt_lt b 23
  have b24 := byteAt_lt b 24
  have b25 := byteAt_lt b 25
  have b26 := byteAt_lt b 26
  have b27 := byteAt_lt b 27
  have b28 := byteAt_lt b 28
  have b29 := byteAt_lt b 29
  have b30 := byteAt_lt b 30
  simp only [clampedVal]
  omega

theorem eight_dvd_clampedVal (b : Std.Array Std.U8 32#usize) : 8 ∣ clampedVal b := by
  have h0 := and248_mod_eight (byteAt b 0)
  simp only [clampedVal]
  omega

/-- **`x25519` as one field-arithmetic statement.** Clamp the scalar, run the ladder over its
bits from the base point the u-coordinate decodes to, and write the affine result. -/
theorem x25519_spec (k u : Std.Array Std.U8 32#usize) :
    RustDalekSerial.x25519 k u ⦃ r => ∃ c : Std.Array Std.U8 32#usize,
      bytesVal c = clampedVal k ∧
      bytesVal r = (Kummer.readout (ladderLoop (bitAt c) (uOf u) 255
        ((1, 0), (uOf u, 1)) false)).val ⦄ := by
  unfold RustDalekSerial.x25519 montgomery.MontgomeryPoint.mul_clamped
    scalar.Scalar.Insts.CoreOpsArithMulMontgomeryPointMontgomeryPoint.mul
    Shared1Scalar.Insts.CoreOpsArithMulShared0MontgomeryPointMontgomeryPoint.mul
    montgomery.MontgomeryPoint.to_bytes
  step with clamp_val k as ⟨ c, hc ⟩
  step with mont_mul_spec u ⟨c⟩ as ⟨ mp, hmp ⟩
  exact ⟨c, hc, hmp⟩

end Field
