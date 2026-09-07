import Proof.X25519

/-!
# The ladder against the specification

`ladder_eq_spec` is the join: the loop's answer is the u-coordinate of `m • P`, where `P` is the
point RFC 7748 picks out for the given u-coordinate — on Curve25519 when there is one, on the
twist by `2` otherwise. Curve25519 *is* the twist by `1`, so both branches come from the same
lemma, transported along `Curve = Twist 1`.

The one base point the ladder cannot handle projectively, `u = 0`, is also the one the
specification sends to zero: it is a point of order two, and the clamped scalar is a multiple of
eight.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field WeierstrassCurve Kummer
open X25519

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace Kummer

/-- The ladder loop's statement, transported along `W = Twist d`. Curve25519 is the twist by
`1`, so this one lemma covers both branches of the specification's curve/twist split. -/
theorem ladderLoop_affine' {W : WeierstrassCurve BaseField} {d : BaseField} (hW : W = Twist d)
    (hd : d ≠ 0) (P₀ : W.toAffine.Point) (hu0 : uCoord P₀ ≠ 0) (bitOf : Nat → Bool) (i : Nat) :
    readout (ladderLoop bitOf (uCoord P₀ / d) i ((1, 0), (uCoord P₀ / d, 1)) false)
      = uCoord ((bitsBelow bitOf i) • P₀) / d := by
  subst hW
  exact ladderLoop_affine d hd P₀ hu0 bitOf i

/-- A point with u-coordinate zero is a point of order two. -/
theorem dbl_eq_zero_of_uCoord_zero {W : WeierstrassCurve BaseField} (hs : MontShape W)
    (P : W.toAffine.Point) (h : uCoord P = 0) : P + P = 0 := by
  cases P with
  | zero => rfl
  | some x y hns =>
    have hx : x = 0 := h
    subst hx
    have hy : y = 0 := by
      have := eq_of_equation hs hns.1
      have h2 : y ^ 2 = 0 := by rw [this]; ring
      exact pow_eq_zero_iff two_ne_zero |>.mp h2
    exact dbl_eq_zero hs hns hy

/-- An even multiple of a point of order two is the point at infinity. -/
theorem nsmul_eq_zero_of_dbl {W : WeierstrassCurve BaseField} (P : W.toAffine.Point)
    (h : P + P = 0) (m : ℕ) (hm : 2 ∣ m) : m • P = 0 := by
  obtain ⟨j, rfl⟩ := hm
  rw [mul_nsmul, two_nsmul, h, nsmul_zero]

theorem mkCurvePoint_get {u : BaseField} (h : (mkCurvePoint u).isSome) :
    ∃ y hy, (mkCurvePoint u).get h = Affine.Point.some u y hy := by
  revert h
  simp only [mkCurvePoint]
  split
  · rename_i hy
    exact fun _ => ⟨_, mem_curve hy, rfl⟩
  · exact fun h => by simp at h

theorem mkTwistPoint_get {d u : BaseField} (hd : d ≠ 0) (h : (mkTwistPoint d hd u).isSome) :
    ∃ y hy, (mkTwistPoint d hd u).get h = Affine.Point.some (d * u) y hy := by
  revert h
  simp only [mkTwistPoint]
  split
  · rename_i hy
    exact fun _ => ⟨_, mem_twist hd hy, rfl⟩
  · exact fun h => by simp at h

/-- **The ladder computes the specification's scalar multiple.** The base u-coordinate picks out
a point on Curve25519 or on its twist by `2`; the loop returns the u-coordinate of the multiple
of that point by the integer its bits spell out. -/
theorem ladder_eq_spec (uu : BaseField) (m : ℕ) (hm : 8 ∣ m) (bitOf : Nat → Bool)
    (hbits : bitsBelow bitOf 255 = m) :
    readout (ladderLoop bitOf uu 255 ((1, 0), (uu, 1)) false)
      = if h : (mkCurvePoint uu).isSome then uCoord (m • (mkCurvePoint uu).get h)
        else uCoord (m • (mkTwistPoint 2 (ne_zero_of_not_square two_not_square) uu).get
          (mkTwistPoint_isSome_of_not_curve two_not_square h)) / 2 := by
  by_cases h0 : uu = 0
  · -- the base point has order two, and the clamped scalar is even
    subst h0
    have hcs : IsSquare (curveRhs (0 : BaseField)) := ⟨0, by simp [curveRhs]⟩
    rw [ladderLoop_affine_flat bitOf 255, dif_pos (mkCurvePoint_isSome hcs)]
    obtain ⟨y, hy, hget⟩ := mkCurvePoint_get (mkCurvePoint_isSome hcs)
    rw [hget]
    rw [nsmul_eq_zero_of_dbl _ (dbl_eq_zero_of_uCoord_zero curve_shape _ rfl) m
      (dvd_trans (by norm_num) hm)]
    rfl
  · by_cases hc : (mkCurvePoint uu).isSome
    · rw [dif_pos hc]
      obtain ⟨y, hy, hget⟩ := mkCurvePoint_get hc
      rw [hget]
      have hu : uCoord (Affine.Point.some uu y hy) = uu := rfl
      have := ladderLoop_affine' curve_eq_twist_one one_ne_zero
        (Affine.Point.some uu y hy) (by rw [hu]; exact h0) bitOf 255
      rw [hu, div_one] at this
      rw [this, hbits, div_one]
    · rw [dif_neg hc]
      have hd2 : (2 : BaseField) ≠ 0 := ne_zero_of_not_square two_not_square
      obtain ⟨y, hy, hget⟩ := mkTwistPoint_get hd2 (mkTwistPoint_isSome_of_not_curve two_not_square hc)
      rw [hget]
      have hu : uCoord (Affine.Point.some (2 * uu) y hy) = 2 * uu := rfl
      have := ladderLoop_affine' (rfl : Twist 2 = Twist 2) hd2
        (Affine.Point.some (2 * uu) y hy) (by rw [hu]; exact mul_ne_zero hd2 h0) bitOf 255
      rw [hu, mul_div_cancel_left₀ _ hd2] at this
      rw [this, hbits]

end Kummer
