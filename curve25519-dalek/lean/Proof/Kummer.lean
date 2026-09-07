import Curve25519

/-!
# The x-line of a Montgomery-shaped Weierstrass curve

Both `Curve` and `Twist d` have the shape `y² = x³ + a₂x² + a₄x` — that is, `a₁ = a₃ = a₆ = 0`.
For such a curve the x-coordinate of a sum depends only on the x-coordinates of the summands
and of their difference, which is what makes the Montgomery ladder possible. The two identities
this module proves are the whole of that:

* doubling: `x(2P) · (2y)² = (x² - a₄)²`;
* differential addition: `x(P+Q) · x(P-Q) · (x₁ - x₂)² = (x₁x₂ - a₄)²`.

Both are stated with denominators cleared, because that is the form the projective ladder uses,
and then lifted to mathlib's `Affine.Point` addition.
-/

open WeierstrassCurve

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Kummer

theorem two_ne : (2 : BaseField) ≠ 0 := ne_zero_of_not_square two_not_square

/-- A Weierstrass curve in the shape the x-line arithmetic needs: `y² = x³ + a₂x² + a₄x`. -/
structure MontShape (W : WeierstrassCurve BaseField) : Prop where
  ha1 : W.a₁ = 0
  ha3 : W.a₃ = 0
  ha6 : W.a₆ = 0

theorem curve_shape : MontShape Curve := ⟨rfl, rfl, rfl⟩

theorem twist_shape (d : BaseField) : MontShape (Twist d) := ⟨rfl, rfl, rfl⟩

/-- On a Montgomery-shaped curve the equation reads `y² = x³ + a₂x² + a₄x`. -/
theorem eq_of_equation {W : WeierstrassCurve BaseField} (hs : MontShape W) {x y : BaseField}
    (h : W.toAffine.Equation x y) : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x := by
  rw [Affine.equation_iff'] at h
  simp only [hs.ha1, hs.ha3, hs.ha6] at h
  linear_combination h

/-! ## The two identities -/

/-- Doubling in x-coordinates, denominators cleared. `l` is the tangent slope. -/
theorem xdbl_id (a₂ a₄ x y l : BaseField)
    (h : y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x)
    (hl : l * (2 * y) = 3 * x ^ 2 + 2 * a₂ * x + a₄) :
    (l ^ 2 - a₂ - x - x) * (2 * y) ^ 2 = (x ^ 2 - a₄) ^ 2 := by
  linear_combination (l * (2 * y) + (3 * x ^ 2 + 2 * a₂ * x + a₄)) * hl
    - (4 * (a₂ + 2 * x)) * h

/-- Differential addition in x-coordinates: the product of the x-coordinates of `P + Q` and
`P - Q` depends only on those of `P` and `Q`. -/
theorem xadd_id (a₂ a₄ x₁ y₁ x₂ y₂ : BaseField) (hne : x₁ ≠ x₂)
    (h1 : y₁ ^ 2 = x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁)
    (h2 : y₂ ^ 2 = x₂ ^ 3 + a₂ * x₂ ^ 2 + a₄ * x₂) :
    (((y₁ - y₂) / (x₁ - x₂)) ^ 2 - a₂ - x₁ - x₂)
      * (((y₁ + y₂) / (x₁ - x₂)) ^ 2 - a₂ - x₁ - x₂) * (x₁ - x₂) ^ 2
      = (x₁ * x₂ - a₄) ^ 2 := by
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp
  linear_combination
    ((y₁ ^ 2 - y₂ ^ 2 + (x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁) - (x₂ ^ 3 + a₂ * x₂ ^ 2 + a₄ * x₂))
      - 2 * (a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) * h1
    + (-(y₁ ^ 2 - y₂ ^ 2 + (x₁ ^ 3 + a₂ * x₁ ^ 2 + a₄ * x₁) - (x₂ ^ 3 + a₂ * x₂ ^ 2 + a₄ * x₂))
      - 2 * (a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) * h2

/-! ## The identities at the level of mathlib's group law -/

theorem uCoord_add {W : WeierstrassCurve BaseField} {x₁ y₁ x₂ y₂ : BaseField}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hne : x₁ ≠ x₂) :
    uCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂)
      = W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  rw [Affine.Point.add_def]
  unfold Affine.Point.add
  dsimp only
  rw [dif_neg (by simp [hne])]
  rfl

theorem uCoord_dbl {W : WeierstrassCurve BaseField} {x y : BaseField}
    (h : W.toAffine.Nonsingular x y) (hs : MontShape W) (hy : y ≠ 0) :
    uCoord (Affine.Point.some x y h + Affine.Point.some x y h)
      = W.toAffine.addX x x (W.toAffine.slope x x y y) := by
  rw [Affine.Point.add_def]
  unfold Affine.Point.add
  dsimp only
  rw [dif_neg ?_]
  · rfl
  · rintro ⟨-, hyy⟩
    apply hy
    have : W.toAffine.negY x y = -y := by
      simp [Affine.negY, hs.ha1, hs.ha3]
    rw [this] at hyy
    have : (2 : BaseField) * y = 0 := by linear_combination hyy
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' two_ne
    · exact h'

theorem negY_eq {W : WeierstrassCurve BaseField} (hs : MontShape W) (x y : BaseField) :
    W.toAffine.negY x y = -y := by simp [Affine.negY, hs.ha1, hs.ha3]

theorem slope_dbl {W : WeierstrassCurve BaseField} (hs : MontShape W) {x y : BaseField}
    (hy : y ≠ 0) :
    W.toAffine.slope x x y y = (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) / (2 * y) := by
  have h2y : (2 : BaseField) * y ≠ 0 := mul_ne_zero two_ne hy
  rw [Affine.slope, if_pos rfl, if_neg ?_, negY_eq hs]
  · congr 1
    · simp [hs.ha1]
    · ring
  · rw [negY_eq hs]
    intro hc
    exact h2y (by linear_combination hc)

theorem xdbl_point {W : WeierstrassCurve BaseField} (hs : MontShape W) {x y : BaseField}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    uCoord (Affine.Point.some x y h + Affine.Point.some x y h) * (2 * y) ^ 2
      = (x ^ 2 - W.a₄) ^ 2 := by
  have h2y : (2 : BaseField) * y ≠ 0 := mul_ne_zero two_ne hy
  have hcurve : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x :=
    eq_of_equation hs h.1
  rw [uCoord_dbl h hs hy, Affine.addX, hs.ha1]
  simp only [zero_mul, add_zero]
  exact xdbl_id W.a₂ W.a₄ x y _ hcurve (by rw [slope_dbl hs hy, div_mul_cancel₀ _ h2y])

theorem slope_add {W : WeierstrassCurve BaseField} {x₁ y₁ x₂ y₂ : BaseField} (hne : x₁ ≠ x₂) :
    W.toAffine.slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) := by
  rw [Affine.slope, if_neg hne]

theorem xadd_point {W : WeierstrassCurve BaseField} (hs : MontShape W)
    {x₁ y₁ x₂ y₂ : BaseField} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (hne : x₁ ≠ x₂) :
    uCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂)
      * uCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) * (x₁ - x₂) ^ 2
      = (x₁ * x₂ - W.a₄) ^ 2 := by
  rw [sub_eq_add_neg, Affine.Point.neg_some, uCoord_add h₁ h₂ hne,
    uCoord_add h₁ _ hne, slope_add hne, slope_add hne, Affine.addX, Affine.addX, hs.ha1,
    negY_eq hs]
  simp only [zero_mul, add_zero]
  rw [show y₁ - -y₂ = y₁ + y₂ from by ring]
  exact xadd_id W.a₂ W.a₄ x₁ y₁ x₂ y₂ hne (eq_of_equation hs h₁.1) (eq_of_equation hs h₂.1)

end Kummer
