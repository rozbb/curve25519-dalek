import Curve25519

/-!
# The x-line of a Montgomery-shaped Weierstrass curve

Both `Curve` and `Twist d` have the shape `y² = x³ + a₂x² + a₄x` — that is, `a₁ = a₃ = a₆ = 0`.
For such a curve the x-coordinate of a sum depends only on the x-coordinates of the summands
and of their difference, which is what makes the Montgomery ladder possible. The two identities
this module proves are the whole of that:

* doubling: `x(2P) · (2y)² = (x² - a₄)²`;
* differential addition: `x(P+Q) · x(P-Q) · (x₁ - x₂)² = (x₁x₂ - a₄)²`.

Both are stated with denominators cleared, because that is the form the projective ladder uses.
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

end Kummer
