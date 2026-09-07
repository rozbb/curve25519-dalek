import X25519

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
open X25519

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

/-! ## The u-line

Putting the twist by `d` in Weierstrass form uses the map `u ↦ d·u`, so the u-coordinate of a
point on `Twist d` is `x / d`. In terms of `u` the two identities lose every trace of `d`: the
u-line of the curve and of any of its twists carry the *same* arithmetic. That is why one
ladder, which never sees `d`, serves both branches of the specification. -/

/-- `Curve` is the twist by `1`: the specification's two branches live on the same family. -/
theorem curve_eq_twist_one : Curve = Twist 1 := by
  simp only [Curve, Twist, WeierstrassCurve.mk.injEq]
  norm_num

/-- The u-coordinate of a point on the twist by `d`: the twist is put in Weierstrass form by
`u ↦ d·u`, so `u = x / d`. -/
noncomputable def uT (d : BaseField) {W : WeierstrassCurve BaseField} (P : W.toAffine.Point) :
    BaseField := uCoord P / d

/-- Doubling on the u-line of the twist by `d`. This is the same identity for every `d` — in
particular the same for the curve (`d = 1`) and for the twist — which is why one ladder serves
both. -/
theorem udbl_twist (d u y : BaseField) (hd : d ≠ 0)
    (h : (Twist d).toAffine.Nonsingular (d * u) y) (hy : y ≠ 0) :
    uCoord (Affine.Point.some (d * u) y h + Affine.Point.some (d * u) y h) / d
      * (4 * (u ^ 3 + 486662 * u ^ 2 + u)) = (u ^ 2 - 1) ^ 2 := by
  have ha2 : (Twist d).a₂ = d * 486662 := rfl
  have ha4 : (Twist d).a₄ = d ^ 2 := rfl
  have hx := xdbl_point (twist_shape d) h hy
  have hcurve := eq_of_equation (twist_shape d) h.1
  rw [ha4] at hx
  rw [ha2, ha4] at hcurve
  have hd3 : (d : BaseField) ^ 3 ≠ 0 := pow_ne_zero 3 hd
  rw [div_mul_eq_mul_div, div_eq_iff hd]
  refine mul_right_cancel₀ hd3 ?_
  linear_combination hx
    - (4 * uCoord (Affine.Point.some (d * u) y h + Affine.Point.some (d * u) y h)) * hcurve

/-- Differential addition on the u-line of the twist by `d`, again independent of `d`. -/
theorem uadd_twist (d u₁ y₁ u₂ y₂ : BaseField) (hd : d ≠ 0) (hne : u₁ ≠ u₂)
    (h₁ : (Twist d).toAffine.Nonsingular (d * u₁) y₁)
    (h₂ : (Twist d).toAffine.Nonsingular (d * u₂) y₂) :
    uCoord (Affine.Point.some (d * u₁) y₁ h₁ + Affine.Point.some (d * u₂) y₂ h₂) / d
      * (uCoord (Affine.Point.some (d * u₁) y₁ h₁ - Affine.Point.some (d * u₂) y₂ h₂) / d)
      * (u₁ - u₂) ^ 2 = (u₁ * u₂ - 1) ^ 2 := by
  have ha4 : (Twist d).a₄ = d ^ 2 := rfl
  have hxne : d * u₁ ≠ d * u₂ := fun hc => hne (mul_left_cancel₀ hd hc)
  have hx := xadd_point (twist_shape d) h₁ h₂ hxne
  rw [ha4] at hx
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd hd)]
  refine mul_right_cancel₀ (pow_ne_zero 2 hd) ?_
  linear_combination hx

end Kummer
