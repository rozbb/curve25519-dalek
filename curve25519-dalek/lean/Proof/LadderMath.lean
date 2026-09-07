import Proof.Kummer
import Proof.Ladder

/-!
# The ladder step against the curve

`Field.xStep` is the arithmetic the extracted `differential_add_and_double` performs. This
module says what it computes: on affine-normalised inputs its two halves are exactly the
numerator and denominator of the u-line doubling and differential-addition identities, so
`xStep` computes the u-coordinates of `2P` and of `P + Q` projectively.
-/

open WeierstrassCurve Kummer

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Kummer

/-- The doubling half of `xStep`, on an affine-normalised input. -/
theorem xStep_fst (u QU QW D : BaseField) :
    (Field.xStep u 1 QU QW D).1
      = ((u ^ 2 - 1) ^ 2, 4 * (u ^ 3 + 486662 * u ^ 2 + u)) := by
  simp only [Field.xStep, Prod.mk.injEq]
  constructor <;> ring

/-- The differential-addition half of `xStep`, on affine-normalised inputs. -/
theorem xStep_snd (u₁ u₂ D : BaseField) :
    (Field.xStep u₁ 1 u₂ 1 D).2
      = (4 * (u₁ * u₂ - 1) ^ 2, D * (4 * (u₁ - u₂) ^ 2)) := by
  simp only [Field.xStep, Prod.mk.injEq]
  constructor <;> ring

/-- The doubling half of `xStep` computes the u-coordinate of `2P` projectively. -/
theorem xStep_dbl_correct (d u y : BaseField) (hd : d ≠ 0)
    (h : (Twist d).toAffine.Nonsingular (d * u) y) (hy : y ≠ 0) (QU QW D : BaseField) :
    uCoord (Affine.Point.some (d * u) y h + Affine.Point.some (d * u) y h) / d
        * (Field.xStep u 1 QU QW D).1.2
      = (Field.xStep u 1 QU QW D).1.1 := by
  rw [xStep_fst]
  exact udbl_twist d u y hd h hy

/-- The differential-addition half of `xStep` computes the u-coordinate of `P + Q`
projectively, given the u-coordinate of `P - Q`. -/
theorem xStep_add_correct (d u₁ y₁ u₂ y₂ : BaseField) (hd : d ≠ 0) (hne : u₁ ≠ u₂)
    (h₁ : (Twist d).toAffine.Nonsingular (d * u₁) y₁)
    (h₂ : (Twist d).toAffine.Nonsingular (d * u₂) y₂) :
    uCoord (Affine.Point.some (d * u₁) y₁ h₁ + Affine.Point.some (d * u₂) y₂ h₂) / d
        * (Field.xStep u₁ 1 u₂ 1
            (uCoord (Affine.Point.some (d * u₁) y₁ h₁ - Affine.Point.some (d * u₂) y₂ h₂) / d)).2.2
      = (Field.xStep u₁ 1 u₂ 1
          (uCoord (Affine.Point.some (d * u₁) y₁ h₁ - Affine.Point.some (d * u₂) y₂ h₂) / d)).2.1 := by
  rw [xStep_snd]
  linear_combination 4 * uadd_twist d u₁ y₁ u₂ y₂ hd hne h₁ h₂

end Kummer
