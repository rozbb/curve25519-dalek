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
open X25519

set_option maxRecDepth 200000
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

/-- `xStep` is homogeneous: scaling either projective input scales the outputs. -/
theorem xStep_homog (a b PU PW QU QW D : BaseField) :
    Field.xStep (a * PU) (a * PW) (b * QU) (b * QW) D
      = ((a ^ 4 * (Field.xStep PU PW QU QW D).1.1,
          a ^ 4 * (Field.xStep PU PW QU QW D).1.2),
         ((a * b) ^ 2 * (Field.xStep PU PW QU QW D).2.1,
          (a * b) ^ 2 * (Field.xStep PU PW QU QW D).2.2)) := by
  simp only [Field.xStep, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-! ## The projective u-line

The ladder works projectively, so the map to record is the one that sends the point at infinity
to `(1 : 0)`. With that, the doubling half of `xStep` is correct for *every* point — infinity
and the points of order two included — with no side conditions at all. -/

/-- The projective u-coordinate of a point on the twist by `d`: `(1 : 0)` at infinity. -/
noncomputable def kap (d : BaseField) (P : (Twist d).toAffine.Point) : BaseField × BaseField :=
  match P with
  | .zero => (1, 0)
  | .some x _ _ => (x / d, 1)

@[simp] theorem kap_zero (d : BaseField) : kap d 0 = (1, 0) := rfl

@[simp] theorem kap_some (d x y : BaseField) (h : (Twist d).toAffine.Nonsingular x y) :
    kap d (Affine.Point.some x y h) = (x / d, 1) := rfl

theorem kap_of_ne_zero (d : BaseField) {Q : (Twist d).toAffine.Point} (hQ : Q ≠ 0) :
    kap d Q = (uCoord Q / d, 1) := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => rfl

/-- Doubling a 2-torsion point gives the point at infinity. -/
theorem dbl_eq_zero {W : WeierstrassCurve BaseField} (hs : MontShape W) {x y : BaseField}
    (h : W.toAffine.Nonsingular x y) (hy : y = 0) :
    Affine.Point.some x y h + Affine.Point.some x y h = 0 := by
  rw [Affine.Point.add_def]
  unfold Affine.Point.add
  dsimp only
  rw [dif_pos ⟨rfl, by rw [negY_eq hs, hy, neg_zero]⟩]

/-- Doubling a point that is not 2-torsion gives an affine point. -/
theorem dbl_ne_zero {W : WeierstrassCurve BaseField} (hs : MontShape W) {x y : BaseField}
    (h : W.toAffine.Nonsingular x y) (hy : y ≠ 0) :
    Affine.Point.some x y h + Affine.Point.some x y h ≠ 0 := by
  rw [Affine.Point.add_def]
  unfold Affine.Point.add
  dsimp only
  rw [dif_neg ?_]
  · simp [Affine.Point.zero_def]
  · rintro ⟨-, hyy⟩
    rw [negY_eq hs] at hyy
    exact hy (by
      rcases mul_eq_zero.mp (show (2 : BaseField) * y = 0 by linear_combination hyy) with h' | h'
      · exact absurd h' two_ne
      · exact h')

theorem udbl_twist' (d x y : BaseField) (hd : d ≠ 0)
    (h : (Twist d).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    uCoord (Affine.Point.some x y h + Affine.Point.some x y h) / d
      * (4 * ((x / d) ^ 3 + 486662 * (x / d) ^ 2 + (x / d))) = ((x / d) ^ 2 - 1) ^ 2 := by
  have ha2 : (Twist d).a₂ = d * 486662 := rfl
  have ha4 : (Twist d).a₄ = d ^ 2 := rfl
  have hx := xdbl_point (twist_shape d) h hy
  have hcurve := eq_of_equation (twist_shape d) h.1
  rw [ha4] at hx
  rw [ha2, ha4] at hcurve
  field_simp
  linear_combination hx
    - (4 * uCoord (Affine.Point.some x y h + Affine.Point.some x y h)) * hcurve

/-- The doubling half of `xStep` computes `2P` on the projective u-line, for every `P` —
including the point at infinity and the points of order two. -/
theorem kap_dbl (d : BaseField) (hd : d ≠ 0) (P : (Twist d).toAffine.Point)
    (QU QW D : BaseField) :
    (kap d (P + P)).1 * (Field.xStep (kap d P).1 (kap d P).2 QU QW D).1.2
      = (Field.xStep (kap d P).1 (kap d P).2 QU QW D).1.1 * (kap d (P + P)).2 := by
  cases P with
  | zero => simp [Field.xStep, Affine.Point.add_def, Affine.Point.add, kap]
  | some x y h =>
    by_cases hy : y = 0
    · have ha2 : (Twist d).a₂ = d * 486662 := rfl
      have ha4 : (Twist d).a₄ = d ^ 2 := rfl
      have hcurve := eq_of_equation (twist_shape d) h.1
      rw [ha2, ha4, hy] at hcurve
      have hc0 : x ^ 3 + d * 486662 * x ^ 2 + d ^ 2 * x = 0 := by linear_combination -hcurve
      rw [dbl_eq_zero (twist_shape d) h hy, kap_zero, kap_some, xStep_fst]
      simp only [one_mul, mul_zero]
      field_simp
      linear_combination 4 * hc0
    · rw [kap_of_ne_zero d (dbl_ne_zero (twist_shape d) h hy), kap_some, xStep_fst]
      simpa using udbl_twist' d x y hd h hy

/-! ## Differential addition, projectively

The addition half needs one hypothesis, `P ≠ Q`, and the ladder supplies it: the difference of
the two running points is the base point, which is never the point at infinity. Everything else
— either summand at infinity, `P = -Q`, and the generic case — is handled. -/

/-- Two affine points with the same x-coordinate are equal or opposite. -/
theorem eq_or_neg_of_x_eq {W : WeierstrassCurve BaseField} (hs : MontShape W)
    {x y₁ y₂ : BaseField} (h₁ : W.toAffine.Nonsingular x y₁) (h₂ : W.toAffine.Nonsingular x y₂) :
    y₁ = y₂ ∨ y₁ = -y₂ := by
  have e₁ := eq_of_equation hs h₁.1
  have e₂ := eq_of_equation hs h₂.1
  have : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e₁ - e₂
  rcases mul_eq_zero.mp this with hc | hc
  · exact Or.inl (by linear_combination hc)
  · exact Or.inr (by linear_combination hc)

theorem uadd_twist' (d x₁ y₁ x₂ y₂ : BaseField) (hd : d ≠ 0) (hne : x₁ ≠ x₂)
    (h₁ : (Twist d).toAffine.Nonsingular x₁ y₁)
    (h₂ : (Twist d).toAffine.Nonsingular x₂ y₂) :
    uCoord (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) / d
      * (uCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂) / d)
      * (x₁ / d - x₂ / d) ^ 2 = (x₁ / d * (x₂ / d) - 1) ^ 2 := by
  have ha4 : (Twist d).a₄ = d ^ 2 := rfl
  have hx := xadd_point (twist_shape d) h₁ h₂ hne
  rw [ha4] at hx
  field_simp
  linear_combination hx

theorem kap_zeroP (d : BaseField) :
    kap d (Affine.Point.zero : (Twist d).toAffine.Point) = (1, 0) := rfl

theorem kap_add (d : BaseField) (hd : d ≠ 0) (P Q : (Twist d).toAffine.Point) (hPQ : P ≠ Q) :
    (kap d (P + Q)).1 * (Field.xStep (kap d P).1 (kap d P).2 (kap d Q).1 (kap d Q).2
        (uCoord (P - Q) / d)).2.2
      = (Field.xStep (kap d P).1 (kap d P).2 (kap d Q).1 (kap d Q).2
          (uCoord (P - Q) / d)).2.1 * (kap d (P + Q)).2 := by
  cases P with
  | zero =>
    cases Q with
    | zero => exact absurd rfl hPQ
    | some x y h =>
      have hz : Affine.Point.zero + Affine.Point.some x y h
          = (Affine.Point.some x y h : (Twist d).toAffine.Point) := rfl
      have hD : uCoord (Affine.Point.zero - Affine.Point.some x y h
          : (Twist d).toAffine.Point) = x := by
        rw [sub_eq_add_neg, Affine.Point.neg_some]; rfl
      rw [hz, hD]
      simp only [kap_some, kap_zero, kap_zeroP, Field.xStep]
      ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      have hz : Affine.Point.some x₁ y₁ h₁ + Affine.Point.zero
          = (Affine.Point.some x₁ y₁ h₁ : (Twist d).toAffine.Point) := rfl
      have hD : uCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.zero
          : (Twist d).toAffine.Point) = x₁ := rfl
      rw [hz, hD]
      simp only [kap_some, kap_zero, kap_zeroP, Field.xStep]
      ring
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        rcases eq_or_neg_of_x_eq (twist_shape d) h₁ h₂ with hy | hy
        · exact absurd (by subst hy; rfl) hPQ
        · have hval : y₁ = (Twist d).toAffine.negY x₁ y₂ := by
            rw [negY_eq (twist_shape d)]; linear_combination hy
          subst hval
          have hsum : (Affine.Point.some x₁ ((Twist d).toAffine.negY x₁ y₂) h₁
              + Affine.Point.some x₁ y₂ h₂ : (Twist d).toAffine.Point) = 0 := by
            rw [← Affine.Point.neg_some h₂, neg_add_cancel]
          rw [hsum, kap_zero]
          simp only [kap_some, Field.xStep]
          ring
      · have hPQ0 : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ ≠ 0 := by
          intro hc
          apply hx
          have : Affine.Point.some x₁ y₁ h₁ = -(Affine.Point.some x₂ y₂ h₂) := by
            rw [eq_neg_iff_add_eq_zero]; exact hc
          rw [Affine.Point.neg_some] at this
          exact congrArg (fun P => uCoord P) this
        rw [kap_of_ne_zero d hPQ0]
        simp only [kap_some]
        rw [xStep_snd]
        linear_combination 4 * uadd_twist' d x₁ y₁ x₂ y₂ hd hx h₁ h₂

/-! ## Projective equality

The ladder carries its two points projectively, so the invariant it maintains is an equality in
`P¹`. Away from `(0, 0)` that is the same as an exact scaling, and `xStep` — being homogeneous
— only sees its inputs through it. -/

/-- Projective equality of two points of the u-line. -/
def PEq (p q : BaseField × BaseField) : Prop := p.1 * q.2 = q.1 * p.2

/-- A pair that is not `(0, 0)`. -/
def NonDeg (p : BaseField × BaseField) : Prop := p.1 ≠ 0 ∨ p.2 ≠ 0

theorem pEq_refl (p : BaseField × BaseField) : PEq p p := by simp [PEq, mul_comm]

theorem pEq_symm {p q : BaseField × BaseField} (h : PEq p q) : PEq q p := Eq.symm h

/-- `kap` never returns `(0, 0)`. -/
theorem kap_nondeg (d : BaseField) (P : (Twist d).toAffine.Point) : NonDeg (kap d P) := by
  cases P with
  | zero => exact Or.inl (by simp [kap])
  | some x y h => exact Or.inr (by simp [kap])

/-- Projective equality with non-degenerate pairs means exact scaling. -/
theorem pEq_exists_smul {p q : BaseField × BaseField} (h : PEq p q)
    (hp : NonDeg p) (hq : NonDeg q) : ∃ c : BaseField, c ≠ 0 ∧ p = (c * q.1, c * q.2) := by
  simp only [PEq] at h
  rcases eq_or_ne q.2 0 with hq2 | hq2
  · have hq1 : q.1 ≠ 0 := by
      rcases hq with h' | h'
      · exact h'
      · exact absurd hq2 h'
    have hp2 : p.2 = 0 := by
      rw [hq2, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hq1
    have hp1 : p.1 ≠ 0 := by
      rcases hp with h' | h'
      · exact h'
      · exact absurd hp2 h'
    refine ⟨p.1 / q.1, div_ne_zero hp1 hq1, Prod.ext ?_ ?_⟩
    · simp [div_mul_cancel₀ _ hq1]
    · simp [hq2, hp2]
  · refine ⟨p.2 / q.2, ?_, Prod.ext ?_ ?_⟩
    · intro hc
      have hp2 : p.2 = 0 := by
        rcases div_eq_zero_iff.mp hc with h' | h'
        · exact h'
        · exact absurd h' hq2
      rw [hp2, mul_zero] at h
      have hp1 : p.1 = 0 := by
        rcases mul_eq_zero.mp h with h' | h'
        · exact h'
        · exact absurd h' hq2
      rcases hp with h' | h'
      · exact h' hp1
      · exact h' hp2
    · field_simp
      linear_combination h
    · field_simp

/-- `xStep` only sees its inputs up to projective equality. -/
theorem xStep_pEq {PU PW QU QW PU' PW' QU' QW' D : BaseField}
    (hP : PEq (PU, PW) (PU', PW')) (hQ : PEq (QU, QW) (QU', QW'))
    (hPn : NonDeg (PU, PW)) (hPn' : NonDeg (PU', PW'))
    (hQn : NonDeg (QU, QW)) (hQn' : NonDeg (QU', QW')) :
    PEq (Field.xStep PU PW QU QW D).1 (Field.xStep PU' PW' QU' QW' D).1
      ∧ PEq (Field.xStep PU PW QU QW D).2 (Field.xStep PU' PW' QU' QW' D).2 := by
  obtain ⟨a, ha, hae⟩ := pEq_exists_smul hP hPn hPn'
  obtain ⟨b, hb, hbe⟩ := pEq_exists_smul hQ hQn hQn'
  have hPU : PU = a * PU' := congrArg Prod.fst hae
  have hPW : PW = a * PW' := congrArg Prod.snd hae
  have hQU : QU = b * QU' := congrArg Prod.fst hbe
  have hQW : QW = b * QW' := congrArg Prod.snd hbe
  subst hPU; subst hPW; subst hQU; subst hQW
  rw [xStep_homog]
  constructor <;> simp only [PEq] <;> ring


/-! ## Order four

The only way the ladder's differential addition can degenerate to `(0, 0)` is for the two
running points to have equal u-coordinates squaring to `1`. A point with `u² = 1` has order
four — doubling it lands on the point of order two with `u = 0` — and that pins the base point
down to `u = 0`, which is the one case the main argument has to set aside. -/

theorem natCast_ne_zero_of_lt (a : ℕ) (ha : a ≠ 0) (hlt : a < p) : (a : BaseField) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hdvd) (by omega)

theorem A_add_two : (1946656 : BaseField) ≠ 0 := by
  have := natCast_ne_zero_of_lt 1946656 (by norm_num) (by simp only [p]; norm_num)
  simpa using this

theorem A_sub_two : (1946640 : BaseField) ≠ 0 := by
  have := natCast_ne_zero_of_lt 1946640 (by norm_num) (by simp only [p]; norm_num)
  simpa using this

theorem uCoord_neg {W : WeierstrassCurve BaseField} (P : W.toAffine.Point) :
    uCoord (-P) = uCoord P := by
  cases P with
  | zero => rfl
  | some x y h => rw [Affine.Point.neg_some]; rfl

/-- A point whose u-coordinate squares to `1` has order four: doubling it lands on the point of
order two with u-coordinate `0`. This is the fact that keeps the ladder out of trouble. -/
theorem u_dbl_eq_zero (d x y : BaseField) (hd : d ≠ 0)
    (h : (Twist d).toAffine.Nonsingular x y) (hy : y ≠ 0) (hu : (x / d) ^ 2 = 1) :
    uCoord (Affine.Point.some x y h + Affine.Point.some x y h) = 0 := by
  have hdbl := udbl_twist' d x y hd h hy
  rw [hu] at hdbl
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hdbl
  have hne : (4 : BaseField) * ((x / d) ^ 3 + 486662 * 1 + (x / d)) ≠ 0 := by
    have hpm : x / d = 1 ∨ x / d = -1 := by
      have : (x / d - 1) * (x / d + 1) = 0 := by linear_combination hu
      rcases mul_eq_zero.mp this with hc | hc
      · exact Or.inl (by linear_combination hc)
      · exact Or.inr (by linear_combination hc)
    rcases hpm with hc | hc <;> rw [hc] <;> intro hz
    · exact A_add_two (by linear_combination hz)
    · exact A_sub_two (by linear_combination hz)
  have := (mul_eq_zero.mp hdbl).resolve_right hne
  exact (div_eq_zero_iff.mp this).resolve_right hd

theorem c486664 : (486664 : BaseField) ≠ 0 := by
  have := natCast_ne_zero_of_lt 486664 (by norm_num) (by simp only [p]; norm_num)
  simpa using this

theorem c486660 : (486660 : BaseField) ≠ 0 := by
  have := natCast_ne_zero_of_lt 486660 (by norm_num) (by simp only [p]; norm_num)
  simpa using this

theorem four_ne : (4 : BaseField) ≠ 0 := by
  have := natCast_ne_zero_of_lt 4 (by norm_num) (by simp only [p]; norm_num)
  simpa using this

/-- The curve equation of the twist, written on the u-line. -/
theorem twist_u_eq (d x y : BaseField) (hd : d ≠ 0)
    (h : (Twist d).toAffine.Nonsingular x y) :
    y ^ 2 = d ^ 3 * ((x / d) ^ 3 + 486662 * (x / d) ^ 2 + (x / d)) := by
  have ha2 : (Twist d).a₂ = d * 486662 := rfl
  have ha4 : (Twist d).a₄ = d ^ 2 := rfl
  have hcurve := eq_of_equation (twist_shape d) h.1
  rw [ha2, ha4] at hcurve
  field_simp
  linear_combination hcurve

/-- The doubling half of `xStep` never degenerates to `(0, 0)`, whatever the point. -/
theorem xStep_dbl_nondeg (d : BaseField) (hd : d ≠ 0) (P : (Twist d).toAffine.Point)
    (QU QW D : BaseField) :
    NonDeg (Field.xStep (kap d P).1 (kap d P).2 QU QW D).1 := by
  cases P with
  | zero =>
    refine Or.inl ?_
    norm_num [Field.xStep, kap]
  | some x y h =>
    rw [kap_some, xStep_fst]
    by_cases hy : y = 0
    · refine Or.inl ?_
      intro hz
      have hu : (x / d) ^ 2 - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hz
      have hcu := twist_u_eq d x y hd h
      rw [hy] at hcu
      have hz3 : (x / d) ^ 3 + 486662 * (x / d) ^ 2 + (x / d) = 0 :=
        (mul_eq_zero.mp (show d ^ 3 * ((x / d) ^ 3 + 486662 * (x / d) ^ 2 + (x / d)) = 0 by
          linear_combination -hcu)).resolve_left (pow_ne_zero 3 hd)
      have hpm : x / d = 1 ∨ x / d = -1 := by
        have : (x / d - 1) * (x / d + 1) = 0 := by linear_combination hu
        rcases mul_eq_zero.mp this with hc | hc
        · exact Or.inl (by linear_combination hc)
        · exact Or.inr (by linear_combination hc)
      rcases hpm with hc | hc <;> rw [hc] at hz3
      · exact c486664 (by linear_combination hz3)
      · exact c486660 (by linear_combination hz3)
    · refine Or.inr ?_
      intro hz
      apply hy
      have hcu := twist_u_eq d x y hd h
      have h4 : (4 : BaseField) * y ^ 2 = 0 := by linear_combination 4 * hcu + d ^ 3 * hz
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((mul_eq_zero.mp h4).resolve_left four_ne)

theorem xStep_snd_zeroP (u D : BaseField) :
    (Field.xStep 1 0 u 1 D).2 = (4 * u ^ 2, D * 4) := by
  simp only [Field.xStep, Prod.mk.injEq]; constructor <;> ring

theorem xStep_snd_zeroQ (u D : BaseField) :
    (Field.xStep u 1 1 0 D).2 = (4 * u ^ 2, D * 4) := by
  simp only [Field.xStep, Prod.mk.injEq]; constructor <;> ring

/-- The differential-addition half of `xStep` degenerates to `(0, 0)` only when the difference
point's u-coordinate is zero (or the two inputs are the same point). -/
theorem xStep_add_nondeg (d : BaseField) (hd : d ≠ 0) (P Q : (Twist d).toAffine.Point)
    (hPQ : P ≠ Q) (hD : uCoord (P - Q) ≠ 0) :
    NonDeg (Field.xStep (kap d P).1 (kap d P).2 (kap d Q).1 (kap d Q).2
      (uCoord (P - Q) / d)).2 := by
  cases P with
  | zero =>
    cases Q with
    | zero => exact absurd rfl hPQ
    | some x y h =>
      have hD' : uCoord (Affine.Point.zero - Affine.Point.some x y h
          : (Twist d).toAffine.Point) = x := by
        rw [sub_eq_add_neg, Affine.Point.neg_some]; rfl
      rw [hD'] at hD ⊢
      rw [kap_zeroP, kap_some, xStep_snd_zeroP]
      exact Or.inr (mul_ne_zero (div_ne_zero hD hd) four_ne)
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      have hD' : uCoord (Affine.Point.some x₁ y₁ h₁ - Affine.Point.zero
          : (Twist d).toAffine.Point) = x₁ := rfl
      rw [hD'] at hD ⊢
      rw [kap_zeroP, kap_some, xStep_snd_zeroQ]
      exact Or.inr (mul_ne_zero (div_ne_zero hD hd) four_ne)
    | some x₂ y₂ h₂ =>
      by_cases hx : x₁ = x₂
      · subst hx
        rcases eq_or_neg_of_x_eq (twist_shape d) h₁ h₂ with hy | hy
        · exact absurd (by subst hy; rfl) hPQ
        · have hy1 : y₁ ≠ 0 := fun h0 => hPQ (by
            have h2 : y₂ = 0 := by linear_combination hy - h0
            subst h0; subst h2; rfl)
          have hval : y₂ = (Twist d).toAffine.negY x₁ y₁ := by
            rw [negY_eq (twist_shape d)]; linear_combination hy
          subst hval
          have hDeq : (Affine.Point.some x₁ y₁ h₁
              - Affine.Point.some x₁ ((Twist d).toAffine.negY x₁ y₁) h₂
              : (Twist d).toAffine.Point)
              = Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₁ y₁ h₁ := by
            rw [show (Affine.Point.some x₁ ((Twist d).toAffine.negY x₁ y₁) h₂
                : (Twist d).toAffine.Point) = -(Affine.Point.some x₁ y₁ h₁) from
              (Affine.Point.neg_some h₁).symm, sub_neg_eq_add]
          rw [hDeq] at hD ⊢
          refine Or.inl ?_
          rw [kap_some, kap_some, xStep_snd]
          simp only
          intro hz
          exact hD (u_dbl_eq_zero d x₁ y₁ hd h₁ hy1 (by
            have := (mul_eq_zero.mp hz).resolve_left four_ne
            have h2 := pow_eq_zero_iff (two_ne_zero) |>.mp this
            linear_combination h2))
      · refine Or.inr ?_
        rw [kap_some, kap_some, xStep_snd]
        simp only
        refine mul_ne_zero (div_ne_zero hD hd) (mul_ne_zero four_ne (pow_ne_zero 2 ?_))
        intro hc
        exact hx (by field_simp at hc; linear_combination hc)

/-! ## Exact representatives

Combining correctness with non-degeneracy: each half of `xStep` returns an honest scalar
multiple of the projective u-coordinate of the point it is supposed to compute. This is the
form the ladder invariant needs, since it propagates non-degeneracy for free. -/

theorem kap_dbl_rep (d : BaseField) (hd : d ≠ 0) (P : (Twist d).toAffine.Point)
    (QU QW D : BaseField) :
    ∃ c : BaseField, c ≠ 0 ∧ (Field.xStep (kap d P).1 (kap d P).2 QU QW D).1
      = (c * (kap d (P + P)).1, c * (kap d (P + P)).2) :=
  pEq_exists_smul (pEq_symm (kap_dbl d hd P QU QW D))
    (xStep_dbl_nondeg d hd P QU QW D) (kap_nondeg d _)

theorem kap_add_rep (d : BaseField) (hd : d ≠ 0) (P Q : (Twist d).toAffine.Point)
    (hPQ : P ≠ Q) (hD : uCoord (P - Q) ≠ 0) :
    ∃ c : BaseField, c ≠ 0 ∧
      (Field.xStep (kap d P).1 (kap d P).2 (kap d Q).1 (kap d Q).2 (uCoord (P - Q) / d)).2
        = (c * (kap d (P + Q)).1, c * (kap d (P + Q)).2) :=
  pEq_exists_smul (pEq_symm (kap_add d hd P Q hPQ))
    (xStep_add_nondeg d hd P Q hPQ hD) (kap_nondeg d _)

end Kummer
