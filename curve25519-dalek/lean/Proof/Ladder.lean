import Proof.Swap

/-!
# The ladder step

`differential_add_and_double` is the Montgomery x-only combined double-and-differential-add:
from the projective x-coordinates of `P` and `Q` and the affine x-coordinate of `P - Q` it
computes those of `2P` and `P + Q`. This module says what it computes as arithmetic in
`BaseField`; that this arithmetic tracks the group law is the separate, and much larger,
question.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Field

unseal RustDalekSerial.backend.serial.u64.constants.APLUS2_OVER_FOUR in
/-- `(A + 2)/4` for `A = 486662`. -/
@[step]
theorem aplus2_spec :
    backend.serial.u64.constants.APLUS2_OVER_FOUR ⦃ r => fp r = 121666 ∧ Bnd 52 r ⦄ := by
  unfold backend.serial.u64.constants.APLUS2_OVER_FOUR FieldElement51.from_limbs
  step*
  refine ⟨?_, ?_⟩
  · rw [fp, eval_make]; norm_num
  · intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [limb_make]

/-- Adding two reduced elements, in the shape `step` wants. -/
@[step]
theorem add52 (a b : FieldElement51) (ha : Bnd 52 a) (hb : Bnd 52 b) :
    Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51.add a b
      ⦃ r => fp r = fp a + fp b ∧ Bnd 53 r ⦄ :=
  add_spec 52 (by norm_num) a b ha hb

attribute [step] sub_spec

/-- One combined double-and-differential-add, as arithmetic in the base field. `PU`, `PW` are
the projective x-coordinate of `P`, `QU`, `QW` that of `Q`, and `D` the affine x-coordinate of
`P - Q`; the result is the projective x-coordinate of `2P` and then of `P + Q`. -/
def xStep (PU PW QU QW D : BaseField) : (BaseField × BaseField) × (BaseField × BaseField) :=
  let t0 := PU + PW
  let t1 := PU - PW
  let t2 := QU + QW
  let t3 := QU - QW
  let t4 := t0 * t0
  let t5 := t1 * t1
  let t6 := t4 - t5
  let t7 := t0 * t3
  let t8 := t1 * t2
  let t9 := t7 + t8
  let t10 := t7 - t8
  ((t4 * t5, t6 * (121666 * t6 + t5)), (t9 * t9, D * (t10 * t10)))

theorem diff_add_and_double_spec (P Q : montgomery.ProjectivePoint) (d : FieldElement51)
    (h1 : Bnd 52 P.U) (h2 : Bnd 52 P.W) (h3 : Bnd 52 Q.U) (h4 : Bnd 52 Q.W) (h5 : Bnd 52 d) :
    montgomery.differential_add_and_double P Q d ⦃ (x, y) =>
      (fp x.U, fp x.W) = (xStep (fp P.U) (fp P.W) (fp Q.U) (fp Q.W) (fp d)).1 ∧
      (fp y.U, fp y.W) = (xStep (fp P.U) (fp P.W) (fp Q.U) (fp Q.W) (fp d)).2 ∧
      Bnd 52 x.U ∧ Bnd 52 x.W ∧ Bnd 52 y.U ∧ Bnd 52 y.W ⦄ := by
  unfold montgomery.differential_add_and_double
  step* by (first | assumption | exact Bnd.to54 (by assumption))
  refine ⟨?_, ?_, by assumption, by assumption, by assumption, by assumption⟩ <;>
    simp only [xStep, Prod.mk.injEq] <;>
    constructor <;>
    simp_all only [] <;> try ring

attribute [step] diff_add_and_double_spec

theorem choice_from0 : subtle.Choice.Insts.CoreConvertFromU8.from 0#u8 ⦃ r => r = 0#u8 ⦄ := by
  unfold subtle.Choice.Insts.CoreConvertFromU8.from subtle.black_box; simp

theorem choice_from1 : subtle.Choice.Insts.CoreConvertFromU8.from 1#u8 ⦃ r => r = 1#u8 ⦄ := by
  unfold subtle.Choice.Insts.CoreConvertFromU8.from subtle.black_box; simp

/-- `ladder_step` swaps the two projective points when the two scalar bits differ, then does one
combined double-and-differential-add. -/
theorem ladder_step_spec (x0 x1 : montgomery.ProjectivePoint) (u : FieldElement51) (pb cb : Bool)
    (h0 : Bnd 52 x0.U) (h1 : Bnd 52 x0.W) (h2 : Bnd 52 x1.U) (h3 : Bnd 52 x1.W)
    (hu : Bnd 52 u) :
    montgomery.ladder_step x0 x1 u pb cb ⦃ (y0, y1) =>
      ((fp y0.U, fp y0.W), (fp y1.U, fp y1.W)) =
        (if pb ^^ cb then xStep (fp x1.U) (fp x1.W) (fp x0.U) (fp x0.W) (fp u)
         else xStep (fp x0.U) (fp x0.W) (fp x1.U) (fp x1.W) (fp u)) ∧
      Bnd 52 y0.U ∧ Bnd 52 y0.W ∧ Bnd 52 y1.U ∧ Bnd 52 y1.W ⦄ := by
  unfold montgomery.ladder_step
  step*
  split
  · rename_i hc
    have hxor : (pb ^^ cb) = false := by
      have := choice_post
      rw [hc] at this
      rcases hb : (pb ^^ cb) with _ | _ <;> simp_all
    rw [hc]
    step with choice_from0 as ⟨ c, hcv ⟩
    rw [hcv]
    step with pp_cswap0 as ⟨ p, q, hp, hq ⟩
    rw [hp, hq]
    step with diff_add_and_double_spec x0 x1 u h0 h1 h2 h3 hu as ⟨ r0, r1, e1, e2, b1, b2, b3, b4 ⟩
    rw [hxor]
    exact ⟨by simp only [Bool.false_eq_true, if_false]; rw [e1, e2], b1, b2, b3, b4⟩
  · rename_i hc
    have hone : choice = 1#u8 := by
      have := choice_post
      rcases hb : (pb ^^ cb) with _ | _ <;> simp_all <;> scalar_tac
    have hxor : (pb ^^ cb) = true := by
      have := choice_post
      rw [hone] at this
      rcases hb : (pb ^^ cb) with _ | _ <;> simp_all
    rw [hone]
    step*
    step with choice_from1 as ⟨ c, hcv ⟩
    rw [hcv]
    step with pp_cswap1 as ⟨ p, q, hp, hq ⟩
    rw [hp, hq]
    step with diff_add_and_double_spec x1 x0 u h2 h3 h0 h1 hu as ⟨ r0, r1, e1, e2, b1, b2, b3, b4 ⟩
    rw [hxor]
    exact ⟨by simp only [if_true]; rw [e1, e2], b1, b2, b3, b4⟩

end Field
