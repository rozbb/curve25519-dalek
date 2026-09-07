import Proof.Ladder

/-!
# The ladder loop

`&Scalar * &MontgomeryPoint` walks the 255 scalar bits from the top down, running one
`ladder_step` per bit. This module pins that loop to `ladderLoop`, the same walk written as
arithmetic in `BaseField`, and `Scalar::bit` to `bitAt`, bit `i` of the 32 bytes read
little-endian.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Field

/-! ## Scalar bits -/

/-- Bit `i` of a 32-byte little-endian integer. -/
def bitAt (b : Std.Array Std.U8 32#usize) (i : Nat) : Bool :=
  byteAt b (i / 8) / 2 ^ (i % 8) % 2 = 1

theorem and7 (x : Std.Usize) : (x &&& 7#usize).val = x.val % 8 := by
  show x.val &&& (7#usize).val = _
  rw [show (7#usize).val = 2 ^ 3 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem and1_u8 (x : Std.U8) : (x &&& 1#u8).val = x.val % 2 := by
  show x.val &&& (1#u8).val = _
  rw [show (1#u8).val = 2 ^ 1 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

@[step]
theorem bit_spec (n : scalar.Scalar) (i : Std.Usize) (hi : i.val < 256) :
    scalar.Scalar.bit n i ⦃ r => r = bitAt n.bytes i.val ⦄ := by
  unfold scalar.Scalar.bit
  step* by (first
    | (cases System.Platform.numBits_eq <;> simp_all <;> omega)
    | (rw [i3_post1, and7]; omega)
    | scalar_tac)
  simp only [bitAt, byteAt, decide_eq_decide]
  have h1 : i1.val = i.val / 8 := by rw [i1_post1, Nat.shiftRight_eq_div_pow]; try norm_num
  have h3 : i3.val = i.val % 8 := by rw [i3_post1, and7]
  have h2 : i2.val = (n.bytes.val[i.val / 8]!).val := by rw [i2_post, ← h1, getElem_bang]
  have h4 : i4.val = i2.val / 2 ^ (i.val % 8) := by
    rw [i4_post1, h3, Nat.shiftRight_eq_div_pow]
  have h5 : i5.val = i2.val / 2 ^ (i.val % 8) % 2 := by rw [i5_post1, and1_u8, h4]
  rw [← h2, ← h5]
  constructor
  · intro h; rw [h]; rfl
  · intro h; scalar_tac

/-! ## The loop -/

/-- The ladder loop as arithmetic in the base field: `i` steps, from bit `i - 1` down to bit
`0`, carrying the two projective x-coordinates and the previous bit. -/
def ladderLoop (bitOf : Nat → Bool) (u : BaseField) :
    Nat → (BaseField × BaseField) × (BaseField × BaseField) → Bool →
      ((BaseField × BaseField) × (BaseField × BaseField)) × Bool
  | 0, st, pb => (st, pb)
  | i + 1, st, pb =>
      let cb := bitOf i
      ladderLoop bitOf u i
        (if pb ^^ cb then xStep st.2.1 st.2.2 st.1.1 st.1.2 u
         else xStep st.1.1 st.1.2 st.2.1 st.2.2 u) cb

attribute [step] ladder_step_spec

theorem mul_loop_spec : ∀ (d : Nat) (n : scalar.Scalar) (u : FieldElement51)
    (x0 x1 : montgomery.ProjectivePoint) (pb : Bool) (i : Std.Usize),
    i.val = d → d ≤ 255 →
    Bnd 52 x0.U → Bnd 52 x0.W → Bnd 52 x1.U → Bnd 52 x1.W → Bnd 52 u →
    Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul_loop
      n u x0 x1 pb i ⦃ (y0, y1, b) =>
      ((((fp y0.U, fp y0.W), (fp y1.U, fp y1.W)), b) =
        ladderLoop (bitAt n.bytes) (fp u) d ((fp x0.U, fp x0.W), (fp x1.U, fp x1.W)) pb) ∧
      Bnd 52 y0.U ∧ Bnd 52 y0.W ∧ Bnd 52 y1.U ∧ Bnd 52 y1.W ⦄ := by
  intro d
  induction d with
  | zero =>
    intro n u x0 x1 pb i hi _ b0 b1 b2 b3 _
    rw [Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul_loop]
    rw [if_neg (by scalar_tac)]
    exact ⟨rfl, b0, b1, b2, b3⟩
  | succ m ih =>
    intro n u x0 x1 pb i hi hd b0 b1 b2 b3 bu
    rw [Shared1MontgomeryPoint.Insts.CoreOpsArithMulShared0ScalarMontgomeryPoint.mul_loop]
    rw [if_pos (by scalar_tac)]
    step as ⟨ i1, hi1 ⟩
    step as ⟨ cbit, hcbit ⟩ by scalar_tac
    step with ladder_step_spec x0 x1 u pb cbit b0 b1 b2 b3 bu as ⟨ y0, y1, he, c0, c1, c2, c3 ⟩
    have hrec := ih n u y0 y1 cbit i1 (by omega) (by omega) c0 c1 c2 c3 bu
    apply WP.spec_mono hrec
    rintro ⟨z0, z1, zb⟩ ⟨hz, d0, d1, d2, d3⟩
    refine ⟨?_, d0, d1, d2, d3⟩
    have hcb : cbit = bitAt n.bytes m := by
      rw [hcbit, hi1, show i.val - 1 = m from by omega]
    rw [hz, ladderLoop]
    dsimp only
    rw [← hcb, ← he]

end Field
