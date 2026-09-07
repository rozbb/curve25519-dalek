import Proof.FieldSquare

/-!
# `pow2k`, `square` and `invert`

`invert` is `x ↦ x^(p-2)`, computed by the addition chain in `pow22501` plus five more
squarings. In a field that is exactly the inverse, `0` included, so the specification below is
unconditional.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Field

/-- A reduced element is small enough to multiply. -/
theorem Bnd.to54 {k : Nat} {a : Std.Array Std.U64 5#usize} (h : Bnd k a)
    (hk : k ≤ 54 := by norm_num) : Bnd 54 a := h.mono hk

@[step]
theorem square_spec (a : FieldElement51) (ha : Bnd 54 a) :
    FieldElement51.square a ⦃ r => fp r = fp a * fp a ∧ Bnd 52 r ⦄ := by
  unfold FieldElement51.square
  step with square_limbs_spec as ⟨ b, hb1, hb2 ⟩
  exact ⟨hb1, hb2⟩

/-- `pow2k`'s loop: `k` successive squarings. -/
theorem pow2k_loop_spec : ∀ (n : Nat) (k : Std.U32) (a : FieldElement51),
    k.val = n → 0 < n → Bnd 54 a →
    FieldElement51.pow2k_loop k a ⦃ r => fp r = fp a ^ (2 ^ n) ∧ Bnd 52 r ⦄ := by
  intro n
  induction n with
  | zero => intro k a hk h0 _; omega
  | succ m ih =>
    intro k a hk _ ha
    rw [FieldElement51.pow2k_loop]
    step with square_limbs_spec as ⟨ a1, h1, hb1 ⟩
    step as ⟨ k1, hk1 ⟩
    split
    · rename_i hzero
      have hm : m = 0 := by
        have : k1.val = 0 := by rw [hzero]; rfl
        omega
      subst hm
      exact ⟨by rw [h1]; ring, hb1⟩
    · rename_i hnz
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · exact absurd (by scalar_tac : k1 = 0#u32) hnz
        · exact h
      apply WP.spec_mono (ih k1 a1 (by omega) hm (Bnd.to54 hb1))
      rintro r ⟨hr1, hr2⟩
      refine ⟨?_, hr2⟩
      rw [hr1, h1, ← sq, ← pow_mul]
      congr 1
      rw [pow_succ]
      ring

@[step]
theorem pow2k_spec (a : FieldElement51) (k : Std.U32) (ha : Bnd 54 a) (hk : 0 < k.val) :
    FieldElement51.pow2k a k ⦃ r => fp r = fp a ^ (2 ^ k.val) ∧ Bnd 52 r ⦄ := by
  unfold FieldElement51.pow2k
  step
  step with pow2k_loop_spec k.val k a rfl hk ha as ⟨ b, hb1, hb2 ⟩
  exact ⟨hb1, hb2⟩

attribute [step] mul_spec

set_option maxHeartbeats 8000000 in
/-- `pow22501 a = (a^(2^250 - 1), a^11)`. -/
theorem pow22501_spec (a : FieldElement51) (ha : Bnd 54 a) :
    field.FieldElement51.pow22501 a ⦃ (x, y) =>
      fp x = fp a ^ (2 ^ 250 - 1) ∧ fp y = fp a ^ 11 ∧ Bnd 52 x ∧ Bnd 52 y ⦄ := by
  unfold field.FieldElement51.pow22501
  step* by (first | assumption | exact Bnd.to54 (by assumption))
  have e0 : fp t0 = fp a ^ 2 := by rw [t0_post1]; ring
  have efe : fp fe = fp a ^ 4 := by rw [fe_post1, e0]; ring
  have e1 : fp t1 = fp a ^ 8 := by rw [t1_post1, efe]; ring
  have e2 : fp t2 = fp a ^ 9 := by rw [t2_post1, e1]; ring
  have e3 : fp t3 = fp a ^ 11 := by rw [t3_post1, e0, e2]; ring
  have e4 : fp t4 = fp a ^ 22 := by rw [t4_post1, e3]; ring
  have e5 : fp t5 = fp a ^ (2 ^ 5 - 1) := by rw [t5_post1, e2, e4]; norm_num; ring
  have e6 : fp t6 = fp a ^ ((2 ^ 5 - 1) * 2 ^ 5) := by rw [t6_post1, e5, ← pow_mul]
  have e7 : fp t7 = fp a ^ (2 ^ 10 - 1) := by rw [t7_post1, e6, e5, ← pow_add]; norm_num
  have e8 : fp t8 = fp a ^ ((2 ^ 10 - 1) * 2 ^ 10) := by rw [t8_post1, e7, ← pow_mul]
  have e9 : fp t9 = fp a ^ (2 ^ 20 - 1) := by rw [t9_post1, e8, e7, ← pow_add]; norm_num
  have e10 : fp t10 = fp a ^ ((2 ^ 20 - 1) * 2 ^ 20) := by rw [t10_post1, e9, ← pow_mul]
  have e11 : fp t11 = fp a ^ (2 ^ 40 - 1) := by rw [t11_post1, e10, e9, ← pow_add]; norm_num
  have e12 : fp t12 = fp a ^ ((2 ^ 40 - 1) * 2 ^ 10) := by rw [t12_post1, e11, ← pow_mul]
  have e13 : fp t13 = fp a ^ (2 ^ 50 - 1) := by rw [t13_post1, e12, e7, ← pow_add]; norm_num
  have e14 : fp t14 = fp a ^ ((2 ^ 50 - 1) * 2 ^ 50) := by rw [t14_post1, e13, ← pow_mul]
  have e15 : fp t15 = fp a ^ (2 ^ 100 - 1) := by rw [t15_post1, e14, e13, ← pow_add]; norm_num
  have e16 : fp t16 = fp a ^ ((2 ^ 100 - 1) * 2 ^ 100) := by rw [t16_post1, e15, ← pow_mul]
  have e17 : fp t17 = fp a ^ (2 ^ 200 - 1) := by rw [t17_post1, e16, e15, ← pow_add]; norm_num
  have e18 : fp t18 = fp a ^ ((2 ^ 200 - 1) * 2 ^ 50) := by rw [t18_post1, e17, ← pow_mul]
  refine ⟨?_, e3, ?_, t3_post2⟩
  · rw [t19_post1, e18, e13, ← pow_add]; norm_num
  · exact t19_post2

/-- In a field, `a ^ (q - 2)` is `a⁻¹` — at `a = 0` too, where both sides are `0`. -/
theorem pow_card_sub_two_eq_inv (a : BaseField) : a ^ (p - 2) = a⁻¹ := by
  have hp2 : 2 < p := by simp only [p]; norm_num
  rcases eq_or_ne a 0 with rfl | h
  · rw [zero_pow (by omega), inv_zero]
  · have h1 : a ^ (p - 2) * a = 1 := by
      rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one h
    exact eq_inv_of_mul_eq_one_left h1

attribute [step] pow22501_spec

/-- `invert a = a^(p-2)`, which in a field is `a⁻¹` — including at `0`, where both sides are
`0`. This is the only place the extracted code needs `p` to be prime. -/
@[step]
theorem invert_spec (a : FieldElement51) (ha : Bnd 54 a) :
    field.FieldElement51.invert a ⦃ r => fp r = (fp a)⁻¹ ∧ Bnd 52 r ⦄ := by
  unfold field.FieldElement51.invert
  step* by (first | assumption | exact Bnd.to54 (by assumption))
  refine ⟨?_, r_post2⟩
  have hexp : (2 ^ 250 - 1) * 2 ^ 5 + 11 = p - 2 := by simp only [p]; norm_num
  have hr : fp r = fp a ^ (p - 2) := by
    rw [r_post1, t20_post1, t19_post1, t19_post2, ← pow_mul, ← pow_add, hexp]
  rw [hr, pow_card_sub_two_eq_inv]

end Field
