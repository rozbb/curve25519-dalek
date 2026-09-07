import Proof.FieldMul

/-!
# `FieldElement51` squaring

`square_limbs` is the same schoolbook fold as `mul`, with the symmetric products doubled instead
of written twice. The bounds and the two uses of `2^255 = 19` are the same.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Field

theorem prod19'_lt {x y : Nat} (hx : x < 2 ^ 54) (hy : y < 2 ^ 54) :
    x * (19 * y) < 19 * 2 ^ 108 := by
  have h : 19 * y < 19 * 2 ^ 54 := by omega
  calc x * (19 * y) < 2 ^ 54 * (19 * 2 ^ 54) := Nat.mul_lt_mul'' hx h
  _ = 19 * 2 ^ 108 := by ring

@[step]
theorem square_m_spec (x y : Std.U64) :
    square_limbs.m x y ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold square_limbs.m
  step*

unseal RustDalekSerial.backend.serial.u64.field.square_limbs.LOW_51_BIT_MASK in
theorem square_mask_eq : square_limbs.LOW_51_BIT_MASK = ok 2251799813685247#u64 := by
  unfold square_limbs.LOW_51_BIT_MASK; rfl

/-- The high half of the schoolbook square: the `a_i a_j` with `i + j ≥ 5`, folded down by five
limbs. -/
def sqHighPart (a : FieldElement51) : Nat :=
  2 * (limb a 1 * limb a 4 + limb a 2 * limb a 3)
  + 2 ^ 51 * (2 * (limb a 2 * limb a 4) + limb a 3 * limb a 3)
  + 2 ^ 102 * (2 * (limb a 3 * limb a 4))
  + 2 ^ 153 * (limb a 4 * limb a 4)

/-- Squaring a `2^54`-bounded element. -/
theorem square_limbs_spec (a : FieldElement51) (ha : Bnd 54 a) :
    square_limbs a ⦃ r => fp r = fp a * fp a ∧ Bnd 52 r ⦄ := by
  have ha0 := ha 0 (by norm_num)
  have ha1 := ha 1 (by norm_num)
  have ha2 := ha 2 (by norm_num)
  have ha3 := ha 3 (by norm_num)
  have ha4 := ha 4 (by norm_num)
  have q00 : limb a 0 * limb a 0 < 2 ^ 108 := prod_lt ha0 ha0
  have q01 : limb a 0 * limb a 1 < 2 ^ 108 := prod_lt ha0 ha1
  have q02 : limb a 0 * limb a 2 < 2 ^ 108 := prod_lt ha0 ha2
  have q03 : limb a 0 * limb a 3 < 2 ^ 108 := prod_lt ha0 ha3
  have q04 : limb a 0 * limb a 4 < 2 ^ 108 := prod_lt ha0 ha4
  have q11 : limb a 1 * limb a 1 < 2 ^ 108 := prod_lt ha1 ha1
  have q12 : limb a 1 * limb a 2 < 2 ^ 108 := prod_lt ha1 ha2
  have q13 : limb a 1 * limb a 3 < 2 ^ 108 := prod_lt ha1 ha3
  have q22 : limb a 2 * limb a 2 < 2 ^ 108 := prod_lt ha2 ha2
  have s14 : limb a 1 * (19 * limb a 4) < 19 * 2 ^ 108 := prod19'_lt ha1 ha4
  have s23 : limb a 2 * (19 * limb a 3) < 19 * 2 ^ 108 := prod19'_lt ha2 ha3
  have s33 : limb a 3 * (19 * limb a 3) < 19 * 2 ^ 108 := prod19'_lt ha3 ha3
  have s24 : limb a 2 * (19 * limb a 4) < 19 * 2 ^ 108 := prod19'_lt ha2 ha4
  have s43 : limb a 4 * (19 * limb a 3) < 19 * 2 ^ 108 := prod19'_lt ha4 ha3
  have s44 : limb a 4 * (19 * limb a 4) < 19 * 2 ^ 108 := prod19'_lt ha4 ha4
  clear ha
  have hv2 : (2#u128).val = 2 := rfl
  have hv19 : (19#u64).val = 19 := rfl
  unfold square_limbs
  rw [square_mask_eq]
  step*
  all_goals (try (simp_all only [limb_eq_getElem, Nat.shiftRight_eq_div_pow,
    u64_max_eq, u128_max_eq, Std.UScalar.cast_val_eq, Std.UScalarTy.numBits,
    Nat.shiftLeft_eq]; omega))
  all_goals (try (
    simp only [*, limb_eq_getElem] at c0_post c1_post c2_post c3_post c4_post
    have tc0 : c0.val < 77 * 2 ^ 108 := by rw [c0_post]; omega
    have tc1 : c1.val < 77 * 2 ^ 108 := by rw [c1_post]; omega
    have tc2 : c2.val < 77 * 2 ^ 108 := by rw [c2_post]; omega
    have tc3 : c3.val < 77 * 2 ^ 108 := by rw [c3_post]; omega
    have tc4 : c4.val < 5 * 2 ^ 108 := by rw [c4_post]; omega
    have ec11 : c11.val = c1.val + c0.val / 2 ^ 51 := by
      rw [c11_post, cast128_exact i31_post1 i32_post i33_post (by omega)]
    have ec21 : c21.val = c2.val + c11.val / 2 ^ 51 := by
      rw [c21_post, cast128_exact i37_post1 i38_post i39_post (by omega)]
    have ec31 : c31.val = c3.val + c21.val / 2 ^ 51 := by
      rw [c31_post, cast128_exact i42_post1 i43_post i44_post (by omega)]
    have ec41 : c41.val = c4.val + c31.val / 2 ^ 51 := by
      rw [c41_post, cast128_exact i47_post1 i48_post i49_post (by omega)]
    have ecarry : carry.val = c41.val / 2 ^ 51 := cast64_exact i52_post1 carry_post (by omega)
    have hcl : carry.val < 5 * 2 ^ 57 + 2 ^ 13 := by rw [ecarry]; omega
    have e36 : i36.val = c0.val % 2 ^ 51 := cast_and_mask i34_post i36_post1
    have e41 : i41.val = c11.val % 2 ^ 51 := cast_and_mask i40_post i41_post1
    have e46 : i46.val = c21.val % 2 ^ 51 := cast_and_mask i45_post i46_post1
    have e51 : i51.val = c31.val % 2 ^ 51 := cast_and_mask i50_post i51_post1
    have e54 : i54.val = c41.val % 2 ^ 51 := cast_and_mask i53_post i54_post1
    have h19 : (19#u64).val = 19 := rfl
    have hm := u64_max_eq
    first
    | (simp only [i55_post, h19, u64_max_eq]; omega)
    | (have hi56 : i56.val = c0.val % 2 ^ 51 := by
         rw [i56_post, a5_post, a4_post, a3_post, a2_post, a1_post]
         simpa using e36
       simp only [hi56, i55_post, h19, u64_max_eq]
       omega)
    | (have hi56 : i56.val = c0.val % 2 ^ 51 := by
         rw [i56_post, a5_post, a4_post, a3_post, a2_post, a1_post]
         simpa using e36
       have hi60 : i60.val = c11.val % 2 ^ 51 := by
         rw [i60_post, a6_post, a5_post, a4_post, a3_post, a2_post, a1_post]
         simpa using e41
       have hi58 : i58.val = i56.val + i55.val := by
         rw [i58_post, a6_post]
         simpa using i57_post
       simp only [hi60, i59_post1, hi58, hi56, i55_post, h19, u64_max_eq,
         Nat.shiftRight_eq_div_pow]
       omega)))
  simp only [*, limb_eq_getElem] at c0_post c1_post c2_post c3_post c4_post
  have tc0 : c0.val < 77 * 2 ^ 108 := by rw [c0_post]; omega
  have tc1 : c1.val < 77 * 2 ^ 108 := by rw [c1_post]; omega
  have tc2 : c2.val < 77 * 2 ^ 108 := by rw [c2_post]; omega
  have tc3 : c3.val < 77 * 2 ^ 108 := by rw [c3_post]; omega
  have tc4 : c4.val < 5 * 2 ^ 108 := by rw [c4_post]; omega
  have ec11 : c11.val = c1.val + c0.val / 2 ^ 51 := by
    rw [c11_post, cast128_exact i31_post1 i32_post i33_post (by omega)]
  have ec21 : c21.val = c2.val + c11.val / 2 ^ 51 := by
    rw [c21_post, cast128_exact i37_post1 i38_post i39_post (by omega)]
  have ec31 : c31.val = c3.val + c21.val / 2 ^ 51 := by
    rw [c31_post, cast128_exact i42_post1 i43_post i44_post (by omega)]
  have ec41 : c41.val = c4.val + c31.val / 2 ^ 51 := by
    rw [c41_post, cast128_exact i47_post1 i48_post i49_post (by omega)]
  have ecarry : carry.val = c41.val / 2 ^ 51 := cast64_exact i52_post1 carry_post (by omega)
  have hcl : carry.val < 5 * 2 ^ 57 + 2 ^ 13 := by rw [ecarry]; omega
  have e36 : i36.val = c0.val % 2 ^ 51 := cast_and_mask i34_post i36_post1
  have e41 : i41.val = c11.val % 2 ^ 51 := cast_and_mask i40_post i41_post1
  have e46 : i46.val = c21.val % 2 ^ 51 := cast_and_mask i45_post i46_post1
  have e51 : i51.val = c31.val % 2 ^ 51 := cast_and_mask i50_post i51_post1
  have e54 : i54.val = c41.val % 2 ^ 51 := cast_and_mask i53_post i54_post1
  have hi56 : i56.val = c0.val % 2 ^ 51 := by
    rw [i56_post, a5_post, a4_post, a3_post, a2_post, a1_post]
    simpa using e36
  have hi57 : i57.val = c0.val % 2 ^ 51 + carry.val * 19 := by
    rw [i57_post, hi56, i55_post]
  have hi58 : i58.val = i57.val := by
    rw [i58_post, a6_post]; simp
  have hi60 : i60.val = c11.val % 2 ^ 51 := by
    rw [i60_post, a6_post, a5_post, a4_post, a3_post, a2_post, a1_post]
    simpa using e41
  have hi61 : i61.val = c11.val % 2 ^ 51 + i57.val / 2 ^ 51 := by
    rw [i61_post, hi60, i59_post1, hi58, Nat.shiftRight_eq_div_pow]
  have hi62 : i62.val = i57.val := by
    rw [i62_post, a7_post, a6_post]; simp
  have hi63 : i63.val = i57.val % 2 ^ 51 := by
    rw [i63_post1, and_mask_val, hi62]
  have hlimb : ∀ i < 5, limb r i =
      [i63.val, i61.val, i46.val, i51.val, i54.val][i]! := by
    intro i hi
    rw [r_post, a7_post, a6_post, a5_post, a4_post, a3_post, a2_post, a1_post]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [limb_set]
  have hev : eval r = i63.val + 2 ^ 51 * i61.val + 2 ^ 102 * i46.val
      + 2 ^ 153 * i51.val + 2 ^ 204 * i54.val := by
    simp only [eval, hlimb 0 (by norm_num), hlimb 1 (by norm_num), hlimb 2 (by norm_num),
      hlimb 3 (by norm_num), hlimb 4 (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · have n6 : eval r + 2 ^ 255 * carry.val
        = (c0.val + 2 ^ 51 * c1.val + 2 ^ 102 * c2.val + 2 ^ 153 * c3.val + 2 ^ 204 * c4.val)
          + 19 * carry.val := by
      rw [hev, hi63, hi61, hi57, e46, e51, e54, ec11, ec21, ec31, ec41, ecarry]
      omega
    have n7 : (c0.val + 2 ^ 51 * c1.val + 2 ^ 102 * c2.val + 2 ^ 153 * c3.val + 2 ^ 204 * c4.val)
          + 2 ^ 255 * sqHighPart a = eval a * eval a + 19 * sqHighPart a := by
      rw [c0_post, c1_post, c2_post, c3_post, c4_post]
      simp only [eval, sqHighPart]
      ring
    have f6 := congrArg (Nat.cast : Nat → BaseField) n6
    have f7 := congrArg (Nat.cast : Nat → BaseField) n7
    push_cast at f6 f7
    rw [two_pow_255_lit] at f6 f7
    rw [fp, fp]
    linear_combination f6 + f7
  · intro i hi
    match i, hi with
    | 0, _ => rw [hlimb 0 (by norm_num)]; simp only [List.getElem!_cons_zero]; rw [hi63]
              omega
    | 1, _ => rw [hlimb 1 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [hi61, hi57]; omega
    | 2, _ => rw [hlimb 2 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [e46]; omega
    | 3, _ => rw [hlimb 3 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [e51]; omega
    | 4, _ => rw [hlimb 4 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [e54]; omega

end Field
