import Proof.Field

/-!
# `FieldElement51` multiplication

`mul` is the schoolbook 5×5 product in `u128`, folded back into five 51-bit limbs. The two
things that have to be checked are that nothing overflows — which is why the extracted code
carries `debug_assert!`s that every input limb is `< 2^54`, and why this file's specifications
take `Bnd 54` hypotheses — and that the fold is right, which is where `2^255 = 19` comes in
twice: once for the ten high products `a_i b_j` with `i + j ≥ 5`, and once for the carry out of
the top limb.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

attribute [scalar_tac_simps] Limbs.limb_eq_getElem

namespace Field

/-! ## Bounds on the partial products -/

theorem prod_lt {x y : Nat} (hx : x < 2 ^ 54) (hy : y < 2 ^ 54) : x * y < 2 ^ 108 := by
  calc x * y < 2 ^ 54 * 2 ^ 54 := Nat.mul_lt_mul'' hx hy
  _ = 2 ^ 108 := by norm_num

theorem prod19_lt {x y : Nat} (hx : x < 2 ^ 54) (hy : y < 2 ^ 54) :
    x * (y * 19) < 19 * 2 ^ 108 := by
  have h : y * 19 < 2 ^ 54 * 19 := by omega
  calc x * (y * 19) < 2 ^ 54 * (2 ^ 54 * 19) := Nat.mul_lt_mul'' hx h
  _ = 19 * 2 ^ 108 := by ring

theorem u128_max_eq : Std.U128.max = 2 ^ 128 - 1 := by scalar_tac

/-! ## The carry chain

Each carry is `c >>> 51` truncated to a `u64` and widened back; the truncation is the identity
because every accumulator stays below `2^115`. -/

theorem cast64_exact {c q : Std.U128} {x : Std.U64}
    (hq : q.val = c.val >>> 51) (hx : x = Std.UScalar.cast .U64 q) (hb : c.val < 2 ^ 115) :
    x.val = c.val / 2 ^ 51 := by
  have h1 : q.val = c.val / 2 ^ 51 := by rw [hq, Nat.shiftRight_eq_div_pow]
  have h2 : q.val < 2 ^ 64 := by omega
  rw [hx, Std.UScalar.cast_val_eq]
  have h : (2 : Nat) ^ (Std.UScalarTy.U64.numBits) = 2 ^ 64 := by norm_num [Std.UScalarTy.numBits]
  rw [h, Nat.mod_eq_of_lt h2, h1]

theorem cast128_exact {c q : Std.U128} {x : Std.U64} {y : Std.U128}
    (hq : q.val = c.val >>> 51) (hx : x = Std.UScalar.cast .U64 q)
    (hy : y = Std.UScalar.cast .U128 x) (hb : c.val < 2 ^ 115) :
    y.val = c.val / 2 ^ 51 := by
  rw [hy, Std.U64.cast_U128_val_eq, cast64_exact hq hx hb]

theorem cast_and_mask {c : Std.U128} {x y : Std.U64}
    (hx : x = Std.UScalar.cast .U64 c) (hy : y.val = (x &&& 2251799813685247#u64).val) :
    y.val = c.val % 2 ^ 51 := by
  rw [hy, and_mask_val, hx, Std.UScalar.cast_val_eq]
  have h : (2 : Nat) ^ (Std.UScalarTy.U64.numBits) = 2 ^ 64 := by norm_num [Std.UScalarTy.numBits]
  rw [h, Nat.mod_mod_of_dvd _ (by norm_num : (2:Nat) ^ 51 ∣ 2 ^ 64)]

/-! ## `mul` -/

@[step]
theorem mul_m_spec (x y : Std.U64) :
    MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m x y
      ⦃ r => r.val = x.val * y.val ⦄ := by
  unfold MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.m
  step*

unseal MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.LOW_51_BIT_MASK in
theorem mul_mask_eq :
    MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.LOW_51_BIT_MASK
      = ok 2251799813685247#u64 := by
  unfold MulShared0FieldElement51SharedAFieldElement51FieldElement51.mul.LOW_51_BIT_MASK; rfl

/-- The high half of the schoolbook product: the ten `a_i b_j` with `i + j ≥ 5`, folded down by
five limbs. These are the ones that come back multiplied by 19, because `2^255 = 19`. -/
def highPart (a b : FieldElement51) : Nat :=
  (limb a 4 * limb b 1 + limb a 3 * limb b 2 + limb a 2 * limb b 3 + limb a 1 * limb b 4)
  + 2 ^ 51 * (limb a 4 * limb b 2 + limb a 3 * limb b 3 + limb a 2 * limb b 4)
  + 2 ^ 102 * (limb a 4 * limb b 3 + limb a 3 * limb b 4)
  + 2 ^ 153 * (limb a 4 * limb b 4)

/-- Multiplying two `2^54`-bounded elements: the field values multiply, and the result is
reduced. -/
theorem mul_spec (a b : FieldElement51) (ha : Bnd 54 a) (hb : Bnd 54 b) :
    Shared0FieldElement51.Insts.CoreOpsArithMulSharedAFieldElement51FieldElement51.mul a b
      ⦃ r => fp r = fp a * fp b ∧ Bnd 52 r ⦄ := by
  have ha0 := ha 0 (by norm_num)
  have ha1 := ha 1 (by norm_num)
  have ha2 := ha 2 (by norm_num)
  have ha3 := ha 3 (by norm_num)
  have ha4 := ha 4 (by norm_num)
  have hb0 := hb 0 (by norm_num)
  have hb1 := hb 1 (by norm_num)
  have hb2 := hb 2 (by norm_num)
  have hb3 := hb 3 (by norm_num)
  have hb4 := hb 4 (by norm_num)
  have q00 : limb a 0 * limb b 0 < 2 ^ 108 := prod_lt ha0 hb0
  have q01 : limb a 0 * limb b 1 < 2 ^ 108 := prod_lt ha0 hb1
  have q02 : limb a 0 * limb b 2 < 2 ^ 108 := prod_lt ha0 hb2
  have q03 : limb a 0 * limb b 3 < 2 ^ 108 := prod_lt ha0 hb3
  have q04 : limb a 0 * limb b 4 < 2 ^ 108 := prod_lt ha0 hb4
  have q10 : limb a 1 * limb b 0 < 2 ^ 108 := prod_lt ha1 hb0
  have q11 : limb a 1 * limb b 1 < 2 ^ 108 := prod_lt ha1 hb1
  have q12 : limb a 1 * limb b 2 < 2 ^ 108 := prod_lt ha1 hb2
  have q13 : limb a 1 * limb b 3 < 2 ^ 108 := prod_lt ha1 hb3
  have q20 : limb a 2 * limb b 0 < 2 ^ 108 := prod_lt ha2 hb0
  have q21 : limb a 2 * limb b 1 < 2 ^ 108 := prod_lt ha2 hb1
  have q22 : limb a 2 * limb b 2 < 2 ^ 108 := prod_lt ha2 hb2
  have q30 : limb a 3 * limb b 0 < 2 ^ 108 := prod_lt ha3 hb0
  have q31 : limb a 3 * limb b 1 < 2 ^ 108 := prod_lt ha3 hb1
  have q40 : limb a 4 * limb b 0 < 2 ^ 108 := prod_lt ha4 hb0
  have s14 : limb a 1 * (limb b 4 * 19) < 19 * 2 ^ 108 := prod19_lt ha1 hb4
  have s23 : limb a 2 * (limb b 3 * 19) < 19 * 2 ^ 108 := prod19_lt ha2 hb3
  have s24 : limb a 2 * (limb b 4 * 19) < 19 * 2 ^ 108 := prod19_lt ha2 hb4
  have s32 : limb a 3 * (limb b 2 * 19) < 19 * 2 ^ 108 := prod19_lt ha3 hb2
  have s33 : limb a 3 * (limb b 3 * 19) < 19 * 2 ^ 108 := prod19_lt ha3 hb3
  have s34 : limb a 3 * (limb b 4 * 19) < 19 * 2 ^ 108 := prod19_lt ha3 hb4
  have s41 : limb a 4 * (limb b 1 * 19) < 19 * 2 ^ 108 := prod19_lt ha4 hb1
  have s42 : limb a 4 * (limb b 2 * 19) < 19 * 2 ^ 108 := prod19_lt ha4 hb2
  have s43 : limb a 4 * (limb b 3 * 19) < 19 * 2 ^ 108 := prod19_lt ha4 hb3
  have s44 : limb a 4 * (limb b 4 * 19) < 19 * 2 ^ 108 := prod19_lt ha4 hb4
  clear ha hb
  unfold Shared0FieldElement51.Insts.CoreOpsArithMulSharedAFieldElement51FieldElement51.mul
  rw [mul_mask_eq]
  step*
  -- Every overflow check that only involves the partial products.
  all_goals (try (simp_all only [limb_eq_getElem, Nat.shiftRight_eq_div_pow,
    u64_max_eq, u128_max_eq, Std.UScalar.cast_val_eq, Std.U64.cast_U128_val_eq,
    Std.UScalarTy.numBits, Nat.shiftLeft_eq]; omega))
  -- `carry * 19` fits in a u64.
  on_goal 1 => (
    simp only [*, limb_eq_getElem] at c0_post c1_post c2_post c3_post c4_post
    have tc0 : c0.val < 77 * 2 ^ 108 := by rw [c0_post]; omega
    have tc1 : c1.val < 77 * 2 ^ 108 := by rw [c1_post]; omega
    have tc2 : c2.val < 77 * 2 ^ 108 := by rw [c2_post]; omega
    have tc3 : c3.val < 77 * 2 ^ 108 := by rw [c3_post]; omega
    have tc4 : c4.val < 5 * 2 ^ 108 := by rw [c4_post]; omega
    have ec11 : c11.val = c1.val + c0.val / 2 ^ 51 := by
      rw [c11_post, cast128_exact i51_post1 i52_post i53_post (by omega)]
    have ec21 : c21.val = c2.val + c11.val / 2 ^ 51 := by
      rw [c21_post, cast128_exact i57_post1 i58_post i59_post (by omega)]
    have ec31 : c31.val = c3.val + c21.val / 2 ^ 51 := by
      rw [c31_post, cast128_exact i62_post1 i63_post i64_post (by omega)]
    have ec41 : c41.val = c4.val + c31.val / 2 ^ 51 := by
      rw [c41_post, cast128_exact i67_post1 i68_post i69_post (by omega)]
    have ecarry : carry.val = c41.val / 2 ^ 51 := cast64_exact i72_post1 carry_post (by omega)
    have e56 : i56.val = c0.val % 2 ^ 51 := cast_and_mask i54_post i56_post1
    have e61 : i61.val = c11.val % 2 ^ 51 := cast_and_mask i60_post i61_post1
    have e66 : i66.val = c21.val % 2 ^ 51 := cast_and_mask i65_post i66_post1
    have e71 : i71.val = c31.val % 2 ^ 51 := cast_and_mask i70_post i71_post1
    have e74 : i74.val = c41.val % 2 ^ 51 := cast_and_mask i73_post i74_post1
    have h19 : (19#u64).val = 19 := rfl
    simp only [h19, u64_max_eq]
    omega)
  -- `out[0] += carry * 19` fits.
  on_goal 1 => (
    simp only [*, limb_eq_getElem] at c0_post c1_post c2_post c3_post c4_post
    have tc0 : c0.val < 77 * 2 ^ 108 := by rw [c0_post]; omega
    have tc1 : c1.val < 77 * 2 ^ 108 := by rw [c1_post]; omega
    have tc2 : c2.val < 77 * 2 ^ 108 := by rw [c2_post]; omega
    have tc3 : c3.val < 77 * 2 ^ 108 := by rw [c3_post]; omega
    have tc4 : c4.val < 5 * 2 ^ 108 := by rw [c4_post]; omega
    have ec11 : c11.val = c1.val + c0.val / 2 ^ 51 := by
      rw [c11_post, cast128_exact i51_post1 i52_post i53_post (by omega)]
    have ec21 : c21.val = c2.val + c11.val / 2 ^ 51 := by
      rw [c21_post, cast128_exact i57_post1 i58_post i59_post (by omega)]
    have ec31 : c31.val = c3.val + c21.val / 2 ^ 51 := by
      rw [c31_post, cast128_exact i62_post1 i63_post i64_post (by omega)]
    have ec41 : c41.val = c4.val + c31.val / 2 ^ 51 := by
      rw [c41_post, cast128_exact i67_post1 i68_post i69_post (by omega)]
    have ecarry : carry.val = c41.val / 2 ^ 51 := cast64_exact i72_post1 carry_post (by omega)
    have e56 : i56.val = c0.val % 2 ^ 51 := cast_and_mask i54_post i56_post1
    have e61 : i61.val = c11.val % 2 ^ 51 := cast_and_mask i60_post i61_post1
    have e66 : i66.val = c21.val % 2 ^ 51 := cast_and_mask i65_post i66_post1
    have e71 : i71.val = c31.val % 2 ^ 51 := cast_and_mask i70_post i71_post1
    have e74 : i74.val = c41.val % 2 ^ 51 := cast_and_mask i73_post i74_post1
    have hi76 : i76.val = c0.val % 2 ^ 51 := by
      rw [i76_post, out5_post, out4_post, out3_post, out2_post, out1_post]
      simpa using e56
    simp only [hi76, i75_post, u64_max_eq]
    omega)
  -- `out[1] += out[0] >> 51` fits.
  on_goal 1 => (
    simp only [*, limb_eq_getElem] at c0_post c1_post c2_post c3_post c4_post
    have tc0 : c0.val < 77 * 2 ^ 108 := by rw [c0_post]; omega
    have tc1 : c1.val < 77 * 2 ^ 108 := by rw [c1_post]; omega
    have tc2 : c2.val < 77 * 2 ^ 108 := by rw [c2_post]; omega
    have tc3 : c3.val < 77 * 2 ^ 108 := by rw [c3_post]; omega
    have tc4 : c4.val < 5 * 2 ^ 108 := by rw [c4_post]; omega
    have ec11 : c11.val = c1.val + c0.val / 2 ^ 51 := by
      rw [c11_post, cast128_exact i51_post1 i52_post i53_post (by omega)]
    have ec21 : c21.val = c2.val + c11.val / 2 ^ 51 := by
      rw [c21_post, cast128_exact i57_post1 i58_post i59_post (by omega)]
    have ec31 : c31.val = c3.val + c21.val / 2 ^ 51 := by
      rw [c31_post, cast128_exact i62_post1 i63_post i64_post (by omega)]
    have ec41 : c41.val = c4.val + c31.val / 2 ^ 51 := by
      rw [c41_post, cast128_exact i67_post1 i68_post i69_post (by omega)]
    have ecarry : carry.val = c41.val / 2 ^ 51 := cast64_exact i72_post1 carry_post (by omega)
    have e56 : i56.val = c0.val % 2 ^ 51 := cast_and_mask i54_post i56_post1
    have e61 : i61.val = c11.val % 2 ^ 51 := cast_and_mask i60_post i61_post1
    have e66 : i66.val = c21.val % 2 ^ 51 := cast_and_mask i65_post i66_post1
    have e71 : i71.val = c31.val % 2 ^ 51 := cast_and_mask i70_post i71_post1
    have e74 : i74.val = c41.val % 2 ^ 51 := cast_and_mask i73_post i74_post1
    have hi76 : i76.val = c0.val % 2 ^ 51 := by
      rw [i76_post, out5_post, out4_post, out3_post, out2_post, out1_post]
      simpa using e56
    have hi80 : i80.val = c11.val % 2 ^ 51 := by
      rw [i80_post, out6_post, out5_post, out4_post, out3_post, out2_post, out1_post]
      simpa using e61
    have hi78 : i78.val = i76.val + i75.val := by
      rw [i78_post, out6_post]
      simpa using i77_post
    simp only [hi80, i79_post1, hi78, hi76, i75_post, u64_max_eq, Nat.shiftRight_eq_div_pow]
    omega)
  -- What is left is the postcondition.
  simp only [*, limb_eq_getElem] at c0_post c1_post c2_post c3_post c4_post
  have tc0 : c0.val < 77 * 2 ^ 108 := by rw [c0_post]; omega
  have tc1 : c1.val < 77 * 2 ^ 108 := by rw [c1_post]; omega
  have tc2 : c2.val < 77 * 2 ^ 108 := by rw [c2_post]; omega
  have tc3 : c3.val < 77 * 2 ^ 108 := by rw [c3_post]; omega
  have tc4 : c4.val < 5 * 2 ^ 108 := by rw [c4_post]; omega
  have ec11 : c11.val = c1.val + c0.val / 2 ^ 51 := by
    rw [c11_post, cast128_exact i51_post1 i52_post i53_post (by omega)]
  have ec21 : c21.val = c2.val + c11.val / 2 ^ 51 := by
    rw [c21_post, cast128_exact i57_post1 i58_post i59_post (by omega)]
  have ec31 : c31.val = c3.val + c21.val / 2 ^ 51 := by
    rw [c31_post, cast128_exact i62_post1 i63_post i64_post (by omega)]
  have ec41 : c41.val = c4.val + c31.val / 2 ^ 51 := by
    rw [c41_post, cast128_exact i67_post1 i68_post i69_post (by omega)]
  have ecarry : carry.val = c41.val / 2 ^ 51 := cast64_exact i72_post1 carry_post (by omega)
  have e56 : i56.val = c0.val % 2 ^ 51 := cast_and_mask i54_post i56_post1
  have e61 : i61.val = c11.val % 2 ^ 51 := cast_and_mask i60_post i61_post1
  have e66 : i66.val = c21.val % 2 ^ 51 := cast_and_mask i65_post i66_post1
  have e71 : i71.val = c31.val % 2 ^ 51 := cast_and_mask i70_post i71_post1
  have e74 : i74.val = c41.val % 2 ^ 51 := cast_and_mask i73_post i74_post1
  have hi76 : i76.val = c0.val % 2 ^ 51 := by
    rw [i76_post, out5_post, out4_post, out3_post, out2_post, out1_post]
    simpa using e56
  have hi77 : i77.val = c0.val % 2 ^ 51 + carry.val * 19 := by
    rw [i77_post, hi76, i75_post]
  have hi78 : i78.val = i77.val := by
    rw [i78_post, out6_post]; simp
  have hi80 : i80.val = c11.val % 2 ^ 51 := by
    rw [i80_post, out6_post, out5_post, out4_post, out3_post, out2_post, out1_post]
    simpa using e61
  have hi81 : i81.val = c11.val % 2 ^ 51 + i77.val / 2 ^ 51 := by
    rw [i81_post, hi80, i79_post1, hi78, Nat.shiftRight_eq_div_pow]
  have hi82 : i82.val = i77.val := by
    rw [i82_post, out7_post, out6_post]; simp
  have hi83 : i83.val = i77.val % 2 ^ 51 := by
    rw [i83_post1, and_mask_val, hi82]
  have hlimb : ∀ i < 5, limb out8 i = [i83.val, i81.val, i66.val, i71.val, i74.val][i]! := by
    intro i hi
    rw [out8_post, out7_post, out6_post, out5_post, out4_post, out3_post, out2_post, out1_post]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [limb_set]
  have hev : eval out8 = i83.val + 2 ^ 51 * i81.val + 2 ^ 102 * i66.val + 2 ^ 153 * i71.val
      + 2 ^ 204 * i74.val := by
    simp only [eval, hlimb 0 (by norm_num), hlimb 1 (by norm_num), hlimb 2 (by norm_num),
      hlimb 3 (by norm_num), hlimb 4 (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · -- The carry chain is value-preserving apart from the top carry, which folds back as 19.
    have n6 : eval out8 + 2 ^ 255 * carry.val
        = (c0.val + 2 ^ 51 * c1.val + 2 ^ 102 * c2.val + 2 ^ 153 * c3.val + 2 ^ 204 * c4.val)
          + 19 * carry.val := by
      rw [hev, hi83, hi81, hi77, e66, e71, e74, ec11, ec21, ec31, ec41, ecarry]
      omega
    -- The ten high products fold back as 19 too.
    have n7 : (c0.val + 2 ^ 51 * c1.val + 2 ^ 102 * c2.val + 2 ^ 153 * c3.val + 2 ^ 204 * c4.val)
          + 2 ^ 255 * highPart a b = eval a * eval b + 19 * highPart a b := by
      rw [c0_post, c1_post, c2_post, c3_post, c4_post]
      simp only [eval, highPart]
      ring
    have f6 := congrArg (Nat.cast : Nat → BaseField) n6
    have f7 := congrArg (Nat.cast : Nat → BaseField) n7
    push_cast at f6 f7
    rw [two_pow_255_lit] at f6 f7
    rw [fp, fp, fp]
    linear_combination f6 + f7
  · intro i hi
    have hcl : carry.val < 5 * 2 ^ 57 + 2 ^ 13 := by rw [ecarry]; omega
    match i, hi with
    | 0, _ => rw [hlimb 0 (by norm_num)]; simp only [List.getElem!_cons_zero]; rw [hi83]
              omega
    | 1, _ => rw [hlimb 1 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [hi81, hi77]; omega
    | 2, _ => rw [hlimb 2 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [e66]; omega
    | 3, _ => rw [hlimb 3 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [e71]; omega
    | 4, _ => rw [hlimb 4 (by norm_num)]; simp only [List.getElem!_cons_succ,
        List.getElem!_cons_zero]; rw [e74]; omega

end Field
