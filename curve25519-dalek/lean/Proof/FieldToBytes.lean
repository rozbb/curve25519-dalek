import Proof.FieldBytes
open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519
set_option maxRecDepth 100000


/-!
# `to_bytes`

`to_bytes` writes the canonical representative of the element, little-endian. The `q` chain at
the top computes whether the value is at least `p` — that is, whether `value + 19` carries out
of bit 254 — and the fold that follows subtracts `p` exactly when it does, so the result is in
`[0, p)` and the top bit of the last byte is clear, which is what the final `debug_assert!` in
the extracted code checks.

The two arithmetic halves are lifted out as `byteAssembly` and `canonicalise`, standalone
statements about naturals. That is not only for readability: `step*` leaves around two hundred
hypotheses, and closing the same goals in that context is much slower than proving them outside
it and applying them. The same effect made this file unbuildable for a while: one `omega` in
the byte block was missing the bound it needed, and searching without it cost more than the
whole rest of the proof.
-/
/-- The 32 little-endian bytes of a five-limb, 255-bit number reassemble to the number. -/
theorem byteAssembly (L0 L1 L2 L3 L4 : Nat)
    (h0 : L0 < 2 ^ 51) (h1 : L1 < 2 ^ 51) (h2 : L2 < 2 ^ 51) (h3 : L3 < 2 ^ 51)
    (h4 : L4 < 2 ^ 51) :
    (L0 % 2 ^ 8) + (L0 / 2 ^ 8 % 2 ^ 8) * 2 ^ 8 + (L0 / 2 ^ 16 % 2 ^ 8) * 2 ^ 16 +
    (L0 / 2 ^ 24 % 2 ^ 8) * 2 ^ 24 + (L0 / 2 ^ 32 % 2 ^ 8) * 2 ^ 32 + (L0 / 2 ^ 40 % 2 ^ 8) * 2 ^ 40 +
    ((L0 / 2 ^ 48 + L1 * 2 ^ 3) % 2 ^ 8) * 2 ^ 48 + (L1 / 2 ^ 5 % 2 ^ 8) * 2 ^ 56 +
    (L1 / 2 ^ 13 % 2 ^ 8) * 2 ^ 64 + (L1 / 2 ^ 21 % 2 ^ 8) * 2 ^ 72 + (L1 / 2 ^ 29 % 2 ^ 8) * 2 ^ 80 +
    (L1 / 2 ^ 37 % 2 ^ 8) * 2 ^ 88 + ((L1 / 2 ^ 45 + L2 * 2 ^ 6) % 2 ^ 8) * 2 ^ 96 +
    (L2 / 2 ^ 2 % 2 ^ 8) * 2 ^ 104 + (L2 / 2 ^ 10 % 2 ^ 8) * 2 ^ 112 +
    (L2 / 2 ^ 18 % 2 ^ 8) * 2 ^ 120 + (L2 / 2 ^ 26 % 2 ^ 8) * 2 ^ 128 +
    (L2 / 2 ^ 34 % 2 ^ 8) * 2 ^ 136 + (L2 / 2 ^ 42 % 2 ^ 8) * 2 ^ 144 +
    ((L2 / 2 ^ 50 + L3 * 2 ^ 1) % 2 ^ 8) * 2 ^ 152 + (L3 / 2 ^ 7 % 2 ^ 8) * 2 ^ 160 +
    (L3 / 2 ^ 15 % 2 ^ 8) * 2 ^ 168 + (L3 / 2 ^ 23 % 2 ^ 8) * 2 ^ 176 +
    (L3 / 2 ^ 31 % 2 ^ 8) * 2 ^ 184 + (L3 / 2 ^ 39 % 2 ^ 8) * 2 ^ 192 +
    ((L3 / 2 ^ 47 + L4 * 2 ^ 4) % 2 ^ 8) * 2 ^ 200 + (L4 / 2 ^ 4 % 2 ^ 8) * 2 ^ 208 +
    (L4 / 2 ^ 12 % 2 ^ 8) * 2 ^ 216 + (L4 / 2 ^ 20 % 2 ^ 8) * 2 ^ 224 +
    (L4 / 2 ^ 28 % 2 ^ 8) * 2 ^ 232 + (L4 / 2 ^ 36 % 2 ^ 8) * 2 ^ 240 +
    (L4 / 2 ^ 44 % 2 ^ 8) * 2 ^ 248
      = L0 + 2 ^ 51 * L1 + 2 ^ 102 * L2 + 2 ^ 153 * L3 + 2 ^ 204 * L4 := by
  have d0 : L0 = L0 % 2 ^ 8 + 2 ^ 8 * (L0 / 2 ^ 8 % 2 ^ 8) + 2 ^ 16 * (L0 / 2 ^ 16 % 2 ^ 8)
      + 2 ^ 24 * (L0 / 2 ^ 24 % 2 ^ 8) + 2 ^ 32 * (L0 / 2 ^ 32 % 2 ^ 8)
      + 2 ^ 40 * (L0 / 2 ^ 40 % 2 ^ 8) + 2 ^ 48 * (L0 / 2 ^ 48) := by omega
  have d1 : L1 = L1 % 32 + 2 ^ 5 * (L1 / 2 ^ 5 % 2 ^ 8) + 2 ^ 13 * (L1 / 2 ^ 13 % 2 ^ 8)
      + 2 ^ 21 * (L1 / 2 ^ 21 % 2 ^ 8) + 2 ^ 29 * (L1 / 2 ^ 29 % 2 ^ 8)
      + 2 ^ 37 * (L1 / 2 ^ 37 % 2 ^ 8) + 2 ^ 45 * (L1 / 2 ^ 45) := by omega
  have d2 : L2 = L2 % 4 + 2 ^ 2 * (L2 / 2 ^ 2 % 2 ^ 8) + 2 ^ 10 * (L2 / 2 ^ 10 % 2 ^ 8)
      + 2 ^ 18 * (L2 / 2 ^ 18 % 2 ^ 8) + 2 ^ 26 * (L2 / 2 ^ 26 % 2 ^ 8)
      + 2 ^ 34 * (L2 / 2 ^ 34 % 2 ^ 8) + 2 ^ 42 * (L2 / 2 ^ 42 % 2 ^ 8)
      + 2 ^ 50 * (L2 / 2 ^ 50) := by omega
  have d3 : L3 = L3 % 128 + 2 ^ 7 * (L3 / 2 ^ 7 % 2 ^ 8) + 2 ^ 15 * (L3 / 2 ^ 15 % 2 ^ 8)
      + 2 ^ 23 * (L3 / 2 ^ 23 % 2 ^ 8) + 2 ^ 31 * (L3 / 2 ^ 31 % 2 ^ 8)
      + 2 ^ 39 * (L3 / 2 ^ 39 % 2 ^ 8) + 2 ^ 47 * (L3 / 2 ^ 47) := by omega
  have d4 : L4 = L4 % 16 + 2 ^ 4 * (L4 / 2 ^ 4 % 2 ^ 8) + 2 ^ 12 * (L4 / 2 ^ 12 % 2 ^ 8)
      + 2 ^ 20 * (L4 / 2 ^ 20 % 2 ^ 8) + 2 ^ 28 * (L4 / 2 ^ 28 % 2 ^ 8)
      + 2 ^ 36 * (L4 / 2 ^ 36 % 2 ^ 8) + 2 ^ 44 * (L4 / 2 ^ 44 % 2 ^ 8) := by omega
  have e6 : (L0 / 2 ^ 48 + L1 * 2 ^ 3) % 2 ^ 8 = L0 / 2 ^ 48 + 8 * (L1 % 32) := by omega
  have e12 : (L1 / 2 ^ 45 + L2 * 2 ^ 6) % 2 ^ 8 = L1 / 2 ^ 45 + 64 * (L2 % 4) := by omega
  have e19 : (L2 / 2 ^ 50 + L3 * 2 ^ 1) % 2 ^ 8 = L2 / 2 ^ 50 + 2 * (L3 % 128) := by omega
  have e25 : (L3 / 2 ^ 47 + L4 * 2 ^ 4) % 2 ^ 8 = L3 / 2 ^ 47 + 16 * (L4 % 16) := by omega
  rw [e6, e12, e19, e25]
  omega

/-- The final reduction in `to_bytes`: the `q` chain decides whether the value is at least `p`,
and the fold that follows subtracts `p` exactly when it is. -/
theorem canonicalise (F0 F1 F2 F3 F4 E C Q Q1 Q2 Q3 Q4 M0 C1 M1 C2 M2 C3 M3 C4 M4 : Nat)
    (b0 : F0 < 2 ^ 51 + 19) (b1 : F1 < 2 ^ 51 + 1) (b2 : F2 < 2 ^ 51 + 1)
    (b3 : F3 < 2 ^ 51 + 1) (b4 : F4 < 2 ^ 51 + 1)
    (hq : Q = (F0 + 19) / 2 ^ 51) (hq1 : Q1 = (F1 + Q) / 2 ^ 51)
    (hq2 : Q2 = (F2 + Q1) / 2 ^ 51) (hq3 : Q3 = (F3 + Q2) / 2 ^ 51)
    (hq4 : Q4 = (F4 + Q3) / 2 ^ 51)
    (hm0 : M0 = (F0 + 19 * Q4) % 2 ^ 51) (hc1 : C1 = F1 + (F0 + 19 * Q4) / 2 ^ 51)
    (hm1 : M1 = C1 % 2 ^ 51) (hc2 : C2 = F2 + C1 / 2 ^ 51) (hm2 : M2 = C2 % 2 ^ 51)
    (hc3 : C3 = F3 + C2 / 2 ^ 51) (hm3 : M3 = C3 % 2 ^ 51)
    (hc4 : C4 = F4 + C3 / 2 ^ 51) (hm4 : M4 = C4 % 2 ^ 51)
    (hred : F0 + 2 ^ 51 * F1 + 2 ^ 102 * F2 + 2 ^ 153 * F3 + 2 ^ 204 * F4 + p * C = E) :
    M0 + 2 ^ 51 * M1 + 2 ^ 102 * M2 + 2 ^ 153 * M3 + 2 ^ 204 * M4 = E % p := by
  have hsum : F0 + 2 ^ 51 * F1 + 2 ^ 102 * F2 + 2 ^ 153 * F3 + 2 ^ 204 * F4 + 19
      = (F0 + 19) % 2 ^ 51 + 2 ^ 51 * ((F1 + Q) % 2 ^ 51) + 2 ^ 102 * ((F2 + Q1) % 2 ^ 51)
        + 2 ^ 153 * ((F3 + Q2) % 2 ^ 51) + 2 ^ 204 * ((F4 + Q3) % 2 ^ 51)
        + 2 ^ 255 * Q4 := by omega
  have hq4le : Q4 ≤ 1 := by omega
  have hres : M0 + 2 ^ 51 * M1 + 2 ^ 102 * M2 + 2 ^ 153 * M3 + 2 ^ 204 * M4 + 2 ^ 255 * Q4
      = F0 + 19 * Q4 + 2 ^ 51 * F1 + 2 ^ 102 * F2 + 2 ^ 153 * F3 + 2 ^ 204 * F4 := by omega
  simp only [p] at hred ⊢
  omega

namespace Field
set_option maxHeartbeats 4000000 in
/-- `to_bytes` writes the canonical representative of the element, little-endian. It reduces
fully: the `q` chain decides whether the value is at least `p`, and subtracts `p` if it is. -/
theorem to_bytes_spec (a : FieldElement51) (ha : Bnd 52 a) :
    FieldElement51.to_bytes a ⦃ r => bytesVal r = eval a % p ⦄ := by
  have h0 := ha 0 (by norm_num); have h1 := ha 1 (by norm_num); have h2 := ha 2 (by norm_num)
  have h3 := ha 3 (by norm_num); have h4 := ha 4 (by norm_num)
  unfold FieldElement51.to_bytes
  step with reduce_limbs as ⟨ fe, e0, e1, e2, e3, e4 ⟩
  have b0 : limb fe 0 < 2 ^ 51 + 19 := by rw [e0]; omega
  have b1 : limb fe 1 < 2 ^ 51 + 1 := by rw [e1]; omega
  have b2 : limb fe 2 < 2 ^ 51 + 1 := by rw [e2]; omega
  have b3 : limb fe 3 < 2 ^ 51 + 1 := by rw [e3]; omega
  have b4 : limb fe 4 < 2 ^ 51 + 1 := by rw [e4]; omega
  have hred : limb fe 0 + 2 ^ 51 * limb fe 1 + 2 ^ 102 * limb fe 2 + 2 ^ 153 * limb fe 3
      + 2 ^ 204 * limb fe 4 + p * (limb a 4 / 2 ^ 51) = eval a := by
    simp only [eval, e0, e1, e2, e3, e4, p]; omega
  clear h0 h1 h2 h3 h4 ha e0 e1 e2 e3 e4
  step* by scalar_tac
  all_goals (
    have hm := u64_max_eq
    try (have hsz : Std.U64.size = 2 ^ 64 := by scalar_tac)
    try (have hmv : low_51_bit_mask.val = 2 ^ 51 - 1 := by rw [low_51_bit_mask_post1, i12_post1, hsz, Nat.shiftLeft_eq]; norm_num)
    try (have hand : ∀ x : Std.U64, (x &&& low_51_bit_mask).val = x.val % 2 ^ 51 := fun x => by rw [show ((x &&& low_51_bit_mask).val) = x.val &&& low_51_bit_mask.val from rfl, hmv]; exact Nat.and_two_pow_sub_one_eq_mod _ _)
    try (have f_i : i.val = limb fe 0 := by rw [i_post, limb_eq_getElem])
    try (have f_i2 : i2.val = limb fe 1 := by rw [i2_post, limb_eq_getElem])
    try (have f_i4 : i4.val = limb fe 2 := by rw [i4_post, limb_eq_getElem])
    try (have f_i6 : i6.val = limb fe 3 := by rw [i6_post, limb_eq_getElem])
    try (have f_i8 : i8.val = limb fe 4 := by rw [i8_post, limb_eq_getElem])
    try (have vq : q.val = (limb fe 0 + 19) / 2 ^ 51 := by rw [q_post1, i1_post, f_i, Nat.shiftRight_eq_div_pow])
    try (have vq1 : q1.val = (limb fe 1 + q.val) / 2 ^ 51 := by rw [q1_post1, i3_post, f_i2, Nat.shiftRight_eq_div_pow])
    try (have vq2 : q2.val = (limb fe 2 + q1.val) / 2 ^ 51 := by rw [q2_post1, i5_post, f_i4, Nat.shiftRight_eq_div_pow])
    try (have vq3 : q3.val = (limb fe 3 + q2.val) / 2 ^ 51 := by rw [q3_post1, i7_post, f_i6, Nat.shiftRight_eq_div_pow])
    try (have vq4 : q4.val = (limb fe 4 + q3.val) / 2 ^ 51 := by rw [q4_post1, i9_post, f_i8, Nat.shiftRight_eq_div_pow])
    try (have v11 : i11.val = limb fe 0 + 19 * q4.val := by rw [i11_post, i10_post, f_i])
    try (have r13 : i13.val = i11.val := by rw [i13_post, limb_eq_getElem]; simp only [limbs_post]; simp [limb_set])
    try (have v14 : i14.val = i11.val / 2 ^ 51 := by rw [i14_post1, r13, Nat.shiftRight_eq_div_pow])
    try (have r15 : i15.val = limb fe 1 := by rw [i15_post, limb_eq_getElem]; simp only [limbs_post]; simp [limb_set])
    try (have v16 : i16.val = limb fe 1 + i14.val := by rw [i16_post, r15])
    try (have r17 : i17.val = i11.val := by rw [i17_post, limb_eq_getElem]; simp only [limbs1_post, limbs_post]; simp [limb_set])
    try (have v18 : i18.val = i11.val % 2 ^ 51 := by rw [i18_post1, hand, r17])
    try (have r19 : i19.val = i16.val := by rw [i19_post, limb_eq_getElem]; simp only [limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v20 : i20.val = i16.val / 2 ^ 51 := by rw [i20_post1, r19, Nat.shiftRight_eq_div_pow])
    try (have r21 : i21.val = limb fe 2 := by rw [i21_post, limb_eq_getElem]; simp only [limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v22 : i22.val = limb fe 2 + i20.val := by rw [i22_post, r21])
    try (have r23 : i23.val = i16.val := by rw [i23_post, limb_eq_getElem]; simp only [limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v24 : i24.val = i16.val % 2 ^ 51 := by rw [i24_post1, hand, r23])
    try (have r25 : i25.val = i22.val := by rw [i25_post, limb_eq_getElem]; simp only [limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v26 : i26.val = i22.val / 2 ^ 51 := by rw [i26_post1, r25, Nat.shiftRight_eq_div_pow])
    try (have r27 : i27.val = limb fe 3 := by rw [i27_post, limb_eq_getElem]; simp only [limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v28 : i28.val = limb fe 3 + i26.val := by rw [i28_post, r27])
    try (have r29 : i29.val = i22.val := by rw [i29_post, limb_eq_getElem]; simp only [limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v30 : i30.val = i22.val % 2 ^ 51 := by rw [i30_post1, hand, r29])
    try (have r31 : i31.val = i28.val := by rw [i31_post, limb_eq_getElem]; simp only [limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v32 : i32.val = i28.val / 2 ^ 51 := by rw [i32_post1, r31, Nat.shiftRight_eq_div_pow])
    try (have r33 : i33.val = limb fe 4 := by rw [i33_post, limb_eq_getElem]; simp only [limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v34 : i34.val = limb fe 4 + i32.val := by rw [i34_post, r33])
    try (have r35 : i35.val = i28.val := by rw [i35_post, limb_eq_getElem]; simp only [limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v36 : i36.val = i28.val % 2 ^ 51 := by rw [i36_post1, hand, r35])
    try (have r37 : i37.val = i34.val := by rw [i37_post, limb_eq_getElem]; simp only [limbs8_post, limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have v38 : i38.val = i34.val % 2 ^ 51 := by rw [i38_post1, hand, r37])
    try (have r39 : i39.val = i18.val := by rw [i39_post, limb_eq_getElem]; simp only [limbs9_post, limbs8_post, limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have r52 : i52.val = i24.val := by rw [i52_post, limb_eq_getElem]; simp only [limbs9_post, limbs8_post, limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have r67 : i67.val = i30.val := by rw [i67_post, limb_eq_getElem]; simp only [limbs9_post, limbs8_post, limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have r84 : i84.val = i36.val := by rw [i84_post, limb_eq_getElem]; simp only [limbs9_post, limbs8_post, limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    try (have r99 : i99.val = i38.val := by rw [i99_post, limb_eq_getElem]; simp only [limbs9_post, limbs8_post, limbs7_post, limbs6_post, limbs5_post, limbs4_post, limbs3_post, limbs2_post, limbs1_post, limbs_post]; simp [limb_set])
    skip)
  all_goals (try omega)
  -- the top bit of the last byte is clear
  all_goals (
    have hL4 : i99.val < 2 ^ 51 := by rw [r99, v38]; exact Nat.mod_lt _ (by norm_num)
    have hL0 : i39.val < 2 ^ 51 := by rw [r39, v18]; exact Nat.mod_lt _ (by norm_num)
    have hL1 : i52.val < 2 ^ 51 := by rw [r52, v24]; exact Nat.mod_lt _ (by norm_num)
    have hL2 : i67.val < 2 ^ 51 := by rw [r67, v30]; exact Nat.mod_lt _ (by norm_num)
    have hL3 : i84.val < 2 ^ 51 := by rw [r84, v36]; exact Nat.mod_lt _ (by norm_num)
    have c0 : i40.val = i39.val % 2 ^ 8 := by rw [i40_post, cast8_val]
    have c1 : i42.val = i39.val / 2 ^ 8 % 2 ^ 8 := by rw [i42_post, cast8_val, i41_post1, Nat.shiftRight_eq_div_pow]
    have c2 : i44.val = i39.val / 2 ^ 16 % 2 ^ 8 := by rw [i44_post, cast8_val, i43_post1, Nat.shiftRight_eq_div_pow]
    have c3 : i46.val = i39.val / 2 ^ 24 % 2 ^ 8 := by rw [i46_post, cast8_val, i45_post1, Nat.shiftRight_eq_div_pow]
    have c4 : i48.val = i39.val / 2 ^ 32 % 2 ^ 8 := by rw [i48_post, cast8_val, i47_post1, Nat.shiftRight_eq_div_pow]
    have c5 : i50.val = i39.val / 2 ^ 40 % 2 ^ 8 := by rw [i50_post, cast8_val, i49_post1, Nat.shiftRight_eq_div_pow]
    have hx6 : i51.val < 2 ^ 3 := by
      rw [i51_post1, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [show (2:Nat) ^ 48 * 2 ^ 3 = 2 ^ 51 by norm_num]; exact hL0)
    have c6 : i55.val = (i39.val / 2 ^ 48 + i52.val * 2 ^ 3) % 2 ^ 8 := by rw [i55_post, cast8_val, i54_post1, or_step' hx6 hL1 i53_post1 (by norm_num), i51_post1, Nat.shiftRight_eq_div_pow]
    have c7 : i57.val = i52.val / 2 ^ 5 % 2 ^ 8 := by rw [i57_post, cast8_val, i56_post1, Nat.shiftRight_eq_div_pow]
    have c8 : i59.val = i52.val / 2 ^ 13 % 2 ^ 8 := by rw [i59_post, cast8_val, i58_post1, Nat.shiftRight_eq_div_pow]
    have c9 : i61.val = i52.val / 2 ^ 21 % 2 ^ 8 := by rw [i61_post, cast8_val, i60_post1, Nat.shiftRight_eq_div_pow]
    have c10 : i63.val = i52.val / 2 ^ 29 % 2 ^ 8 := by rw [i63_post, cast8_val, i62_post1, Nat.shiftRight_eq_div_pow]
    have c11 : i65.val = i52.val / 2 ^ 37 % 2 ^ 8 := by rw [i65_post, cast8_val, i64_post1, Nat.shiftRight_eq_div_pow]
    have hx12 : i66.val < 2 ^ 6 := by
      rw [i66_post1, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [show (2:Nat) ^ 45 * 2 ^ 6 = 2 ^ 51 by norm_num]; exact hL1)
    have c12 : i70.val = (i52.val / 2 ^ 45 + i67.val * 2 ^ 6) % 2 ^ 8 := by rw [i70_post, cast8_val, i69_post1, or_step' hx12 hL2 i68_post1 (by norm_num), i66_post1, Nat.shiftRight_eq_div_pow]
    have c13 : i72.val = i67.val / 2 ^ 2 % 2 ^ 8 := by rw [i72_post, cast8_val, i71_post1, Nat.shiftRight_eq_div_pow]
    have c14 : i74.val = i67.val / 2 ^ 10 % 2 ^ 8 := by rw [i74_post, cast8_val, i73_post1, Nat.shiftRight_eq_div_pow]
    have c15 : i76.val = i67.val / 2 ^ 18 % 2 ^ 8 := by rw [i76_post, cast8_val, i75_post1, Nat.shiftRight_eq_div_pow]
    have c16 : i78.val = i67.val / 2 ^ 26 % 2 ^ 8 := by rw [i78_post, cast8_val, i77_post1, Nat.shiftRight_eq_div_pow]
    have c17 : i80.val = i67.val / 2 ^ 34 % 2 ^ 8 := by rw [i80_post, cast8_val, i79_post1, Nat.shiftRight_eq_div_pow]
    have c18 : i82.val = i67.val / 2 ^ 42 % 2 ^ 8 := by rw [i82_post, cast8_val, i81_post1, Nat.shiftRight_eq_div_pow]
    have hx19 : i83.val < 2 ^ 1 := by
      rw [i83_post1, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [show (2:Nat) ^ 50 * 2 ^ 1 = 2 ^ 51 by norm_num]; exact hL2)
    have c19 : i87.val = (i67.val / 2 ^ 50 + i84.val * 2 ^ 1) % 2 ^ 8 := by rw [i87_post, cast8_val, i86_post1, or_step' hx19 hL3 i85_post1 (by norm_num), i83_post1, Nat.shiftRight_eq_div_pow]
    have c20 : i89.val = i84.val / 2 ^ 7 % 2 ^ 8 := by rw [i89_post, cast8_val, i88_post1, Nat.shiftRight_eq_div_pow]
    have c21 : i91.val = i84.val / 2 ^ 15 % 2 ^ 8 := by rw [i91_post, cast8_val, i90_post1, Nat.shiftRight_eq_div_pow]
    have c22 : i93.val = i84.val / 2 ^ 23 % 2 ^ 8 := by rw [i93_post, cast8_val, i92_post1, Nat.shiftRight_eq_div_pow]
    have c23 : i95.val = i84.val / 2 ^ 31 % 2 ^ 8 := by rw [i95_post, cast8_val, i94_post1, Nat.shiftRight_eq_div_pow]
    have c24 : i97.val = i84.val / 2 ^ 39 % 2 ^ 8 := by rw [i97_post, cast8_val, i96_post1, Nat.shiftRight_eq_div_pow]
    have hx25 : i98.val < 2 ^ 4 := by
      rw [i98_post1, Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [show (2:Nat) ^ 47 * 2 ^ 4 = 2 ^ 51 by norm_num]; exact hL3)
    have c25 : i102.val = (i84.val / 2 ^ 47 + i99.val * 2 ^ 4) % 2 ^ 8 := by rw [i102_post, cast8_val, i101_post1, or_step' hx25 hL4 i100_post1 (by norm_num), i98_post1, Nat.shiftRight_eq_div_pow]
    have c26 : i104.val = i99.val / 2 ^ 4 % 2 ^ 8 := by rw [i104_post, cast8_val, i103_post1, Nat.shiftRight_eq_div_pow]
    have c27 : i106.val = i99.val / 2 ^ 12 % 2 ^ 8 := by rw [i106_post, cast8_val, i105_post1, Nat.shiftRight_eq_div_pow]
    have c28 : i108.val = i99.val / 2 ^ 20 % 2 ^ 8 := by rw [i108_post, cast8_val, i107_post1, Nat.shiftRight_eq_div_pow]
    have c29 : i110.val = i99.val / 2 ^ 28 % 2 ^ 8 := by rw [i110_post, cast8_val, i109_post1, Nat.shiftRight_eq_div_pow]
    have c30 : i112.val = i99.val / 2 ^ 36 % 2 ^ 8 := by rw [i112_post, cast8_val, i111_post1, Nat.shiftRight_eq_div_pow]
    have c31 : i114.val = i99.val / 2 ^ 44 % 2 ^ 8 := by rw [i114_post, cast8_val, i113_post1, Nat.shiftRight_eq_div_pow]
    have h114 : i114.val < 2 ^ 7 := by
      rw [c31]
      exact lt_of_le_of_lt (Nat.mod_le _ _)
        (Nat.div_lt_of_lt_mul (by rw [show (2:Nat) ^ 44 * 2 ^ 7 = 2 ^ 51 by norm_num]; exact hL4))
    skip)
  on_goal 1 => (
    have h115 : i115.val = i114.val := by rw [i115_post, s32_post]; simp
    have h116 : i116.val = 0 := by
      rw [show i116.val = i115.val &&& (128#u8).val from by rw [i116_post1]; rfl,
        show (128#u8).val = 2 ^ 7 from rfl, h115]
      exact and_two_pow_seven _ h114
    scalar_tac)
  have hV : bytesVal s32 = i39.val + 2 ^ 51 * i52.val + 2 ^ 102 * i67.val
      + 2 ^ 153 * i84.val + 2 ^ 204 * i99.val := by
    rw [s32_post, s31_post, s30_post, s29_post, s28_post, s27_post, s26_post, s25_post, s24_post, s23_post, s22_post, s21_post, s20_post, s19_post, s18_post, s17_post, s16_post, s15_post, s14_post, s13_post, s12_post, s11_post, s10_post, s9_post, s8_post, s7_post, s6_post, s5_post, s4_post, s3_post, s2_post, s1_post, bytesVal_set32,
      c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
      c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]
    exact byteAssembly _ _ _ _ _ hL0 hL1 hL2 hL3 hL4
  have hC : i39.val + 2 ^ 51 * i52.val + 2 ^ 102 * i67.val + 2 ^ 153 * i84.val
      + 2 ^ 204 * i99.val = eval a % p := by
    rw [r39, r52, r67, r84, r99]
    exact canonicalise (limb fe 0) (limb fe 1) (limb fe 2) (limb fe 3) (limb fe 4)
      (eval a) (limb a 4 / 2 ^ 51) q.val q1.val q2.val q3.val q4.val
      i18.val i16.val i24.val i22.val i30.val i28.val i36.val i34.val i38.val
      b0 b1 b2 b3 b4 vq vq1 vq2 vq3 vq4
      (by rw [v18, v11]) (by rw [v16, v14, v11]) v24 (by rw [v22, v20]) v30
      (by rw [v28, v26]) v36 (by rw [v34, v32]) v38 hred
  rw [hV, hC]



end Field
