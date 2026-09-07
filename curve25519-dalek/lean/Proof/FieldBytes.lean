import Proof.FieldPow

/-!
# `from_bytes`

`from_bytes` reads 32 little-endian bytes as a field element: it loads five overlapping
eight-byte windows and slices 51 bits out of each. The value it represents is therefore the
integer the bytes spell out, with bit 255 dropped — which is exactly what RFC 7748's
`decodeUCoordinate` does with `bits = 255`.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Field

/-! ## Disjoint `or` is addition -/

/-- `x ||| (y <<< k)` is `x + y * 2^k` when `x` has no bits at or above `k`. -/
theorem or_shift (x y k : ℕ) (hx : x < 2 ^ k) : x ||| (y <<< k) = x + y * 2 ^ k := by
  rw [show x + y * 2 ^ k = 2 ^ k * y + x by ring]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul_add y hx j]
  by_cases h : j < k
  · simp [h, show ¬ (j ≥ k) by omega]
  · have hxj : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [h, show j ≥ k by omega, Nat.testBit_lt_two_pow hxj]

/-- One step of `load8_at`'s byte chain. -/
theorem or_step {x y z : Std.U64} {k : ℕ} (hx : x.val < 2 ^ k) (hy : y.val < 2 ^ 8)
    (hz : z.val = y.val <<< k % Std.U64.size) (hk : k + 8 ≤ 64) :
    (x ||| z).val = x.val + y.val * 2 ^ k := by
  have hsize : Std.U64.size = 2 ^ 64 := by scalar_tac
  have hlt : y.val * 2 ^ k < 2 ^ 64 := by
    calc y.val * 2 ^ k < 2 ^ 8 * 2 ^ k := by
          exact (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mpr hy
    _ = 2 ^ (k + 8) := by ring
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hzv : z.val = y.val * 2 ^ k := by
    rw [hz, hsize, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  show x.val ||| z.val = _
  rw [hzv, ← Nat.shiftLeft_eq, or_shift _ _ _ hx, Nat.shiftLeft_eq]

/-- The byte at index `j` of a 32-byte array, as a natural number. -/
def byteAt (b : Std.Array Std.U8 32#usize) (j : Nat) : Nat := (b.val[j]!).val

theorem byteAt_lt (b : Std.Array Std.U8 32#usize) (j : Nat) : byteAt b j < 2 ^ 8 := by
  simp only [byteAt]; scalar_tac


theorem getElem_bang {α : Type _} [Inhabited α] (l : List α) (j : Nat) (h : j < l.length) :
    l[j]'h = l[j]! := (getElem!_pos l j h).symm

/-- The byte at index `j` of a slice, as a natural number. -/
def sliceByte (s : Slice Std.U8) (j : Nat) : Nat := (s.val[j]!).val

theorem sliceByte_lt (s : Slice Std.U8) (j : Nat) : sliceByte s j < 2 ^ 8 := by
  simp only [sliceByte]; scalar_tac

set_option maxHeartbeats 8000000 in
/-- `load8_at s i` reads eight little-endian bytes. -/
theorem load8_spec (s : Slice Std.U8) (i : Std.Usize) (h : i.val + 8 ≤ s.length) :
    FieldElement51.from_bytes.load8_at s i ⦃ r =>
      r.val = sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8
        + sliceByte s (i.val + 2) * 2 ^ 16 + sliceByte s (i.val + 3) * 2 ^ 24
        + sliceByte s (i.val + 4) * 2 ^ 32 + sliceByte s (i.val + 5) * 2 ^ 40
        + sliceByte s (i.val + 6) * 2 ^ 48 + sliceByte s (i.val + 7) * 2 ^ 56 ⦄ := by
  unfold FieldElement51.from_bytes.load8_at
  step* by scalar_tac
  have v0 : i2.val = sliceByte s (i.val + 0) := by
    rw [i2_post, Std.U8.cast_U64_val_eq, i1_post, getElem_bang]
    simp only [sliceByte, Nat.add_zero]
  have v1 : i5.val = sliceByte s (i.val + 1) := by
    rw [i5_post, Std.U8.cast_U64_val_eq, i4_post, getElem_bang, i3_post]
    rfl
  have v2 : i10.val = sliceByte s (i.val + 2) := by
    rw [i10_post, Std.U8.cast_U64_val_eq, i9_post, getElem_bang, i8_post]
    rfl
  have v3 : i15.val = sliceByte s (i.val + 3) := by
    rw [i15_post, Std.U8.cast_U64_val_eq, i14_post, getElem_bang, i13_post]
    rfl
  have v4 : i20.val = sliceByte s (i.val + 4) := by
    rw [i20_post, Std.U8.cast_U64_val_eq, i19_post, getElem_bang, i18_post]
    rfl
  have v5 : i25.val = sliceByte s (i.val + 5) := by
    rw [i25_post, Std.U8.cast_U64_val_eq, i24_post, getElem_bang, i23_post]
    rfl
  have v6 : i30.val = sliceByte s (i.val + 6) := by
    rw [i30_post, Std.U8.cast_U64_val_eq, i29_post, getElem_bang, i28_post]
    rfl
  have v7 : i35.val = sliceByte s (i.val + 7) := by
    rw [i35_post, Std.U8.cast_U64_val_eq, i34_post, getElem_bang, i33_post]
    rfl
  have hv0 := sliceByte_lt s (i.val + 0)
  have hv1 := sliceByte_lt s (i.val + 1)
  have hv2 := sliceByte_lt s (i.val + 2)
  have hv3 := sliceByte_lt s (i.val + 3)
  have hv4 := sliceByte_lt s (i.val + 4)
  have hv5 := sliceByte_lt s (i.val + 5)
  have hv6 := sliceByte_lt s (i.val + 6)
  have hv7 := sliceByte_lt s (i.val + 7)
  have a8 : i7.val = sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8 := by
    rw [i7_post1, or_step (by omega) (by omega) i6_post1 (by norm_num), v1, v0]
  have a16 : i12.val = (sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8) + sliceByte s (i.val + 2) * 2 ^ 16 := by
    rw [i12_post1, or_step (by omega) (by omega) i11_post1 (by norm_num), v2, a8]
  have a24 : i17.val = ((sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8) + sliceByte s (i.val + 2) * 2 ^ 16) + sliceByte s (i.val + 3) * 2 ^ 24 := by
    rw [i17_post1, or_step (by omega) (by omega) i16_post1 (by norm_num), v3, a16]
  have a32 : i22.val = (((sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8) + sliceByte s (i.val + 2) * 2 ^ 16) + sliceByte s (i.val + 3) * 2 ^ 24) + sliceByte s (i.val + 4) * 2 ^ 32 := by
    rw [i22_post1, or_step (by omega) (by omega) i21_post1 (by norm_num), v4, a24]
  have a40 : i27.val = ((((sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8) + sliceByte s (i.val + 2) * 2 ^ 16) + sliceByte s (i.val + 3) * 2 ^ 24) + sliceByte s (i.val + 4) * 2 ^ 32) + sliceByte s (i.val + 5) * 2 ^ 40 := by
    rw [i27_post1, or_step (by omega) (by omega) i26_post1 (by norm_num), v5, a32]
  have a48 : i32.val = (((((sliceByte s (i.val + 0) + sliceByte s (i.val + 1) * 2 ^ 8) + sliceByte s (i.val + 2) * 2 ^ 16) + sliceByte s (i.val + 3) * 2 ^ 24) + sliceByte s (i.val + 4) * 2 ^ 32) + sliceByte s (i.val + 5) * 2 ^ 40) + sliceByte s (i.val + 6) * 2 ^ 48 := by
    rw [i32_post1, or_step (by omega) (by omega) i31_post1 (by norm_num), v6, a40]
  rw [or_step (by omega) (by omega) i36_post1 (by norm_num), v7, a48]


/-- One step of the byte chain, for a wider right operand than a byte. -/
theorem or_step' {x y z : Std.U64} {k m : ℕ} (hx : x.val < 2 ^ k) (hy : y.val < 2 ^ m)
    (hz : z.val = y.val <<< k % Std.U64.size) (hk : k + m ≤ 64) :
    (x ||| z).val = x.val + y.val * 2 ^ k := by
  have hsize : Std.U64.size = 2 ^ 64 := by scalar_tac
  have hlt : y.val * 2 ^ k < 2 ^ 64 := by
    calc y.val * 2 ^ k < 2 ^ m * 2 ^ k := (Nat.mul_lt_mul_right (Nat.two_pow_pos k)).mpr hy
    _ = 2 ^ (k + m) := by ring
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hzv : z.val = y.val * 2 ^ k := by
    rw [hz, hsize, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  show x.val ||| z.val = _
  rw [hzv, ← Nat.shiftLeft_eq, or_shift _ _ _ hx, Nat.shiftLeft_eq]

/-- Truncating a `u64` to a `u8`. -/
theorem cast8_val (x : Std.U64) : (Std.UScalar.cast .U8 x).val = x.val % 2 ^ 8 := by
  rw [Std.UScalar.cast_val_eq]; norm_num [Std.UScalarTy.numBits]

/-- Writing one byte of a 32-byte array. -/
theorem byteAt_set (b : Std.Array Std.U8 32#usize) (j : Std.Usize) (x : Std.U8) (k : Nat)
    (hk : k < 32) : byteAt (Std.Array.set b j x) k = if k = j.val then x.val else byteAt b k := by
  have hl : b.val.length = 32 := b.property
  simp only [byteAt, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> rename_i he
  · subst he; simp [hl, hk]
  · simp [Ne.symm he]

/-- The top bit of the last byte is clear. -/
theorem and_two_pow_seven (x : ℕ) (h : x < 2 ^ 7) : x &&& 2 ^ 7 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
  by_cases hj : 7 = j
  · subst hj; simp [Nat.testBit_lt_two_pow h]
  · simp [hj]


attribute [step] load8_spec

/-- The integer 32 little-endian bytes spell out. -/
def bytesVal (b : Std.Array Std.U8 32#usize) : Nat :=
  byteAt b 0 + byteAt b 1 * 2 ^ 8 + byteAt b 2 * 2 ^ 16 + byteAt b 3 * 2 ^ 24 +
  byteAt b 4 * 2 ^ 32 + byteAt b 5 * 2 ^ 40 + byteAt b 6 * 2 ^ 48 + byteAt b 7 * 2 ^ 56 +
  byteAt b 8 * 2 ^ 64 + byteAt b 9 * 2 ^ 72 + byteAt b 10 * 2 ^ 80 + byteAt b 11 * 2 ^ 88 +
  byteAt b 12 * 2 ^ 96 + byteAt b 13 * 2 ^ 104 + byteAt b 14 * 2 ^ 112 + byteAt b 15 * 2 ^ 120 +
  byteAt b 16 * 2 ^ 128 + byteAt b 17 * 2 ^ 136 + byteAt b 18 * 2 ^ 144 + byteAt b 19 * 2 ^ 152 +
  byteAt b 20 * 2 ^ 160 + byteAt b 21 * 2 ^ 168 + byteAt b 22 * 2 ^ 176 + byteAt b 23 * 2 ^ 184 +
  byteAt b 24 * 2 ^ 192 + byteAt b 25 * 2 ^ 200 + byteAt b 26 * 2 ^ 208 + byteAt b 27 * 2 ^ 216 +
  byteAt b 28 * 2 ^ 224 + byteAt b 29 * 2 ^ 232 + byteAt b 30 * 2 ^ 240 + byteAt b 31 * 2 ^ 248

theorem sliceByte_to_slice (b : Std.Array Std.U8 32#usize) (j : Nat) :
    sliceByte (b.to_slice) j = byteAt b j := by
  simp [sliceByte, byteAt, Std.Array.to_slice]

/-- `to_bytes` writes all 32 bytes in order; this reads the result off in one step. -/
theorem bytesVal_set32 (b : Std.Array Std.U8 32#usize) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 : Std.U8) :
    bytesVal ((((((((((((((((((((((((((((((((b.set 0#usize v0).set 1#usize v1).set 2#usize v2).set 3#usize v3).set 4#usize v4).set 5#usize v5).set 6#usize v6).set 7#usize v7).set 8#usize v8).set 9#usize v9).set 10#usize v10).set 11#usize v11).set 12#usize v12).set 13#usize v13).set 14#usize v14).set 15#usize v15).set 16#usize v16).set 17#usize v17).set 18#usize v18).set 19#usize v19).set 20#usize v20).set 21#usize v21).set 22#usize v22).set 23#usize v23).set 24#usize v24).set 25#usize v25).set 26#usize v26).set 27#usize v27).set 28#usize v28).set 29#usize v29).set 30#usize v30).set 31#usize v31) =
      v0.val + v1.val * 2 ^ 8 + v2.val * 2 ^ 16 + v3.val * 2 ^ 24 + v4.val * 2 ^ 32 +
      v5.val * 2 ^ 40 + v6.val * 2 ^ 48 + v7.val * 2 ^ 56 + v8.val * 2 ^ 64 + v9.val * 2 ^ 72 +
      v10.val * 2 ^ 80 + v11.val * 2 ^ 88 + v12.val * 2 ^ 96 + v13.val * 2 ^ 104 +
      v14.val * 2 ^ 112 + v15.val * 2 ^ 120 + v16.val * 2 ^ 128 + v17.val * 2 ^ 136 +
      v18.val * 2 ^ 144 + v19.val * 2 ^ 152 + v20.val * 2 ^ 160 + v21.val * 2 ^ 168 +
      v22.val * 2 ^ 176 + v23.val * 2 ^ 184 + v24.val * 2 ^ 192 + v25.val * 2 ^ 200 +
      v26.val * 2 ^ 208 + v27.val * 2 ^ 216 + v28.val * 2 ^ 224 + v29.val * 2 ^ 232 +
      v30.val * 2 ^ 240 + v31.val * 2 ^ 248 := by
  simp [bytesVal, byteAt_set]


set_option maxHeartbeats 16000000 in
/-- `from_bytes` reads the 32 bytes as an integer and drops bit 255. -/
theorem from_bytes_spec (b : Std.Array Std.U8 32#usize) :
    FieldElement51.from_bytes b ⦃ r => eval r = bytesVal b % 2 ^ 255 ∧ Bnd 51 r ⦄ := by
  unfold FieldElement51.from_bytes
  step* by scalar_tac
  have hsz : Std.U64.size = 2 ^ 64 := by scalar_tac
  have hmask : low_51_bit_mask.val = 2 ^ 51 - 1 := by
    rw [low_51_bit_mask_post1, i_post1, hsz, Nat.shiftLeft_eq]
    norm_num
  have hand : ∀ x : Std.U64, (x &&& low_51_bit_mask).val = x.val % 2 ^ 51 := by
    intro x
    show x.val &&& low_51_bit_mask.val = _
    rw [hmask]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  simp only [s_post, s1_post, s2_post, s3_post, s4_post, sliceByte_to_slice,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add] at i1_post i3_post i6_post i9_post i12_post
  have hb : ∀ j, byteAt b j < 2 ^ 8 := byteAt_lt b
  have e0 := hand i1
  have e1 := hand i4
  have e2 := hand i7
  have e3 := hand i10
  have e4 := hand i13
  rw [← i2_post1] at e0
  rw [← i5_post1] at e1
  rw [← i8_post1] at e2
  rw [← i11_post1] at e3
  rw [← i14_post1] at e4
  simp only [Nat.shiftRight_eq_div_pow] at i4_post1 i7_post1 i10_post1 i13_post1
  refine ⟨?_, ?_⟩
  · rw [eval_make, e0, e1, e2, e3, e4, i4_post1, i7_post1, i10_post1, i13_post1,
      i1_post, i3_post, i6_post, i9_post, i12_post, bytesVal]
    have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5
    have := hb 6; have := hb 7; have := hb 8; have := hb 9; have := hb 10; have := hb 11
    have := hb 12; have := hb 13; have := hb 14; have := hb 15; have := hb 16; have := hb 17
    have := hb 18; have := hb 19; have := hb 20; have := hb 21; have := hb 22; have := hb 23
    have := hb 24; have := hb 25; have := hb 26; have := hb 27; have := hb 28; have := hb 29
    have := hb 30; have := hb 31
    omega
  · intro k hk
    match k, hk with
    | 0, _ => rw [limb_make _ _ _ _ _ 0 (by norm_num)]; simp only [List.getElem!_cons_zero]
              rw [e0]; omega
    | 1, _ => rw [limb_make _ _ _ _ _ 1 (by norm_num)]
              simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]; rw [e1]; omega
    | 2, _ => rw [limb_make _ _ _ _ _ 2 (by norm_num)]
              simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]; rw [e2]; omega
    | 3, _ => rw [limb_make _ _ _ _ _ 3 (by norm_num)]
              simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]; rw [e3]; omega
    | 4, _ => rw [limb_make _ _ _ _ _ 4 (by norm_num)]
              simp only [List.getElem!_cons_succ, List.getElem!_cons_zero]; rw [e4]; omega

end Field
