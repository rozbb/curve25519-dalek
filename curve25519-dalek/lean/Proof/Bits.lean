import Proof.LadderSpec
import Proof.Constants

/-!
# Bytes and bits

The extracted code speaks in 32-byte arrays; the ladder walks their bits; the specification
decodes them as little-endian integers. `bytesVal` is the integer, and this module says the
other two agree with it: byte `j` is a window on it, `Scalar::bit i` is its bit `i`, and the
integer determines the array.
-/

open Aeneas Aeneas.Std
open Field Kummer
open X25519

set_option maxHeartbeats 4000000

namespace Field

/-- Byte `j` is what you get by shifting the little-endian value down and truncating. -/
theorem bytesVal_byte (b : Std.Array Std.U8 32#usize) (j : Nat) (hj : j < 32) :
    bytesVal b / 2 ^ (8 * j) % 2 ^ 8 = byteAt b j := by
  have h0 := byteAt_lt b 0; have h1 := byteAt_lt b 1; have h2 := byteAt_lt b 2
  have h3 := byteAt_lt b 3; have h4 := byteAt_lt b 4; have h5 := byteAt_lt b 5
  have h6 := byteAt_lt b 6; have h7 := byteAt_lt b 7; have h8 := byteAt_lt b 8
  have h9 := byteAt_lt b 9; have h10 := byteAt_lt b 10; have h11 := byteAt_lt b 11
  have h12 := byteAt_lt b 12; have h13 := byteAt_lt b 13; have h14 := byteAt_lt b 14
  have h15 := byteAt_lt b 15; have h16 := byteAt_lt b 16; have h17 := byteAt_lt b 17
  have h18 := byteAt_lt b 18; have h19 := byteAt_lt b 19; have h20 := byteAt_lt b 20
  have h21 := byteAt_lt b 21; have h22 := byteAt_lt b 22; have h23 := byteAt_lt b 23
  have h24 := byteAt_lt b 24; have h25 := byteAt_lt b 25; have h26 := byteAt_lt b 26
  have h27 := byteAt_lt b 27; have h28 := byteAt_lt b 28; have h29 := byteAt_lt b 29
  have h30 := byteAt_lt b 30; have h31 := byteAt_lt b 31
  simp only [bytesVal]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => norm_num; omega
  | _ + 32, h => omega

theorem bytesVal_lt (b : Std.Array Std.U8 32#usize) : bytesVal b < 2 ^ 256 := by
  have h0 := byteAt_lt b 0; have h1 := byteAt_lt b 1; have h2 := byteAt_lt b 2
  have h3 := byteAt_lt b 3; have h4 := byteAt_lt b 4; have h5 := byteAt_lt b 5
  have h6 := byteAt_lt b 6; have h7 := byteAt_lt b 7; have h8 := byteAt_lt b 8
  have h9 := byteAt_lt b 9; have h10 := byteAt_lt b 10; have h11 := byteAt_lt b 11
  have h12 := byteAt_lt b 12; have h13 := byteAt_lt b 13; have h14 := byteAt_lt b 14
  have h15 := byteAt_lt b 15; have h16 := byteAt_lt b 16; have h17 := byteAt_lt b 17
  have h18 := byteAt_lt b 18; have h19 := byteAt_lt b 19; have h20 := byteAt_lt b 20
  have h21 := byteAt_lt b 21; have h22 := byteAt_lt b 22; have h23 := byteAt_lt b 23
  have h24 := byteAt_lt b 24; have h25 := byteAt_lt b 25; have h26 := byteAt_lt b 26
  have h27 := byteAt_lt b 27; have h28 := byteAt_lt b 28; have h29 := byteAt_lt b 29
  have h30 := byteAt_lt b 30; have h31 := byteAt_lt b 31
  simp only [bytesVal]
  omega

/-- `Scalar::bit` reads the bits of the little-endian value. -/
theorem bitAt_eq (b : Std.Array Std.U8 32#usize) (i : Nat) (hi : i < 256) :
    bitAt b i = Nat.testBit (bytesVal b) i := by
  have hj : i / 8 < 32 := by omega
  have hb := bytesVal_byte b (i / 8) hj
  have hi8 : 8 * (i / 8) + i % 8 = i := by omega
  calc bitAt b i = Nat.testBit (byteAt b (i / 8)) (i % 8) := by
        simp only [bitAt, Nat.testBit_eq_decide_div_mod_eq]
    _ = Nat.testBit (bytesVal b / 2 ^ (8 * (i / 8)) % 2 ^ 8) (i % 8) := by rw [hb]
    _ = Nat.testBit (bytesVal b / 2 ^ (8 * (i / 8))) (i % 8) := by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (show i % 8 < 8 by omega), Bool.true_and]
    _ = Nat.testBit (bytesVal b) i := by
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, hi8]

/-- The ladder's accumulated scalar is the low bits of the little-endian value. -/
theorem bitsBelow_bitAt (b : Std.Array Std.U8 32#usize) :
    ∀ i, i ≤ 256 → Kummer.bitsBelow (bitAt b) i = bytesVal b % 2 ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [Kummer.bitsBelow, Nat.mod_one]
  | succ i ih =>
    intro hi
    rw [Kummer.bitsBelow, ih (by omega), bitAt_eq b i (by omega), Nat.mod_pow_succ]
    cases h : Nat.testBit (bytesVal b) i <;>
      rw [Nat.testBit_eq_decide_div_mod_eq] at h
    · rw [decide_eq_false_iff_not] at h
      rw [show bytesVal b / 2 ^ i % 2 = 0 by omega]
      simp
    · rw [decide_eq_true_iff] at h
      rw [h]
      simp [Nat.add_comm]

theorem bitsBelow_bitAt_255 (b : Std.Array Std.U8 32#usize) (h : bytesVal b < 2 ^ 255) :
    Kummer.bitsBelow (bitAt b) 255 = bytesVal b := by
  rw [bitsBelow_bitAt b 255 (by norm_num), Nat.mod_eq_of_lt h]


/-- Thirty-two bytes are determined by their bytes. -/
theorem array_ext (a b : Std.Array Std.U8 32#usize) (h : ∀ j < 32, byteAt a j = byteAt b j) :
    a = b := by
  have ha : a.val.length = 32 := a.property
  have hb : b.val.length = 32 := b.property
  apply Subtype.ext
  apply List.ext_getElem (by rw [ha, hb])
  intro j h1 h2
  have hj := h j (by omega)
  simp only [byteAt, ← getElem_bang _ _ h1, ← getElem_bang _ _ h2] at hj
  exact Std.UScalar.eq_imp _ _ hj

/-- …and hence by the number they spell out. -/
theorem bytesVal_inj {a b : Std.Array Std.U8 32#usize} (h : bytesVal a = bytesVal b) : a = b := by
  refine array_ext a b fun j hj => ?_
  rw [← bytesVal_byte a j hj, ← bytesVal_byte b j hj, h]

end Field
