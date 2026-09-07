import Proof.FieldBytes

/-!
# Constant-time conditional swap

`subtle`'s `conditional_swap` on `u64` builds a mask — `0` or all ones — out of the choice bit
by negating it as a signed integer, and then swaps with three xors. The two specifications
below are stated at the two literal choices, because that is how the ladder uses it: the
`massert` in `ladder_step` establishes that the choice is `0` or `1` before the call.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Field

/-- Choice `0` leaves the pair alone. -/
@[step]
theorem cswap0 (a b : Std.U64) :
    U64.Insts.SubtleConditionallySelectable.conditional_swap a b 0#u8
      ⦃ (x, y) => x = a ∧ y = b ⦄ := by
  unfold U64.Insts.SubtleConditionallySelectable.conditional_swap
  unfold subtle.Choice.unwrap_u8
  step* by (simp [Std.UScalar.hcast]; decide)
  have hi1 : i1 = 0#i64 := by rw [i1_post]; rfl
  have hi2 : i2 = 0#i64 := by scalar_tac
  have hmask : mask = 0#u64 := by rw [mask_post, hi2]; rfl
  have ht : t = 0#u64 := by
    apply Std.U64.bv_eq_imp_eq; rw [t_post2, hmask]; simp
  constructor <;> (apply Std.U64.bv_eq_imp_eq)
  · rw [a1_post2, ht]; simp
  · rw [b1_post2, ht]; simp

/-- Choice `1` swaps the pair. -/
@[step]
theorem cswap1 (a b : Std.U64) :
    U64.Insts.SubtleConditionallySelectable.conditional_swap a b 1#u8
      ⦃ (x, y) => x = b ∧ y = a ⦄ := by
  unfold U64.Insts.SubtleConditionallySelectable.conditional_swap
  unfold subtle.Choice.unwrap_u8
  step* by (simp [Std.UScalar.hcast]; decide)
  have hi1v : i1.val = 1 := by rw [i1_post]; rfl
  have hi2v : i2.val = -1 := by rw [i2_post, hi1v]; try norm_num
  have hmaskval : mask.val = 18446744073709551615 := by
    rw [mask_post, Std.IScalar.hcast_val_eq, hi2v]
    norm_num [Std.UScalarTy.numBits]
    try rfl
  have ht : t.val = i3.val := by
    rw [t_post1]
    show mask.val &&& i3.val = i3.val
    rw [hmaskval, Nat.and_comm, show (18446744073709551615 : Nat) = 2 ^ 64 - 1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by scalar_tac)]
  have hi3v : i3.val = a.val ^^^ b.val := by rw [i3_post1]; rfl
  have ha1 : a1.val = b.val := by
    rw [a1_post1]
    show a.val ^^^ t.val = b.val
    rw [ht, hi3v, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have hb1 : b1.val = a.val := by
    rw [b1_post1]
    show b.val ^^^ t.val = a.val
    rw [ht, hi3v, Nat.xor_comm a.val b.val, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  constructor <;> scalar_tac

end Field
