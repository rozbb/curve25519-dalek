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
open X25519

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

/-! ## The swap on field elements and on projective points -/

/-- Two five-limb arrays with the same limbs are the same array. -/
theorem array5_ext {x y : Std.Array Std.U64 5#usize} (h : ∀ i < 5, x.val[i]! = y.val[i]!) :
    x = y := by
  apply Subtype.ext
  have hx : x.val.length = 5 := x.property
  have hy : y.val.length = 5 := y.property
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have := h i (by omega)
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
  simpa using this

@[step]
theorem fe_cswap0 (a b : FieldElement51) :
    FieldElement51.Insts.SubtleConditionallySelectable.conditional_swap a b 0#u8
      ⦃ (x, y) => x = a ∧ y = b ⦄ := by
  unfold FieldElement51.Insts.SubtleConditionallySelectable.conditional_swap
  step*
  constructor <;>
    (apply array5_ext
     intro i hi
     subst_vars
     match i, hi with
     | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp)

@[step]
theorem fe_cswap1 (a b : FieldElement51) :
    FieldElement51.Insts.SubtleConditionallySelectable.conditional_swap a b 1#u8
      ⦃ (x, y) => x = b ∧ y = a ⦄ := by
  unfold FieldElement51.Insts.SubtleConditionallySelectable.conditional_swap
  step*
  constructor <;>
    (apply array5_ext
     intro i hi
     subst_vars
     match i, hi with
     | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp)

@[step]
theorem pp_cswap0 (a b : montgomery.ProjectivePoint) :
    montgomery.ProjectivePoint.Insts.SubtleConditionallySelectable.conditional_swap a b 0#u8
      ⦃ (x, y) => x = a ∧ y = b ⦄ := by
  unfold montgomery.ProjectivePoint.Insts.SubtleConditionallySelectable.conditional_swap
  step*
  subst_vars
  constructor <;> rfl

@[step]
theorem pp_cswap1 (a b : montgomery.ProjectivePoint) :
    montgomery.ProjectivePoint.Insts.SubtleConditionallySelectable.conditional_swap a b 1#u8
      ⦃ (x, y) => x = b ∧ y = a ⦄ := by
  unfold montgomery.ProjectivePoint.Insts.SubtleConditionallySelectable.conditional_swap
  step*
  subst_vars
  constructor <;> rfl

end Field
