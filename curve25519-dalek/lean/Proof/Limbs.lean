import ExtractedRustSerial
import X25519

/-!
# Limb arithmetic for `FieldElement51`

`curve25519-dalek`'s `FieldElement51` is five `u64` limbs holding a field element in radix
2^51: the element represented by `l` is `∑ i, l[i] * 2^(51 i)`, taken mod `2^255 - 19`. The
limbs are *not* reduced to 51 bits between operations — that is the point of the
representation — so almost every statement about the extracted code is a statement about
`limb`s and their sizes.

This module fixes the vocabulary the rest of the proof uses:

* `limb a i` — the `i`th limb of `a`, as a natural number;
* `eval a` — the integer `a` represents, before reduction mod `p`;
* `Bnd k a` — every limb of `a` is `< 2^k`, the invariant that keeps the `u64`/`u128`
  arithmetic in the extracted code from overflowing.
-/

set_option maxRecDepth 10000

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open X25519

namespace Limbs

/-- The `i`th limb of a five-limb array, as a natural number. Out of range gives `0`. -/
def limb (a : Std.Array Std.U64 5#usize) (i : Nat) : Nat := (a.val[i]!).val

/-- The integer a five-limb array represents in radix 2^51, before reduction mod `p`. -/
def eval (a : Std.Array Std.U64 5#usize) : Nat :=
  limb a 0 + 2 ^ 51 * limb a 1 + 2 ^ 102 * limb a 2 + 2 ^ 153 * limb a 3 + 2 ^ 204 * limb a 4

/-- The base-field element a five-limb array represents. -/
def fp (a : Std.Array Std.U64 5#usize) : BaseField := (eval a : Nat)

/-- `2^255 = 19` in the base field: this is the identity that makes the radix-2^51
representation work, and every carry out of the top limb uses it. -/
theorem two_pow_255 : ((2 : BaseField)) ^ 255 = 19 := by
  have h : (2 : Nat) ^ 255 = p + 19 := by simp only [p]; norm_num
  have h2 := congrArg (Nat.cast : Nat → BaseField) h
  push_cast [ZMod.natCast_self] at h2
  exact h2

/-- `two_pow_255` in the numeral form `push_cast` leaves behind. -/
theorem two_pow_255_lit :
    (57896044618658097711785492504343953926634992332820282019728792003956564819968 : BaseField)
      = 19 := by
  rw [← two_pow_255]; norm_num

/-- Every limb of `a` is `< 2^k`. -/
def Bnd (k : Nat) (a : Std.Array Std.U64 5#usize) : Prop := ∀ i < 5, limb a i < 2 ^ k

theorem Bnd.mono {k l : Nat} {a : Std.Array Std.U64 5#usize} (h : Bnd k a) (hkl : k ≤ l) :
    Bnd l a := fun i hi => lt_of_lt_of_le (h i hi) (Nat.pow_le_pow_right (by norm_num) hkl)

/-- `u64::MAX` as a numeral. -/
theorem u64_max_eq : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac

/-- A limb always fits in a `u64`. -/
theorem limb_le_max (a : Std.Array Std.U64 5#usize) (i : Nat) : limb a i ≤ Std.U64.max := by
  simp only [limb]; scalar_tac

theorem limb_lt (a : Std.Array Std.U64 5#usize) (i : Nat) : limb a i < 2 ^ 64 := by
  simp only [limb]; scalar_tac

/-- Reading a limb through the dependent `getElem`. -/
theorem limb_eq_getElem (a : Std.Array Std.U64 5#usize) (i : Nat) (h : i < a.val.length) :
    (a.val[i]'h).val = limb a i := by
  simp only [limb, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Updating one limb. -/
theorem limb_set (a : Std.Array Std.U64 5#usize) (j : Std.Usize) (x : Std.U64) (i : Nat)
    (hi : i < 5) : limb (Std.Array.set a j x) i = if i = j.val then x.val else limb a i := by
  have hl : a.val.length = 5 := a.property
  simp only [limb, Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split <;> rename_i he
  · subst he; simp [hl, hi]
  · simp [Ne.symm he]

/-- The limbs of a literal array. -/
@[simp] theorem limb_make (l0 l1 l2 l3 l4 : Std.U64) (i : Nat) (hi : i < 5) :
    limb (Std.Array.make 5#usize [l0, l1, l2, l3, l4]) i =
      [l0.val, l1.val, l2.val, l3.val, l4.val][i]! := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [limb, Std.Array.make]

/-- Two arrays with the same limbs have the same evaluation. -/
theorem eval_congr {a b : Std.Array Std.U64 5#usize} (h : ∀ i < 5, limb a i = limb b i) :
    eval a = eval b := by
  simp only [eval, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num)]

/-- Overwriting all five limbs. Both `reduce` and `mul` end by writing every limb, so this
is the shape in which their results come out. -/
theorem limb_set5 (a : Std.Array Std.U64 5#usize) (x0 x1 x2 x3 x4 : Std.U64) (i : Nat)
    (hi : i < 5) :
    limb (((((a.set 0#usize x0).set 1#usize x1).set 2#usize x2).set 3#usize x3).set 4#usize x4) i
      = [x0.val, x1.val, x2.val, x3.val, x4.val][i]! := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [limb_set]

theorem eval_make (x0 x1 x2 x3 x4 : Std.U64) :
    eval (Std.Array.make 5#usize [x0, x1, x2, x3, x4])
      = x0.val + 2 ^ 51 * x1.val + 2 ^ 102 * x2.val + 2 ^ 153 * x3.val + 2 ^ 204 * x4.val := by
  simp only [eval, limb_make x0 x1 x2 x3 x4 0 (by norm_num), limb_make x0 x1 x2 x3 x4 1 (by norm_num),
    limb_make x0 x1 x2 x3 x4 2 (by norm_num), limb_make x0 x1 x2 x3 x4 3 (by norm_num),
    limb_make x0 x1 x2 x3 x4 4 (by norm_num)]
  norm_num

theorem eval_set5 (a : Std.Array Std.U64 5#usize) (x0 x1 x2 x3 x4 : Std.U64) :
    eval (((((a.set 0#usize x0).set 1#usize x1).set 2#usize x2).set 3#usize x3).set 4#usize x4)
      = x0.val + 2 ^ 51 * x1.val + 2 ^ 102 * x2.val + 2 ^ 153 * x3.val + 2 ^ 204 * x4.val := by
  simp only [eval, limb_set5 a x0 x1 x2 x3 x4 0 (by norm_num),
    limb_set5 a x0 x1 x2 x3 x4 1 (by norm_num), limb_set5 a x0 x1 x2 x3 x4 2 (by norm_num),
    limb_set5 a x0 x1 x2 x3 x4 3 (by norm_num), limb_set5 a x0 x1 x2 x3 x4 4 (by norm_num)]
  norm_num

theorem fp_congr {a b : Std.Array Std.U64 5#usize} (h : ∀ i < 5, limb a i = limb b i) :
    fp a = fp b := by rw [fp, fp, eval_congr h]

/-- `fp` in terms of the individual limbs. -/
theorem fp_eq (a : Std.Array Std.U64 5#usize) :
    fp a = (limb a 0 : BaseField) + 2 ^ 51 * limb a 1 + 2 ^ 102 * limb a 2 + 2 ^ 153 * limb a 3
      + 2 ^ 204 * limb a 4 := by
  simp only [fp, eval, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end Limbs
