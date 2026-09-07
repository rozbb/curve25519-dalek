import Proof.Limbs

/-!
# `FieldElement51` arithmetic

Specifications for the extracted radix-2^51 field arithmetic: `reduce`, `+` and `-`. Each is
stated twice — once as an exact description of the output limbs, which is what the monadic
reasoning naturally produces, and once in the form the rest of the proof wants, namely "the
represented field element is what it should be, and the limbs are still small enough for the
next operation".

The size discipline is dalek's: a limb of a *reduced* element is `< 2^52`, `+` of two such is
`< 2^53`, and `mul`/`square` assert their inputs are `< 2^54`. Everything downstream stays
inside that.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs
open X25519

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Field

/-! ## The low-51-bit mask -/

unseal FieldElement51.reduce.LOW_51_BIT_MASK in
theorem mask_eq : FieldElement51.reduce.LOW_51_BIT_MASK = ok 2251799813685247#u64 := by
  unfold FieldElement51.reduce.LOW_51_BIT_MASK; rfl

theorem and_mask_val (x : Std.U64) : (x &&& 2251799813685247#u64).val = x.val % 2 ^ 51 := by
  show x.val &&& (2251799813685247#u64).val = _
  rw [show (2251799813685247#u64).val = 2 ^ 51 - 1 from rfl]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem nat_and_mask (x : Nat) : x &&& 2251799813685247 = x % 2251799813685248 := by
  rw [show (2251799813685247 : Nat) = 2 ^ 51 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]

/-! ## `reduce` -/

/-- `reduce` carries each limb's bits above 51 into the next limb, and the top limb's into the
bottom one multiplied by 19. It never fails. -/
theorem reduce_limbs (l : Std.Array Std.U64 5#usize) :
    FieldElement51.reduce l ⦃ r =>
      limb r 0 = limb l 0 % 2 ^ 51 + limb l 4 / 2 ^ 51 * 19 ∧
      limb r 1 = limb l 1 % 2 ^ 51 + limb l 0 / 2 ^ 51 ∧
      limb r 2 = limb l 2 % 2 ^ 51 + limb l 1 / 2 ^ 51 ∧
      limb r 3 = limb l 3 % 2 ^ 51 + limb l 2 / 2 ^ 51 ∧
      limb r 4 = limb l 4 % 2 ^ 51 + limb l 3 / 2 ^ 51 ⦄ := by
  unfold FieldElement51.reduce
  rw [mask_eq]
  step*
  all_goals (try simp_all [nat_and_mask, Nat.shiftRight_eq_div_pow, limb])
  all_goals (try scalar_tac)

/-- `reduce` preserves the represented field element and leaves every limb `< 2^52`. -/
theorem reduce_spec (l : Std.Array Std.U64 5#usize) :
    FieldElement51.reduce l ⦃ r => fp r = fp l ∧ Bnd 52 r ⦄ := by
  apply WP.spec_mono (reduce_limbs l)
  rintro r ⟨h0, h1, h2, h3, h4⟩
  have b0 := limb_lt l 0
  have b1 := limb_lt l 1
  have b2 := limb_lt l 2
  have b3 := limb_lt l 3
  have b4 := limb_lt l 4
  constructor
  · -- The carry out of the top limb comes back in as `19` rather than `2^255`, and
    -- `2^255 = 19` in the base field.
    have key : eval r + 2 ^ 255 * (limb l 4 / 2 ^ 51) = eval l + 19 * (limb l 4 / 2 ^ 51) := by
      simp only [eval, h0, h1, h2, h3, h4]
      omega
    have := congrArg (Nat.cast : Nat → BaseField) key
    push_cast at this
    rw [two_pow_255_lit] at this
    rw [fp, fp]
    linear_combination this
  · intro i hi
    match i, hi with
    | 0, _ => rw [h0]; omega
    | 1, _ => rw [h1]; omega
    | 2, _ => rw [h2]; omega
    | 3, _ => rw [h3]; omega
    | 4, _ => rw [h4]; omega


/-! ## Addition -/

open FieldElement51.Insts.CoreOpsArithAddAssignSharedAFieldElement51 in
set_option maxHeartbeats 1000000 in
/-- The limb-wise addition loop, from index `s` on. `d` is the number of iterations left; it is
what the induction runs on. -/
theorem add_loop_spec (d : Nat) : ∀ (s : Std.Usize) (self rhs : FieldElement51),
    s.val + d = 5 → (∀ i, s.val ≤ i → i < 5 → limb self i + limb rhs i ≤ Std.U64.max) →
    add_assign_loop { start := s, «end» := 5#usize } self rhs ⦃ r =>
      ∀ i < 5, limb r i = if i < s.val then limb self i else limb self i + limb rhs i ⦄ := by
  induction d with
  | zero =>
    intro s self rhs hs h
    rw [add_assign_loop]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨ o, it, ho, hit ⟩
    cases o with
    | none => simp only [WP.spec_ok]; intro i hi; simp [show i < s.val by scalar_tac]
    | some j => simp at ho
  | succ d ih =>
    intro s self rhs hs h
    have hs5 : s.val < 5 := by omega
    rw [add_assign_loop]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨ o, it, ho, hit1, hit2 ⟩
    cases o with
    | none => simp at ho
    | some j =>
      have hj : j = s := by simpa using ho
      subst hj
      simp only []
      step as ⟨ x, hx ⟩
      step as ⟨ y, hy ⟩
      step as ⟨ z, hz ⟩
      case hmax =>
        rw [hx, hy, limb_eq_getElem, limb_eq_getElem]; exact h j.val (le_refl _) hs5
      step as ⟨ arr, harr ⟩
      have hzv : z.val = limb self j.val + limb rhs j.val := by
        rw [hz, hx, hy, limb_eq_getElem, limb_eq_getElem]
      have hitEq : it = { start := it.start, «end» := 5#usize } := by cases it; simp_all
      rw [hitEq]
      have hrec := ih it.start arr rhs (by omega) ?_
      · apply WP.spec_mono hrec
        intro r hr i hi
        simp only [hr i hi, harr, limb_set _ _ _ _ hi]
        rcases lt_trichotomy i j.val with hc | hc | hc
        · rw [if_pos (show i < it.start.val by omega), if_neg (show i ≠ j.val by omega), if_pos hc]
        · rw [if_pos (show i < it.start.val by omega), if_pos hc,
              if_neg (show ¬ (i < j.val) by omega), hzv, hc]
        · rw [if_neg (show ¬ (i < it.start.val) by omega), if_neg (show i ≠ j.val by omega),
              if_neg (show ¬ (i < j.val) by omega)]
      · intro i hle hi
        rw [harr, limb_set _ _ _ _ hi, if_neg (show i ≠ j.val by omega)]
        exact h i (by omega) hi

/-- `+` on `FieldElement51` adds limbwise, with no carrying at all. -/
theorem add_limbs (a b : FieldElement51)
    (h : ∀ i < 5, limb a i + limb b i ≤ Std.U64.max) :
    Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51.add a b
      ⦃ r => ∀ i < 5, limb r i = limb a i + limb b i ⦄ := by
  unfold Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51.add
  unfold FieldElement51.Insts.CoreOpsArithAddAssignSharedAFieldElement51.add_assign
  apply WP.spec_mono (add_loop_spec 5 0#usize a b (by simp) (fun i _ hi => h i hi))
  intro r hr i hi
  simpa using hr i hi

/-- Adding two `2^k`-bounded elements: the field values add, and the limbs grow by one bit. -/
theorem add_spec (k : Nat) (hk : k ≤ 63) (a b : FieldElement51) (ha : Bnd k a) (hb : Bnd k b) :
    Shared0FieldElement51.Insts.CoreOpsArithAddSharedAFieldElement51FieldElement51.add a b
      ⦃ r => fp r = fp a + fp b ∧ Bnd (k + 1) r ⦄ := by
  have hsum : ∀ i < 5, limb a i + limb b i ≤ Std.U64.max := by
    intro i hi
    have h1 := ha i hi
    have h2 := hb i hi
    have : (2 : Nat) ^ k + 2 ^ k ≤ 2 ^ 64 := by
      have : (2 : Nat) ^ k * 2 ≤ 2 ^ 64 := by
        calc (2 : Nat) ^ k * 2 = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hmax := u64_max_eq
    omega
  apply WP.spec_mono (add_limbs a b hsum)
  intro r hr
  refine ⟨?_, ?_⟩
  · rw [fp_eq, fp_eq, fp_eq]
    simp only [hr 0 (by norm_num), hr 1 (by norm_num), hr 2 (by norm_num), hr 3 (by norm_num),
      hr 4 (by norm_num)]
    push_cast
    ring
  · intro i hi
    rw [hr i hi]
    have h1 := ha i hi
    have h2 := hb i hi
    have : (2 : Nat) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    omega


/-! ## Subtraction

`a - b` is computed as `a + 16p - b`, limbwise, and then reduced: adding a multiple of `p`
first is what keeps the limbwise subtraction from underflowing. -/

unseal RustDalekSerial.backend.serial.u64.field.SIXTEEN_P in
/-- `16p` in the radix-2^51 representation, as the extracted `SIXTEEN_P` holds it. -/
theorem eval_sixteen_p : eval SIXTEEN_P = 16 * p := by
  simp only [SIXTEEN_P, eval_make, p]
  norm_num

theorem fp_sixteen_p : ((16 * p : Nat) : BaseField) = 0 := by
  push_cast [ZMod.natCast_self]
  ring

unseal RustDalekSerial.backend.serial.u64.field.SIXTEEN_P in
/-- Subtracting two `2^54`-bounded elements: the field values subtract, and the result is
reduced. -/
theorem sub_spec (a b : FieldElement51) (ha : Bnd 54 a) (hb : Bnd 54 b) :
    Shared0FieldElement51.Insts.CoreOpsArithSubSharedAFieldElement51FieldElement51.sub a b
      ⦃ r => fp r = fp a - fp b ∧ Bnd 52 r ⦄ := by
  have ha0 := ha 0 (by norm_num); have ha1 := ha 1 (by norm_num); have ha2 := ha 2 (by norm_num)
  have ha3 := ha 3 (by norm_num); have ha4 := ha 4 (by norm_num)
  have hb0 := hb 0 (by norm_num); have hb1 := hb 1 (by norm_num); have hb2 := hb 2 (by norm_num)
  have hb3 := hb 3 (by norm_num); have hb4 := hb 4 (by norm_num)
  unfold Shared0FieldElement51.Insts.CoreOpsArithSubSharedAFieldElement51FieldElement51.sub
  step*
  all_goals (try (simp_all [SIXTEEN_P, limb_eq_getElem]; scalar_tac))
  -- What is left is the call to `reduce` on the limbwise difference.
  apply WP.spec_mono (reduce_spec _)
  rintro r ⟨hfp, hbnd⟩
  refine ⟨?_, hbnd⟩
  rw [hfp, fp, eval_make]
  have hkey : (i4.val + 2 ^ 51 * i9.val + 2 ^ 102 * i14.val + 2 ^ 153 * i19.val
      + 2 ^ 204 * i24.val) + eval b = eval a + 16 * p := by
    rw [← eval_sixteen_p]
    simp_all only [eval, SIXTEEN_P, limb_eq_getElem, limb_make, Bnd]
    omega
  have := congrArg (Nat.cast : Nat → BaseField) hkey
  push_cast at this
  rw [fp, fp]
  push_cast
  have hp : ((p : Nat) : BaseField) = 0 := ZMod.natCast_self p
  linear_combination this + 16 * hp

end Field
