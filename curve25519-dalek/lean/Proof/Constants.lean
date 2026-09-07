import Proof.LadderLoop

/-!
# Constants, clamping, and the pieces around the ladder

`ZERO`, `ONE`, the projective identity, and `clamp_integer` — RFC 7748's `decodeScalar25519`
preprocessing, which clears the low three bits of the first byte and forces bit 254 while
clearing bit 255.
-/

open Aeneas Aeneas.Std Result
open RustDalekSerial backend.serial.u64.field
open Limbs Field
open X25519

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Field

unseal RustDalekSerial.backend.serial.u64.field.FieldElement51.ONE in
@[step]
theorem one_spec : FieldElement51.ONE ⦃ r => fp r = 1 ∧ Bnd 52 r ⦄ := by
  unfold FieldElement51.ONE FieldElement51.from_limbs
  step*
  refine ⟨by rw [fp, eval_make]; norm_num, ?_⟩
  intro i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp [limb_make]

unseal RustDalekSerial.backend.serial.u64.field.FieldElement51.ZERO in
@[step]
theorem zero_spec : FieldElement51.ZERO ⦃ r => fp r = 0 ∧ Bnd 52 r ⦄ := by
  unfold FieldElement51.ZERO FieldElement51.from_limbs
  step*
  refine ⟨by rw [fp, eval]; simp [limb, Std.Array.repeat], ?_⟩
  intro i hi
  simp [limb, Std.Array.repeat]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => simp

@[step]
theorem identity_spec :
    montgomery.ProjectivePoint.Insts.Curve25519_dalekTraitsIdentity.identity
      ⦃ r => fp r.U = 1 ∧ fp r.W = 0 ∧ Bnd 52 r.U ∧ Bnd 52 r.W ⦄ := by
  unfold montgomery.ProjectivePoint.Insts.Curve25519_dalekTraitsIdentity.identity
  step*

theorem clamp_spec (b : Std.Array Std.U8 32#usize) :
    scalar.clamp_integer b ⦃ r => ∀ j < 32, byteAt r j =
      if j = 0 then byteAt b 0 &&& 248
      else if j = 31 then (byteAt b 31 &&& 127) ||| 64
      else byteAt b j ⦄ := by
  unfold scalar.clamp_integer
  step*
  rename_i j
  subst_vars
  simp only [byteAt_set _ _ _ _ (by omega : j < 32)]
  simp only [getElem_bang] at i1_post1 i3_post1 i5_post1
  have e1 : i1.val = byteAt b 0 &&& 248 := by rw [i1_post1]; rfl
  have e3 : i3.val = byteAt b 31 &&& 127 := by
    rw [i3_post1]
    show byteAt (b.set 0#usize i1) 31 &&& 127 = _
    rw [byteAt_set _ _ _ _ (by norm_num), if_neg (by decide)]
  have e5 : i5.val = (byteAt b 31 &&& 127) ||| 64 := by
    rw [i5_post1]
    show byteAt ((b.set 0#usize i1).set 31#usize i3) 31 ||| 64 = _
    rw [byteAt_set _ _ _ _ (by norm_num), if_pos (show (31:Nat) = (31#usize).val from rfl), e3]
  simp only [show ((31#usize).val) = 31 from rfl, show ((0#usize).val) = 0 from rfl]
  split_ifs with h1 h2 h3 <;> simp_all

end Field
