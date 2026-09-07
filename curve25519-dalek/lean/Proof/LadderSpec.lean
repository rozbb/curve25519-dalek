import Proof.LadderLoop
import Proof.LadderMath

/-!
# The ladder loop against the group law

`ladderLoop` walks the scalar's bits carrying two projective u-coordinates. This module shows
what they are: representatives of `m • P₀` and `(m+1) • P₀`, where `m` is the integer formed by
the bits consumed so far, swapped whenever the previous bit was set. That is the whole content
of the Montgomery ladder, and the conditional swap at the end of `mul` undoes the last swap.

The one base point this cannot handle is `u = 0`, a point of order two, where the ladder's
arithmetic degenerates; `ladderLoop_flat` covers that case separately, and both sides report
`0`.
-/

open WeierstrassCurve Kummer Field
open X25519

set_option maxHeartbeats 1000000

namespace Kummer

/-- `p` is an honest projective representative of the u-coordinate of `Q`. -/
def Repr (d : BaseField) (p : BaseField × BaseField) (Q : (Twist d).toAffine.Point) : Prop :=
  ∃ c : BaseField, c ≠ 0 ∧ p = (c * (kap d Q).1, c * (kap d Q).2)

theorem repr_kap (d : BaseField) (Q : (Twist d).toAffine.Point) : Repr d (kap d Q) Q :=
  ⟨1, one_ne_zero, by simp⟩

/-- One ladder step, on representatives: `xStep` sends honest representatives of `A` and `B` to
honest representatives of `2A` and `A + B`. -/
theorem xStep_repr (d : BaseField) (hd : d ≠ 0) (A B : (Twist d).toAffine.Point)
    (hne : A ≠ B) (hu : uCoord (A - B) ≠ 0)
    {p q : BaseField × BaseField} (hp : Repr d p A) (hq : Repr d q B)
    {D : BaseField} (hD : D = uCoord (A - B) / d) :
    Repr d (Field.xStep p.1 p.2 q.1 q.2 D).1 (A + A)
      ∧ Repr d (Field.xStep p.1 p.2 q.1 q.2 D).2 (A + B) := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  subst hD
  obtain ⟨c1, hc1, he1⟩ := kap_dbl_rep d hd A (kap d B).1 (kap d B).2 (uCoord (A - B) / d)
  obtain ⟨c2, hc2, he2⟩ := kap_add_rep d hd A B hne hu
  dsimp only
  rw [xStep_homog]
  refine ⟨⟨a ^ 4 * c1, mul_ne_zero (pow_ne_zero 4 ha) hc1, ?_⟩,
    ⟨(a * b) ^ 2 * c2, mul_ne_zero (pow_ne_zero 2 (mul_ne_zero ha hb)) hc2, ?_⟩⟩
  · dsimp only
    rw [he1]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
  · dsimp only
    rw [he2]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring


/-- The integer formed by bits `i-1 … 0`, which is what the ladder has accumulated once it has
run `i` steps. -/
def bitsBelow (bitOf : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => (if bitOf i then 1 else 0) * 2 ^ i + bitsBelow bitOf i

/-- The ladder invariant: the state holds representatives of `m • P₀` and `(m+1) • P₀`, in that
order, swapped when the previous bit was set. -/
def Inv (d : BaseField) (P₀ : (Twist d).toAffine.Point)
    (st : (BaseField × BaseField) × (BaseField × BaseField)) (pb : Bool) (m : ℕ) : Prop :=
  Repr d (if pb then st.2 else st.1) (m • P₀) ∧ Repr d (if pb then st.1 else st.2) ((m + 1) • P₀)

-- the four (previous bit, current bit) branches need different halves of the `simp` set
set_option linter.unusedSimpArgs false in
theorem ladderLoop_inv (d : BaseField) (hd : d ≠ 0) (P₀ : (Twist d).toAffine.Point)
    (hP₀ : P₀ ≠ 0) (hu0 : uCoord P₀ ≠ 0) (bitOf : Nat → Bool) :
    ∀ (i : Nat) (st : (BaseField × BaseField) × (BaseField × BaseField)) (pb : Bool) (m : ℕ),
      Inv d P₀ st pb m →
      Inv d P₀ (ladderLoop bitOf (uCoord P₀ / d) i st pb).1
        (ladderLoop bitOf (uCoord P₀ / d) i st pb).2 (m * 2 ^ i + bitsBelow bitOf i) := by
  intro i
  induction i with
  | zero =>
    intro st pb m hinv
    simpa [ladderLoop, bitsBelow] using hinv
  | succ i ih =>
    intro st pb m hinv
    obtain ⟨hA, hB⟩ := hinv
    -- the two running points and the facts the step needs
    set A := m • P₀ with hAdef
    set B := (m + 1) • P₀ with hBdef
    have hBA : B - A = P₀ := by rw [hBdef, hAdef, succ_nsmul]; abel
    have hABneg : A - B = -P₀ := by rw [← neg_sub, hBA]
    have huAB : uCoord (A - B) ≠ 0 := by rw [hABneg, uCoord_neg]; exact hu0
    have huBA : uCoord (B - A) ≠ 0 := by rw [hBA]; exact hu0
    have hne : A ≠ B := by
      intro hc
      apply hP₀
      rw [← hBA, hc, sub_self]
    have hDA : uCoord P₀ / d = uCoord (A - B) / d := by rw [hABneg, uCoord_neg]
    have hDB : uCoord P₀ / d = uCoord (B - A) / d := by rw [hBA]
    have hdbl : A + A = (2 * m) • P₀ := by rw [hAdef, two_mul, add_nsmul]
    have hmid : A + B = (2 * m + 1) • P₀ := by
      rw [hAdef, hBdef, ← add_nsmul]; congr 1; omega
    have hmid' : B + A = (2 * m + 1) • P₀ := by rw [add_comm]; exact hmid
    have hdbl' : B + B = (2 * m + 1 + 1) • P₀ := by
      rw [hBdef, ← add_nsmul]; congr 1; omega
    rw [ladderLoop]
    show Inv d P₀ (ladderLoop bitOf (uCoord P₀ / d) i _ (bitOf i)).1 (ladderLoop bitOf (uCoord P₀ / d) i _ (bitOf i)).2 _
    have key : Inv d P₀
        (if pb ^^ bitOf i then Field.xStep st.2.1 st.2.2 st.1.1 st.1.2 (uCoord P₀ / d)
         else Field.xStep st.1.1 st.1.2 st.2.1 st.2.2 (uCoord P₀ / d))
        (bitOf i) (2 * m + (if bitOf i then 1 else 0)) := by
      have hstep : ∀ p q : BaseField × BaseField, Repr d p A → Repr d q B →
          Repr d (Field.xStep p.1 p.2 q.1 q.2 (uCoord P₀ / d)).1 ((2 * m) • P₀) ∧
          Repr d (Field.xStep p.1 p.2 q.1 q.2 (uCoord P₀ / d)).2 ((2 * m + 1) • P₀) := by
        intro p q hp hq
        have := xStep_repr d hd A B hne huAB hp hq hDA
        rw [hdbl, hmid] at this
        exact this
      have hstep' : ∀ p q : BaseField × BaseField, Repr d p B → Repr d q A →
          Repr d (Field.xStep p.1 p.2 q.1 q.2 (uCoord P₀ / d)).1 ((2 * m + 1 + 1) • P₀) ∧
          Repr d (Field.xStep p.1 p.2 q.1 q.2 (uCoord P₀ / d)).2 ((2 * m + 1) • P₀) := by
        intro p q hp hq
        have := xStep_repr d hd B A (Ne.symm hne) huBA hp hq hDB
        rw [hdbl', hmid'] at this
        exact this
      cases hpb : pb <;> cases hcb : bitOf i <;>
        simp only [hpb, hcb, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
          if_true, if_false, Bool.false_eq_true, Inv] <;>
        simp only [hpb, if_true, if_false, Bool.false_eq_true] at hA hB
      · exact ⟨(hstep _ _ hA hB).1, by simpa using (hstep _ _ hA hB).2⟩
      · exact ⟨by simpa using (hstep' _ _ hB hA).2, by simpa using (hstep' _ _ hB hA).1⟩
      · exact ⟨(hstep _ _ hA hB).1, by simpa using (hstep _ _ hA hB).2⟩
      · exact ⟨by simpa using (hstep' _ _ hB hA).2, by simpa using (hstep' _ _ hB hA).1⟩
    have harith : m * 2 ^ (i + 1) + bitsBelow bitOf (i + 1)
        = (2 * m + (if bitOf i then 1 else 0)) * 2 ^ i + bitsBelow bitOf i := by
      simp only [bitsBelow]; ring
    rw [harith]
    exact ih _ (bitOf i) _ key

/-! ## The degenerate base point

A base u-coordinate of zero is a point of order two, and the ladder's arithmetic collapses:
every state it reaches has a vanishing projective coordinate, so the affine u-coordinate it
finally reports is `0` — which is what the specification says too, since the clamped scalar is
even and kills a point of order two. -/

/-- One of the two projective coordinates vanishes. -/
def Flat (p : BaseField × BaseField) : Prop := p.1 = 0 ∨ p.2 = 0

theorem xStep_flat (PU PW QU QW : BaseField) (h : PU = 0 ∨ PW = 0) :
    Flat (Field.xStep PU PW QU QW 0).1 ∧ Flat (Field.xStep PU PW QU QW 0).2 :=
  ⟨Or.inr (by simp only [Field.xStep]; rcases h with h | h <;> rw [h] <;> ring),
   Or.inr (by simp only [Field.xStep]; ring)⟩

theorem ladderLoop_flat (bitOf : Nat → Bool) :
    ∀ (i : Nat) (st : (BaseField × BaseField) × (BaseField × BaseField)) (pb : Bool),
      Flat st.1 → Flat st.2 →
      Flat (ladderLoop bitOf 0 i st pb).1.1 ∧ Flat (ladderLoop bitOf 0 i st pb).1.2 := by
  intro i
  induction i with
  | zero => intro st pb h1 h2; exact ⟨h1, h2⟩
  | succ i ih =>
    intro st pb h1 h2
    rw [ladderLoop]
    cases hc : (pb ^^ bitOf i)
    · simp only [Bool.false_eq_true, if_false]
      exact ih _ (bitOf i) (xStep_flat _ _ _ _ h1).1 (xStep_flat _ _ _ _ h1).2
    · simp only [if_true]
      exact ih _ (bitOf i) (xStep_flat _ _ _ _ h2).1 (xStep_flat _ _ _ _ h2).2

/-! ## Reading the answer off -/

/-- Dividing out the projective factor: a representative's affine u-coordinate is the point's,
and the point at infinity comes out as `0` because `(0 : BaseField)⁻¹ = 0`. -/
theorem repr_affine (d : BaseField) {p : BaseField × BaseField} {Q : (Twist d).toAffine.Point}
    (h : Repr d p Q) : p.1 * p.2⁻¹ = uCoord Q / d := by
  obtain ⟨c, hc, rfl⟩ := h
  cases Q with
  | zero =>
    show c * (1 : BaseField) * (c * 0)⁻¹ = 0 / d
    simp
  | some x y hns =>
    simp only [kap_some, mul_one]
    rw [mul_comm c (x / d), mul_assoc, mul_inv_cancel₀ hc, mul_one]
    rfl

/-- What `mul` reads off the loop's final state: the selected half, dehomogenised. The selection
is the conditional swap that undoes the last step's. -/
def readout (r : ((BaseField × BaseField) × (BaseField × BaseField)) × Bool) : BaseField :=
  ((if r.2 then r.1.2 else r.1.1)).1 * ((if r.2 then r.1.2 else r.1.1)).2⁻¹

/-- What the ladder loop computes, started from the identity and the base point: the affine
u-coordinate of `m • P₀`, where `m` is the integer formed by the bits it has read. -/
theorem ladderLoop_affine (d : BaseField) (hd : d ≠ 0) (P₀ : (Twist d).toAffine.Point)
    (hu0 : uCoord P₀ ≠ 0) (bitOf : Nat → Bool) (i : Nat) :
    readout (ladderLoop bitOf (uCoord P₀ / d) i ((1, 0), (uCoord P₀ / d, 1)) false)
      = uCoord ((bitsBelow bitOf i) • P₀) / d := by
  have hP₀ : P₀ ≠ 0 := by rintro rfl; exact hu0 rfl
  have hinit : Inv d P₀ ((1, 0), (uCoord P₀ / d, 1)) false 0 := by
    refine ⟨⟨1, one_ne_zero, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
    · simp [zero_nsmul, kap]
    · simp [kap_of_ne_zero d hP₀]
  have h := ladderLoop_inv d hd P₀ hP₀ hu0 bitOf i _ false 0 hinit
  rw [zero_mul, zero_add] at h
  exact repr_affine d h.1

/-- The degenerate base point: the ladder reports `0`. -/
theorem ladderLoop_affine_flat (bitOf : Nat → Bool) (i : Nat) :
    readout (ladderLoop bitOf 0 i ((1, 0), (0, 1)) false) = 0 := by
  obtain ⟨f1, f2⟩ := ladderLoop_flat bitOf i ((1, 0), (0, 1)) false (Or.inr rfl) (Or.inl rfl)
  simp only [readout]
  cases (ladderLoop bitOf 0 i ((1, 0), (0, 1)) false).2
  · simp only [Bool.false_eq_true, if_false]
    rcases f1 with h | h <;> simp [h]
  · simp only [if_true]
    rcases f2 with h | h <;> simp [h]

end Kummer
