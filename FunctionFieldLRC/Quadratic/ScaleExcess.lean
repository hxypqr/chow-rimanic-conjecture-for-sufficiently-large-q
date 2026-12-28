import FunctionFieldLRC.Quadratic.Miss
import FunctionFieldLRC.Quadratic.Cleaning

/-!
# Restriction along a common polynomial factor

Multiplication by a nonzero polynomial embeds the shorter coefficient space.
Its dual map has equal-size fibres, so the sum of any function of the hit
multiplicity scales by the fibre size. This includes the repetition count.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank Cleaning

variable {F : Type*} [Field F] [Fintype F] {D d k : ℕ} {P : F[X]} {S T : Finset F[X]}

/-- The uniform restriction of a coefficient functional to the multiples of `P`. -/
theorem uniform_restriction {m n r : ℕ} (hm : m = r + n)
    (hP : P ≠ 0) (hr : P.natDegree ≤ r) :
    ∃ L : CoeffSpace F m →ₗ[F] CoeffSpace F n,
      (∀ x f, f ∈ degreeLT F n →
        coeffPairing (L x) (coeffVector n f) = coeffPairing x (coeffVector m (P * f))) ∧
      ∀ b : CoeffSpace F n → ℕ, ∑ x, b (L x) = Fintype.card F ^ r * ∑ y, b y := by
  classical
  subst m
  let L := kernelEquationMap r n P
  refine ⟨L, ?_, ?_⟩
  · intro x f hf
    have he : coeffPairing (L x) (coeffVector n f) =
        coeffPairing x (speedBlockLinear r n P (coeffVector n f)) :=
      DFunLike.congr_fun (kernelEquationMap_dual_identity r n P x) (coeffVector n f)
    have hf' : (⟨coefficientPolynomialLinear n (coeffVector n f),
        coefficientPolynomialLinear_mem_degreeLT n _⟩ : degreeLT F n) = ⟨f, hf⟩ :=
      (degreeLTEquiv F n).injective (coeffVector_coefficientPolynomialLinear n _)
    have hf'' : coefficientPolynomialLinear n (coeffVector n f) = f := congrArg Subtype.val hf'
    rw [he, speedBlockLinear_eq_coeffVector, hf'', mul_comm f P]
  · intro b
    rw [← Fintype.sum_fiberwise L (fun x => b (L x)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hc : Fintype.card {x // L x = y} = Fintype.card F ^ r := by
      obtain ⟨z, hz⟩ := (kernelEquationMap_surjective (k := n) hP hr) y
      change L z = y at hz
      rw [← Nat.card_eq_fintype_card, ← inKernel_card (k := n) hP hr]
      apply Nat.card_congr
      apply Equiv.subtypeEquiv (Equiv.subRight z)
      intro x
      rw [inKernel_iff_mem_ker, LinearMap.mem_ker]
      change L x = y ↔ L (x - z) = 0
      rw [map_sub, hz, sub_eq_zero]
    have he (x : {x // L x = y}) : b (L x.val) = b y := congrArg b x.property
    simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul, hc]

open scoped Classical in
/-- Scaling an entire family preserves its hit multiplicity after restriction. -/
theorem scale_multiplicity (k : ℕ) (hT : FamilyInDegree d T)
    (hP : P ≠ 0) (ha : P.natDegree + d ≤ D) (b : ℕ → ℕ) :
    (∑ x, b (coveringMultiplicity D k (T.image (fun f => P * f)) x)) =
      Fintype.card F ^ (D - d) * ∑ y, b (coveringMultiplicity d k T y) := by
  obtain ⟨L, hl, hu⟩ := uniform_restriction
    (m := D + k) (n := d + k) (r := D - d) (by omega) hP (by omega)
  rw [← hu (fun y => b (coveringMultiplicity d k T y))]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg b
  unfold coveringMultiplicity
  rw [Finset.filter_image, Finset.card_image_of_injective _ (mul_right_injective₀ hP)]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro f hf
  obtain ⟨hf0, hfd⟩ := hT f hf
  unfold InKernel
  apply forall_congr'
  intro j
  have ht : X ^ (j : ℕ) * f ∈ degreeLT F (d + k) := by
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hf0),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hf0, natDegree_X_pow]
    have hj : (j : ℕ) + f.natDegree < d + k := by omega
    exact WithBot.coe_lt_coe.mpr hj
  rw [hl x _ ht, mul_left_comm P]

open scoped Classical in
/-- The exact scaling law for total excess, including unused degree at infinity. -/
theorem scale_totalExcess (k : ℕ) (hT : FamilyInDegree d T)
    (hP : P ≠ 0) (ha : P.natDegree + d ≤ D) :
    totalExcess D k (T.image (fun f => P * f)) =
      Fintype.card F ^ (D - d) * totalExcess d k T :=
  scale_multiplicity k hT hP ha (fun a => a - 1)

open scoped Classical in
/-- The repetition budget of a cover descends to every scaled subfamily. -/
theorem scale_totalExcess_le (hT : FamilyInDegree d T)
    (hP : P ≠ 0) (ha : P.natDegree + d ≤ D) (hc : IsCoveringFamily D k S)
    (hsub : T.image (fun f => P * f) ⊆ S) :
    totalExcess d k T ≤ (S.card - Fintype.card F ^ k) * Fintype.card F ^ d := by
  have h := totalExcess_mono D k hsub
  rw [scale_totalExcess k hT hP ha, totalExcess_eq hc] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F ^ (D - d) by positivity)
  rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (show d ≤ D by omega)]
  exact h

end FunctionFieldLRC.Quadratic.LinearRange
