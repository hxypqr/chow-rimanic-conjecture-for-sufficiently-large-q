import FunctionFieldLRC.Quadratic.ProjectLabel
import FunctionFieldLRC.Quadratic.ProjectTest
import FunctionFieldLRC.Quadratic.ProjectFibre

/-!
# One hit in a prescribed principal fibre

For a label of size `b < k`, the fibre supports a hit exactly when the
scaled numerator belongs to the first `b + 1` coordinates in the power
basis. Its conditional probability is then precisely `q⁻ᵇ`.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial BlockIntersection Removal

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def projectActive (t α : K) (A : F[X]) (b : ℕ) : Prop :=
  ∃ U ∈ degreeLT F (b + 1), aeval t U = α * aeval t A

variable [Fintype F] {k m d b : ℕ} {M g A B : F[X]} {t α : K} {ℓ : K →ₗ[F] F}
    {x : CoeffSpace F (m + d + k)}

open Classical in
theorem project_single_eq
    (h : ProjectLabel M g A B m d b) (hd : g.natDegree ≤ m + d)
    (hℓ : ∀ j ≤ k, ∀ z : K, (∀ p ∈ degreeLT F (k - j), ℓ (z * aeval t p) = 0) ↔
      ∃ U ∈ degreeLT F (j + 1), aeval t U = z)
    (hx : ∀ p ∈ degreeLT F (d + k), coeffPairing x (coeffVector (m + d + k) (M * p)) =
      ℓ (α * aeval t p)) :
    (projectLaw (polynomialBlock (d + k) M) x).prob (InKernel (m + d) k g) =
      if b < k then (if projectActive t α A b then ((Fintype.card F : ℝ)⁻¹) ^ b else 0)
      else ((Fintype.card F : ℝ)⁻¹) ^ k := by
  classical
  rw [project_prob_eq]
  by_cases hb : b < k
  · rw [if_pos hb]
    have hc := conditional_polynomial h.g_ne hd (polynomialBlock (d + k) M) x
    rw [h.block_inf, finrank_polynomialBlock (mul_ne_zero h.M_ne h.A_ne),
      Nat.sub_sub_self hb.le] at hc
    have he : (∀ p ∈ polynomialBlock (k - b) (M * A),
        coeffPairing x (coeffVector (m + d + k) p) = 0) ↔ projectActive t α A b := by
      rw [projectActive, ← project_event_iff hℓ hx h.num hb.le, event_iff]
      refine ⟨fun H z hz => H _ (mem_polynomialBlock.mpr ⟨z, hz, rfl⟩), ?_⟩
      intro H p hp
      obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
      exact H z hz
    by_cases ha : projectActive t α A b
    · rw [if_pos (he.mpr ha)] at hc
      have hp := agrees_card_pos (coeffSubspace (m + d + k) (polynomialBlock (d + k) M)) x
      rw [if_pos ha, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity),
        one_mul]
      exact_mod_cast hc
    · rw [if_neg (mt he.mp ha)] at hc
      have hz := (mul_eq_zero.mp hc).resolve_right (by positivity)
      rw [if_neg ha, hz, Nat.cast_zero, zero_div]
  · rw [if_neg hb, inv_pow, ← one_div]
    exact probability_free h.g_ne hd (h.block_disjoint (le_of_not_gt hb)) x

open Classical in
theorem project_single_le
    (h : ProjectLabel M g A B m d b) (hd : g.natDegree ≤ m + d)
    (hℓ : ∀ j ≤ k, ∀ z : K, (∀ p ∈ degreeLT F (k - j), ℓ (z * aeval t p) = 0) ↔
      ∃ U ∈ degreeLT F (j + 1), aeval t U = z)
    (hx : ∀ p ∈ degreeLT F (d + k), coeffPairing x (coeffVector (m + d + k) (M * p)) =
      ℓ (α * aeval t p)) :
    (projectLaw (polynomialBlock (d + k) M) x).prob (InKernel (m + d) k g) ≤
      if b < k then (if projectActive t α A b then ((Fintype.card F : ℝ)⁻¹) ^ b else 0)
      else ((Fintype.card F : ℝ)⁻¹) ^ k :=
  (project_single_eq h hd hℓ hx).le

end
end FunctionFieldLRC.Quadratic.LinearRange
