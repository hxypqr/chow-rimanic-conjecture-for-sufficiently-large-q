import FunctionFieldLRC.LinearQuadratic
import FunctionFieldLRC.Quadratic.FrequencyDescent
import FunctionFieldLRC.Quadratic.FrequencyModel
import FunctionFieldLRC.Quadratic.ProjectBlocking

/-!
# The remaining descent problem for the linear threshold

The original family covers. Only a near cover is required of the image.
Every minimum-degree regular model of a strict counterexample admits
a dense graph of distant pairs without shared primes of degree one or two.
The edge condition here does not include a short-line constraint.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
universe u

variable {F : Type*} [Field F] [Fintype F] {k D d : ℕ} {S : Finset F[X]}

open Classical in
/-- Information available before a further compression step. -/
structure DescentData (k D d : ℕ) (S : Finset F[X]) : Prop where
  original : Obstruction k D S
  order : 2 ≤ k
  lower : 2048 * k < d
  upper : d ≤ 2000000 * k ^ 2
  regular : RegularModel k (2048 * k + 1) d S
  image : ∃ (I : Finset F[X]) (τ : F[X] → F[X]), I ⊆ S ∧ Set.InjOn τ (I : Set F[X]) ∧
    Preserves (2048 * k + 1) I τ ∧ Screened d k S.card (I.image τ)

theorem exists_minimum_data (hk : 2 ≤ k) (hS : Obstruction k D S)
    (hq : 10 ^ 40 ≤ Fintype.card F) (hlin : 8200000000 * k ≤ Fintype.card F) :
    ∃ d, DescentData k D d S ∧
      ∀ e, RegularModel k (2048 * k + 1) e S → d ≤ e := by
  obtain ⟨d, hd, hm, hmin⟩ := minimal_regular hk hS.cover hS.small.le (by omega) (by omega)
  have hlow : 2048 * k < d :=
    regular_degree_gt (by omega) hS.cover hS.small (by omega) (by omega) hm
  exact ⟨d, ⟨hS, hk, hlow, hd, hm, screened_of_regular hk hS hq hlin hd hm⟩, hmin⟩

/-- This is the unproved step. For a model satisfying the hypotheses,
one must force a large degree and produce the indicated recompression
of a subset of the *original* family. The same C can absorb different
constants in the two estimates. -/
def DescentStep (C : ℕ) : Prop :=
  ∀ (F : Type u) [Field F] [Fintype F] (k D d : ℕ) (S : Finset F[X]),
    10 ^ 40 ≤ Fintype.card F → 8200000000 * k ≤ Fintype.card F →
    4 * C * C * k ≤ Fintype.card F → DescentData k D d S →
    Fintype.card F ≤ C * d ∧ ∃ e, RegularModel k (2048 * k + 1) e S ∧
      e * Fintype.card F ^ 2 ≤ C * (k * Fintype.card F ^ 2 +
        k ^ 2 * Fintype.card F + k ^ 2 * d)

theorem linear_of_descent {C : ℕ} (hC : 1 ≤ C) (h : DescentStep.{u} C) :
    LinearThreshold.{u} := by
  refine linear_iff_eventual.mpr ⟨8200000000 + 4 * C * C, 10^40, by omega, ?_⟩
  intro F _ _ k hk hq hl
  rw [add_mul] at hl
  by_cases hk' : k = 1
  · subst k
    rw [coveringNumber_one]
    simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
  by_contra hbad
  have h2 : 2 ≤ k := by omega
  obtain ⟨D,S,ho⟩ := exists_obstruction h2 (by omega) hbad
  obtain ⟨d,hd,hmin⟩ := exists_minimum_data h2 ho hq (by omega)
  have hlin : 4 * C * C * k ≤ Fintype.card F := by omega
  obtain ⟨hlo,e,he,he'⟩ := h F k D d S hq (by omega) hlin hd
  exact (descent_arithmetic hC hk hlin hlo he').not_ge (hmin e he)

/-- The reduction is uniform over all prime powers and all original
degree bounds. It is not a proof that a descent constant exists. -/
theorem real_slope_of_descent {C : ℕ} (hC : 1 ≤ C) (h : DescentStep.{u} C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      1 ≤ k → (k : ℝ) ≤ c * (Fintype.card F : ℝ) →
        coveringNumber F k = projectiveThreshold (Fintype.card F) k :=
  linear_iff_real_slope.mp (linear_of_descent hC h)

end FunctionFieldLRC.Quadratic.LinearRange
