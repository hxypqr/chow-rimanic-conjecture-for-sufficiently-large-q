import FunctionFieldLRC.Quadratic.SecantFactor
import FunctionFieldLRC.Quadratic.SecantFactors
import FunctionFieldLRC.Quadratic.SecantRank
import FunctionFieldLRC.Quadratic.SecantSieve

/-!
# External primitive tests

The refinement labels are exactly the eligible primes of degree at
most k. All primes outside the residual denominator contribute the
same factor in the numerator and denominator of the conditional law.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
open Association Association.Law
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I J : Finset F[X]}
    {x z f g : F[X]}

local notation "p" => ((Fintype.card F : ℝ)⁻¹)

theorem primitive_mass (hz : z ≠ 0) (hdz : z.natDegree ≤ D) (k : ℕ) :
    (coeffLaw F (D + k)).prob (sieved D k z) =
      p ^ k * ∏ P ∈ sievePrimes D k z, (1 - p ^ primeDegree P) := by
  classical
  apply avoid_base _ (event z k) _ (refineEvent k z) primeDegree
  intro U hu
  have hpr (P) (hp : P ∈ U) := (mem_sievePrimes hz).mp (hu hp)
  have he (y : CoeffSpace F (D + k)) := refinements_iff (r := k) (U := U) hz
    (fun P hp => ⟨(hpr P hp).1, (hpr P hp).2.2.1⟩) y
  simp_rw [he]
  obtain ⟨ha, hi, hr, _⟩ := secant_factors hz hdz hz hu
  rw [← pow_add]
  apply coeffLaw_cost
  exact frequency_extension_count hz ha hi hr

theorem primitive_pos (hz : z ≠ 0) (hdz : z.natDegree ≤ D) (k : ℕ) :
    0 < (coeffLaw F (D + k)).prob (sieved D k z) := by
  rw [primitive_mass hz hdz]
  apply mul_pos (by positivity)
  refine Finset.prod_pos fun P _ => sub_pos.mpr ?_
  have h : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h)
    (show primeDegree P ≠ 0 from Nat.ne_of_gt (le_max_left 1 _))

def secantTerms (k h : ℕ) (J : Finset F[X]) : ℝ :=
  ∑ U ∈ J.powerset, (-1 : ℝ)^U.card * p ^
    ((∑ P ∈ U, primeDegree P) + min k (h - ∑ P ∈ U, primeDegree P))

open Classical in
theorem secant_intersection (hz : z ≠ 0) (hdz : z.natDegree ≤ D)
    (hx : x ≠ 0) (hdx : x.natDegree ≤ D) (hU : I ⊆ sievePrimes D k z) :
    (coeffLaw F (D + k)).prob (fun y => (event z k y ∧ event x k y) ∧
      ∀ j ∈ I, refineEvent k z j y) =
        p ^ k * p ^ ((∑ P ∈ I, primeDegree P) +
          min k (pairHeight z x - ∑ P ∈ I ∩ secantSupport D k z x, primeDegree P)) := by
  classical
  have hpr (P) (hp : P ∈ I) := (mem_sievePrimes hz).mp (hU hp)
  have he (y : CoeffSpace F (D + k)) := refinements_iff (r := k) (U := I) hz
    (fun P hp => ⟨(hpr P hp).1, (hpr P hp).2.2.1⟩) y
  obtain ⟨ha,hi,hD,hc⟩ := secant_factors hz hdz hx hU
  have hswap (y : CoeffSpace F (D + k)) :
      ((event z k y ∧ event x k y) ∧ ∀ j ∈ I, refineEvent k z j y) ↔
        event (z / ∏ P ∈ I, P) (k + ∑ P ∈ I, primeDegree P) y ∧ event x k y := by
    rw [← he]
    tauto
  simp_rw [hswap]
  rw [coeffLaw_cost (secant_count hz hx hdx ha hi hD), hc, Nat.add_assoc, pow_add]

set_option maxHeartbeats 800000 in
-- The nested predicates include implicitly synthesized finite-set intersections.
open Classical in
theorem secant_joint (hz : z ≠ 0) (hdz : z.natDegree ≤ D)
    (hx : x ≠ 0) (hdx : x.natDegree ≤ D) (k : ℕ) :
    (coeffLaw F (D + k)).prob (fun y => sieved D k z y ∧ event x k y) =
      p ^ k * (∏ P ∈ sievePrimes D k z \ secantSupport D k z x, (1 - p ^ primeDegree P)) *
        secantTerms k (pairHeight z x) (secantSupport D k z x) := by
  classical
  have he (y : CoeffSpace F (D+k)) : (sieved D k z y ∧ event x k y) ↔
      ((event z k y ∧ event x k y) ∧ ∀ j ∈ sievePrimes D k z, ¬refineEvent k z j y) := by
    unfold sieved cleanEvent
    tauto
  simp_rw [he]
  exact avoid_inside_split (coeffLaw F (D + k)) (fun y => event z k y ∧ event x k y)
    _ _ (refineEvent k z) primeDegree p (p ^ k) (secantSupport_subset D k z x)
    (fun U => min k (pairHeight z x - ∑ P ∈ U, primeDegree P))
    fun _ hu => secant_intersection hz hdz hx hdx hu

theorem secant_terms_le (hz : z ≠ 0) (hdz : z.natDegree ≤ D)
    (hx : x ≠ 0) (hdx : x.natDegree ≤ D) (hh : k ≤ pairHeight z x) :
    secantTerms k (pairHeight z x) (secantSupport D k z x) ≤ p ^ k := by
  classical
  let J := secantSupport D k z x
  have he := avoid_inside_split (coeffLaw F (D + k)) (fun y => event z k y ∧ event x k y)
    J J (refineEvent k z) primeDegree p (p ^ k) (Finset.Subset.refl _)
    (fun U => min k (pairHeight z x - ∑ P ∈ U, primeDegree P))
    fun _ hu => secant_intersection hz hdz hx hdx (hu.trans (secantSupport_subset D k z x))
  have hh' := avoid_inside_le (coeffLaw F (D + k)) (fun y => event z k y ∧ event x k y)
    J (refineEvent k z)
  rw [he, Finset.sdiff_self, Finset.prod_empty, mul_one, sieve_free hz hdz hx hdx hh, sq] at hh'
  exact le_of_mul_le_mul_left hh' (by positivity)

theorem secant_product_pos (J : Finset F[X]) :
    0 < ∏ P ∈ J, (1 - p ^ primeDegree P) := by
  refine Finset.prod_pos fun P _ => sub_pos.mpr ?_
  have h : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h)
    (show primeDegree P ≠ 0 from Nat.ne_of_gt (le_max_left 1 _))

open Classical in
theorem secant_point (hz : z ≠ 0) (hdz : z.natDegree ≤ D)
    (hx : x ≠ 0) (hdx : x.natDegree ≤ D) (hpos : 0 < pairHeight z x)
    (hk : 1 ≤ k) (hq : 1000 ≤ Fintype.card F) (hlin : 1000 * k ≤ Fintype.card F) :
    let μ := coeffLaw F (D + k)
    μ.prob (fun y => sieved D k z y ∧ event x k y) ≤
      μ.prob (sieved D k z) * ((1 + 16 / (Fintype.card F : ℝ)) +
        (if pairHeight z x ≤ 2 * k then 2 else 0)) * p ^ k := by
  classical
  dsimp only
  by_cases hh : pairHeight z x ≤ k
  · have he : (fun y => sieved D k z y ∧ event x k y) =
        (fun _ : CoeffSpace F (D + k) => False) := by
      funext y
      exact propext (iff_false_intro fun hy => sieve_separation hz hdz hx hdx hpos hh y
        (trim_spec.mpr ⟨hy.1.1, fun P hP => hy.1.2 P ((mem_sievePrimes hz).mpr hP)⟩) hy.2)
    have h0 : (coeffLaw F (D + k)).prob (fun _ => False) = 0 := by simp [coeffLaw_prob]
    rw [he, h0, coeffLaw_prob, if_pos (by omega)]
    positivity
  let T := secantSupport D k z x
  have hT : T ⊆ sievePrimes D k z := secantSupport_subset _ _ _ _
  have hd : ∀ P ∈ T, 1 ≤ primeDegree P := fun _ _ => le_max_left _ _
  have hs := secantSupport_weight D k hz hx
  have hb : secantTerms k (pairHeight z x) T ≤
      p ^ k * (∏ P ∈ T, (1 - p ^ primeDegree P)) *
        (1 + 16 / (Fintype.card F : ℝ) + (if pairHeight z x ≤ 2*k then 2 else 0)) := by
    split
    next h =>
      refine (secant_terms_le hz hdz hx hdx (le_of_not_ge hh)).trans ?_
      have hp := secant_small_product hd hs hq hlin h
      rw [mul_assoc]
      apply le_mul_of_one_le_right (by positivity)
      have h1 : (2:ℝ) ≤ 1 + 16 / (Fintype.card F : ℝ) + 2 := by
        exact le_add_of_nonneg_left (by positivity)
      exact (show (1:ℝ) ≤ 1/2*2 by norm_num).trans (mul_le_mul hp h1 (by norm_num)
        (secant_product_pos T).le)
    next h =>
      rw [add_zero]
      exact secant_sieve hd hs hk hq (lt_of_not_ge h)
  rw [secant_joint hz hdz hx hdx, primitive_mass hz hdz,
    ← Finset.prod_sdiff hT]
  refine (mul_le_mul_of_nonneg_left hb
    (mul_nonneg (by positivity) (secant_product_pos _).le)).trans_eq ?_
  unfold T
  ring

end
end FunctionFieldLRC.Quadratic.LinearRange
