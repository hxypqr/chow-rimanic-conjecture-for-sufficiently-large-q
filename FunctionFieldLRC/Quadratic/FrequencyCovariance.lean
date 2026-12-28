import FunctionFieldLRC.Quadratic.FrequencyLaw
import FunctionFieldLRC.Quadratic.FrequencyWeight
import FunctionFieldLRC.Quadratic.FrequencyEstimate

/-!
# Covariance of cleaned hit events

Close distinct speeds cannot survive together. For intermediate heights
only the two base events need to be independent. At large heights we
also count intersections with one or two prime refinements.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

open Association Association.Law
variable [Fintype F] {f P Q : F[X]} {r i j : ℕ}

def sieved (D r : ℕ) (f : F[X]) : CoeffSpace F (D + r) → Prop :=
  cleanEvent (event f r) (sievePrimes D r f) (refineEvent r f)

theorem sieve_family (hf : f ≠ 0) (hd : f.natDegree ≤ D) (r : ℕ) :
    BadFamily (coeffLaw F (D + r)) (((Fintype.card F : ℝ)⁻¹)^r)
      (event f r) (sievePrimes D r f) (refineEvent r f)
      (fun P => ((Fintype.card F : ℝ)⁻¹)^primeDegree P) :=
  ⟨coeffLaw_event hf (by omega), fun _ hp =>
    (sieve_refinement hf hd ((mem_sievePrimes hf).mp hp)).1, fun _ hp =>
    (sieve_refinement hf hd ((mem_sievePrimes hf).mp hp)).2⟩

theorem sieve_joint {a b : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) (ha : a ∣ f) (hb : b ∣ g)
    (hi : a.natDegree ≤ i) (hj : b.natDegree ≤ j)
    (haD : f.natDegree + (i - a.natDegree) ≤ D)
    (hbD : g.natDegree + (j - b.natDegree) ≤ D) (hh : r + i + j ≤ pairHeight f g) :
    (coeffLaw F (D + r)).prob (fun x => event (f / a) (r + i) x ∧
        event (g / b) (r + j) x) =
        (((Fintype.card F : ℝ)⁻¹)^r)^2 * ((Fintype.card F : ℝ)⁻¹)^i *
          ((Fintype.card F : ℝ)⁻¹)^j := by
  rw [coeffLaw_cost (frequency_count hf hg ha hb hi hj haD hbD hh)]
  simp only [pow_add]
  ring

theorem sieve_free (hf : f ≠ 0) (hdf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hdg : g.natDegree ≤ D) (hh : r ≤ pairHeight f g) :
    (coeffLaw F (D + r)).prob (fun x => event f r x ∧ event g r x) =
      (((Fintype.card F : ℝ)⁻¹)^r)^2 := by
  simpa using sieve_joint (D := D) (i := 0) (j := 0) (r := r)
    hf hg (one_dvd _) (one_dvd _) (by simp) (by simp)
    (by simpa using hdf) (by simpa using hdg) (by simpa using hh)

theorem sieve_linear (hf : f ≠ 0) (hdf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hdg : g.natDegree ≤ D)
    (hpos : 0 < pairHeight f g) (r : ℕ) :
    let μ := coeffLaw F (D + r)
    μ.prob (fun x => sieved D r f x ∧ sieved D r g x) -
        μ.prob (sieved D r f) * μ.prob (sieved D r g) ≤
      (((Fintype.card F : ℝ)⁻¹)^r)^2 * (sieveLoad D r f + sieveLoad D r g) := by
  dsimp only
  rcases le_total r (pairHeight f g) with h | h
  · exact clean_cov_linear (sieve_family hf hdf r) (sieve_family hg hdg r)
      (sieve_free hf hdf hg hdg h)
  · have he : (fun x => sieved D r f x ∧ sieved D r g x) =
        (fun _ : CoeffSpace F (D + r) => False) := by
      funext x
      apply propext
      exact iff_false_intro fun hx => sieve_separation hf hdf hg hdg hpos h x
        (trim_spec.mpr ⟨hx.1.1, fun p hp => hx.1.2 p ((mem_sievePrimes hf).mpr hp)⟩)
        hx.2.1
    rw [he]
    have h0 : (coeffLaw F (D + r)).prob (fun _ => False) = 0 := by
      simp [coeffLaw_prob]
    rw [h0, coeffLaw_prob, coeffLaw_prob, zero_sub]
    exact (neg_nonpos.mpr (by positivity)).trans (mul_nonneg (sq_nonneg _)
      (add_nonneg (sieveLoad_nonneg ..) (sieveLoad_nonneg ..)))

theorem sieve_quadratic (hf : f ≠ 0) (hdf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hdg : g.natDegree ≤ D) (hh : 3 * r ≤ pairHeight f g) :
    let μ := coeffLaw F (D + r)
    μ.prob (fun x => sieved D r f x ∧ sieved D r g x) -
        μ.prob (sieved D r f) * μ.prob (sieved D r g) ≤
      (((Fintype.card F : ℝ)⁻¹)^r)^2 * (sieveLoad D r f + sieveLoad D r g)^2 := by
  dsimp only
  apply clean_cov_quadratic (sieve_family hf hdf r) (sieve_family hg hdg r)
    (sieve_free hf hdf hg hdg (by omega))
  · intro P hP
    have hrP := (mem_sievePrimes hf).mp hP
    have hlP := hrP.2.1
    simpa [refineEvent, pow_add, mul_assoc] using
      sieve_joint (D := D) (r := r) (i := primeDegree P) (j := 0) hf hg hrP.2.2.1 (one_dvd _)
        (le_max_right _ _) (by simp)
        (frequency_prime_bound hdf hrP) (by simpa using hdg) (by omega)
  · intro P hP
    have hrP := (mem_sievePrimes hg).mp hP
    have hlP := hrP.2.1
    simpa [refineEvent, pow_add, mul_assoc] using
      sieve_joint (D := D) (r := r) (i := 0) (j := primeDegree P) hf hg (one_dvd _) hrP.2.2.1
        (by simp) (le_max_right _ _)
        (by simpa using hdf) (frequency_prime_bound hdg hrP) (by omega)
  · intro P hP Q hQ
    have hrP := (mem_sievePrimes hf).mp hP
    have hlP := hrP.2.1
    have hrQ := (mem_sievePrimes hg).mp hQ
    have hlQ := hrQ.2.1
    simpa [refineEvent, pow_add, mul_assoc] using
      sieve_joint (D := D) (r := r) (i := primeDegree P) (j := primeDegree Q) hf hg
        hrP.2.2.1 hrQ.2.2.1
        (le_max_right _ _) (le_max_right _ _)
        (frequency_prime_bound hdf hrP) (frequency_prime_bound hdg hrQ) (by omega)
  · intro P hP Q hQ hn
    have hrP := (mem_sievePrimes hf).mp hP
    have hlP := hrP.2.1
    have hrQ := (mem_sievePrimes hf).mp hQ
    have hlQ := hrQ.2.1
    obtain ⟨ha, hi, hD⟩ := frequency_primes_bound hf hdf hrP hrQ hn
    simp_rw [← and_assoc, frequency_primes hf hrP hrQ hn]
    simpa [refineEvent, pow_add, mul_assoc] using
      sieve_joint (D := D) (r := r) (j := 0) hf hg ha (one_dvd _)
        hi (by simp)
        hD (by simpa using hdg) (by omega)
  · intro P hP Q hQ hn
    have hrP := (mem_sievePrimes hg).mp hP
    have hlP := hrP.2.1
    have hrQ := (mem_sievePrimes hg).mp hQ
    have hlQ := hrQ.2.1
    obtain ⟨ha, hi, hD⟩ := frequency_primes_bound hg hdg hrP hrQ hn
    simp_rw [frequency_primes hg hrP hrQ hn]
    simpa [refineEvent, pow_add, mul_assoc] using
      sieve_joint (D := D) (r := r) (i := 0) hf hg (one_dvd _) ha
        (by simp) hi
        (by simpa using hdf) hD (by omega)

end
end FunctionFieldLRC.Quadratic.LinearRange
