import FunctionFieldLRC.Quadratic.FrequencyCovariance
import FunctionFieldLRC.Quadratic.FrequencySum
import FunctionFieldLRC.Quadratic.FrequencyConcentration

/-!
# Variance at order k - 2

The image balls cost O(1/q) in every row. This absorbs the linear
covariance estimate on the intermediate pairs.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {N r : ℕ} {T : Finset F[X]}

open Classical in
theorem sieve_variance (h : NearCover D (r + 2) N 180 S)
    (hN : N ≤ projectiveThreshold (Fintype.card F) (r + 2))
    (hq : 100000 ≤ Fintype.card F) (hs : Separated S)
    (hb : ∀ f ∈ S, (Fintype.card F / 1000) *
      (S.filter (fun g => pairHeight f g ≤ 3 * r)).card < N)
    (hT : T ⊆ S) (ht : ∀ f ∈ T, sieveLoad D r f ≤ 10 ^ 9 / (Fintype.card F : ℝ)) :
    (((Fintype.card F : ℝ)⁻¹)^2)^2 * covSum (coeffLaw F (D + r)) T (sieved D r) ≤
      10^20 / (Fintype.card F : ℝ)^2 := by
  classical
  let q := (Fintype.card F : ℝ)
  have hq0 : 0 < q := by unfold q; positivity
  let B := 4000 * q^(r + 2) / q
  let L := fun f g : F[X] => pairHeight f g ≤ 3 * r
  have hN' := hN.trans (threshold_le_twice (by omega) _)
  have hB : ∀ f ∈ T, ((T.filter (L f)).card : ℝ) ≤ B := by
    intro f hf
    have hu := (Nat.mul_le_mul_left _ (Finset.card_le_card
      (Finset.filter_subset_filter (L f) hT))).trans (hb f (hT hf)).le
    have hv := Nat.mul_le_mul_right (T.filter (L f)).card
      (show Fintype.card F ≤ 2000 * (Fintype.card F / 1000) by omega)
    rw [mul_assoc, mul_comm (Fintype.card F)] at hv
    apply (le_div_iff₀ hq0).mpr
    unfold q
    exact_mod_cast (show (T.filter (L f)).card * Fintype.card F ≤
      4000 * Fintype.card F ^ (r + 2) by omega)
  have hcard : (T.card : ℝ) ≤ 2 * q^(r + 2) := by
    unfold q
    exact_mod_cast (Finset.card_le_card hT).trans (h.card.trans hN')
  have hd (f) (hf : f ∈ T) := h.degree _ (hT hf)
  have h1 : ∀ i ∈ T, (coeffLaw F (D + r)).prob (sieved D r i) ≤ (q⁻¹)^r :=
    fun i hi => (sieve_family (hd i hi).1 (hd i hi).2 r).clean_le
  have h2 : ∀ i ∈ T, ∀ j ∈ T, sieveLoad D r i + sieveLoad D r j ≤ 2 * 10 ^ 9 / q := by
    intro i hi j hj
    unfold q
    rw [mul_div_assoc, two_mul]
    exact add_le_add (ht i hi) (ht j hj)
  rw [← pow_mul]
  have hqr : 100000 ≤ q := by unfold q; exact_mod_cast hq
  refine le_trans ?_ (frequency_normalize hqr (by positivity) (by unfold B; positivity) hcard
    (show B * q ≤ 4000 * q ^ (r + 2) from (div_mul_cancel₀ _ hq0.ne').le))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine frequency_sum (L := L) (by positivity) (by positivity) hB h1 ?_ ?_
  · intro i hi j hj hne _
    exact (sieve_linear (hd i hi).1 (hd i hi).2 (hd j hj).1 (hd j hj).2
      (hs i (hT hi) j (hT hj) hne) r).trans (mul_le_mul_of_nonneg_left
      (h2 i hi j hj) (sq_nonneg _))
  · intro i hi j hj _ hl
    exact (sieve_quadratic (hd i hi).1 (hd i hi).2 (hd j hj).1 (hd j hj).2
      (lt_of_not_ge hl).le).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg (sieveLoad_nonneg ..) (sieveLoad_nonneg ..))
        (h2 i hi j hj) _) (sq_nonneg _))

end
end FunctionFieldLRC.Quadratic.LinearRange
