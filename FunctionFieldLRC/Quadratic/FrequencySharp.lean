import FunctionFieldLRC.Quadratic.FrequencyBill
import FunctionFieldLRC.Quadratic.FrequencyVariance
import FunctionFieldLRC.Quadratic.FrequencyTrim
import FunctionFieldLRC.Quadratic.FrequencyTransfer

/-!
# A sharp upper bound for the frequency of quadratic primes

The estimate uses only a near-cover budget. The original covering
hypothesis will enter through the sparse-ball estimate on the model.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {N r : ℕ} {R : F[X]}

open Classical in
theorem quadratic_frequency (h : NearCover D (r + 2) N 180 S)
    (hq : 10 ^ 40 ≤ Fintype.card F)
    (hn : Fintype.card F ^ (r + 2) ≤ N)
    (hN : N ≤ projectiveThreshold (Fintype.card F) (r + 2))
    (hD : D ≤ Fintype.card F ^ 2)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre D S Q s).card * (Fintype.card F - 1) ≤ 148 * N)
    (hs : Separated S)
    (hb : ∀ f ∈ S, (Fintype.card F / 1000) *
      (S.filter (fun g => pairHeight f g ≤ 3 * r)).card < N)
    (hp : Irreducible R) (hR : R.natDegree = 2) :
    ((homogeneousFibre D S R 0).card : ℝ) / (Fintype.card F : ℝ)^(r + 2) ≤
      (101 / 100) / (Fintype.card F : ℝ) := by
  classical
  let I := homogeneousFibre D S R 0
  have hI : I ⊆ S := homogeneousFibre_subset
  have hi := hr R hp.ne_zero 0 (by omega)
  obtain ⟨T,ht,hl,hm⟩ := frequency_trim h hq hn hN hD hr hI hi
  have hT := ht.trans Finset.sdiff_subset
  let μ := coeffLaw F (D + r)
  let ν := coeffLaw F (D + (r + 2))
  let w := ((Fintype.card F : ℝ)⁻¹)^2
  let V := frequencyTest D r S R
  have hw : 0 ≤ w := sq_nonneg _
  have hv : 0 ≤ μ.prob V := by rw [coeffLaw_prob]; positivity
  have he : μ.prob V = ν.prob (hitSome D (r + 2) I) := frequency_test r h.degree hR
  have hv' := hitSome_bound (r + 2) (show FamilyInDegree D I from
    fun f hf => h.degree _ (hI hf))
  have hm' : 9999 / 10000 ≤ w * ∑ f ∈ T, μ.prob (sieved D r f) := by
    refine hm.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hw)
    intro f hf
    have hd := h.degree f (hT hf)
    exact (sieve_family hd.1 hd.2 r).clean_lower
  have hj := joint_budget h hN hI ht
  dsimp only at hj
  unfold ν at he
  rw [← he] at hj
  refine frequency_sharp (by exact_mod_cast hq) (by positivity) hv (he.le.trans hv') ?_ hj
  have hvar := sieve_variance h hN (by omega) hs hb hT hl
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hm' le_rfl) hv).trans
    ((frequency_concentration V hw (T := T) (E := sieved D r)).trans (add_le_add ?_
      (mul_le_mul_of_nonneg_left hvar (by norm_num))))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f hf =>
    frequency_transfer h.degree hR hp (ht hf) (sieved D r f) fun _ hx => hx.1

end
end FunctionFieldLRC.Quadratic.LinearRange
