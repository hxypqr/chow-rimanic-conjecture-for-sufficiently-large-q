import FunctionFieldLRC.Quadratic.SecantProbability
import FunctionFieldLRC.Quadratic.SecantCover
import FunctionFieldLRC.Quadratic.SecantBill

/-!
# Uniform secant bound in a strict small cover

We can charge every intermediate pair to the previously proved height
ball estimate. This removes the dependence on the number of linear
factors of z and works for every external point, without dividing out
a frequent factor first.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
open Association Association.Law
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I J : Finset F[X]}
    {x z f g : F[X]}

omit [Fintype F] in
theorem external_height (hz : z ≠ 0) (hx : x ≠ 0)
    (hext : ¬ ∃ c : F, z = c • x) : 0 < pairHeight z x := by
  by_contra! h
  have he := height_add_center hz hx
  have h1 := associated_of_dvd_of_natDegree_le (center_left z x) hz (by omega)
  have h2 := associated_of_dvd_of_natDegree_le (center_right z x) hx (by omega)
  obtain ⟨a,ha⟩ := (h2.symm.trans h1).dvd
  have ha0 : a ≠ 0 := (mul_ne_zero_iff.mp (show x * a ≠ 0 by rwa [← ha])).2
  have h3 := congrArg natDegree ha
  rw [natDegree_mul hx ha0] at h3
  have h4 := natDegree_le_of_dvd (center_right z x) hx
  have h5 : a.natDegree = 0 := by omega
  apply hext
  refine ⟨a.coeff 0, ?_⟩
  rw [smul_eq_C_mul, ← eq_C_of_natDegree_eq_zero h5, mul_comm, ← ha]

theorem uniform_secants (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hlin : 11000000 * k ≤ Fintype.card F)
    (z : F[X]) (hz : z ≠ 0) (hdz : z.natDegree ≤ D)
    (hext : ¬ ∃ f ∈ S, ∃ c : F, z = c • f) :
    Fintype.card F * (secants z S).card ≤ 10000 * S.card := by
  classical
  let μ := coeffLaw F (D + k)
  let A := sieved D k z
  obtain ⟨T,ht,hsize,hle⟩ := secant_cover hc z A (fun _ hy => hy.1) μ
  have hball := sparse_ball (r := 2 * k) hk hc hN (by omega) hz
  have hb := (Nat.mul_le_mul_left (Fintype.card F / 1000)
    (Finset.card_le_card (Finset.filter_subset_filter (fun g => pairHeight z g ≤ 2*k) ht))).trans
    hball.le
  apply secant_bill (by omega) hk (power_le_family_card_of_cover hc) hN.le hsize hb
  have hpt (f : F[X]) (hf : f ∈ T) := secant_point hz hdz
    (hc.1 f (ht hf)).1 (hc.1 f (ht hf)).2
    (external_height hz (hc.1 f (ht hf)).1 (fun h => hext ⟨f, ht hf, h⟩)) hk
    (by omega) (by omega)
  have huv := hle.trans (Finset.sum_le_sum hpt)
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc] at huv
  apply le_of_mul_le_mul_left _ (primitive_pos hz hdz k)
  rw [mul_one]
  exact huv

end
end FunctionFieldLRC.Quadratic.LinearRange
