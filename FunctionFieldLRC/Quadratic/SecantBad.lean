import FunctionFieldLRC.Quadratic.SecantTotal
import FunctionFieldLRC.Quadratic.SecantRatio

/-!
# Exceptional ratios along long paths

If at least one part in 10^12 of the ratios is missing and both
incident lines are long, that intermediate point consumes at least
L / 10^12 of the weighted secant budget for the fixed endpoints.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {S : Finset F[X]} {f g x : F[X]} {D L : ℕ}

open Classical in
theorem slope_weight_sum (S : Finset F[X]) (x f g : F[X]) :
    (∑ a ∈ slopes S f x, ∑ b ∈ slopes S g x,
      if a / b ∉ slopes S f g then ((slopes S f x).card : ℝ)⁻¹ else 0) =
        (ratioMiss S x f g : ℝ) * ((slopes S f x).card : ℝ)⁻¹ := by
  classical
  unfold ratioMiss
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter, Finset.sum_product]

theorem slope_exterior_bound (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g)
    (hbound : ∀ z : F[X], z ≠ 0 → z.natDegree ≤ D →
      (¬ ∃ f ∈ S, ∃ c : F, z = c • f) →
      Fintype.card F * (secants z S).card ≤ 10000 * S.card)
    (hd : FamilyInDegree D S) :
    (∑ x ∈ S, (ratioMiss S x f g : ℝ) * ((slopes S f x).card : ℝ)⁻¹) ≤
      10000 * (S.card : ℝ) := by
  classical
  simp_rw [← slope_weight_sum]
  have hb (r : F) (_hr : r ≠ 0) (hh : ¬ Direction S (f - r • g)) :
      Fintype.card F * (secants (f - r • g) S).card ≤ 10000 * S.card := by
    have hn : f - r • g ≠ 0 := fun he =>
      hfg (monic_smul_eq (hm _ hf) (hm _ hg) (sub_eq_zero.mp he))
    have hd' : (f - r • g).natDegree ≤ D := (natDegree_sub_le _ _).trans
      (max_le (hd _ hf).2 ((natDegree_smul_le _ _).trans (hd _ hg).2))
    apply hbound _ hn hd'
    rintro ⟨u, hu, c, he⟩
    have hc : c ≠ 0 := fun hz => hn (by rw [he,hz,zero_smul])
    exact hh ⟨u,hu,c,hc,he⟩
  simpa using secant_slopes_sum hm hf hg hfg hb

theorem bad_ratio_cost (hL : 10 ^ 48 ≤ L) (hb : ratioBad L S x f g) :
    (10 : ℝ) ^ 34 ≤ (ratioMiss S x f g : ℝ) * ((slopes S f x).card : ℝ)⁻¹ := by
  obtain ⟨hx,hy,hm⟩ := hb
  have hp : 0 < (slopes S f x).card := by omega
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hp : 0 < ((slopes S f x).card : ℝ))]
  have hh := (Nat.mul_le_mul_left _ (hL.trans hy)).trans hm
  rw [mul_comm _ (10 ^ 48)] at hh
  exact_mod_cast (show 10 ^ 34 * (slopes S f x).card ≤ ratioMiss S x f g by omega)

open Classical in
theorem secant_bad (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g) (hL : 10 ^ 48 ≤ L)
    (hbound : ∀ z : F[X], z ≠ 0 → z.natDegree ≤ D →
      (¬ ∃ f ∈ S, ∃ c : F, z = c • f) →
      Fintype.card F * (secants z S).card ≤ 10000 * S.card)
    (hd : FamilyInDegree D S) :
    10 ^ 30 * (S.filter fun x => ratioBad L S x f g).card ≤ S.card := by
  classical
  let B := S.filter fun x => ratioBad L S x f g
  have hsum : (∑ _x ∈ B, (10 : ℝ)^34) ≤ 10000 * (S.card : ℝ) := by
    refine le_trans ?_ (slope_exterior_bound hm hf hg hfg hbound hd)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show B ⊆ S from Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    exact Finset.sum_le_sum fun _ hx => bad_ratio_cost hL (Finset.mem_filter.mp hx).2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hh : B.card * 10 ^ 34 ≤ 10000 * S.card := by exact_mod_cast hsum
  rw [mul_comm] at hh
  change 10 ^ 30 * B.card ≤ S.card
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
