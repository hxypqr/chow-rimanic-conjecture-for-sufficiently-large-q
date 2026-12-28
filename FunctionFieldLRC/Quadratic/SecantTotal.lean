import FunctionFieldLRC.Quadratic.SecantRow

/-!
# Summing the exterior-direction bound over all ratios

For every fixed pair of distinct points, the inverse t(f,x) weight
is absorbed by the row estimate. Restricting t(g,x) to a long line
supplies the additional small factor in the two-edge estimate.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {S : Finset F[X]} {f g x : F[X]} {a r : F}

open Classical in
def exteriorRatios (S : Finset F[X]) (f g : F[X]) : Finset F :=
  Finset.univ.filter fun r => r ≠ 0 ∧ r ∉ slopes S f g

theorem mem_exteriorRatios :
    r ∈ exteriorRatios S f g ↔ r ≠ 0 ∧ r ∉ slopes S f g := by
  classical
  simp [exteriorRatios]

open Classical in
private theorem ratio_change (ha : a ∈ slopes S f x) (g : F[X]) :
    (∑ b ∈ slopes S g x,
      if a / b ∉ slopes S f g then ((slopes S f x).card : ℝ)⁻¹ else 0) ≤
      ∑ r ∈ exteriorRatios S f g,
        if a / r ∈ slopes S g x then ((slopes S f x).card : ℝ)⁻¹ else 0 := by
  classical
  have ha0 := (mem_slopes.mp ha).2.1
  have hv (b : F) : a / (a / b) = b := by
    by_cases hb : b = 0
    · simp [hb]
    field_simp
  let B := (slopes S g x).filter (fun b => a / b ∉ slopes S f g)
  have hsub : B.image (fun b => a / b) ⊆ exteriorRatios S f g := by
    intro r hr
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hb,hm⟩ := Finset.mem_filter.mp hb
    exact mem_exteriorRatios.mpr ⟨div_ne_zero ha0 (mem_slopes.mp hb).2.1,hm⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · have hi : Function.Injective (fun b => a / b) := Function.LeftInverse.injective
      (show Function.LeftInverse (fun b => a / b) (fun b => a / b) from hv)
    rw [← Finset.sum_filter, Finset.sum_image hi.injOn]
    apply Finset.sum_le_sum
    intro b hb
    rw [hv, if_pos (Finset.mem_filter.mp hb).1]
  · intro r _ _
    split <;> positivity

open Classical in
theorem secant_slopes_sum {C : ℕ} (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g)
    (hbound : ∀ r : F, r ≠ 0 → ¬ Direction S (f - r • g) →
      Fintype.card F * (secants (f - r • g) S).card ≤ C * S.card) :
    (∑ x ∈ S, ∑ a ∈ slopes S f x, ∑ b ∈ slopes S g x,
      if a / b ∉ slopes S f g then ((slopes S f x).card : ℝ)⁻¹ else 0) ≤
        (C : ℝ) * S.card := by
  classical
  have hrow (r : F) (hr : r ∈ exteriorRatios S f g) :
      (∑ x ∈ S, ∑ a ∈ slopes S f x,
        if a / r ∈ slopes S g x then ((slopes S f x).card : ℝ)⁻¹ else 0) ≤
        (C : ℝ) * S.card / Fintype.card F := by
    obtain ⟨hr0,hr'⟩ := mem_exteriorRatios.mp hr
    have hmiss : ¬ Direction S (f - r • g) := fun h =>
      hr' (mem_slopes.mpr ⟨hfg,hr0,h⟩)
    simp_rw [← Finset.sum_filter]
    apply (secant_row hm hf hg hfg hr0 hmiss).trans
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hbound r hr0 hmiss
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun _ ha => ratio_change ha g).trans ?_
  simp_rw [Finset.sum_comm (t := exteriorRatios S f g) (s := slopes S f _)]
  rw [Finset.sum_comm (s := S)]
  apply (Finset.sum_le_sum hrow).trans
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity),
    mul_comm _ ((C : ℝ) * S.card)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Finset.card_le_univ _

end
end FunctionFieldLRC.Quadratic.LinearRange
