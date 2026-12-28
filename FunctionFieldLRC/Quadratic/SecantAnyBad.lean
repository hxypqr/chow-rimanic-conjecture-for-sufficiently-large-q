import FunctionFieldLRC.Quadratic.SecantBad

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {S : Finset F[X]} {f g x : F[X]} {D L : ℕ}

variable {R : ℕ}

theorem bad_ratio_cost_any (hr : 1 ≤ R) (hL : 10 ^ 48 * R ^ 4 ≤ L) (hb : ratioBad L S x f g) :
    (10 : ℝ) ^ 34 * R ^ 4 ≤ (ratioMiss S x f g : ℝ) * ((slopes S f x).card : ℝ)⁻¹ := by
  obtain ⟨hx,hy,hm⟩ := hb
  have hr4 : 1 ≤ R ^ 4 := one_le_pow₀ hr
  have hp : 0 < (slopes S f x).card := by omega
  rw [← div_eq_mul_inv, le_div_iff₀ (by exact_mod_cast hp : 0 < ((slopes S f x).card : ℝ))]
  have hh := (Nat.mul_le_mul_left _ (hL.trans hy)).trans hm
  rw [mul_comm _ (10 ^ 48 * R ^ 4),mul_assoc] at hh
  rw [mul_assoc]
  exact_mod_cast (show 10 ^ 34 * (R ^ 4 * (slopes S f x).card) ≤
    ratioMiss S x f g by omega)

open Classical in
theorem secant_bad_any (hr : 1 ≤ R) (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hfg : f ≠ g) (hL : 10 ^ 48 * R ^ 4 ≤ L)
    (hbound : ∀ z : F[X], z ≠ 0 → z.natDegree ≤ D →
      (¬ ∃ f ∈ S, ∃ c : F, z = c • f) →
      Fintype.card F * (secants z S).card ≤ 10000 * S.card)
    (hd : FamilyInDegree D S) :
    10 ^ 30 * R ^ 4 * (S.filter fun x => ratioBad L S x f g).card ≤ S.card := by
  classical
  let B := S.filter fun x => ratioBad L S x f g
  have hsum : (∑ _x ∈ B, (10 : ℝ)^34 * R ^ 4) ≤ 10000 * (S.card : ℝ) := by
    refine le_trans ?_ (slope_exterior_bound hm hf hg hfg hbound hd)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (show B ⊆ S from Finset.filter_subset _ _) (fun _ _ _ => by positivity))
    exact Finset.sum_le_sum fun _ hx => bad_ratio_cost_any hr hL (Finset.mem_filter.mp hx).2
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hh : B.card * (10 ^ 34 * R ^ 4) ≤ 10000 * S.card := by exact_mod_cast hsum
  rw [mul_comm, mul_assoc] at hh
  change 10 ^ 30 * R ^ 4 * B.card ≤ S.card
  rw [mul_assoc]
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange

