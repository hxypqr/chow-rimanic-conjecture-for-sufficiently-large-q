import FunctionFieldLRC.Quadratic.PrimeWeight

/-!
# A product estimate for the prime weight

The primes already dividing y are charged to its weight. Only the
remaining primes contribute to the degree cost of the multiplier C.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial
noncomputable section

variable {F : Type*} [Field F] {a : ℝ} {C y : F[X]}

private theorem inv_one_sub_weight {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  calc
    _ ≤ 2 * t + 1 := by
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - t)]
      nlinarith [mul_nonneg ht (show 0 ≤ 1 - 2 * t by linarith)]
    _ ≤ _ := Real.add_one_le_exp _

/-- Control the Euler product after multiplication by an arbitrary nonzero polynomial. -/
theorem weight_product (ha : 2 ≤ a) (hC : C ≠ 0) (hy : y ≠ 0)
    (hw : primeWeight a y ≤ 1) :
    ∏ P ∈ primeSupport (C * y), (1 - 1 / a ^ (15 * P.natDegree))⁻¹ ≤
      Real.exp 2 * 2 ^ C.natDegree := by
  classical
  let t := fun P : F[X] => 1 / a ^ (15 * P.natDegree)
  have ha' : 0 < a := by linarith
  have hprod := mul_ne_zero hC hy
  have hsub : primeSupport y ⊆ primeSupport (C * y) := by
    intro P hp
    obtain ⟨hm, hi, hd⟩ := (mem_primeSupport hy).mp hp
    exact (mem_primeSupport hprod).mpr ⟨hm, hi, dvd_mul_of_dvd_right hd C⟩
  let T := primeSupport (C * y) \ primeSupport y
  have hT : T ⊆ primeSupport C := by
    intro P hp
    obtain ⟨hp', hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hm, hi, hd⟩ := (mem_primeSupport hprod).mp hp'
    exact (mem_primeSupport hC).mpr ⟨hm, hi, (hi.prime.dvd_or_dvd hd).resolve_right
      (fun hd' => hn ((mem_primeSupport hy).mpr ⟨hm, hi, hd'⟩))⟩
  have ht (P : F[X]) (hp : P ∈ primeSupport (C * y)) : t P ≤ 1 / 2 := by
    have hd := ((mem_primeSupport hprod).mp hp).2.1.natDegree_pos
    have hl : a ^ 1 ≤ a ^ (15 * P.natDegree) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at hl
    exact one_div_le_one_div_of_le (by norm_num) (ha.trans hl)
  have hpos (P : F[X]) (hp : P ∈ primeSupport (C * y)) : 0 ≤ (1 - t P)⁻¹ :=
    inv_nonneg.mpr (by linarith [ht P hp])
  have hmain : ∏ P ∈ primeSupport y, (1 - t P)⁻¹ ≤ Real.exp 2 := by
    calc
      _ ≤ ∏ P ∈ primeSupport y, Real.exp (2 * t P) :=
        Finset.prod_le_prod (fun P hp => hpos P (hsub hp))
          (fun P hp => inv_one_sub_weight (by unfold t; positivity) (ht P (hsub hp)))
      _ = Real.exp (2 * primeWeight a y) := by rw [← Real.exp_sum, ← Finset.mul_sum]; rfl
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hrest : ∏ P ∈ T, (1 - t P)⁻¹ ≤ 2 ^ C.natDegree := by
    calc
      _ ≤ ∏ _P ∈ T, (2 : ℝ) := by
        refine Finset.prod_le_prod (fun P hp => hpos P (Finset.mem_sdiff.mp hp).1) ?_
        intro P hp
        have hl := ht P (Finset.mem_sdiff.mp hp).1
        rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - t P)]
        linarith
      _ = 2 ^ T.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((Finset.card_le_card hT).trans (primeSupport_le hC))
  rw [← Finset.prod_sdiff hsub, mul_comm]
  exact mul_le_mul hmain hrest
    (Finset.prod_nonneg fun P hp => hpos P (Finset.mem_sdiff.mp hp).1) (Real.exp_pos _).le

end
end FunctionFieldLRC.Quadratic.LinearRange
