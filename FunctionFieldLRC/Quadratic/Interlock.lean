import FunctionFieldLRC.Quadratic.PrimeChoice

/-!
# A short block meeting an earlier speed

For a nonzero intersection, division by the affine gcd gives strict
bounds on both residual degrees. This identifies the sum of the blocks.
The top degree of the multiplier need only be bounded by its assigned
degree, which accounts for possible factors at infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

attribute [local instance] coeffPolyGCD

variable {F : Type*} [Field F] {D k b n m : ℕ} {g h B : F[X]}

/-- A common nonzero multiple places the two reduced quotients strictly
inside the opposite degree bounds. -/
theorem intersection_degrees (hg : g ≠ 0) (hh : h ≠ 0)
    (hi : polynomialBlock n g ⊓ polynomialBlock m h ≠ ⊥) :
    (g / center g h).natDegree < m ∧ (h / center g h).natDegree < n := by
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp hi
  obtain ⟨r, hr, hgr⟩ := mem_polynomialBlock.mp hp.1
  obtain ⟨s, hs, hhs⟩ := mem_polynomialBlock.mp hp.2
  have hr0 : r ≠ 0 := fun hz => hp0 (by rw [← hgr, hz, mul_zero])
  have hs0 : s ≠ 0 := fun hz => hp0 (by rw [← hhs, hz, mul_zero])
  have hd := center_ne hg h
  have he : g / center g h * r = h / center g h * s := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, ← mul_assoc, EuclideanDomain.mul_div_cancel' hd (center_left _ _),
      EuclideanDomain.mul_div_cancel' hd (center_right _ _), hgr, hhs]
  have hcop : IsCoprime (g / center g h) (h / center g h) := isCoprime_div_gcd_div_gcd hh
  have h₁ : g / center g h ∣ s :=
    hcop.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_right _ _)
  have h₂ : h / center g h ∣ r :=
    hcop.symm.dvd_of_dvd_mul_left (by rw [he]; exact dvd_mul_right _ _)
  exact ⟨(natDegree_le_of_dvd h₁ hs0).trans_lt
      ((natDegree_lt_iff_degree_lt hs0).mpr (mem_degreeLT.mp hs)),
    (natDegree_le_of_dvd h₂ hr0).trans_lt
      ((natDegree_lt_iff_degree_lt hr0).mpr (mem_degreeLT.mp hr))⟩

/-- In the bad-intersection case of L (2), an earlier hit forces a
particular extension of the short block. Its additional width is exactly
the original height. -/
theorem interlock (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hh : h ≠ 0)
    (hDh : h.natDegree ≤ D) (hB : B ≠ 0) (hd : B.natDegree ≤ b) (hb : b < k)
    (hi : polynomialBlock (k - b) (g * B) ⊓ polynomialBlock k h ≠ ⊥) :
    pairHeight g h < k ∧ (∀ x : CoeffSpace F (D + k), event (g * B) (k - b) x →
      InKernel D k h x → event (center g h * B) (k - b + pairHeight g h) x) := by
  have hA := mul_ne_zero hg hB
  have he := center_ne hA h
  have hc := mul_ne_zero (center_ne hg h) hB
  have hdvd : center (g * B) h ∣ center g h * B :=
    (dvd_center_mul hg hh).mpr
      ⟨center_left _ _, (center_right _ _).trans (dvd_mul_right _ _)⟩
  have hcd := natDegree_le_of_dvd hdvd hc
  rw [natDegree_mul (center_ne hg h) hB] at hcd
  have ha : g * B / center (g * B) h ≠ 0 := left_div_gcd_ne_zero hA
  have hc' : h / center (g * B) h ≠ 0 := right_div_gcd_ne_zero hh
  have h₁ := congrArg natDegree (EuclideanDomain.mul_div_cancel' he (center_left _ _))
  have h₂ := congrArg natDegree (EuclideanDomain.mul_div_cancel' he (center_right _ _))
  rw [natDegree_mul he ha, natDegree_mul hg hB] at h₁
  rw [natDegree_mul he hc'] at h₂
  obtain ⟨h₃, h₄⟩ := intersection_degrees hA hh hi
  have ht := height_add_center hg hh
  constructor
  · omega
  intro x hx hy
  have hsum := block_sum he ha hc' (isCoprime_div_gcd_div_gcd hh) h₄.le h₃.le
  rw [EuclideanDomain.mul_div_cancel' he (center_left _ _),
    EuclideanDomain.mul_div_cancel' he (center_right _ _)] at hsum
  have hz := (event_sum hsum x).mp ⟨hx, (event_iff_inKernel hh hDh x).mpr hy⟩
  have htop : (center g h * B).natDegree + (k - b + pairHeight g h) ≤
      min (D + k) ((center (g * B) h).natDegree +
        max (k - b + (g * B / center (g * B) h).natDegree)
          (k + (h / center (g * B) h).natDegree)) := by
    rw [natDegree_mul (center_ne hg h) hB]
    omega
  exact event_of_dvd hc hdvd (htop.trans (min_le_right _ _)) x hz

end FunctionFieldLRC.Quadratic.LinearRange
