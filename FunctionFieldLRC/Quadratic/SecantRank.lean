import FunctionFieldLRC.LinearProjection

/-!
# Joint counts above a refined exterior point

For a refinement of assigned degree i at z, the block for f = z / a
has width k+i. A test at x imposes the lesser of k conditions and
the residual height after cancelling common factors, including infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Rank

attribute [local instance] coeffPolyGCD

variable {F : Type*} [Field F] {D k i : ℕ} {f z x a : F[X]}

private theorem secant_disjoint (hf : f ≠ 0) (hx : x ≠ 0)
    (ht : k ≤ max f.natDegree (x.natDegree - i) - (center f x).natDegree) :
    polynomialBlock (k + i) f ⊓ polynomialBlock k x = ⊥ := by
  have hd := center_ne hf x
  have ha : f / center f x ≠ 0 := left_div_gcd_ne_zero hf
  have hb : x / center f x ≠ 0 := right_div_gcd_ne_zero hx
  have h₁ := EuclideanDomain.mul_div_cancel' hd (center_left f x)
  have h₂ := EuclideanDomain.mul_div_cancel' hd (center_right f x)
  have hc : IsCoprime (f / center f x) (x / center f x) :=
    isCoprime_div_gcd_div_gcd hx
  apply le_bot_iff.mp
  intro p hp
  obtain ⟨u, hu, hpu⟩ := mem_polynomialBlock.mp hp.1
  obtain ⟨v, hv, hpv⟩ := mem_polynomialBlock.mp hp.2
  have he : f / center f x * u = x / center f x * v := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, ← mul_assoc, h₁, h₂, hpu, hpv]
  have had : f / center f x ∣ v := hc.dvd_of_dvd_mul_left (by
    rw [← he]
    exact dvd_mul_right _ _)
  have hbd : x / center f x ∣ u := hc.symm.dvd_of_dvd_mul_left (by
    rw [he]
    exact dvd_mul_right _ _)
  change p = 0
  by_contra hne
  have hu0 : u ≠ 0 := fun h => hne (by rw [← hpu, h, mul_zero])
  have hv0 : v ≠ 0 := fun h => hne (by rw [← hpv, h, mul_zero])
  have h₃ := congrArg natDegree h₁
  have h₄ := congrArg natDegree h₂
  rw [natDegree_mul hd ha] at h₃
  rw [natDegree_mul hd hb] at h₄
  have h₅ := (natDegree_le_of_dvd had hv0).trans_lt
    ((natDegree_lt_iff_degree_lt hv0).mpr (mem_degreeLT.mp hv))
  have h₆ := (natDegree_le_of_dvd hbd hu0).trans_lt
    ((natDegree_lt_iff_degree_lt hu0).mpr (mem_degreeLT.mp hu))
  omega

variable [Fintype F]

theorem secant_count_base (hf : f ≠ 0) (hx : x ≠ 0)
    (hdf : f.natDegree + i ≤ D) (hdx : x.natDegree ≤ D) :
    Nat.card {y : CoeffSpace F (D + k) // event f (k + i) y ∧ event x k y} *
      Fintype.card F ^ (k + i + min k
        (max f.natDegree (x.natDegree - i) - (center f x).natDegree)) =
          Fintype.card F ^ (D + k) := by
  rcases le_total k (max f.natDegree (x.natDegree - i) - (center f x).natDegree) with ht | ht
  · rw [min_eq_left ht]
    exact frequency_independent hf hx (by omega) (by omega) (secant_disjoint hf hx ht)
  rw [min_eq_right ht]
  have hd := center_ne hf x
  have ha : f / center f x ≠ 0 := left_div_gcd_ne_zero hf
  have hb : x / center f x ≠ 0 := right_div_gcd_ne_zero hx
  have h₁ := congrArg natDegree (EuclideanDomain.mul_div_cancel' hd (center_left f x))
  have h₂ := congrArg natDegree (EuclideanDomain.mul_div_cancel' hd (center_right f x))
  rw [natDegree_mul hd ha] at h₁
  rw [natDegree_mul hd hb] at h₂
  have hs := block_sum (n := k + i) (m := k) hd ha hb
    (isCoprime_div_gcd_div_gcd hx) (by omega) (by omega)
  rw [EuclideanDomain.mul_div_cancel' hd (center_left _ _),
      EuclideanDomain.mul_div_cancel' hd (center_right _ _)] at hs
  have he : max (k + i + (f / center f x).natDegree) (k + (x / center f x).natDegree) =
      k + i + (max f.natDegree (x.natDegree - i) - (center f x).natDegree) := by omega
  rw [he] at hs
  simp_rw [event_sum hs]
  rw [event_card hd (by omega), ← pow_add, Nat.sub_add_cancel (by omega)]

theorem secant_count (hz : z ≠ 0) (hx : x ≠ 0) (hdx : x.natDegree ≤ D)
    (ha : a ∣ z) (hi : a.natDegree ≤ i) (hD : z.natDegree + (i - a.natDegree) ≤ D) :
    Nat.card {y : CoeffSpace F (D + k) // event (z / a) (k + i) y ∧ event x k y} *
      Fintype.card F ^ (k + i + min k
        (max (z / a).natDegree (x.natDegree - i) - (center (z / a) x).natDegree)) =
          Fintype.card F ^ (D + k) := by
  have ha0 := ne_zero_of_dvd_ne_zero hz ha
  have he := EuclideanDomain.mul_div_cancel' ha0 ha
  have hf : z / a ≠ 0 := fun h => hz (by rw [← he, h, mul_zero])
  have h := congrArg natDegree he
  rw [natDegree_mul ha0 hf] at h
  exact secant_count_base hf hx (by omega) hdx

end FunctionFieldLRC.Quadratic.LinearRange
