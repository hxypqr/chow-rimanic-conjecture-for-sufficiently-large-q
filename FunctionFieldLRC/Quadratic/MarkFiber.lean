import FunctionFieldLRC.LinearProjection

/-!
# Polynomial labels constrained by common congruences

Each prime constrains a disjoint block of degrees through its contribution
to the squarefree modulus. After division by the modulus, fixing all
coefficients from degree four upwards leaves a cubic parameter.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F α : Type*} [Field F] {e a n : ℕ} {Y : Finset α} {L : α → F[X]}
    {U : Finset F[X]}

private theorem fiber_short {u : F[X]} (hu : u ≠ 0) :
    u ∈ degreeLT F n ↔ u.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hu]
  exact WithBot.coe_lt_coe

/-- Coordinates in the common residue class, also valid when the modulus
degree exceeds e and the quotient is identically zero. -/
theorem mark_fiber_coordinates
    (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hU : ∀ p ∈ U, p.Monic ∧ Irreducible p)
    (hd : ∀ p ∈ U, ∀ y ∈ Y, ∀ z ∈ Y, p ∣ L y - L z)
    (ha : a ≤ ∑ p ∈ U, p.natDegree) :
    ∃ (c : F[X]) (W : α → F[X]), ∀ y ∈ Y,
      L y = c + (∏ p ∈ U, p) * W y ∧ W y ∈ degreeLT F (e + 1 - a) := by
  classical
  rcases Y.eq_empty_or_nonempty with h0 | ⟨z, hz⟩
  · exact ⟨0, fun _ => 0, by simp [h0]⟩
  let P := ∏ p ∈ U, p
  have hp : P ≠ 0 := (monic_prod_of_monic U (fun p => p) (fun p h => (hU p h).1)).ne_zero
  have hdeg : a ≤ P.natDegree := by
    unfold P
    rwa [natDegree_prod_of_monic _ (fun p => p) (fun p h => (hU p h).1)]
  let W := fun y => (L y - L z) / P
  refine ⟨L z, W, fun y hy => ?_⟩
  have hdiv : P ∣ L y - L z := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      obtain ⟨hm, hi⟩ := hU p hp
      obtain ⟨hm', hi'⟩ := hU q hq
      exact hi.coprime_iff_not_dvd.mpr fun h =>
        hne (eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' h))
    exact fun p hp => hd p hp y hy z hz
  have he : P * W y = L y - L z := EuclideanDomain.mul_div_cancel' hp hdiv
  refine ⟨by rw [he, add_sub_cancel], ?_⟩
  by_cases hw : W y = 0
  · rw [hw]; exact Submodule.zero_mem _
  have hw' : (P * W y).natDegree ≤ e := by
    rw [he]
    exact (natDegree_sub_le ..).trans (max_le (hL y hy) (hL z hz))
  rw [natDegree_mul hp hw] at hw'
  rw [fiber_short hw]
  omega

variable [Fintype F]

private theorem fiber_box_count {A : Finset F[X]}
    (h : ∀ u ∈ A, u ∈ degreeLT F n) : A.card ≤ Fintype.card F ^ n := by
  have hi : Function.Injective (fun u : A =>
      degreeLTEquiv F n ⟨u.val, h u.val u.property⟩) := by
    intro u v he
    have he' := congrArg Subtype.val ((degreeLTEquiv F n).injective he)
    exact Subtype.ext he'
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective _ hi

theorem mark_fiber_card (hi : Set.InjOn L (Y : Set α))
    (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hU : ∀ p ∈ U, p.Monic ∧ Irreducible p)
    (hd : ∀ p ∈ U, ∀ y ∈ Y, ∀ z ∈ Y, p ∣ L y - L z)
    (ha : a ≤ ∑ p ∈ U, p.natDegree) :
    Y.card ≤ Fintype.card F ^ (e + 1 - a) := by
  classical
  obtain ⟨c, W, hw⟩ := mark_fiber_coordinates hL hU hd ha
  have hw' : Set.InjOn W (Y : Set α) := by
    intro y hy z hz he
    apply hi hy hz
    rw [(hw y hy).1, (hw z hz).1, he]
  rw [← Finset.card_image_of_injOn hw']
  apply fiber_box_count
  intro u hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
  exact (hw y hy).2

omit [Fintype F] in
private theorem fiber_high {u : F[X]} (hu : u ∈ degreeLT F n) :
    u / X ^ 4 ∈ degreeLT F (n - 4) := by
  by_cases hz : u / X ^ 4 = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hp : 4 ≤ u.natDegree := by
    by_contra! h
    apply hz
    exact (Polynomial.div_eq_zero_iff (pow_ne_zero _ X_ne_zero)).mpr
      (degree_lt_degree (by rw [natDegree_X_pow]; exact h))
  have hu' : u ≠ 0 := by rintro rfl; simp at hp
  rw [fiber_short hu'] at hu
  rw [fiber_short hz, ← divByMonic_eq_div u (monic_X_pow _),
    natDegree_divByMonic _ (monic_X_pow _), natDegree_X_pow]
  omega

open Classical in
/-- Partition by the constant term of the affine form c + P V, where
the polynomial parameter V is cubic and injective on each part. -/
theorem mark_fiber_cubic (hi : Set.InjOn L (Y : Set α))
    (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hU : ∀ p ∈ U, p.Monic ∧ Irreducible p)
    (hd : ∀ p ∈ U, ∀ y ∈ Y, ∀ z ∈ Y, p ∣ L y - L z)
    (ha : a ≤ ∑ p ∈ U, p.natDegree) :
    ∃ (T : Finset F[X]) (π V : α → F[X]),
      T.card ≤ Fintype.card F ^ (e - 3 - a) ∧
      (∀ y ∈ Y, π y ∈ T) ∧
      (∀ y ∈ Y, L y = π y + (∏ p ∈ U, p) * V y ∧ (V y).natDegree ≤ 3) ∧
      ∀ c ∈ T, Set.InjOn V ((Y.filter (fun y => π y = c)) : Set α) := by
  classical
  obtain ⟨c, W, hw⟩ := mark_fiber_coordinates hL hU hd ha
  let P := ∏ p ∈ U, p
  let H := fun y => W y / X ^ 4
  let V := fun y => W y % X ^ 4
  let base := fun u => c + P * (X ^ 4 * u)
  let π := fun y => base (H y)
  have he (y) (hy : y ∈ Y) : L y = π y + P * V y := by
    have h : V y + X ^ 4 * H y = W y := EuclideanDomain.mod_add_div _ _
    change L y = c + P * (X ^ 4 * H y) + P * V y
    rw [add_assoc, ← mul_add, add_comm _ (V y), h]
    exact (hw y hy).1
  refine ⟨Y.image π, π, V, ?_, fun y hy => Finset.mem_image_of_mem _ hy, ?_, ?_⟩
  · have hT : Y.image π = (Y.image H).image base := by
      rw [Finset.image_image]
      rfl
    rw [hT, show e - 3 - a = e + 1 - a - 4 by omega]
    refine Finset.card_image_le.trans (fiber_box_count ?_)
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    exact fiber_high (hw y hy).2
  · intro y hy
    refine ⟨he y hy, ?_⟩
    have h := natDegree_mod_lt (W y) (show (X ^ 4 : F[X]).natDegree ≠ 0 by simp)
    rw [natDegree_X_pow] at h
    exact Nat.le_of_lt_succ h
  · intro b _ y hy z hz hv
    obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    apply hi hy hz
    rw [he y hy, he z hz, hy', hz', hv]

end FunctionFieldLRC.Quadratic.LinearRange
