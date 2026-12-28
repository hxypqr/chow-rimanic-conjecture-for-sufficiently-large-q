import FunctionFieldLRC.Quadratic.MarkNumerator
import FunctionFieldLRC.Quadratic.MarkDual

/-!
# Numerator image of three simultaneous kernel conditions

On the chart at f the condition at x bounds the reduced numerator u.
Choose an inverse c of the reduced x modulo the reduced f and write
the representative as c u modulo the reduced f. Solving the condition
at y leaves exactly the tests divisible by H / gcd(H,y), with H = gcd(f,x).
Their common kernel is the space to which the roughness sieve applies.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Module
attribute [local instance] coeffPolyGCD

variable {F : Type*} [Field F] {f x y a c H u z : F[X]} {D k : ℕ}

private theorem mark_divisor (hH : H ≠ 0) (ha : a ≠ 0) (hy : y ≠ 0)
    (he : H * a = f) (t : F[X]) :
    f ∣ a * y * t ↔ H / center H y ∣ t := by
  have hg := center_ne hH y
  rw [← he, mul_comm H a, mul_assoc, mul_dvd_mul_iff_left ha]
  have hd : H / center H y ∣ t ↔ H ∣ center H y * t := by
    rw [← mul_dvd_mul_iff_left hg, EuclideanDomain.mul_div_cancel' hg (center_left H y)]
  rw [hd, dvd_center_mul hH hy, and_iff_right (dvd_mul_right H t)]

private theorem mark_short_mul (hc : c ≠ 0) (A : F[X]) :
    c * A ∈ degreeLT F k ↔ A ∈ degreeLT F (k - c.natDegree) := by
  by_cases h : A = 0
  · simp [h]
  rw [mem_degreeLT, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hc h),
    ← natDegree_lt_iff_degree_lt h, natDegree_mul hc h]
  omega

private theorem mark_residual_tests (hH : H ≠ 0) (ha : a ≠ 0) (hy : y ≠ 0)
    (he : H * a = f) (c u : F[X]) :
    (∀ t : degreeLT F k, f ∣ a * y * t.val → chartTop f D (c * u * y * t.val) = 0) ↔
      ∀ A ∈ degreeLT F (k - (H / center H y).natDegree),
        chartTop f D (c * y * (H / center H y) * (A * u)) = 0 := by
  let L := H / center H y
  have hL : L ≠ 0 := left_div_gcd_ne_zero hH
  have heq (A : F[X]) : c * u * y * (L * A) = c * y * (H / center H y) * (A * u) := by
    unfold L
    ring
  constructor
  · intro h A hA
    rw [← heq]
    exact h ⟨L * A, (mark_short_mul hL _).mpr hA⟩
      ((mark_divisor hH ha hy he _).mpr (dvd_mul_right _ _))
  · intro h t ht
    obtain ⟨A, hA⟩ := (mark_divisor hH ha hy he _).mp ht
    have hshort : L * A ∈ degreeLT F k := hA ▸ t.property
    rw [hA, heq]
    exact h A ((mark_short_mul hL _).mp hshort)

private theorem mark_numerator_lift (hf : f ≠ 0) (hx : x ≠ 0) (hd : f.natDegree = D)
    (hz : numerator f x z = u) :
    (∃ w, f / center f x ∣ z - w ∧ InKernel D k y (chartPoint f D k w)) ↔
      ∃ w ∈ degreeLT F D, InKernel D k y (chartPoint f D k w) ∧ numerator f x w = u := by
  constructor
  · rintro ⟨w, h, hw⟩
    have hdv : f ∣ w - w % f :=
      ⟨w / f, sub_eq_iff_eq_add'.mpr (EuclideanDomain.mod_add_div w f).symm⟩
    have ha : f / center f x ∣ f :=
      ⟨center f x, (EuclideanDomain.mul_div_cancel'
        (center_ne hf x) (center_left f x)).symm.trans (mul_comm _ _)⟩
    have hm : f / center f x ∣ z - w % f := by
      simpa only [sub_add_sub_cancel] using dvd_add h (ha.trans hdv)
    have he : chartPoint f D k w = chartPoint f D k (w % f) := by
      funext i
      unfold chartPoint
      rw [Polynomial.mod_eq_of_dvd_sub (show f ∣ w * X ^ i.val - w % f * X ^ i.val by
        rw [← sub_mul]; exact dvd_mul_of_dvd_left hdv _)]
    refine ⟨w % f, ?_, he ▸ hw, ?_⟩
    · rw [mem_degreeLT, ← hd, ← degree_eq_natDegree hf]
      exact degree_mod_lt _ hf
    · have hk := LinearMap.mem_ker.mp ((mem_ker_numerator hx).mpr hm)
      rw [map_sub, sub_eq_zero, hz] at hk
      exact hk.symm
  · rintro ⟨w, _, hw, hn⟩
    refine ⟨w, (mem_ker_numerator hx).mp (LinearMap.mem_ker.mpr ?_), hw⟩
    rw [map_sub, hz, hn, sub_self]

/-- The same inverse coefficient works for all numerators in the short space. -/
private theorem mark_inverse (hf : f ≠ 0) (hx : x ≠ 0) (hxD : x.natDegree ≤ f.natDegree) :
    ∃ c : F[X], ∀ u ∈ degreeLT F (pairHeight f x - k), numerator f x (c * u) = u := by
  let a := f / center f x
  let b := x / center f x
  have ha : a ≠ 0 := left_div_gcd_ne_zero hf
  obtain ⟨v, c, he⟩ : IsCoprime a b := isCoprime_div_gcd_div_gcd hx
  refine ⟨c, ?_⟩
  intro u hu
  rw [pairHeight_full hf hx hxD] at hu
  have hu' : u % a = u := by
    rw [Polynomial.mod_eq_self_iff ha, degree_eq_natDegree ha]
    exact mem_degreeLT.mp (degreeLT_mono (Nat.sub_le _ _) hu)
  symm
  refine hu'.symm.trans (Polynomial.mod_eq_of_dvd_sub ?_)
  change a ∣ u - c * u * b
  exact ⟨v * u, by linear_combination -u * he⟩

/-- The image of the simultaneous hit conditions under the reduced
numerator is a space cut out by at most k short tests. -/
theorem mark_space (hfD : f.natDegree = D) (hD : 0 < D) (hx : x ≠ 0)
    (hxD : x.natDegree ≤ D) (hy : y ≠ 0) (hyD : y.natDegree ≤ D)
    (hh : k < pairHeight f x) :
    ∃ (ξ : F[X] →ₗ[F] F) (r : ℕ), r ≤ k ∧ ∀ u : F[X],
      u ∈ roughSpace ξ (pairHeight f x - k - 1) r ↔
      ∃ z ∈ degreeLT F D, InKernel D k x (chartPoint f D k z) ∧
        InKernel D k y (chartPoint f D k z) ∧ numerator f x z = u := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfD; omega
  let H := center f x
  let L := H / center H y
  let a := f / H
  have hH : H ≠ 0 := center_ne hf x
  have ha : a ≠ 0 := left_div_gcd_ne_zero hf
  have he : H * a = f := EuclideanDomain.mul_div_cancel' hH (center_left f x)
  obtain ⟨c, hc⟩ := mark_inverse (k := k) hf hx (hxD.trans_eq hfD.symm)
  let ξ := (chartTop f D).comp (LinearMap.mulLeft F (c * y * L))
  refine ⟨ξ, k - L.natDegree, Nat.sub_le _ _, ?_⟩
  intro u
  rw [mem_roughSpace, show pairHeight f x - k - 1 + 1 = pairHeight f x - k by omega]
  have hs (hu : u ∈ degreeLT F (pairHeight f x - k)) :
      (∀ A ∈ degreeLT F (k - L.natDegree), ξ (A * u) = 0) ↔
        ∃ z ∈ degreeLT F D, InKernel D k y (chartPoint f D k z) ∧ numerator f x z = u := by
    rw [← mark_numerator_lift hf hx hfD (hc u hu), mark_chart_solvable hfD hD hyD,
      mark_residual_tests hH ha hy he]
    rfl
  constructor
  · rintro ⟨hu, ht⟩
    obtain ⟨z, hz, hzy, hn⟩ := (hs hu).mp ht
    refine ⟨z, hz, (chartPoint_numerator_iff hfD hD hx hxD).mpr ?_, hzy, hn⟩
    rwa [hn]
  · rintro ⟨z, hz, hzx, hzy, rfl⟩
    have hu := (chartPoint_numerator_iff hfD hD hx hxD).mp hzx
    exact ⟨hu, (hs hu).mpr ⟨z, hz, hzy, rfl⟩⟩

end FunctionFieldLRC.Quadratic.LinearRange
