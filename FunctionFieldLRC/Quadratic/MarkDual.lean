import FunctionFieldLRC.Quadratic.MarkChart
import FunctionFieldLRC.Quadratic.RoughRank

/-!
# Solving a chart congruence and a simultaneous kernel condition

The shift tests on the chart form the dual of the space of polynomials
of degree below k. We can adjust the representative by arbitrary
multiples of a. A test vanishes on every adjustment exactly when the
corresponding product is divisible by the chart modulus.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Module
noncomputable section

variable {F : Type*} [Field F] {f y a z : F[X]} {D k : ℕ}

/-- A linear system on a coset of the ideal (a), tested by the double dual. -/
private theorem mark_solvable (T : F[X] →ₗ[F] Dual F (degreeLT F k)) (a z : F[X]) :
    (∃ w, a ∣ z - w ∧ T w = 0) ↔
      ∀ t : degreeLT F k, (∀ q, T (a * q) t = 0) → T z t = 0 := by
  constructor
  · rintro ⟨w, ⟨q, hq⟩, hw⟩ t ht
    have h := ht q
    rw [← hq, map_sub, hw, sub_zero] at h
    exact h
  · intro h
    let M := T.comp (LinearMap.mulLeft F a)
    have hz : T z ∈ LinearMap.range M := by
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
      intro φ hφ
      rw [← apply_evalEquiv_symm_apply F (degreeLT F k)]
      apply h
      intro q
      rw [apply_evalEquiv_symm_apply]
      exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (LinearMap.mem_range.mpr ⟨q, rfl⟩)
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hz
    change T (a * q) = T z at hq
    exact ⟨z - a * q, ⟨q, sub_sub_cancel z _⟩, by rw [map_sub, hq, sub_self]⟩

def chartTop (f : F[X]) (D : ℕ) : F[X] →ₗ[F] F :=
  (lcoeff F (D - 1)).comp (modByMonicHom (f * C f.leadingCoeff⁻¹))

theorem chartTop_apply (f z : F[X]) (D : ℕ) :
    chartTop f D z = (z % f).coeff (D - 1) := rfl

private def markTests (f y : F[X]) (D k : ℕ) : F[X] →ₗ[F] Dual F (degreeLT F k) :=
  (roughPair (chartTop f D) k).comp (LinearMap.mulRight F y)

private theorem markTests_apply (f y z : F[X]) (D : ℕ) (t : degreeLT F k) :
    markTests f y D k z t = chartTop f D (z * y * t.val) := by
  change chartTop f D (t.val * (z * y)) = _
  rw [mul_comm]

private theorem markTests_zero (hf : f.natDegree = D) (hD : 0 < D) (hy : y.natDegree ≤ D) :
    markTests f y D k z = 0 ↔ InKernel D k y (chartPoint f D k z) := by
  rw [chartPoint_inKernel_iff hf hD hy, ← chart_shift_iff hf hD]
  constructor
  · intro h i
    have hi : X ^ i.val ∈ degreeLT F k := by
      rw [mem_degreeLT, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr i.isLt
    exact (markTests_apply f y z D ⟨_, hi⟩).symm.trans (LinearMap.congr_fun h ⟨_, hi⟩)
  · intro h
    apply LinearMap.ext
    intro t
    rw [markTests_apply, LinearMap.zero_apply]
    by_cases ht : t.val = 0
    · simp [ht]
    have hd := (natDegree_lt_iff_degree_lt ht).mpr (mem_degreeLT.mp t.property)
    conv_lhs => rw [t.val.as_sum_range_C_mul_X_pow' hd]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_left_comm, ← smul_eq_C_mul, map_smul]
    have hz : chartTop f D (z * y * X ^ i) = 0 := h ⟨i, Finset.mem_range.mp hi⟩
    rw [hz, smul_zero]

private theorem markTests_invisible (hf : f.natDegree = D) (hD : 0 < D)
    (t : degreeLT F k) :
    (∀ q, markTests f y D k (a * q) t = 0) ↔ f ∣ a * y * t.val := by
  have he (q : F[X]) : markTests f y D k (a * q) t =
      ((a * y * t.val * q) % f).coeff (D - 1) := by
    rw [markTests_apply, chartTop_apply, show a * q * y * t.val = a * y * t.val * q by ring]
  constructor
  · intro h
    have hu : (a * y * t.val) % f ∈ degreeLT F (D - D) :=
      (chart_shift_iff hf hD _ _).mp fun i => (he (X ^ i.val)).symm.trans (h _)
    apply EuclideanDomain.mod_eq_zero.mp
    by_contra hn
    have hlt := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp hu)
    omega
  · intro h q
    rw [he, EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_left h _), coeff_zero]

theorem mark_chart_solvable (hf : f.natDegree = D) (hD : 0 < D) (hy : y.natDegree ≤ D) :
    (∃ w, a ∣ z - w ∧ InKernel D k y (chartPoint f D k w)) ↔
      ∀ t : degreeLT F k, f ∣ a * y * t.val → chartTop f D (z * y * t.val) = 0 := by
  simp_rw [← markTests_zero hf hD hy]
  rw [mark_solvable]
  refine forall_congr' fun t => ?_
  rw [markTests_invisible hf hD, markTests_apply]

end
end FunctionFieldLRC.Quadratic.LinearRange
