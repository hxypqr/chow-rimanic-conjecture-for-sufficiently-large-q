import FunctionFieldLRC.Basic

/-!
# The finite-dimensional intersection calculation in compression

The quotient-field construction chooses a multiplier in the common kernel of
`d` maps, each landing in a quotient of dimension `h`.  This file proves the
linear-algebra statement which guarantees a nonzero common-kernel vector.
-/

namespace FunctionFieldLRC
namespace Compression

noncomputable section

/-- If `d` linear maps from an `M`-dimensional space each land in an
`h`-dimensional space and `d*h < M`, their kernels have a common nonzero
vector.  This is the formal version of
`dim (⋂ b_i⁻¹ V_L) ≥ M-dh ≥ 1`. -/
theorem exists_nonzero_in_all_kernels
    {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    {d h : ℕ} (maps : Fin d → V →ₗ[K] Q)
    (hQ : Module.finrank K Q ≤ h)
    (hbudget : d * h < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, maps i v = 0 := by
  let combined : V →ₗ[K] (Fin d → Q) := LinearMap.pi maps
  have hcodomain : Module.finrank K (Fin d → Q) ≤ d * h := by
    rw [Module.finrank_pi_fintype]
    calc
      ∑ _i : Fin d, Module.finrank K Q ≤ ∑ _i : Fin d, h :=
        Finset.sum_le_sum fun _ _ ↦ hQ
      _ = d * h := by simp
  have hdim :
      Module.finrank K (Fin d → Q) < Module.finrank K V :=
    hcodomain.trans_lt hbudget
  have hker : LinearMap.ker combined ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨v, hv0, ?_⟩
  intro i
  have hcombined : combined v = 0 := LinearMap.mem_ker.mp hv
  exact congrFun hcombined i

/-- Quantitative form: the common kernel has finrank at least `M-dh`. -/
theorem commonKernel_finrank_lower
    {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
    {d h : ℕ} (maps : Fin d → V →ₗ[K] Q)
    (hQ : Module.finrank K Q ≤ h) :
    Module.finrank K V - d * h ≤
      Module.finrank K (LinearMap.ker (LinearMap.pi maps)) := by
  let combined : V →ₗ[K] (Fin d → Q) := LinearMap.pi maps
  have hrange :
      Module.finrank K (LinearMap.range combined) ≤ d * h := by
    calc
      Module.finrank K (LinearMap.range combined) ≤
          Module.finrank K (Fin d → Q) := Submodule.finrank_le _
      _ = ∑ _i : Fin d, Module.finrank K Q :=
        Module.finrank_pi_fintype (R := K)
      _ ≤ ∑ _i : Fin d, h := Finset.sum_le_sum fun _ _ ↦ hQ
      _ = d * h := by simp
  have hrankNullity := combined.finrank_range_add_finrank_ker
  change Module.finrank K V - d * h ≤
    Module.finrank K (LinearMap.ker combined)
  omega

end

end Compression
end FunctionFieldLRC
