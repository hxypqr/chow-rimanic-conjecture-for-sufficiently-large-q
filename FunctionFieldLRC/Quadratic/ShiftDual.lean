import FunctionFieldLRC.Basic

/-!
# Dual constraints for common shifted remainders

For a space W of polynomials, asking for a fixed coefficient of the
remainder of a·u modulo P to vanish for every u in W imposes at most
dim W independent conditions on the multiplier a.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Module

variable {F : Type*} [Field F]

/-- The multiplier maps to the linear functional on W reading the
coefficient of degree M-1 in the remainder of the product. -/
noncomputable def shiftDualMap (P : F[X]) (M : ℕ) (W : Submodule F F[X]) :
    DegreeBlock F M →ₗ[F] Dual F W :=
  let c : F[X] →ₗ[F] F := (lcoeff F (M - 1)).comp (modByMonicHom P)
  (((LinearMap.mul F F[X]).compr₂ c).compl₂ W.subtype).comp (degreeLT F M).subtype

@[simp] theorem shiftDualMap_apply (P : F[X]) (M : ℕ) (W : Submodule F F[X])
    (a : DegreeBlock F M) (u : W) :
    shiftDualMap P M W a u = ((a.val * u.val) %ₘ P).coeff (M - 1) := rfl

/-- A single nonzero multiplier kills the top coefficient for all of W.
Neither irreducibility of P nor a bound on the degrees in W is needed. -/
theorem exists_shift_multiplier (P : F[X]) (M : ℕ) (W : Submodule F F[X])
    [FiniteDimensional F W] (hW : finrank F W < M) :
    ∃ a : DegreeBlock F M, a ≠ 0 ∧
      ∀ u ∈ W, ((a.val * u) %ₘ P).coeff (M - 1) = 0 := by
  have hdim : finrank F (Dual F W) < finrank F (DegreeBlock F M) := by
    rw [Subspace.dual_finrank_eq, DegreeBlock, (degreeLTEquiv F M).finrank_eq,
      finrank_pi_fintype]
    simpa using hW
  have hker : LinearMap.ker (shiftDualMap P M W) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨a, ha0, fun u hu ↦ LinearMap.congr_fun (LinearMap.mem_ker.mp ha) ⟨u, hu⟩⟩

end FunctionFieldLRC.Quadratic

