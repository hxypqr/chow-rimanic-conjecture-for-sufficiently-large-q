import FunctionFieldLRC.Quadratic.RoughGcd

/-!
# Rank of short congruence conditions on the annihilating space

A short multiplier tests a polynomial against a fixed linear functional.
The resulting map takes values in the dual of a finite-dimensional space.
After excluding the prime divisors of one polynomial, the image of each
short congruence block is the full image: testing by a linear functional
on the dual reduces this to cancellation of the modulus. This also gives
the exact codimension of the congruence in the kernel.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank Module
noncomputable section

variable {F : Type*} [Field F] {ξ : F[X] →ₗ[F] F} {J k s r : ℕ} {u P : F[X]}

def roughPair (ξ : F[X] →ₗ[F] F) (r : ℕ) :
    F[X] →ₗ[F] Dual F (degreeLT F r) :=
  ((LinearMap.mul F F[X]).compr₂ ξ).flip.compl₂ (degreeLT F r).subtype

@[simp] theorem roughPair_apply (u : F[X]) (A : degreeLT F r) :
    roughPair ξ r u A = ξ (A.val * u) := rfl

def roughSpace (ξ : F[X] →ₗ[F] F) (s r : ℕ) : Submodule F F[X] :=
  degreeLT F (s + 1) ⊓ LinearMap.ker (roughPair ξ r)

@[simp] theorem mem_roughSpace :
    u ∈ roughSpace ξ s r ↔ u ∈ degreeLT F (s + 1) ∧ ∀ A ∈ degreeLT F r, ξ (A * u) = 0 := by
  rw [roughSpace, Submodule.mem_inf, LinearMap.mem_ker]
  refine and_congr_right fun _ => ⟨fun h A hA => ?_, fun h => ?_⟩
  · exact LinearMap.congr_fun h ⟨A, hA⟩
  · exact LinearMap.ext fun A => h _ A.property

theorem roughSpace_le : roughSpace ξ s r ≤ degreeLT F (s + 1) := inf_le_left

instance roughSpace_finite : FiniteDimensional F (roughSpace ξ s r) :=
  Submodule.finiteDimensional_of_le roughSpace_le

private theorem rough_block_le (hp : P ≠ 0) :
    polynomialBlock (s + 1 - P.natDegree) P ≤ degreeLT F (s + 1) := by
  intro u hu
  obtain ⟨v, hv, rfl⟩ := mem_polynomialBlock.mp hu
  by_cases hv0 : v = 0
  · simp [hv0]
  have hd := (natDegree_lt_iff_degree_lt hv0).mpr (mem_degreeLT.mp hv)
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hp hv0), natDegree_mul hp hv0]
  omega

/-- Equality of the images under all linear tests, expressed as a
membership statement for a single polynomial. -/
private theorem rough_pair_mem (h :
      ∀ A ∈ degreeLT F r, (∀ v ∈ degreeLT F (s + 1 - P.natDegree), ξ (A * (P * v)) = 0) →
        ∀ u ∈ degreeLT F (s + 1), ξ (A * u) = 0)
    (hu : u ∈ degreeLT F (s + 1)) :
    roughPair ξ r u ∈ (polynomialBlock (s + 1 - P.natDegree) P).map (roughPair ξ r) := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  let A := (evalEquiv F (degreeLT F r)).symm φ
  have he (v : F[X]) : ξ (A.val * v) = φ (roughPair ξ r v) :=
    apply_evalEquiv_symm_apply F (degreeLT F r) (roughPair ξ r v) φ
  rw [← he]
  refine h A.val A.property ?_ u hu
  intro v hv
  rw [he]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _
    (Submodule.mem_map.mpr ⟨P * v, mem_polynomialBlock.mpr ⟨v, hv, rfl⟩, rfl⟩)

private theorem rough_sup (hp : P ≠ 0) (h :
      ∀ A ∈ degreeLT F r, (∀ v ∈ degreeLT F (s + 1 - P.natDegree), ξ (A * (P * v)) = 0) →
        ∀ u ∈ degreeLT F (s + 1), ξ (A * u) = 0) :
    roughSpace ξ s r ⊔ polynomialBlock (s + 1 - P.natDegree) P = degreeLT F (s + 1) := by
  refine le_antisymm (sup_le roughSpace_le (rough_block_le hp)) ?_
  intro u hu
  obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp (rough_pair_mem h hu)
  refine Submodule.mem_sup.mpr ⟨u - v, ?_, v, hv, sub_add_cancel _ _⟩
  refine ⟨(degreeLT F _).sub_mem hu (rough_block_le hp hv), LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub, he, sub_self]

theorem rough_rank (ξ : F[X] →ₗ[F] F) (hJ : 2 ≤ J) (hJk : J ≤ k) (hr : r ≤ k)
    (hs : 2 * k ≤ s) :
    ∃ G : F[X], G ≠ 0 ∧ G.natDegree ≤ 2 * k ∧
      ∀ P : F[X], P ≠ 0 → IsCoprime G P → P.natDegree ≤ 2 * (J / 8) →
        roughSpace ξ s r ⊔ polynomialBlock (s + 1 - P.natDegree) P = degreeLT F (s + 1) ∧
        finrank F ↥(roughSpace ξ s r ⊓ polynomialBlock (s + 1 - P.natDegree) P) +
          P.natDegree = finrank F (roughSpace ξ s r) := by
  obtain ⟨G, hG, hdG, hc⟩ :=
    exists_rough_gcd (n := s + r - 1) (m := r + 2 * (J / 8)) ξ (by omega)
  refine ⟨G, hG, by omega, ?_⟩
  intro P hp hcop hdp
  have he : roughSpace ξ s r ⊔ polynomialBlock (s + 1 - P.natDegree) P =
      degreeLT F (s + 1) := by
    apply rough_sup hp
    intro A hA h
    by_cases ha : A = 0
    · simp [ha]
    have hdA := (natDegree_lt_iff_degree_lt ha).mpr (mem_degreeLT.mp hA)
    have h₁ : annihilates ξ (s + r - 1) (A * P) (r - 1 + P.natDegree) := by
      unfold annihilates
      rw [show s + r - 1 + 1 - (r - 1 + P.natDegree) = s + 1 - P.natDegree by omega]
      exact fun v hv => by rw [mul_assoc]; exact h v hv
    have h₂ := hc A P (r - 1) ha hp (by omega) (by omega) h₁ hcop
    unfold annihilates at h₂
    rwa [show s + r - 1 + 1 - (r - 1) = s + 1 by omega] at h₂
  refine ⟨he, ?_⟩
  letI := Submodule.finiteDimensional_of_le (rough_block_le (s := s) hp)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (roughSpace ξ s r)
    (polynomialBlock (s + 1 - P.natDegree) P)
  have hw : finrank F (degreeLT F (s + 1)) = s + 1 := by
    simpa using finrank_eq_card_basis (degreeLT.basis F (s + 1))
  rw [he, hw, finrank_polynomialBlock hp] at hdim
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
