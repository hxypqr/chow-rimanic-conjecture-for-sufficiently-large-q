import FunctionFieldLRC.Rank.CoveringMultiplicity

/-!
# The projection bound for a covering family

If a linear projection to a (k+1)-dimensional space preserves the k
independent shifts of every speed, the family has at least Q_k members.
This is just a count of nonzero functionals in the target dual. It does
not require the projection to be onto or the speeds to be monic.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Module

variable {F V : Type*} [Field F] [Fintype F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k : ℕ}

/-- In dimension k+1, the annihilators of a family of k-dimensional
subspaces cannot cover the dual unless the family has at least Q_k members. -/
theorem projectiveThreshold_le_of_dual_cover {ι : Type*} (s : Finset ι)
    (W : ι → Submodule F V) (hdim : finrank F V = k + 1)
    (hrank : ∀ i ∈ s, finrank F (W i) = k)
    (hcover : ∀ φ : Dual F V, ∃ i ∈ s, φ ∈ (W i).dualAnnihilator) :
    projectiveThreshold (Fintype.card F) k ≤ s.card := by
  classical
  letI : Finite (Dual F V) := Module.finite_of_finite F
  letI : Fintype (Dual F V) := Fintype.ofFinite _
  let U : Finset (Dual F V) := Finset.univ.erase 0
  let A (i : ι) : Finset (Dual F V) :=
    (Finset.univ.filter fun φ : Dual F V ↦ φ ∈ (W i).dualAnnihilator).erase 0
  have hU : U.card = Fintype.card F ^ (k + 1) - 1 := by
    unfold U
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Module.card_eq_pow_finrank (K := F), Subspace.dual_finrank_eq, hdim]
  have hA (i : ι) (hi : i ∈ s) : (A i).card = Fintype.card F - 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (W i)
    rw [hrank i hi, hdim] at h
    have hdim' : finrank F (W i).dualAnnihilator = 1 := Nat.add_left_cancel h
    have h0 : (0 : Dual F V) ∈
        (Finset.univ.filter fun φ : Dual F V ↦ φ ∈ (W i).dualAnnihilator) := by simp
    unfold A
    rw [Finset.card_erase_of_mem h0, ← Fintype.card_subtype,
      Module.card_eq_pow_finrank (K := F), hdim', pow_one]
  have hsub : U ⊆ s.biUnion A := by
    intro φ hφ
    obtain ⟨i, hi, hφi⟩ := hcover φ
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hφ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφi⟩⟩⟩
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  apply (Nat.mul_le_mul_right_iff (Nat.sub_pos_of_lt hq)).mp
  calc
    projectiveThreshold (Fintype.card F) k * (Fintype.card F - 1)
        = U.card := by rw [hU, projectiveThreshold, geom_sum_mul_of_one_le hq.le]
    _ ≤ (s.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ s, (A i).card := Finset.card_biUnion_le
    _ = ∑ _i ∈ s, (Fintype.card F - 1) := Finset.sum_congr rfl hA
    _ = s.card * (Fintype.card F - 1) := by simp

/-- A common projection preserving the rank of all shift blocks suffices. -/
theorem projectiveThreshold_le_of_projection {D : ℕ} {S : Finset F[X]}
    (hS : IsCoveringFamily D k S) (π : CoeffSpace F (D + k) →ₗ[F] V)
    (hdim : finrank F V = k + 1)
    (hind : ∀ f ∈ S, LinearIndependent F
      (fun j : Fin k ↦ π (coeffVector (D + k) (X ^ (j : ℕ) * f)))) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  let v (f : F[X]) (j : Fin k) := π (coeffVector (D + k) (X ^ (j : ℕ) * f))
  let W (f : F[X]) := Submodule.span F (Set.range (v f))
  apply projectiveThreshold_le_of_dual_cover S W hdim
  · intro f hf
    have hi : LinearIndependent F (v f) := hind f hf
    unfold W
    rw [finrank_span_eq_card hi, Fintype.card_fin]
  · intro φ
    obtain ⟨x, hx⟩ := (Rank.coefficientPairingDualLinear_bijective (D + k)).surjective
      (φ.comp π)
    obtain ⟨f, hf, hfx⟩ := hS.2 x
    refine ⟨f, hf, (Submodule.mem_dualAnnihilator φ).mpr ?_⟩
    have hle : W f ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change (φ.comp π) (coeffVector (D + k) (X ^ (j : ℕ) * f)) = 0
      rw [← hx]
      exact hfx j
    exact fun w hw ↦ LinearMap.mem_ker.mp (hle hw)

/-- Evaluate in a degree k+1 extension. Every speed must be nonzero
at t, and evaluation must detect all nonzero polynomials of degree < k.
The original degrees of the speeds can be arbitrarily large. -/
theorem projectiveThreshold_le_of_eval
    {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
    {D : ℕ} {S : Finset F[X]} (hS : IsCoveringFamily D k S)
    (t : K) (hdim : finrank F K = k + 1)
    (hSnonzero : ∀ f ∈ S, aeval t f ≠ 0)
    (hlow : ∀ g : F[X], g ∈ Polynomial.degreeLT F k → g ≠ 0 → aeval t g ≠ 0) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  let π : CoeffSpace F (D + k) →ₗ[F] K :=
    (aeval (R := F) t).toLinearMap.comp
      ((degreeLT F (D + k)).subtype.comp (degreeLTEquiv F (D + k)).symm.toLinearMap)
  have hπ (p : F[X]) (hp : p ∈ degreeLT F (D + k)) :
      π (coeffVector (D + k) p) = aeval t p := by
    change aeval t (((degreeLTEquiv F (D + k)).symm
      (degreeLTEquiv F (D + k) ⟨p, hp⟩) : degreeLT F (D + k)) : F[X]) = _
    rw [LinearEquiv.symm_apply_apply]
  apply projectiveThreshold_le_of_projection hS π hdim
  intro f hf
  obtain ⟨hf0, hdeg⟩ := hS.1 f hf
  have heval (j : Fin k) :
      π (coeffVector (D + k) (X ^ (j : ℕ) * f)) = aeval t (X ^ (j : ℕ) * f) := by
    apply hπ
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hf0),
      natDegree_X_pow_mul _ hf0]
    exact WithBot.coe_lt_coe.mpr (Nat.add_lt_add_of_le_of_lt hdeg j.isLt)
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have hprod : aeval t (Rank.coefficientPolynomialLinear k a * f) = 0 := by
    rw [Rank.coefficientPolynomialLinear_apply, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) ha
    intro i _
    rw [heval, mul_assoc, ← smul_eq_C_mul, map_smul]
  rw [map_mul] at hprod
  have hpoly : Rank.coefficientPolynomialLinear k a = 0 := by
    by_contra hne
    exact mul_ne_zero
      (hlow _ (Rank.coefficientPolynomialLinear_mem_degreeLT k a) hne)
      (hSnonzero f hf) hprod
  have ha0 : a = 0 := Rank.coefficientPolynomialLinear_injective k
    (hpoly.trans (map_zero _).symm)
  exact congrFun ha0 j

end FunctionFieldLRC.Quadratic

