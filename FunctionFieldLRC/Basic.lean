import Mathlib

/-!
# Basic objects for the function-field Lonely Runner problem

The paper works with the coefficient-space covering model.  This file records
that model directly, so later results do not hide the mathematics behind an
uninterpreted proposition.
-/

namespace FunctionFieldLRC

open scoped BigOperators
open Polynomial

noncomputable section

/-- The coefficient space `V_M = 𝔽[T]_{<M}`, represented by its `M`
coefficients. -/
abbrev CoeffSpace (𝔽 : Type*) (M : ℕ) := Fin M → 𝔽

/-- The coefficient vector of a polynomial, truncated to `V_M`. -/
def coeffVector {𝔽 : Type*} [Semiring 𝔽] (M : ℕ) (f : 𝔽[X]) : CoeffSpace 𝔽 M :=
  fun i ↦ f.coeff i

/-- The nondegenerate coefficient pairing used in the paper. -/
def coeffPairing {𝔽 : Type*} [Semiring 𝔽] {M : ℕ}
    (x y : CoeffSpace 𝔽 M) : 𝔽 :=
  ∑ i, x i * y i

/-- Membership in the partial-circulant kernel `K_f`: the vector is
orthogonal to `f, T f, ..., T^(k-1) f`. -/
def InKernel {𝔽 : Type*} [Field 𝔽] (D k : ℕ) (f : 𝔽[X])
    (x : CoeffSpace 𝔽 (D + k)) : Prop :=
  ∀ j : Fin k,
    coeffPairing x (coeffVector (D + k) (X ^ (j : ℕ) * f)) = 0

/-- A finite polynomial family is valid in the degree window `≤ D`. -/
def FamilyInDegree {𝔽 : Type*} [Field 𝔽] (D : ℕ)
    (F : Finset 𝔽[X]) : Prop :=
  ∀ f ∈ F, f ≠ 0 ∧ f.natDegree ≤ D

/-- The kernels belonging to `F` cover the full coefficient space.  By the
paper's covering lemma this is equivalent to `δ(F) < q⁻ᵏ`. -/
def IsCoveringFamily {𝔽 : Type*} [Field 𝔽] (D k : ℕ)
    (F : Finset 𝔽[X]) : Prop :=
  FamilyInDegree D F ∧
    ∀ x : CoeffSpace 𝔽 (D + k), ∃ f ∈ F, InKernel D k f x

/-- The block `A_k = 𝔽[T]_{<k}`. -/
abbrev DegreeBlock (𝔽 : Type*) [Semiring 𝔽] (k : ℕ) :=
  Polynomial.degreeLT 𝔽 k

/-- The linear rank `d(F) = dim span(F)`. -/
def familyRank {𝔽 : Type*} [Field 𝔽] (F : Finset 𝔽[X]) : ℕ :=
  Module.finrank 𝔽 (Submodule.span 𝔽 (F : Set 𝔽[X]))

/-- The projective threshold `Q_k(q) = 1 + q + ... + q^k`. -/
def projectiveThreshold (q k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), q ^ i

/-- The integer excess over the union-bound threshold. -/
def excess (q k : ℕ) {𝔽 : Type*} [Field 𝔽]
    (F : Finset 𝔽[X]) : ℕ :=
  F.card - q ^ k

/-- The logarithmic factor in Theorem 1.3. -/
def phaseLog (q k N S : ℕ) : ℝ :=
  Real.log (Real.exp 1 * (N : ℝ) * (q : ℝ) ^ k / (S : ℝ))

/-- Paper-faithful epsilon/eventual form of a lower limit along prime powers. -/
def LiminfAlongPrimePowersAtLeast (a : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → IsPrimePow q → c - ε ≤ a q

/-- Coefficient triples `(A,B,C) ∈ A_k^3`. -/
abbrev RelationCoeffs (𝔽 : Type*) [Semiring 𝔽] (k : ℕ) :=
  Fin 3 → DegreeBlock 𝔽 k

/-- The map `(A,B,C) ↦ A m + B f + C g`. -/
def relationMap {𝔽 : Type*} [Field 𝔽] (k : ℕ)
    (speed : Fin 3 → 𝔽[X]) : RelationCoeffs 𝔽 k →ₗ[𝔽] 𝔽[X] where
  toFun c := ∑ i, (c i : 𝔽[X]) * speed i
  map_add' c d := by
    simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact smul_mul_assoc r (c i : 𝔽[X]) (speed i)

/-- The relation space `R_k(m,f,g)`. -/
def relationSpace {𝔽 : Type*} [Field 𝔽] (k : ℕ)
    (speed : Fin 3 → 𝔽[X]) : Submodule 𝔽 (RelationCoeffs 𝔽 k) :=
  LinearMap.ker (relationMap k speed)

/-- Alternative (i) in Theorem 1.6: a nonzero relation whose three
coefficients have degree at most `k-2`. -/
def HasLowDegreeRelation {𝔽 : Type*} [Field 𝔽] (k : ℕ)
    (speed : Fin 3 → 𝔽[X]) : Prop :=
  ∃ c : RelationCoeffs 𝔽 k,
    c ≠ 0 ∧ relationMap k speed c = 0 ∧
      ∀ i, (c i : 𝔽[X]) ∈ Polynomial.degreeLT 𝔽 (k - 1)

/-- Alternative (ii) in Theorem 1.6: a common nonzero polynomial factor,
with all three quotients of degree at most `2k-2`. -/
def HasBoundedCommonFactor {𝔽 : Type*} [Field 𝔽] (k : ℕ)
    (speed : Fin 3 → 𝔽[X]) : Prop :=
  ∃ P : 𝔽[X], P ≠ 0 ∧
    ∃ speed₀ : Fin 3 → 𝔽[X],
      (∀ i, speed i = P * speed₀ i) ∧
      ∀ i, speed₀ i ∈ Polynomial.degreeLT 𝔽 (2 * k - 1)

/-- Exact logical shape of Theorem 1.6. -/
def Theorem16Statement : Prop :=
  ∀ (𝔽 : Type) [Field 𝔽] (k : ℕ) (speed : Fin 3 → 𝔽[X]),
    2 ≤ k →
    2 ≤ Module.finrank 𝔽 (relationSpace k speed) →
    HasLowDegreeRelation k speed ∨ HasBoundedCommonFactor k speed

end

end FunctionFieldLRC
