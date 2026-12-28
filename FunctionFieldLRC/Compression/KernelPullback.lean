import FunctionFieldLRC.Compression.Step

/-!
# Transposing a coefficient-space compression

The cover-transfer part of Proposition 5.2 needs no choice of a dual basis:
the standard coefficient pairing identifies a finite coefficient space with
its dual.  This file constructs the transpose explicitly and proves the
pairing identity used to pull a putative uncovered vector back through the
modular remainder map.
-/

namespace FunctionFieldLRC
namespace Compression

open scoped BigOperators

noncomputable section

/-- Every coefficient vector is the sum of its standard-coordinate vectors. -/
theorem coeffSpace_eq_sum_single
    {F : Type*} [Field F] {n : ℕ} (y : CoeffSpace F n) :
    y = ∑ i : Fin n, y i • Pi.single i (1 : F) := by
  classical
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [hij]
  · simp

/-- The transpose of a linear map between coefficient spaces, written using
the coefficient pairing rather than an abstract dual-space equivalence. -/
def coeffTranspose
    {F : Type*} [Field F] {m n : ℕ}
    (T : CoeffSpace F n →ₗ[F] CoeffSpace F m)
    (x : CoeffSpace F m) : CoeffSpace F n :=
  fun i ↦ coeffPairing x (T (Pi.single i 1))

/-- Defining transpose identity for the nondegenerate coefficient pairing. -/
theorem coeffPairing_coeffTranspose
    {F : Type*} [Field F] {m n : ℕ}
    (T : CoeffSpace F n →ₗ[F] CoeffSpace F m)
    (x : CoeffSpace F m) (y : CoeffSpace F n) :
    coeffPairing (coeffTranspose T x) y = coeffPairing x (T y) := by
  classical
  unfold coeffPairing coeffTranspose
  have hy := coeffSpace_eq_sum_single y
  conv_rhs => rw [hy, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [coeffPairing]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- If a transformed polynomial block is paired to zero with `x`, then the
original block is paired to zero with the transposed vector. -/
theorem coeffPairing_coeffTranspose_eq_zero
    {F : Type*} [Field F] {m n : ℕ}
    (T : CoeffSpace F n →ₗ[F] CoeffSpace F m)
    (x : CoeffSpace F m) (y : CoeffSpace F n)
    (h : coeffPairing x (T y) = 0) :
    coeffPairing (coeffTranspose T x) y = 0 := by
  rw [coeffPairing_coeffTranspose]
  exact h

end

end Compression
end FunctionFieldLRC
