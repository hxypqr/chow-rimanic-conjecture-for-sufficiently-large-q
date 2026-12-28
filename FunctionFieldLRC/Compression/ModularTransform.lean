import FunctionFieldLRC.Compression.KernelPullback
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The modular remainder transform used in compression

This file turns multiplication followed by reduction modulo a monic
polynomial into an explicit linear map on truncated coefficient vectors.  Its
transpose is the pullback map needed for cover preservation.
-/

namespace FunctionFieldLRC
namespace Compression

open Polynomial

noncomputable section

/-- Taking the first `n` coefficients is linear. -/
def coeffVectorLinear
    {F : Type*} [Field F] (n : ℕ) : F[X] →ₗ[F] CoeffSpace F n where
  toFun := coeffVector n
  map_add' p q := by
    funext i
    simp [coeffVector]
  map_smul' c p := by
    funext i
    simp [coeffVector]

/-- Reconstruct the unique polynomial of degree `< n` from its coefficient
vector. -/
def polynomialOfCoeffLinear
    {F : Type*} [Field F] (n : ℕ) : CoeffSpace F n →ₗ[F] F[X] :=
  (Polynomial.degreeLT F n).subtype.comp
    (Polynomial.degreeLTEquiv F n).symm.toLinearMap

theorem polynomialOfCoeffLinear_mem_degreeLT
    {F : Type*} [Field F] (n : ℕ) (x : CoeffSpace F n) :
    polynomialOfCoeffLinear n x ∈ Polynomial.degreeLT F n :=
  ((Polynomial.degreeLTEquiv F n).symm x).property

@[simp] theorem coeffVectorLinear_polynomialOfCoeffLinear
    {F : Type*} [Field F] (n : ℕ) (x : CoeffSpace F n) :
    coeffVectorLinear n (polynomialOfCoeffLinear n x) = x := by
  change Polynomial.degreeLTEquiv F n
      ((Polynomial.degreeLTEquiv F n).symm x) = x
  exact (Polynomial.degreeLTEquiv F n).apply_symm_apply x

theorem polynomialOfCoeffLinear_coeffVectorLinear
    {F : Type*} [Field F] {n : ℕ} {p : F[X]}
    (hp : p ∈ Polynomial.degreeLT F n) :
    polynomialOfCoeffLinear n (coeffVectorLinear n p) = p := by
  change (((Polynomial.degreeLTEquiv F n).symm
      ((Polynomial.degreeLTEquiv F n) ⟨p, hp⟩) :
        Polynomial.degreeLT F n) : F[X]) = p
  exact congrArg Subtype.val ((Polynomial.degreeLTEquiv F n).symm_apply_apply ⟨p, hp⟩)

/-- Multiplication by a fixed polynomial is linear over the coefficient
field. -/
def multiplyPolynomialLinear
    {F : Type*} [Field F] (a : F[X]) : F[X] →ₗ[F] F[X] where
  toFun p := a * p
  map_add' p q := by rw [mul_add]
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul]
    ring

/-- On coefficient vectors: reconstruct, multiply by `a`, reduce modulo
`P`, and retain the first `newM` coefficients. -/
def modularCoefficientTransform
    {F : Type*} [Field F] (oldM newM : ℕ) (P a : F[X]) :
    CoeffSpace F oldM →ₗ[F] CoeffSpace F newM :=
  (coeffVectorLinear newM).comp
    ((Polynomial.modByMonicHom P).comp
      ((multiplyPolynomialLinear a).comp (polynomialOfCoeffLinear oldM)))

@[simp] theorem modularCoefficientTransform_apply
    {F : Type*} [Field F] (oldM newM : ℕ) (P a : F[X])
    (x : CoeffSpace F oldM) :
    modularCoefficientTransform oldM newM P a x =
      coeffVector newM ((a * polynomialOfCoeffLinear oldM x) %ₘ P) := rfl

theorem modularCoefficientTransform_coeffVector
    {F : Type*} [Field F] {oldM newM : ℕ} (P a p : F[X])
    (hp : p ∈ Polynomial.degreeLT F oldM) :
    modularCoefficientTransform oldM newM P a (coeffVector oldM p) =
      coeffVector newM ((a * p) %ₘ P) := by
  rw [modularCoefficientTransform_apply]
  change coeffVector newM
      ((a * polynomialOfCoeffLinear oldM (coeffVectorLinear oldM p)) %ₘ P) = _
  rw [polynomialOfCoeffLinear_coeffVectorLinear hp]

/-- The canonical pullback of a new coefficient vector through modular
multiplication. -/
def modularCoefficientPullback
    {F : Type*} [Field F] (oldM newM : ℕ) (P a : F[X])
    (x : CoeffSpace F newM) : CoeffSpace F oldM :=
  coeffTranspose (modularCoefficientTransform oldM newM P a) x

theorem pairing_modularCoefficientPullback
    {F : Type*} [Field F] (oldM newM : ℕ) (P a : F[X])
    (x : CoeffSpace F newM) (y : CoeffSpace F oldM) :
    coeffPairing (modularCoefficientPullback oldM newM P a x) y =
      coeffPairing x (modularCoefficientTransform oldM newM P a y) :=
  coeffPairing_coeffTranspose _ _ _

theorem pairing_modularCoefficientPullback_coeffVector
    {F : Type*} [Field F] {oldM newM : ℕ} (P a p : F[X])
    (hp : p ∈ Polynomial.degreeLT F oldM)
    (x : CoeffSpace F newM) :
    coeffPairing (modularCoefficientPullback oldM newM P a x)
        (coeffVector oldM p) =
      coeffPairing x (coeffVector newM ((a * p) %ₘ P)) := by
  rw [pairing_modularCoefficientPullback,
    modularCoefficientTransform_coeffVector P a p hp]

/-- Core cover-transfer calculation.  If `q ≡ C(c) * a * p (mod P)` and
`q` already has degree below the monic modulus, vanishing on the pulled-back
old block `p` forces vanishing on the new block `q`. -/
theorem pairing_transfer_of_modular_relation
    {F : Type*} [Field F] {oldM newM : ℕ}
    {P a p q : F[X]} {c : F}
    (hP : P.Monic)
    (hp : p ∈ Polynomial.degreeLT F oldM)
    (hqDegree : q.degree < P.degree)
    (hrelation : P ∣ q - C c * a * p)
    (x : CoeffSpace F newM)
    (hvanish :
      coeffPairing (modularCoefficientPullback oldM newM P a x)
        (coeffVector oldM p) = 0) :
    coeffPairing x (coeffVector newM q) = 0 := by
  have hrem :
      coeffPairing x (coeffVector newM ((a * p) %ₘ P)) = 0 := by
    rw [← pairing_modularCoefficientPullback_coeffVector P a p hp]
    exact hvanish
  have hmod := Polynomial.modByMonic_eq_of_dvd_sub hP hrelation
  have hqself : q %ₘ P = q :=
    (Polynomial.modByMonic_eq_self_iff hP).2 hqDegree
  have hpoly : q = c • ((a * p) %ₘ P) := by
    calc
      q = q %ₘ P := hqself.symm
      _ = (C c * a * p) %ₘ P := hmod
      _ = (c • (a * p)) %ₘ P := by
        rw [smul_eq_C_mul]
        ring
      _ = c • ((a * p) %ₘ P) := Polynomial.smul_modByMonic c (a * p)
  rw [hpoly]
  unfold coeffPairing coeffVector at hrem ⊢
  simp only [coeff_smul, smul_eq_mul]
  calc
    ∑ i, x i * (c * ((a * p) %ₘ P).coeff i) =
        c * ∑ i, x i * ((a * p) %ₘ P).coeff i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [hrem, mul_zero]

end

end Compression
end FunctionFieldLRC
