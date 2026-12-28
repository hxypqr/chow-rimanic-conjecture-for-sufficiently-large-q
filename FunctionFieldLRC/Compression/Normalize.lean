import FunctionFieldLRC.Compression.Step
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Normalizing speed families

The last paragraph of the proof of Theorem 1.4 first replaces every nonzero
speed by its monic associate and deletes repetitions.  This file checks that
operation in the partial-circulant covering model.
-/

namespace FunctionFieldLRC
namespace Compression

open Polynomial
open scoped BigOperators Classical

noncomputable section

/-- Multiplying a speed by a nonzero scalar does not change its
partial-circulant kernel. -/
theorem inKernel_C_mul_iff
    {F : Type*} [Field F] {D k : ℕ} {c : F} (hc : c ≠ 0)
    (f : F[X]) (x : CoeffSpace F (D + k)) :
    InKernel D k (C c * f) x ↔ InKernel D k f x := by
  constructor <;> intro h j
  · have hj := h j
    have hscale :
        coeffPairing x
            (coeffVector (D + k) (X ^ (j : ℕ) * (C c * f))) =
          c * coeffPairing x
            (coeffVector (D + k) (X ^ (j : ℕ) * f)) := by
      unfold coeffPairing coeffVector
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show X ^ (j : ℕ) * (C c * f) =
          C c * (X ^ (j : ℕ) * f) by ring]
      simp
      ring
    rw [hscale] at hj
    exact (mul_eq_zero.mp hj).resolve_left hc
  · have hj := h j
    have hscale :
        coeffPairing x
            (coeffVector (D + k) (X ^ (j : ℕ) * (C c * f))) =
          c * coeffPairing x
            (coeffVector (D + k) (X ^ (j : ℕ) * f)) := by
      unfold coeffPairing coeffVector
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show X ^ (j : ℕ) * (C c * f) =
          C c * (X ^ (j : ℕ) * f) by ring]
      simp
      ring
    rw [hscale, hj, mul_zero]

/-- The canonical monic associate of a nonzero polynomial over a field. -/
def monicAssociate {F : Type*} [Field F] (f : F[X]) : F[X] :=
  f * C f.leadingCoeff⁻¹

theorem monicAssociate_monic
    {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (monicAssociate f).Monic := by
  exact monic_mul_leadingCoeff_inv hf

theorem monicAssociate_ne_zero
    {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    monicAssociate f ≠ 0 := by
  unfold monicAssociate
  exact mul_ne_zero hf (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf)))

theorem natDegree_monicAssociate
    {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (monicAssociate f).natDegree = f.natDegree := by
  unfold monicAssociate
  exact natDegree_eq_of_degree_eq (degree_mul_leadingCoeff_inv f hf)

/-- A polynomial and its monic associate have identical kernels. -/
theorem inKernel_monicAssociate_iff
    {F : Type*} [Field F] {D k : ℕ} {f : F[X]} (hf : f ≠ 0)
    (x : CoeffSpace F (D + k)) :
    InKernel D k (monicAssociate f) x ↔ InKernel D k f x := by
  unfold monicAssociate
  rw [mul_comm]
  exact inKernel_C_mul_iff
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hf)) f x

/-- Normalize every member and let `Finset.image` delete scalar
duplicates. -/
def normalizeFamily {F : Type*} [Field F]
    (family : Finset F[X]) : Finset F[X] :=
  family.image monicAssociate

theorem normalizeFamily_card_le
    {F : Type*} [Field F] (family : Finset F[X]) :
    (normalizeFamily family).card ≤ family.card := by
  exact Finset.card_image_le

theorem normalizeFamily_isMonic
    {F : Type*} [Field F] {D k : ℕ} {family : Finset F[X]}
    (hcover : IsCoveringFamily D k family) :
    IsMonicFamily (normalizeFamily family) := by
  intro g hg
  rcases Finset.mem_image.mp (by simpa [normalizeFamily] using hg) with ⟨f, hf, rfl⟩
  exact monicAssociate_monic (hcover.1 f hf).1

theorem normalizeFamily_degree
    {F : Type*} [Field F] {D : ℕ} {family : Finset F[X]}
    (hdegree : FamilyInDegree D family) :
    FamilyInDegree D (normalizeFamily family) := by
  intro g hg
  rcases Finset.mem_image.mp (by simpa [normalizeFamily] using hg) with ⟨f, hf, rfl⟩
  have hf0 := (hdegree f hf).1
  constructor
  · exact monicAssociate_ne_zero hf0
  · rw [natDegree_monicAssociate hf0]
    exact (hdegree f hf).2

/-- Monic normalization and deletion of repetitions preserve a cover. -/
theorem normalizeFamily_cover
    {F : Type*} [Field F] {D k : ℕ} {family : Finset F[X]}
    (hcover : IsCoveringFamily D k family) :
    IsCoveringFamily D k (normalizeFamily family) := by
  refine ⟨normalizeFamily_degree hcover.1, ?_⟩
  intro x
  obtain ⟨f, hf, hfx⟩ := hcover.2 x
  refine ⟨monicAssociate f, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
  · exact (inKernel_monicAssociate_iff (hcover.1 f hf).1 x).2 hfx

/-- Normalising and deleting scalar duplicates does not change the linear
span.  This is stronger than the cardinality inequality and records exactly
why the rank parameter in Theorem 1.3 is unaffected by the reduction to
distinct monic speeds. -/
theorem span_normalizeFamily
    {F : Type*} [Field F] {family : Finset F[X]}
    (hnonzero : ∀ f ∈ family, f ≠ 0) :
    Submodule.span F (normalizeFamily family : Set F[X]) =
      Submodule.span F (family : Set F[X]) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    rcases Finset.mem_image.mp (by simpa [normalizeFamily] using hg) with
      ⟨f, hf, rfl⟩
    have hfspan : f ∈ Submodule.span F (family : Set F[X]) :=
      Submodule.subset_span hf
    change f * C f.leadingCoeff⁻¹ ∈ Submodule.span F (family : Set F[X])
    rw [mul_comm, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ hfspan
  · rw [Submodule.span_le]
    intro f hf
    have hf0 : f ≠ 0 := hnonzero f hf
    have hassociate : monicAssociate f ∈ normalizeFamily family :=
      Finset.mem_image.mpr ⟨f, hf, rfl⟩
    have hspan : monicAssociate f ∈
        Submodule.span F (normalizeFamily family : Set F[X]) :=
      Submodule.subset_span hassociate
    have hrecover : f.leadingCoeff • monicAssociate f = f := by
      rw [smul_eq_C_mul]
      unfold monicAssociate
      rw [show C f.leadingCoeff * (f * C f.leadingCoeff⁻¹) =
          f * (C f.leadingCoeff * C f.leadingCoeff⁻¹) by ring]
      rw [← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf0),
        C_1, mul_one]
    rw [← hrecover]
    exact Submodule.smul_mem _ _ hspan

/-- Consequently the linear rank is invariant under monic normalization. -/
theorem familyRank_normalizeFamily
    {F : Type*} [Field F] {family : Finset F[X]}
    (hnonzero : ∀ f ∈ family, f ≠ 0) :
    familyRank (normalizeFamily family) = familyRank family := by
  unfold familyRank
  rw [span_normalizeFamily hnonzero]

theorem familyRank_normalizeFamily_of_cover
    {F : Type*} [Field F] {D k : ℕ} {family : Finset F[X]}
    (hcover : IsCoveringFamily D k family) :
    familyRank (normalizeFamily family) = familyRank family :=
  familyRank_normalizeFamily fun f hf ↦ (hcover.1 f hf).1

end

end Compression
end FunctionFieldLRC
