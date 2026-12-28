import FunctionFieldLRC.Compression.ModularConstruction
import FunctionFieldLRC.Compression.Iteration
import FunctionFieldLRC.Compression.Normalize
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Unconditional degree compression over finite fields

A primitive generator of the extension of degree M has a monic irreducible
minimal polynomial of degree M. This supplies the modulus in each compression
step. Normalization may identify proportional speeds. The iteration that
follows preserves the rank and the cardinality of the normalized family.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Compression

/-- The modulus required by the compression argument exists in every positive degree. -/
theorem irreducibleModulus (F : Type*) [Field F] [Fintype F] :
    IrreducibleModulusExistenceStatement F := by
  intro m hm
  letI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨α, hα⟩ :=
    Field.exists_primitive_element_of_finite_top F (FiniteField.Extension F (ringChar F) m)
  have hint := IsIntegral.of_finite F α
  refine ⟨minpoly F α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  exact ((Field.primitive_element_iff_minpoly_natDegree_eq F α).mp hα).trans
    (FiniteField.finrank_extension F (ringChar F) m)

variable {F : Type*} [Field F] [Finite F] {D k : ℕ} {S : Finset F[X]}

/-- Normalize, then perform the degree-lowering iteration until the terminal bound. -/
theorem compress_monic (hk : 2 ≤ k) (h : IsCoveringFamily D k S) :
    ∃ (D' : ℕ) (S' : Finset F[X]),
      D' < (k - 1) * familyRank S ∧ IsMonicFamily S' ∧
      S'.card = (normalizeFamily S).card ∧ familyRank S' = familyRank S ∧
      IsCoveringFamily D' k S' := by
  letI := Fintype.ofFinite F
  have hstep : OneStepCompressionStatement F k :=
    oneStepCompression_of_modular
      (modularOneStepCompression_of_irreducibleModulus (irreducibleModulus F))
  have hnorm := normalizeFamily_cover h
  have hc := compress_until_terminal hk hstep (normalizeFamily S)
    (normalizeFamily_isMonic h) hnorm (familyRank_pos_of_cover hnorm)
  rwa [familyRank_normalizeFamily_of_cover h] at hc

/-- Compression for an arbitrary covering family, allowing proportional speeds. -/
theorem compress_cover (hk : 2 ≤ k) (h : IsCoveringFamily D k S) :
    ∃ (D' : ℕ) (S' : Finset F[X]),
      D' < (k - 1) * familyRank S ∧ IsCoveringFamily D' k S' ∧ S'.card ≤ S.card := by
  obtain ⟨D', S', hD', _, hcard, _, hcover⟩ := compress_monic hk h
  exact ⟨D', S', hD', hcover, hcard.le.trans (normalizeFamily_card_le S)⟩

end FunctionFieldLRC.Quadratic
