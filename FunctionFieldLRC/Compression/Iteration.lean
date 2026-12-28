import FunctionFieldLRC.Compression.Step

/-!
# Iterating `T`-compatible compression

This file contains the well-founded part of Proposition 5.2 in the paper.
Every active step lowers the natural-number degree bound, so strong induction
produces a terminal cover.  No compactness or unspecified iteration principle
is used.
-/

namespace FunctionFieldLRC
namespace Compression

open Polynomial

noncomputable section

/-- Iterating the exact one-step interface terminates at a monic covering
family with maximum-degree bound strictly below `(k-1)d`.  Cardinality and
linear rank are preserved through every step. -/
theorem compress_until_terminal
    {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : 2 ≤ k)
    (hstep : OneStepCompressionStatement F k)
    {D : ℕ} (family : Finset F[X])
    (hmonic : IsMonicFamily family)
    (hcover : IsCoveringFamily D k family)
    (hrank : 0 < familyRank family) :
    ∃ (D' : ℕ) (compressed : Finset F[X]),
      D' < (k - 1) * familyRank family ∧
      IsMonicFamily compressed ∧
      compressed.card = family.card ∧
      familyRank compressed = familyRank family ∧
      IsCoveringFamily D' k compressed := by
  induction D using Nat.strong_induction_on generalizing family with
  | h D ih =>
      by_cases hterminal : D < (k - 1) * familyRank family
      · exact ⟨D, family, hterminal, hmonic, rfl, rfl, hcover⟩
      · have hdegree : (k - 1) * familyRank family ≤ D :=
          Nat.le_of_not_gt hterminal
        have hactive :
            k - 1 ≤ compressionHeight D (familyRank family) :=
          active_of_not_terminal hrank hdegree
        obtain ⟨family₁, hmonic₁, hcard₁, hrank₁, hcover₁⟩ :=
          hstep D family hmonic hcover hrank hactive
        have hdecrease :
            nextDegree D (familyRank family) < D :=
          nextDegree_lt hk hactive
        have hrankpos₁ : 0 < familyRank family₁ := by
          rw [hrank₁]
          exact hrank
        obtain ⟨D', compressed, hD', hmonic', hcard', hrank', hcover'⟩ :=
          ih (nextDegree D (familyRank family)) hdecrease family₁
            hmonic₁ hcover₁ hrankpos₁
        refine ⟨D', compressed, ?_, hmonic', ?_, ?_, hcover'⟩
        · simpa [hrank₁] using hD'
        · exact hcard'.trans hcard₁
        · exact hrank'.trans hrank₁

end

end Compression
end FunctionFieldLRC
