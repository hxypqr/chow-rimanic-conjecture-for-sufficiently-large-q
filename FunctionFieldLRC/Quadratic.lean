import FunctionFieldLRC.Quadratic.Cases
import FunctionFieldLRC.Quadratic.Diagonal
import FunctionFieldLRC.Quadratic.RandomEvaluation

/-!
# Function-field lonely runner, quadratic range

The main unconditional structural results are `capture`, `seed_of_norm_cover`,
`thin_blocks` and `counterexample_cases`. The unrestricted target remains
open in this development. The equivalence below records the remaining task.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial

universe u

/-- A putative minimal counterexample carries the full collection of
finite-window conditions and belongs to at least one of the two cases. -/
def Remaining (k D : ℕ) {F : Type*} [Field F] [Fintype F] (S : Finset F[X]) : Prop :=
  Obstruction k D S ∧ LargeSeed k S ∧ (ManyIntersections k S ∨ Dispersed k S)

theorem quadratic_iff_no_remaining :
    QuadraticThreshold.{u} ↔
    ∃ C : ℕ, 100000000 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      2 ≤ k → C * (k + 1) ^ 2 ≤ Fintype.card F →
      ¬ ∃ (D : ℕ) (S : Finset F[X]), Remaining k D S := by
  rw [quadratic_iff_no_obstruction]
  constructor
  · rintro ⟨C, _, h⟩
    refine ⟨max 100000000 C, le_max_left _ _, ?_⟩
    rintro F _ _ k hk hq ⟨D, S, hs, _⟩
    exact h F k hk ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hq) ⟨D, S, hs⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, by omega, ?_⟩
    rintro F _ _ k hk hq ⟨D, S, hs⟩
    have hq' := (Nat.mul_le_mul_right _ hC).trans hq
    exact h F k hk hq ⟨D, S, hs, seed_of_small_cover (by omega) hs.cover hs.small.le hq',
      counterexample_cases hk hs.cover hs.small hq'⟩

end FunctionFieldLRC.Quadratic
