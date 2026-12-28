import FunctionFieldLRC.Quadratic.WideSeed

/-!
# The explicit slope and the remaining obstruction

The theorem for slope 1/50000 is reduced to a finite obstruction at
each field size and order. Only the equivalence has been proved.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial

universe u

/-- A version of the reduction using a real slope. -/
theorem one_over_50000_iff (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    (hs : (k : ℝ) ≤ (1 / 50000 : ℝ) * Fintype.card F) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
      ¬ ∃ (D : ℕ) (S : Finset F[X]), Obstruction k D S ∧ WideSeed D k S := by
  apply explicit_iff_no_wide_obstruction F hk
  exact_mod_cast (show 50000 * (k : ℝ) ≤ Fintype.card F by linarith)

/-- The linear conjecture can be tested on the structured obstructions
alone since taking a larger reciprocal slope is harmless. -/
theorem linear_iff_no_wide_obstruction :
    LinearThreshold.{u} ↔
    ∃ C : ℕ, 50000 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      1 ≤ k → C * k ≤ Fintype.card F →
      ¬ ∃ (D : ℕ) (S : Finset F[X]), Obstruction k D S ∧ WideSeed D k S := by
  constructor
  · rintro ⟨C, _, h⟩
    refine ⟨max 50000 C, le_max_left _ _, ?_⟩
    intro F _ _ k hk hq
    have hs := (Nat.mul_le_mul_right k (le_max_left 50000 C)).trans hq
    exact (explicit_iff_no_wide_obstruction F hk hs).mp
      (h F k hk ((Nat.mul_le_mul_right k (le_max_right 50000 C)).trans hq))
  · rintro ⟨C, hC, h⟩
    refine ⟨C, by omega, ?_⟩
    intro F _ _ k hk hq
    exact (explicit_iff_no_wide_obstruction F hk ((Nat.mul_le_mul_right k hC).trans hq)).mpr
      (h F k hk hq)

end FunctionFieldLRC.Quadratic.LinearRange
