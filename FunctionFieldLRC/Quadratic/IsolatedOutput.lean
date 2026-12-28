import FunctionFieldLRC.Quadratic.Edge
import FunctionFieldLRC.Quadratic.Budget

/-!
# Suppression of intermediate-height outputs

Keep both input tests and the original normalization of the transition.
Discard an output when another hit has height in (k,2k] from that output.
This one-sided test preserves both marginal upper bounds.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S : Finset F[X]} {idx : F[X] → ℕ} {f g u : F[X]}

def isolated (D k : ℕ) (S : Finset F[X]) (u : F[X]) (x : CoeffSpace F (D + k)) : Prop :=
  ∀ v ∈ hits D k S x, k < pairHeight u v → 2 * k < pairHeight u v

open Classical in
def thinWeight (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (f g u : F[X]) (x : CoeffSpace F (D + k)) : ℝ :=
  if isolated D k S u x then (rationalKernel D k S idx).weight f g u x else 0

def thinP (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f g u : F[X]) : ℝ :=
  scale F D k * ∑ x, thinWeight D k S idx f g u x

theorem thinP_nonneg (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f g u : F[X]) :
    0 ≤ thinP D k S idx f g u := by
  apply mul_nonneg scale_pos.le
  apply Finset.sum_nonneg
  intro x _
  unfold thinWeight
  split
  · exact weight_nonneg _ _ _ _ _
  · exact le_rfl

theorem thinP_le (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f g u : F[X]) :
    thinP D k S idx f g u ≤ (rationalKernel D k S idx).P f g u := by
  apply mul_le_mul_of_nonneg_left _ scale_pos.le
  apply Finset.sum_le_sum
  intro x _
  unfold thinWeight
  split
  · exact le_rfl
  · exact weight_nonneg _ _ _ _ _

theorem thinP_valid (hp : 0 < thinP D k S idx f g u) : (edge k f g u).Valid k f g u :=
  edge_valid (hp.trans_le (thinP_le _ _ _ _ _ _ _))

end
end FunctionFieldLRC.Quadratic.LinearRange
