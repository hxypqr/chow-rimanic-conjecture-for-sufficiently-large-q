import FunctionFieldLRC.Quadratic.Tuples

/-! # Weighted terminal mass up to and including the first crossing -/

namespace FunctionFieldLRC.Quadratic.Walk

variable {V σ : Type*} [DecidableEq V] (S : Finset V) (P : V → V → V → ℝ)
    (ban : List V → Finset V) (step : V → V → V → σ → σ) (d : σ → ℕ) (B : ℕ) (a : ℝ)

noncomputable def flow : List V → List V → V → σ → V → ℝ
  | [], _, x, s, z => if x = z then a ^ d s else 0
  | g :: t, l, x, s, z =>
    if d s < B ∧ g ∈ S \ ban l then
      ∑ u ∈ good S P, P x g u * flow t (g :: l) u (step x g u s) z
    else 0

end FunctionFieldLRC.Quadratic.Walk
