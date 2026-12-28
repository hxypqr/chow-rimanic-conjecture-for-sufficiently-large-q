import FunctionFieldLRC.LinearProjection

/-!
# Evaluation of a monomial on a finite-dimensional coordinate space
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

def kakMon {F : Type*} [Field F] {d : ℕ} (v : Fin d → F) (e : Fin d → ℕ) : F :=
  ∏ i, (v i) ^ (e i)

end FunctionFieldLRC.Quadratic.LinearRange
