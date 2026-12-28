import FunctionFieldLRC.Quadratic.MarkKernel
import FunctionFieldLRC.Quadratic.KakeyaWeighted
import FunctionFieldLRC.Quadratic.MarkEnergy
import FunctionFieldLRC.Quadratic.RoughPrimes
import FunctionFieldLRC.Quadratic.MarkSpace
import FunctionFieldLRC.Quadratic.MarkNumeratorCount
import FunctionFieldLRC.Quadratic.MarkCount
import FunctionFieldLRC.Quadratic.MarkUnion
import FunctionFieldLRC.Quadratic.RoughSpaceSieve
import FunctionFieldLRC.Quadratic.MarkOrient
import FunctionFieldLRC.Quadratic.MarkQuadratic
import FunctionFieldLRC.Quadratic.MarkLarge
import FunctionFieldLRC.Quadratic.MarkCubicPoly
import FunctionFieldLRC.Quadratic.MarkFiber
import FunctionFieldLRC.Quadratic.MarkAllocation
import FunctionFieldLRC.Quadratic.LinearSharp
import FunctionFieldLRC.Quadratic.SecantFull

/-!
# Function-field lonely runner at a linear threshold

* `Quadratic.LinearRange.function_field_real_slope` gives the uniform existence theorem.
* `Quadratic.LinearRange.exact_linear_slope` supplies a specific positive slope.
* `Quadratic.LinearRange.sharp_laurent_threshold` gives both bounds directly in Laurent time.
* `Quadratic.LinearRange.short_lines_epsilon` gives the short-line lemma at arbitrary density.

See the audit at the project root for the full statements, definitions and axiom checks.
-/
