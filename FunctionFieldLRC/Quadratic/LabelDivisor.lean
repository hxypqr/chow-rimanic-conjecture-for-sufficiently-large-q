import FunctionFieldLRC.Quadratic.BlockIntersection
import FunctionFieldLRC.Quadratic.Denominators

/-!
# A prime-power label forces a coefficient divisor

Clear the denominators of the two low points with their least common
multiple. Primitivity and directness make the denominator of the high
point divide the resulting coefficient. A missing prime power cannot
be recovered by taking this least common multiple.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {b G H K : ι → F[X]} {w : ι → ℕ}
    {s a k L m n r e : ℕ} {g u v R U V A B C P : F[X]}

private theorem label_sum_mul (b H : ι → F[X]) (z : F[X]) :
    (∑ i, b i * (H i * z)) = (∑ i, b i * H i) * z := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-- The finite-place argument only needs reduced coordinates for the high point. -/
theorem label_divisor_pow
    (hg : Reduced b w s g m R G) (hu : Rep b w s u n U H) (hv : Rep b w s v r V K)
    (hi : Function.Injective (blocks b w (L + 1))) (hL : s + m + n + r + k ≤ L)
    (hA : A.natDegree ≤ k) (hB : B.natDegree ≤ k) (hC : C.natDegree ≤ k)
    (he : C * g = A * u + B * v) (hP : Irreducible P)
    (hh : P ^ e ∣ R) (hU : ¬ P ^ e ∣ U) (hV : ¬ P ^ e ∣ V) :
    P ∣ C := by
  classical
  by_contra hn
  have hc : C ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  let d := gcd U V
  let X := U / d
  let Y := V / d
  have hd : d ≠ 0 := gcd_ne_zero_of_left hu.ne
  have hx : d * X = U := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hy : d * Y = V := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have hx₀ : X ≠ 0 := right_ne_zero_of_mul (hx.symm ▸ hu.ne : d * X ≠ 0)
  have hxd : X.natDegree ≤ n :=
    (natDegree_le_of_dvd ((dvd_mul_left X d).trans (dvd_of_eq hx)) hu.ne).trans hu.den
  have hyd : Y.natDegree ≤ r :=
    (natDegree_le_of_dvd ((dvd_mul_left Y d).trans (dvd_of_eq hy)) hv.ne).trans hv.den
  have heq : U * Y = V * X := by rw [← hx, ← hy, mul_right_comm]
  have hrep : Rep b w s g (n + r + k) (C * (V * X))
      (fun i => H i * (A * Y) + K i * (B * X)) := by
    refine ⟨mul_ne_zero hc (mul_ne_zero hv.ne hx₀), ?_, ?_, ?_⟩
    · apply natDegree_mul_le.trans
      exact (Nat.add_le_add hC (natDegree_mul_le.trans (Nat.add_le_add hv.den hxd))).trans
        (by omega)
    · intro i
      apply (natDegree_add_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        exact (Nat.add_le_add (hu.num i)
          (natDegree_mul_le.trans (Nat.add_le_add hA hyd))).trans (by omega)
      · apply natDegree_mul_le.trans
        exact (Nat.add_le_add (hv.num i)
          (natDegree_mul_le.trans (Nat.add_le_add hB hxd))).trans (by omega)
    · simp only [mul_add, Finset.sum_add_distrib]
      rw [label_sum_mul, label_sum_mul, hu.eqn, hv.eqn]
      calc
        _ = A * u * (U * Y) + B * v * (V * X) := by ring
        _ = _ := by rw [heq, ← add_mul, ← he]; ring
  have hdiv : R ∣ C * (V * X) :=
    hg.dvd hrep.ne (hg.toRep.cross hrep (ShiftDecomposition.injective_mono (by omega) hi))
  have hpow : P ^ e ∣ V * X := hP.prime.pow_dvd_of_dvd_mul_left e hn (hh.trans hdiv)
  exact hU (new_power_dvd (A := U) hv.ne hP hpow hV dvd_rfl)

/-- Equation (9) for labels of assigned degree at most a. -/
theorem label_divisor
    (hg : Reduced b w 0 g m R G) (hu : Reduced b w 0 u n U H) (hv : Reduced b w 0 v r V K)
    (hm : m ≤ a) (hn : n ≤ a) (hr : r ≤ a)
    (hi : Function.Injective (blocks b w (L + 1))) (hL : 3 * a + k ≤ L)
    (hA : A.natDegree < k) (hB : B.natDegree < k) (hC : C.natDegree < k)
    (he : C * g = A * u + B * v) (hP : Irreducible P)
    (hh : P ^ (e + 1) ∣ R) (hU : ¬ P ^ (e + 1) ∣ U) (hV : ¬ P ^ (e + 1) ∣ V) :
    P ∣ C :=
  label_divisor_pow hg hu.toRep hv.toRep hi (by omega)
    hA.le hB.le hC.le he hP hh hU hV

end FunctionFieldLRC.Quadratic.LinearRange
