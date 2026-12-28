import FunctionFieldLRC.LinearProjection

/-!
# The secant loss budget

The surviving representatives account for the whole test space. Short
height representatives are charged separately using the sparse-ball
bound. Clearing denominators gives a uniform bound for the omitted
points on nontrivial secants.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

theorem secant_bill {q k N t b B : ℕ} (hq : 1000000 ≤ q) (hk : 1 ≤ k)
    (hn : q ^ k ≤ N) (hN : N ≤ projectiveThreshold q k)
    (ht : 2 * t + B ≤ 2 * N) (hb : (q / 1000) * b ≤ N)
    (h : 1 ≤ ((t : ℝ) * (1 + 16 / (q : ℝ)) + (b : ℝ) * 2) * ((q : ℝ)⁻¹) ^ k) :
    q * B ≤ 10000 * N := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have htest : q ^ k * q ≤ t * (q + 16) + b * 2 * q := by
    rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity : 0 < (q : ℝ)^k)] at h
    have h1 := mul_le_mul_of_nonneg_right h hp.le
    have h2 : (q : ℝ)^k * q ≤ t * ((q : ℝ) + 16) + b * 2 * (q : ℝ) := by
      rw [add_mul, mul_assoc (t : ℝ), add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at h1
      exact h1
    exact_mod_cast h2
  have hsmall : q * b ≤ 2000 * N := by
    have hx := Nat.mul_le_mul_right b (by omega : q ≤ 2000 * (q / 1000))
    rw [mul_assoc] at hx
    exact hx.trans (Nat.mul_le_mul_left _ hb)
  have hgap : N * q ≤ q ^ k * q + 2 * N := by
    have h0 : q ≤ N := (Nat.le_self_pow (by omega : k ≠ 0) q).trans hn
    have he := threshold_mul (by omega : 1 ≤ q) k
    rw [pow_succ] at he
    have hu := (Nat.mul_le_mul_right (q - 1) hN).trans (by omega : _ ≤ q ^ k * q)
    have hp' : N * q = N * (q - 1) + N := by
      rw [← Nat.mul_succ, show (q - 1).succ = q by omega]
    omega
  have hcost := Nat.mul_le_mul_left q ht
  linarith only [hcost, ht, hsmall, hgap, htest]

end FunctionFieldLRC.Quadratic.LinearRange
