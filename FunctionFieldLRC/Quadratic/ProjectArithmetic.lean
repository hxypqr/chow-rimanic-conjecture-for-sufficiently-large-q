import FunctionFieldLRC.LinearQuadratic

/-!
# Closing the cost estimate for a principal projection

The complement bound gives `O*q ≤ 64*q^k`. This controls both the tail
probability and the quadratic error in the averaged cost.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

private theorem project_outside {q k N O : ℕ} (hq : 2 ≤ q)
    (hN : N ≤ projectiveThreshold q k) (hO : O * (q - 1) ≤ 16 * N) :
    O * q ≤ 64 * q ^ k := by
  have hs := Nat.mul_le_mul_left O (show q ≤ 2 * (q - 1) by omega)
  have hn := hN.trans (threshold_le_twice hq k)
  linarith only [hs, hO, hn]

theorem project_tail {q k N O : ℕ} (hq : 1000000 ≤ q)
    (hN : N ≤ projectiveThreshold q k) (hO : O * (q - 1) ≤ 16 * N) :
    (O : ℝ) * ((q : ℝ)⁻¹) ^ k ≤ 1 / 200 := by
  have hs := project_outside (by omega) hN hO
  have hh := Nat.mul_le_mul_left O (show 200 * 64 ≤ q by omega)
  have ht : O * 200 ≤ 1 * q ^ k := by linarith only [hs, hh]
  have hq' : 0 < q := by omega
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast ht

theorem project_arithmetic {q k d N I O Z : ℕ} (hk : 1 ≤ k)
    (hq : 1000000 * (d + 2 * k + 1) ≤ q)
    (hN : N ≤ projectiveThreshold q k)
    (hIO : I + O = N) (hO : O * (q - 1) ≤ 16 * N) (hZ : q ^ (k + 1) ≤ 2 * Z)
    (hcost : (Z : ℝ) * ((q : ℝ) ^ (k + 1) - 1) ≤
      (Z : ℝ) * ((q : ℝ) - 1) * I + 3 / 4 * ((Z : ℝ) * q * O) +
      100 * ((O : ℝ) * O * q ^ 2 * (d + 2 * (k : ℝ)))) :
    projectiveThreshold q k ≤ N := by
  have hq' : 3000000 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hs := project_outside (by omega) hN hO
  have hOZ : O * q ^ 2 ≤ 128 * Z := by
    rw [pow_succ] at hZ
    linarith only [Nat.mul_le_mul_right q hs, hZ]
  have haux : 400 * (O * q ^ 2 * (d + 2 * k)) + 4 * Z ≤ Z * q := by
    calc
      _ ≤ 400 * (128 * Z * (d + 2 * k)) + 4 * Z := by gcongr
      _ = Z * (51200 * (d + 2 * k) + 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left Z (by omega)
  have haux' : 400 * ((O : ℝ) * q ^ 2 * (d + 2 * (k : ℝ))) + 4 * Z ≤ (Z : ℝ) * q := by
    exact_mod_cast haux
  have ht := congrArg (Nat.cast : ℕ → ℝ) (threshold_mul hq1 k)
  push_cast [Nat.cast_sub hq1] at ht
  rw [← ht] at hcost
  have hzp : 0 < Z := by
    have : 0 < q := by omega
    have := pow_pos this (k + 1)
    omega
  have hqp : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hn : (projectiveThreshold q k : ℝ) ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < (Z : ℝ) * ((q : ℝ) - 1) by positivity)
    rw [← hIO, Nat.cast_add]
    linarith only [hcost, mul_le_mul_of_nonneg_left haux' (Nat.cast_nonneg (α := ℝ) O)]
  exact_mod_cast hn

end FunctionFieldLRC.Quadratic.LinearRange
