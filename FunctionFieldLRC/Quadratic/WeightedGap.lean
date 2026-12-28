import FunctionFieldLRC.Quadratic.WideCapture

/-!
# Numerical gap for the weighted path bound

The exceptional term is dominated by the ordinary path term. The
remaining factor of two fits into the gap from the field size bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

private theorem weighted_numerator_le : 200 * Real.exp 2 ≤ 1800 := by
  have h : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_three.le).trans
      (by norm_num)
  linarith

theorem weighted_rate_le {q : ℝ} (hq : (6 : ℝ) ^ 16 ≤ q) :
    200 * Real.exp 2 / q ≤ 1 := by
  have hq₀ : 0 < q := by linarith
  exact (div_le_one hq₀).mpr (weighted_numerator_le.trans (by linarith))

theorem weighted_gap {q n b : ℝ} {k : ℕ} (hk : 1 ≤ k) (hq : (6 : ℝ) ^ 16 ≤ q)
    (hkq : (k : ℝ) ≤ q) (hn : 0 ≤ n) (hN : n ≤ 2 * q ^ k)
    (hb : 2 ≤ b) (hp : b ^ 32 = q) :
    n * ((200 * Real.exp 2 / q) ^ (2 * k) +
      (2 * (k : ℝ)) * (200 * Real.exp 2 / q) / b ^ (128 * k)) <
      (1 / 2 : ℝ) ^ (2 * k) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hb₀ : 0 < b := by linarith
  let r := 200 * Real.exp 2 / q
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := weighted_rate_le hq
  have hr₂ : 1 / q ≤ r :=
    div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) hq₀.le
  have hpow : b ^ (128 * k) = q ^ (2 * k) * q ^ (2 * k) := by
    rw [← pow_add, ← hp, ← pow_mul, show 128 * k = 32 * (2 * k + 2 * k) by omega]
  have hbad : (2 * (k : ℝ)) * r / b ^ (128 * k) ≤ r ^ (2 * k) := by
    calc
      _ ≤ q ^ (2 * k) / b ^ (128 * k) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc
          _ ≤ (2 * q) * 1 := by gcongr
          _ ≤ q ^ 2 := by rw [mul_one, pow_two]; gcongr; linarith
          _ ≤ q ^ (2 * k) := pow_le_pow_right₀ hq₁ (by omega)
      _ = (1 / q) ^ (2 * k) := by
        rw [hpow, div_pow, one_pow]
        field_simp
      _ ≤ r ^ (2 * k) := by gcongr
  have hrate : q * r ^ 2 ≤ (1 / 5) * (1 / 2) ^ 2 := by
    have hr' : r ≤ 1800 / q := div_le_div_of_nonneg_right weighted_numerator_le hq₀.le
    calc
      _ ≤ q * (1800 / q) ^ 2 := by gcongr
      _ ≤ _ := by field_simp; linarith
  have hsmall : (1 / 5 : ℝ) ^ k ≤ 1 / 5 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ n * (r ^ (2 * k) + r ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hbad) hn
    _ ≤ (2 * q ^ k) * (r ^ (2 * k) + r ^ (2 * k)) := by gcongr
    _ = 4 * (q * r ^ 2) ^ k := by rw [mul_pow, pow_mul]; ring
    _ ≤ 4 * ((1 / 5) * (1 / 2) ^ 2) ^ k := by gcongr
    _ = 4 * (1 / 5) ^ k * (1 / 2) ^ (2 * k) := by rw [mul_pow, pow_mul, mul_assoc]
    _ < _ := mul_lt_of_lt_one_left (by positivity) (by linarith)

end FunctionFieldLRC.Quadratic.LinearRange
