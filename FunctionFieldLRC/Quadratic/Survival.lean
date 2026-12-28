import FunctionFieldLRC.Quadratic.Weight

/-!
# Numerical separation of the two survival bounds

Use rho = 600 k / q. The discount at the first crossing is
(3 k / q)^(4k), at most rho^(2k). The calculation uses only rationals.
-/

namespace FunctionFieldLRC.Quadratic

theorem geometric_prefix_le_one {r : ℝ} (hr : 0 ≤ r) (hh : r ≤ 1 / 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ (i + 1)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ _ (_ + 1), ← Finset.sum_mul]
    norm_num
    nlinarith

theorem quadratic_rates {q k : ℝ} (hk : 1 ≤ k) (hq : 100000000 * (k + 1) ^ 2 ≤ q) :
    0 < q ∧ 600 * k / q ≤ 1 / 2 ∧ q * (600 * k / q) ^ 2 ≤ 1 / 64 := by
  have hp : 0 < q := by nlinarith
  refine ⟨hp, (div_le_iff₀ hp).mpr (by nlinarith), ?_⟩
  rw [show q * (600 * k / q) ^ 2 = (600 * k) ^ 2 / q by field_simp]
  exact (div_le_iff₀ hp).mpr (by nlinarith)

theorem survival_gap {q N : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hq : 100000000 * ((k : ℝ) + 1) ^ 2 ≤ q)
    (hn : 0 ≤ N) (hN : N ≤ 2 * q ^ k) (n : ℕ) :
    let r := 600 * (k : ℝ) / q
    N * r ^ (2 * k) + N * (3 * (k : ℝ) / q) ^ (4 * k) *
      (∑ i ∈ Finset.range n, r ^ (i + 1)) < (1 / 2 : ℝ) ^ (2 * k + 1) := by
  intro r
  obtain ⟨hp, hh, hb⟩ := quadratic_rates (k := k) (by exact_mod_cast hk) hq
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 / 2 := hh
  have hd : (3 * (k : ℝ) / q) ^ (4 * k) ≤ r ^ (2 * k) := by
    have he : 3 * (k : ℝ) / q ≤ r := by
      unfold r
      gcongr
      norm_num
    exact (pow_le_pow_left₀ (by positivity) he _).trans
      (pow_le_pow_of_le_one hr (by linarith) (by omega))
  have hfirst : N * r ^ (2 * k) ≤ 2 * (1 / 64 : ℝ) ^ k := by
    calc
      _ ≤ 2 * q ^ k * r ^ (2 * k) := by gcongr
      _ = 2 * (q * r ^ 2) ^ k := by rw [pow_mul, mul_pow, mul_assoc]
      _ ≤ _ := by gcongr
  have hsecond : N * (3 * (k : ℝ) / q) ^ (4 * k) *
      (∑ i ∈ Finset.range n, r ^ (i + 1)) ≤ N * r ^ (2 * k) := by
    apply (mul_le_of_le_one_right (by positivity) (geometric_prefix_le_one hr hh n)).trans
    exact mul_le_mul_of_nonneg_left hd hn
  have ht : (1 / 16 : ℝ) ^ k ≤ 1 / 16 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hs : (1 / 64 : ℝ) ^ k ≤ 1 / 16 * (1 / 4 : ℝ) ^ k := by
    rw [show (1 / 64 : ℝ) = 1 / 16 * (1 / 4) by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  rw [pow_succ, pow_mul (1 / 2 : ℝ), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  linarith [show (0 : ℝ) < (1 / 4 : ℝ) ^ k by positivity]

end FunctionFieldLRC.Quadratic
