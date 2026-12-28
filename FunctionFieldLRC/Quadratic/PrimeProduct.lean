import FunctionFieldLRC.Basic

/-!
# An elementary lower bound for the small-prime product

Bernoulli's inequality gives a telescoping product from degree two
onwards. The degree-one layer allows q+1 primes, including infinity.
-/

namespace FunctionFieldLRC.Quadratic

private theorem bernoulli {x : ℝ} (hx : 1 ≤ x) (a : ℕ) :
    1 - (a : ℝ) / x ≤ (1 - 1 / x) ^ a := by
  have hle : 1 / x ≤ 1 := (div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)
  simpa [sub_eq_add_neg, div_eq_mul_inv] using
    one_add_mul_le_pow (a := -(1 / x)) (by linarith) a

theorem linear_layer {q a : ℕ} (hq : 2 ≤ q) (ha : a ≤ q + 1) :
    (1 / 12 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ a := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  have hh : (1 / 2 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
    have : 1 / (q : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have h₁ : (1 / 2 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ (q / 2) := by
    apply le_trans _ (bernoulli (by linarith : (1 : ℝ) ≤ q) (q / 2))
    have he : 2 * ((q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast (show 2 * (q / 2) ≤ q by omega)
    have : ((q / 2 : ℕ) : ℝ) / q ≤ 1 / 2 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have h₂ : (1 / 3 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ (q - q / 2) := by
    apply le_trans _ (bernoulli (by linarith : (1 : ℝ) ≤ q) (q - q / 2))
    have he : 3 * ((q - q / 2 : ℕ) : ℝ) ≤ 2 * q := by
      exact_mod_cast (show 3 * (q - q / 2) ≤ 2 * q by omega)
    have : ((q - q / 2 : ℕ) : ℝ) / q ≤ 2 / 3 := (div_le_iff₀ hp).mpr (by linarith)
    linarith
  have hle : 1 - 1 / (q : ℝ) ≤ 1 := sub_le_self _ (by positivity)
  apply le_trans _ (pow_le_pow_of_le_one (by linarith) hle ha)
  rw [pow_succ, show (1 - 1 / (q : ℝ)) ^ q =
    (1 - 1 / (q : ℝ)) ^ (q / 2) * (1 - 1 / (q : ℝ)) ^ (q - q / 2) by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]]
  exact (show (1 / 12 : ℝ) = 1 / 2 * (1 / 3) * (1 / 2) by norm_num).trans_le
    (mul_le_mul (mul_le_mul h₁ h₂ (by norm_num) (by linarith)) hh (by norm_num)
      (mul_nonneg (by linarith) (by linarith)))

theorem prime_product_layers {q : ℕ} (hq : 2 ≤ q) (a : ℕ → ℕ) (h₁ : a 1 ≤ q + 1)
    {k : ℕ} (hk : 1 ≤ k) (h : ∀ j, 2 ≤ j → j ≤ k → j * a j ≤ q ^ j) :
    1 / (12 * (k : ℝ)) ≤
    ∏ i ∈ Finset.range k, (1 - 1 / (q : ℝ) ^ (i + 1)) ^ a (i + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using linear_layer hq h₁
  | succ k hk ih =>
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have hu : ((k : ℝ) + 1) * a (k + 1) ≤ (q : ℝ) ^ (k + 1) := by
      exact_mod_cast h (k + 1) (by omega) le_rfl
    have hl : (k : ℝ) / (k + 1) ≤ (1 - 1 / (q : ℝ) ^ (k + 1)) ^ a (k + 1) := by
      apply le_trans _ (bernoulli (one_le_pow₀ hq') _)
      have hv : (a (k + 1) : ℝ) / (q : ℝ) ^ (k + 1) ≤ 1 / (k + 1 : ℝ) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      linarith [show (k : ℝ) / (k + 1) + 1 / (k + 1 : ℝ) = 1 by
        rw [← add_div, div_self (by positivity)]]
    rw [Finset.prod_range_succ, Nat.cast_succ]
    have hprev := ih (fun j hj hjk => h j hj (by omega))
    exact (show 1 / (12 * ((k : ℝ) + 1)) = 1 / (12 * (k : ℝ)) * (k / (k + 1 : ℝ))
      by field_simp).trans_le
        (mul_le_mul hprev hl (by positivity) (le_trans (by positivity) hprev))

end FunctionFieldLRC.Quadratic
