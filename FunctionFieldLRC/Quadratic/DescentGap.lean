import FunctionFieldLRC.LinearProjection

/-!
# The numerical gap for stopped paths

The slope weight has base b with b^64 = q. Accumulating 128k degrees,
or completing a path of length l with lJ ≥ 128k, pays a factor q^(-2k).
The comparison below allows an arbitrary positive lower mass γ.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

private theorem descent_cost {q γ : ℝ} {k l : ℕ} (hk : 2 ≤ k) (hl' : l ≤ 129 * k)
    (hq : 10 ^ 10 ≤ q) (hkq : (k : ℝ) ≤ q) (hg : 0 < γ) (hgle : γ ≤ 1)
    (hγ : (8 / γ) ^ 516 ≤ q) : 2 * (1 + (l : ℝ)) * (8 / γ) ^ l < q ^ k := by
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have h1 : 1 ≤ 8 / γ := (one_le_div hg).mpr (by linarith)
  have h3 : ((8 / γ) ^ l) ^ 4 ≤ q ^ k := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ h1 (by omega : l * 4 ≤ 516 * k)).trans
      ((pow_mul _ _ _).le.trans (pow_le_pow_left₀ (by positivity) hγ k))
  have h4 : (2 * (1 + (l : ℝ))) ^ 4 ≤ q ^ 5 := by
    have hl : (l : ℝ) ≤ 129 * (k : ℝ) := by exact_mod_cast hl'
    calc
      _ ≤ (260 * q) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ q ^ 5 := by
        rw [mul_pow, show q ^ 5 = q * q ^ 4 by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  by_contra! h
  have hu := pow_le_pow_left₀ (by positivity) h 4
  rw [mul_pow, ← pow_mul] at hu
  have hb := hu.trans (mul_le_mul h4 h3 (by positivity) (by positivity))
  rw [← pow_add] at hb
  exact (pow_lt_pow_right₀ hq1 (by omega : 5 + k < k * 4)).not_ge hb

private theorem descent_weight {b ρ : ℝ} {k J l : ℕ} (hl : 128 * k ≤ l * J)
    (hbase : 1 ≤ b) (hr : 0 ≤ ρ) (hρ : ρ * b ^ J ≤ 1) :
    (ρ ^ l + (l : ℝ) * ρ / b ^ (128 * k)) * b ^ (128 * k) ≤ 1 + (l : ℝ) := by
  have hb0 : 0 < b := by linarith
  have hr1 : ρ ≤ 1 :=
    (le_mul_of_one_le_right hr (one_le_pow₀ hbase)).trans hρ
  have hm : ρ ^ l * b ^ (128 * k) ≤ 1 := by
    have hp := pow_le_pow_left₀ (by positivity) hρ l
    rw [mul_pow, one_pow, ← pow_mul, Nat.mul_comm J l] at hp
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hl) (by positivity)).trans hp
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  exact add_le_add hm (mul_le_of_le_one_right (by positivity) hr1)

theorem descent_gap {q γ n b ρ : ℝ} {k J l : ℕ} (hk : 2 ≤ k) (_hJ : 1 ≤ J)
    (_hJk : J ≤ k) (hl : 128 * k ≤ l * J) (hl' : l ≤ 129 * k)
    (hq : 10 ^ 10 ≤ q) (hkq : (k : ℝ) ≤ q) (hn : 0 ≤ n) (hnq : n ≤ 2 * q ^ k)
    (hg : 0 < γ) (hgle : γ ≤ 1) (hbase : 1 ≤ b) (hb : b ^ 64 = q)
    (hr : 0 ≤ ρ) (hρ : ρ * b ^ J ≤ 1) (hγ : (8 / γ) ^ 516 ≤ q) :
    n * (ρ ^ l + (l : ℝ) * ρ / b ^ (128 * k)) < (γ / 8) ^ l := by
  have hq0 : 0 < q := by linarith
  have hb0 : 0 < b := by linarith
  have hw := descent_weight hl hbase hr hρ
  have he : q ^ k * q ^ k = b ^ (128 * k) := by
    rw [← pow_add, ← hb, ← pow_mul, show 64 * (k + k) = 128 * k by omega]
  have hc := descent_cost hk hl' hq hkq hg hgle hγ
  have hu :
      n * (ρ ^ l + (l : ℝ) * ρ / b ^ (128 * k)) * q ^ k ≤ 2 * (1 + (l : ℝ)) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < q ^ k)
    rw [mul_assoc (n * _), he, mul_assoc n, mul_comm n]
    exact (mul_le_mul hw hnq hn (by positivity)).trans_eq (by ring)
  rw [show γ / 8 = (8 / γ)⁻¹ by rw [inv_div], inv_pow, ← one_div, lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ q ^ k)
  rw [one_mul, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_lt hc

end FunctionFieldLRC.Quadratic.LinearRange
