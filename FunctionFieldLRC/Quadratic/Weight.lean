import FunctionFieldLRC.Quadratic.Avoidance

/-!
# The binomial cost in the stopped direction estimate

All estimates are finite, and the factor exp(1) is bounded by three.
The hypothesis on a cell is a bound for its unweighted transition mass.
-/

namespace FunctionFieldLRC.Quadratic

theorem threshold_le_twice {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    projectiveThreshold q k ≤ 2 * q ^ k := by
  have h := threshold_mul (by omega : 1 ≤ q) k
  rw [pow_succ] at h
  have hs := Nat.mul_le_mul_left (projectiveThreshold q k)
    (show q ≤ 2 * (q - 1) by omega)
  apply le_of_mul_le_mul_right _ (show 0 < q by omega)
  nlinarith

theorem partial_binomial_cost {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    (∑ d ∈ Finset.range (j + 1), (1 / (n : ℝ)) ^ d * (n.choose d : ℝ)) ≤ 3 := by
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ d ∈ Finset.range (n + 1), (1 / (n : ℝ)) ^ d * (n.choose d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun _ _ _ => by positivity)
    _ = (1 / (n : ℝ) + 1) ^ n := by rw [add_pow]; simp
    _ ≤ Real.exp (1 / (n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
    _ ≤ 3 := by
      rw [← Real.exp_nat_mul, mul_one_div, div_self hpos.ne']
      exact Real.exp_one_lt_three.le

/-- A single cell consists of outputs with assigned degree j and cost d. -/
theorem cell_cost {q n j d : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (hd : d ≤ j)
    {M : ℝ} (hM : M * (q : ℝ) ^ j ≤
      (n.choose d : ℝ) * projectiveThreshold q (j - d)) :
    ((q : ℝ) / n) ^ d * M ≤ 2 * ((1 / (n : ℝ)) ^ d * (n.choose d : ℝ)) := by
  have hq' : (0 : ℝ) < q := by positivity
  have hQ : (projectiveThreshold q (j - d) : ℝ) ≤ 2 * (q : ℝ) ^ (j - d) := by
    exact_mod_cast threshold_le_twice hq (j - d)
  have h := hM.trans (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _))
  rw [pow_sub₀ (q : ℝ) hq'.ne' hd] at h
  have hx : M * (q : ℝ) ^ d ≤ 2 * (n.choose d : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (q : ℝ) ^ j by positivity)
    calc
      _ = (M * (q : ℝ) ^ j) * (q : ℝ) ^ d := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (pow_nonneg hq'.le d)).trans
        (by field_simp; exact le_rfl)
  rw [div_pow, div_pow, one_pow]
  calc
    _ = (M * (q : ℝ) ^ d) / (n : ℝ) ^ d := by ring
    _ ≤ (2 * (n.choose d : ℝ)) / (n : ℝ) ^ d := by gcongr
    _ = _ := by ring

/-- The weight used for a surviving degree d is (q/(3k))^d.
The factor m is the cutoff on the number of simultaneous hits. -/
theorem weighted_direction_step {q k m : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (M : ℕ → ℕ → ℝ)
    (h : ∀ j < k, ∀ d ≤ j, ((m : ℝ) * M j d) * (q : ℝ) ^ j ≤
      ((3 * k).choose d : ℝ) * projectiveThreshold q (j - d)) :
    (∑ j ∈ Finset.range k, ∑ d ∈ Finset.range (j + 1),
      ((q : ℝ) / ((3 * k : ℕ) : ℝ)) ^ d * M j d) ≤ 6 * k / (m : ℝ) := by
  have hn : 0 < 3 * k := by omega
  have hm' : (0 : ℝ) < m := by positivity
  apply (le_div_iff₀ hm').mpr
  rw [mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range k, (6 : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ d ∈ Finset.range (j + 1),
            2 * ((1 / ((3 * k : ℕ) : ℝ)) ^ d * ((3 * k).choose d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [mul_left_comm]
          have hdp := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
          exact cell_cost hq hn hdp (h j hj' d hdp)
        _ ≤ 6 := by
          rw [← Finset.mul_sum]
          linarith [partial_binomial_cost hn (show j ≤ 3 * k by omega)]
    _ = _ := by simp [mul_comm]

end FunctionFieldLRC.Quadratic
