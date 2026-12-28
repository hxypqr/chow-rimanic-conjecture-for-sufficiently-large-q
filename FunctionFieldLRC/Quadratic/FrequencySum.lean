import FunctionFieldLRC.LinearQuadratic

/-!
# Summing covariance bounds

The diagonal contributes at most the total single-event mass. For each
row, bound the exceptional pairs using their row count and the remaining
pairs by the uniform bound. The relation need not be symmetric.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Association

theorem frequency_sum {Ω ι : Type*} [Fintype Ω] {μ : Law Ω} {T : Finset ι}
    {E : ι → Ω → Prop} {L : ι → ι → Prop} [DecidableRel L] {p a c B : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hb : ∀ i ∈ T, ((T.filter (L i)).card : ℝ) ≤ B)
    (hs : ∀ i ∈ T, μ.prob (E i) ≤ p)
    (hn : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → L i j →
      μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j) ≤ p ^ 2 * a)
    (hf : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ L i j →
      μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j) ≤ p ^ 2 * c) :
    (∑ i ∈ T, ∑ j ∈ T,
      (μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j))) ≤
      T.card * p + T.card * B * (p ^ 2 * a) + T.card * T.card * (p ^ 2 * c) := by
  classical
  have hna : 0 ≤ p ^ 2 * a := by positivity
  have hnc : 0 ≤ p ^ 2 * c := by positivity
  have hrow (i) (hi : i ∈ T) :
      (∑ j ∈ T, (μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j))) ≤
        p + B * (p ^ 2 * a) + T.card * (p ^ 2 * c) := by
    have hpair (j) (hj : j ∈ T) :
        μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j) ≤
          (if i = j then p else 0) + (if L i j then p ^ 2 * a else 0) + p ^ 2 * c := by
      by_cases he : i = j
      · subst j
        simp only [and_self, if_true]
        have h : 0 ≤ if L i i then p ^ 2 * a else 0 := by split <;> positivity
        linarith only [hs i hi, mul_self_nonneg (μ.prob (E i)), h, hnc]
      rw [if_neg he, zero_add]
      by_cases h : L i j
      · rw [if_pos h]
        exact (hn i hi j hj he h).trans (le_add_of_nonneg_right hnc)
      · rw [if_neg h, zero_add]
        exact hf i hi j hj he h
    have h := Finset.sum_le_sum hpair
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq_of_mem T i _ hi, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h
    exact h.trans (add_le_add_left
      (add_le_add_right (mul_le_mul_of_nonneg_right (hb i hi) hna) _) _)
  have h := Finset.sum_le_sum hrow
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

theorem frequency_normalize {q t B : ℝ} {r : ℕ} (hq : 100000 ≤ q)
    (ht : 0 ≤ t) (hB : 0 ≤ B) (hT : t ≤ 2 * q ^ (r + 2))
    (hb : B * q ≤ 4000 * q ^ (r + 2)) :
    (q⁻¹) ^ 4 * (t * (q⁻¹) ^ r + t * B * (((q⁻¹) ^ r) ^ 2 * (2 * 10 ^ 9 / q)) +
      t * t * (((q⁻¹) ^ r) ^ 2 * (2 * 10 ^ 9 / q) ^ 2)) ≤ (10 ^ 20 : ℝ) / q ^ 2 := by
  have hq' : 0 < q := by linarith
  have hb' := (le_div_iff₀ hq').mpr hb
  let T := 2 * q ^ (r + 2)
  let M := 4000 * q ^ (r + 2) / q
  calc
    _ ≤ (q⁻¹) ^ 4 * (T * (q⁻¹) ^ r + T * M * (((q⁻¹) ^ r) ^ 2 * (2 * 10 ^ 9 / q)) +
          T * T * (((q⁻¹) ^ r) ^ 2 * (2 * 10 ^ 9 / q) ^ 2)) := by
      unfold T M
      gcongr
    _ = (2 + 2 * 4000 * (2 * 10 ^ 9) + 4 * (2 * 10 ^ 9) ^ 2) / q ^ 2 := by
      unfold T M
      rw [pow_add, inv_pow q r, inv_pow q 4]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg q)

end FunctionFieldLRC.Quadratic.LinearRange
