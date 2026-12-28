import FunctionFieldLRC.Quadratic.FrequencyEstimate

/-!
# Concentration of the count of clean events

The variance of the count is the sum of the covariances. Compare the
count with its mean on a test event, and bound the deficit by a small
fixed tolerance and the squared deviation.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Association

variable {Ω ι : Type*} [Fintype Ω] {μ : Law Ω} {T : Finset ι} {E : ι → Ω → Prop}

noncomputable def covSum (μ : Law Ω) (T : Finset ι) (E : ι → Ω → Prop) : ℝ :=
  ∑ i ∈ T, ∑ j ∈ T, (μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j))

private theorem mean_sum (μ : Law Ω) (T : Finset ι) (f : ι → Ω → ℝ) :
    μ.expect (fun x => ∑ i ∈ T, f i x) = ∑ i ∈ T, μ.expect (f i) := by
  unfold Law.expect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

private theorem mean_mul (μ : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expect (fun x => c * f x) = c * μ.expect f := by
  unfold Law.expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem mean_add (μ : Law Ω) (f g : Ω → ℝ) :
    μ.expect (fun x => f x + g x) = μ.expect f + μ.expect g := by
  simp only [Law.expect, mul_add, Finset.sum_add_distrib]

private theorem mean_sub (μ : Law Ω) (f g : Ω → ℝ) :
    μ.expect (fun x => f x - g x) = μ.expect f - μ.expect g := by
  simp only [Law.expect, mul_sub, Finset.sum_sub_distrib]

private theorem mean_const (μ : Law Ω) (c : ℝ) : μ.expect (fun _ => c) = c := by
  rw [Law.expect, ← Finset.sum_mul, μ.total, one_mul]

private theorem flag_inter (P Q : Prop) :
    Law.flag (P ∧ Q) = Law.flag P * Law.flag Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [Law.flag, hp, hq]

theorem frequency_variance (μ : Law Ω) (T : Finset ι) (E : ι → Ω → Prop) :
    μ.expect (fun x => ((∑ i ∈ T, μ.prob (E i)) - ∑ i ∈ T, Law.flag (E i x)) ^ 2) =
      covSum μ T E := by
  let Z := fun i x => μ.prob (E i) - Law.flag (E i x)
  have hpair (i j : ι) : μ.expect (fun x => Z i x * Z j x) =
      μ.prob (fun x => E i x ∧ E j x) - μ.prob (E i) * μ.prob (E j) := by
    have hexp (x : Ω) : Z i x * Z j x =
        Law.flag (E i x ∧ E j x) - μ.prob (E i) * Law.flag (E j x) -
          μ.prob (E j) * Law.flag (E i x) + μ.prob (E i) * μ.prob (E j) := by
      rw [flag_inter]
      unfold Z
      ring
    simp_rw [hexp, mean_add, mean_sub, mean_mul, mean_const]
    unfold Law.prob
    ring
  have hexp (x : Ω) :
      ((∑ i ∈ T, μ.prob (E i)) - ∑ i ∈ T, Law.flag (E i x)) ^ 2 =
        ∑ i ∈ T, ∑ j ∈ T, Z i x * Z j x := by
    rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp_rw [hexp, mean_sum, hpair]
  rfl

/-- A weighted count of events on a test event is close to its prediction
up to an absolute tolerance and a variance term. -/
theorem frequency_concentration (V : Ω → Prop) {w : ℝ} (hw : 0 ≤ w) :
    μ.prob V * ((w * ∑ i ∈ T, μ.prob (E i)) - 1 / 1000000) ≤
      w * (∑ i ∈ T, μ.prob (fun x => V x ∧ E i x)) + 1000000 * (w ^ 2 * covSum μ T E) := by
  let M := ∑ i ∈ T, μ.prob (E i)
  let N := fun x => ∑ i ∈ T, Law.flag (E i x)
  have hpoint (x : Ω) : (w * M - 1 / 1000000) * Law.flag (V x) ≤
      w * (∑ i ∈ T, Law.flag (V x ∧ E i x)) + 1000000 * (w ^ 2 * (M - N x) ^ 2) := by
    have ht : (∑ i ∈ T, Law.flag (V x ∧ E i x)) = Law.flag (V x) * N x := by
      simp only [flag_inter, N, Finset.mul_sum]
    rw [ht]
    by_cases hx : V x
    · rw [show Law.flag (V x) = 1 from if_pos hx, mul_one, one_mul]
      nlinarith only [sq_nonneg (w * (M - N x) - 1 / 2000000)]
    · rw [show Law.flag (V x) = 0 from if_neg hx, mul_zero, zero_mul, mul_zero, zero_add]
      exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hw 2) (sq_nonneg _))
  have hmean :
      μ.expect (fun x => (w * M - 1 / 1000000) * Law.flag (V x)) ≤
        μ.expect (fun x => w * (∑ i ∈ T, Law.flag (V x ∧ E i x)) +
          1000000 * (w ^ 2 * (M - N x) ^ 2)) :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x)
  rw [mean_mul, mean_add, mean_mul, mean_sum, mean_mul, mean_mul,
    mul_comm (w * M - 1 / 1000000)] at hmean
  rw [← frequency_variance]
  exact hmean

/-- Numerical conclusion after the covariance and excess estimates. -/
theorem frequency_sharp {q i v s : ℝ} (hq : 10 ^ 40 ≤ q) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hiv : v ≤ i)
    (hp : v * (9999 / 10000 - 1 / 1000000) ≤ s + 1000000 * (10 ^ 20 / q ^ 2))
    (hex : i - v + s ≤ 1 / (q - 1)) : i ≤ (101 / 100) / q := by
  have hq0 : 0 < q := by linarith only [hq]
  have hq1 : 0 < q - 1 := by linarith only [hq]
  have h1 : 1 / (q - 1) ≤ (1001 / 1000) / q := by
    field_simp
    linarith only [hq]
  have h2 : 1000000 * (10 ^ 20 / q ^ 2) ≤ (1 / 1000) / q := by
    field_simp
    linarith only [hq]
  have h3 : v * (999 / 1000) ≤ s + (1 / 1000) / q := by
    linarith only [hv, hp, h2]
  have h4 := hex.trans h1
  simp only [div_eq_mul_inv] at h3 h4 ⊢
  linarith only [hi, hiv, h3, h4]

end FunctionFieldLRC.Quadratic.LinearRange
