import FunctionFieldLRC.LinearProjection

/-!
# Symmetric pair weights and endpoint labels

Each positive pair has a label at each end. Averaging the two directed
costs uses the inequality a/b + b/a ≥ 2 and saves a factor of two over
charging only the endpoint with larger label weight. The argument also
allows a different budget for each label.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {α β ι : Type*} [DecidableEq β]

private theorem orient_pair {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) :
    2 * w ≤ a * (w / b) + b * (w / a) := by
  field_simp
  linarith only [sq_nonneg (a - b)]

private theorem orient_row (X : Finset α) (W : α → α → ℝ) (B : α → α → β)
    (D : α → Finset β) (p : α → β → ℝ) (x : α)
    (hW : ∀ y ∈ X, 0 ≤ W x y)
    (hB : ∀ y ∈ X, 0 < W x y → B x y ∈ D x) :
    (∑ y ∈ X, p x (B x y) * (W x y / p y (B y x))) =
      ∑ b ∈ D x, p x b * ∑ y ∈ X.filter (fun y => B x y = b), W x y / p y (B y x) := by
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm (s := D x)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rcases (hW y hy).eq_or_lt with he | hw
  · simp [← he]
  rw [Finset.sum_eq_single_of_mem (B x y) (hB y hy hw)]
  · rw [if_pos rfl]
  · intro b _ hne
    rw [if_neg (Ne.symm hne), mul_zero]

variable (X : Finset α) (W : α → α → ℝ) (B : α → α → β)
  (D : α → Finset β) (p : α → β → ℝ) {K : ℝ}
  (hs : ∀ x ∈ X, ∀ y ∈ X, W x y = W y x)
  (hW : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ W x y)
  (hB : ∀ x ∈ X, ∀ y ∈ X, 0 < W x y → B x y ∈ D x)
  (hp : ∀ x ∈ X, ∀ b ∈ D x, 0 ≤ p x b)
  (hpp : ∀ x ∈ X, ∀ y ∈ X, 0 < W x y → 0 < p x (B x y))

include hs hW hB hp hpp

/-- A label-dependent cost bound. Only the weighted average of the costs
at each endpoint must be bounded by K. -/
theorem mark_orient_cost (C : α → β → ℝ)
    (hc : ∀ x ∈ X, ∀ b ∈ D x,
      (∑ y ∈ X.filter (fun y => B x y = b), W x y / p y (B y x)) ≤ C x b)
    (hk : ∀ x ∈ X, (∑ b ∈ D x, p x b * C x b) ≤ K) :
    (∑ x ∈ X, ∑ y ∈ X, W x y) ≤ K * X.card := by
  let V := fun x y => p x (B x y) * (W x y / p y (B y x))
  have hv (x) (hx : x ∈ X) : (∑ y ∈ X, V x y) ≤ K := by
    unfold V
    rw [orient_row X W B D p x (hW x hx) (hB x hx)]
    refine (Finset.sum_le_sum fun b hb => ?_).trans (hk x hx)
    exact mul_le_mul_of_nonneg_left (hc x hx b hb) (hp x hx b hb)
  have htotal := Finset.sum_le_sum hv
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at htotal
  have hpair (x) (hx : x ∈ X) (y) (hy : y ∈ X) :
      2 * W x y ≤ V x y + V y x := by
    unfold V
    rw [← hs x hx y hy]
    rcases (hW x hx y hy).eq_or_lt with he | hw
    · simp [← he]
    exact orient_pair (hpp x hx y hy hw) (hpp y hy x hx ((hs x hx y hy) ▸ hw)) hw
  have h := Finset.sum_le_sum fun x hx => Finset.sum_le_sum (hpair x hx)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at h
  have hrev : (∑ x ∈ X, ∑ y ∈ X, V y x) = ∑ x ∈ X, ∑ y ∈ X, V x y := Finset.sum_comm
  rw [hrev] at h
  linarith only [h, htotal]

/-- Uniform endpoint budgets give a bound for the total pair weight. -/
theorem mark_orient (hK : 0 ≤ K)
    (hm : ∀ x ∈ X, (∑ b ∈ D x, p x b) ≤ 1)
    (hc : ∀ x ∈ X, ∀ b ∈ D x,
      (∑ y ∈ X.filter (fun y => B x y = b), W x y / p y (B y x)) ≤ K) :
    (∑ x ∈ X, ∑ y ∈ X, W x y) ≤ 2 * K * X.card := by
  refine (mark_orient_cost X W B D p hs hW hB hp hpp (fun _ _ => K) hc
    (K := K) ?_).trans ?_
  · intro x hx
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hK (hm x hx)
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Per-height budgets may be summed even when label probabilities are
normalized separately on each height. The two endpoint heights need
not coincide. -/
theorem mark_orient_heights [DecidableEq ι] (H : Finset ι) (h : β → ι) (C : ι → ℝ)
    (hh : ∀ x ∈ X, ∀ b ∈ D x, h b ∈ H)
    (hm : ∀ x ∈ X, ∀ i ∈ H, (∑ b ∈ (D x).filter (fun b => h b = i), p x b) ≤ 1)
    (hC : ∀ i ∈ H, 0 ≤ C i) (hk : (∑ i ∈ H, C i) ≤ K)
    (hc : ∀ x ∈ X, ∀ b ∈ D x,
      (∑ y ∈ X.filter (fun y => B x y = b), W x y / p y (B y x)) ≤ C (h b)) :
    (∑ x ∈ X, ∑ y ∈ X, W x y) ≤ K * X.card := by
  refine mark_orient_cost X W B D p hs hW hB hp hpp (fun _ b => C (h b)) hc ?_
  intro x hx
  rw [← Finset.sum_fiberwise_of_maps_to (hh x hx)]
  refine (Finset.sum_le_sum fun i hi => ?_).trans hk
  refine le_trans ?_ (mul_le_of_le_one_left (hC i hi) (hm x hx i hi))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [(Finset.mem_filter.mp hb).2]

/-- Global label probabilities and a summable height budget. Only the
heights of labels actually used by positive pairs need to belong to H. -/
theorem mark_orient_sum (H : Finset ι) (h : β → ι) (C : ι → ℝ)
    (hh : ∀ x ∈ X, ∀ y ∈ X, 0 < W x y → h (B x y) ∈ H)
    (hm : ∀ x ∈ X, (∑ b ∈ D x, p x b) ≤ 1)
    (hC : ∀ i ∈ H, 0 ≤ C i) (hk : (∑ i ∈ H, C i) ≤ K)
    (hc : ∀ x ∈ X, ∀ b ∈ D x,
      (∑ y ∈ X.filter (fun y => B x y = b), W x y / p y (B y x)) ≤ C (h b)) :
    (∑ x ∈ X, ∑ y ∈ X, W x y) ≤ 2 * K * X.card := by
  have hK := (Finset.sum_nonneg hC).trans hk
  refine mark_orient X W B D p hs hW hB hp hpp hK hm ?_
  intro x hx b hb
  by_cases hi : h b ∈ H
  · exact (hc x hx b hb).trans ((Finset.single_le_sum hC hi).trans hk)
  refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hK
  intro y hy
  obtain ⟨hy, he⟩ := Finset.mem_filter.mp hy
  have hz : W x y = 0 := (hW x hx y hy).eq_or_lt.elim Eq.symm fun hw =>
    False.elim (hi (he ▸ hh x hx y hy hw))
  rw [hz, zero_div]

end FunctionFieldLRC.Quadratic.LinearRange
