import FunctionFieldLRC.LinearProjection

/-!
# Normalizing transitions by hit counts

A sample hitting at least t vertices gives each hit vertex one full
row of weight W times the sample weight before pair restrictions.
We bound the losses from samples with too few hits and from forbidden
pairs separately. No assumption that the sample weights sum to one
is needed.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange.MarkRow
noncomputable section

variable {α Ω : Type*} [Fintype Ω]

def mass (μ : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] : ℝ :=
  ∑ w, if E w then μ w else 0

def R (T : Finset α) (H : α → Ω → Prop) [∀ x w, Decidable (H x w)] (w : Ω) : ℕ :=
  (T.filter fun x => H x w).card

def P (T : Finset α) (μ : Ω → ℝ) (H : α → Ω → Prop) [∀ x w, Decidable (H x w)]
    (L : α → α → Prop) [DecidableRel L] (t W : ℝ) (x y : α) : ℝ :=
  ∑ w, if H x w ∧ H y w ∧ L x y ∧ t ≤ (R T H w : ℝ) then
    W * μ w / (R T H w : ℝ) else 0

private def full (T : Finset α) (μ : Ω → ℝ) (H : α → Ω → Prop) [∀ x w, Decidable (H x w)]
    (t W : ℝ) (x y : α) : ℝ :=
  ∑ w, if H x w ∧ H y w ∧ t ≤ (R T H w : ℝ) then
    W * μ w / (R T H w : ℝ) else 0

variable {T U : Finset α} {μ : Ω → ℝ} {H : α → Ω → Prop} [∀ x w, Decidable (H x w)]
  {L : α → α → Prop} [DecidableRel L] {t W : ℝ} {x y : α}

theorem nonneg (hμ : ∀ w, 0 ≤ μ w) (hW : 0 < W) : 0 ≤ P T μ H L t W x y := by
  refine Finset.sum_nonneg fun w _ => ?_
  split
  · exact div_nonneg (mul_nonneg hW.le (hμ w)) (by positivity)
  · exact le_rfl

theorem positive (hp : 0 < P T μ H L t W x y) :
    ∃ w, H x w ∧ H y w ∧ L x y ∧ t ≤ (R T H w : ℝ) := by
  by_contra h
  apply hp.not_ge
  refine Finset.sum_nonpos fun w _ => ?_
  rw [if_neg (fun hw => h ⟨w, hw⟩)]

theorem symm (hs : ∀ x y, L x y ↔ L y x) : P T μ H L t W x y = P T μ H L t W y x := by
  unfold P
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [hs x y, and_left_comm]

private theorem restrict_pair : P T μ H L t W x y =
    if L x y then full T μ H t W x y else 0 := by
  by_cases h : L x y <;> simp [P, full, h]

private theorem le_full (hμ : ∀ w, 0 ≤ μ w) (hW : 0 < W) :
    P T μ H L t W x y ≤ full T μ H t W x y := by
  rw [restrict_pair]
  split
  · exact le_rfl
  · refine Finset.sum_nonneg fun w _ => ?_
    split
    · exact div_nonneg (mul_nonneg hW.le (hμ w)) (by positivity)
    · exact le_rfl

private theorem full_row (ht : 0 < t) :
    ∑ y ∈ T, full T μ H t W x y =
      W * mass μ (fun w => H x w ∧ t ≤ (R T H w : ℝ)) := by
  unfold full mass
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hx : H x w
  · by_cases hr : t ≤ (R T H w : ℝ)
    · simp only [hx, hr, true_and, and_true, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change (R T H w : ℝ) * (W * μ w / (R T H w : ℝ)) = W * μ w
      exact mul_div_cancel₀ _ (ht.trans_le hr).ne'
    · simp [hr]
  · simp [hx]

theorem row (hμ : ∀ w, 0 ≤ μ w) (hW : 0 < W) (ht : 0 < t) :
    ∑ y ∈ T, P T μ H L t W x y ≤ W * mass μ (H x) := by
  refine (Finset.sum_le_sum fun y _ => le_full hμ hW).trans ?_
  rw [full_row ht]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) hW.le
  by_cases hx : H x w
  · simp only [hx, true_and, if_true]
    split
    · exact le_rfl
    · exact hμ w
  · simp [hx]

private theorem pair_cost (hμ : ∀ w, 0 ≤ μ w) (hW : 0 < W) (ht : 0 < t) :
    full T μ H t W x y ≤ W / t * mass μ (fun w => H x w ∧ H y w) := by
  unfold full mass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hx : H x w ∧ H y w
  · simp only [hx.1, hx.2, true_and, if_true]
    rw [div_mul_eq_mul_div]
    split
    next hr =>
      exact div_le_div_of_nonneg_left (mul_nonneg hW.le (hμ w)) ht hr
    next => exact div_nonneg (mul_nonneg hW.le (hμ w)) ht.le
  · simp [← and_assoc, hx]

private theorem mass_rows :
    ∑ x ∈ T, mass μ (H x) = ∑ w, ∑ x ∈ T, if H x w then μ w else 0 := by
  unfold mass
  rw [Finset.sum_comm]

private theorem cutoff (hμ : ∀ w, 0 ≤ μ w) (ht : 0 < t) :
    ∑ x ∈ T, mass μ (H x) ≤
      (∑ x ∈ T, mass μ (fun w => H x w ∧ t ≤ (R T H w : ℝ))) +
      t * mass μ (fun w => 0 < R T H w) := by
  rw [mass_rows, mass_rows, mass, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hr : t ≤ (R T H w : ℝ)
  · have hp : 0 < R T H w := by exact_mod_cast ht.trans_le hr
    simp only [hr, and_true, hp, if_true]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (hμ w))
  · simp only [hr, and_false, if_false, Finset.sum_const_zero, zero_add]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (R T H w : ℝ) * μ w ≤ t * (if 0 < R T H w then μ w else 0)
    by_cases hp : 0 < R T H w
    · rw [if_pos hp]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hr) (hμ w)
    · simp [Nat.eq_zero_of_not_pos hp]

theorem total (hμ : ∀ w, 0 ≤ μ w) (hW : 0 < W) (ht : 0 < t) :
    W * (∑ x ∈ T, mass μ (H x)) ≤
      (∑ x ∈ T, ∑ y ∈ T, P T μ H L t W x y) +
      W * t * mass μ (fun w => 0 < R T H w) +
      W / t * ∑ x ∈ T, ∑ y ∈ T, if L x y then 0 else
        mass μ (fun w => H x w ∧ H y w) := by
  refine (mul_le_mul_of_nonneg_left (cutoff hμ ht) hW.le).trans ?_
  rw [mul_add, ← mul_assoc W t, add_right_comm _ (W * t * _)]
  refine add_le_add_left ?_ _
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← full_row ht, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [restrict_pair]
  by_cases h : L x y
  · simp [h]
  · simp only [if_neg h, zero_add]
    exact pair_cost hμ hW ht

theorem sparse {E : Ω → Prop} [DecidablePred E]
    (hμ : ∀ w, 0 ≤ μ w) (hW : 0 < W) (ht : 0 < t) (_hU : U ⊆ T)
    (hone : ∀ w, ∀ y ∈ U, ∀ z ∈ U, H y w → H z w → y = z)
    (he : ∀ w, ∀ y ∈ U, H x w → H y w → E w) :
    ∑ y ∈ U, P T μ H L t W x y ≤ W / t * mass μ E := by
  refine (Finset.sum_le_sum fun y _ =>
    (le_full hμ hW).trans (pair_cost hμ hW ht)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hW.le ht.le)
  rw [mass_rows, mass]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let A := U.filter fun y => H x w ∧ H y w
  change (A.card : ℝ) * μ w ≤ if E w then μ w else 0
  by_cases hA : A.Nonempty
  · obtain ⟨y, hy⟩ := hA
    obtain ⟨hyU, hx, hyH⟩ := Finset.mem_filter.mp hy
    rw [if_pos (he w y hyU hx hyH)]
    have hc : A.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨haU, _, haH⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbU, _, hbH⟩ := Finset.mem_filter.mp hb
      exact hone w a haU b hbU haH hbH
    exact mul_le_of_le_one_left (hμ w) (by exact_mod_cast hc)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty, Nat.cast_zero, zero_mul]
    split
    · exact hμ w
    · exact le_rfl

end
end FunctionFieldLRC.Quadratic.LinearRange.MarkRow
