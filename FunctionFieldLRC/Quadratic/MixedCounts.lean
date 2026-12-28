import FunctionFieldLRC.Quadratic.FibreAverage

/-!
# Mixed moments with an indicator on the smaller class

A pointwise tangent bound keeps the second moment of the large class
restricted to times at which the small class is present.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
noncomputable section

variable {α Ω : Type*} {J Z : Finset α} {A B : α → Ω → Prop}
    {x : Ω} {s : ℝ}

def tests (J : Finset α) (A : α → Ω → Prop) (x : Ω) : ℝ := ∑ f ∈ J, flag (A f x)

theorem tests_nonneg (J : Finset α) (A : α → Ω → Prop) (x : Ω) :
    0 ≤ tests J A x := Finset.sum_nonneg fun _ _ => flag_nonneg _

open Classical in
theorem tests_card (J : Finset α) (A : α → Ω → Prop) (x : Ω) :
    tests J A x = ((J.filter fun f => A f x).card : ℝ) := by
  simp only [tests, flag, Finset.sum_boole]

theorem tests_diag (J : Finset α) (A : α → Ω → Prop) (x : Ω) :
    tests J A x ^ 2 - tests J A x =
      ∑ u ∈ J, ∑ v ∈ J, flag (A u x ∧ A v x ∧ u ≠ v) := by
  classical
  rw [sq, tests, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ (fun v =>
    flag (A u x ∧ A v x ∧ u ≠ v)) hu]
  simp only [flag_mul, and_self, ne_eq, not_true_eq_false, and_false]
  have h : flag False = 0 := by simp [flag]
  rw [h, zero_add, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp [(Finset.mem_erase.mp hv).1.symm]

variable [Fintype Ω]

theorem tests_switch (s : ℝ) :
    s * (∑ x, tests J A x * tests Z B x) =
      ∑ u ∈ J, ∑ v ∈ Z, s * (∑ x, flag (A u x ∧ B v x)) := by
  simp only [tests, Finset.sum_mul, Finset.mul_sum, flag_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def gated (J : Finset α) (A : α → Ω → Prop) (Z : Finset α) (B : α → Ω → Prop)
    (x : Ω) : ℝ := (tests Z B x ^ 2 - tests Z B x) * flag (∃ g ∈ J, A g x)

theorem tests_diag_bound {c : ℝ}
    (h : ∀ u ∈ J, ∀ v ∈ J, s * (∑ x, flag (A u x ∧ A v x ∧ u ≠ v)) ≤ c) :
    s * (∑ x, (tests J A x ^ 2 - tests J A x)) ≤ (J.card : ℝ) ^ 2 * c := by
  simp_rw [tests_diag]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ _u ∈ J, ∑ _v ∈ J, c := Finset.sum_le_sum fun u hu => by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum (h u hu)
    _ = _ := by simp [sq, mul_assoc]

theorem gated_bound {c : ℝ}
    (h : ∀ u ∈ Z, ∀ v ∈ Z,
      s * (∑ x, flag ((B u x ∧ B v x ∧ u ≠ v) ∧ ∃ g ∈ J, A g x)) ≤ c) :
    s * (∑ x, gated J A Z B x) ≤ (Z.card : ℝ) ^ 2 * c := by
  simp only [gated, tests_diag, Finset.sum_mul, flag_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ _u ∈ Z, ∑ _v ∈ Z, c := Finset.sum_le_sum fun u hu => by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_le_sum (h u hu)
    _ = _ := by simp [sq, mul_assoc]

omit [Fintype Ω] in
theorem mixed_pointwise {e : ℝ} (he : 0 ≤ e)
    (h : (∃ g ∈ J, A g x) → (∃ u ∈ Z, B u x) →
      tests J A x ≤ e ∧ tests Z B x ≤ e) :
    8 * (tests J A x * tests Z B x) ≤
      16 * (tests J A x ^ 2 - tests J A x) + gated J A Z B x + 17 * e := by
  classical
  have hd : 0 ≤ tests J A x ^ 2 - tests J A x := by
    rw [tests_diag]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => flag_nonneg _
  by_cases hj : ∃ g ∈ J, A g x
  · rw [gated, show flag (∃ g ∈ J, A g x) = 1 by simp [flag, hj], mul_one]
    by_cases hz : ∃ u ∈ Z, B u x
    · obtain ⟨h1, h2⟩ := h hj hz
      linarith only [sq_nonneg (4 * tests J A x - tests Z B x), h1, h2]
    · have hb : tests Z B x = 0 :=
        Finset.sum_eq_zero fun u hu => by simp [flag, show ¬ B u x from fun h => hz ⟨u,hu,h⟩]
      rw [hb]
      linarith only [hd, he]
  · have ha : tests J A x = 0 :=
      Finset.sum_eq_zero fun g hg => by simp [flag, show ¬ A g x from fun h => hj ⟨g,hg,h⟩]
    simp only [ha, gated, flag, if_neg hj]
    linarith only [he]


end
end FunctionFieldLRC.Quadratic.LinearRange
