import FunctionFieldLRC.Quadratic.Association

/-!
# A second-moment sieve with independence on unions of two supports

We sum the unnormalized products of centered indicators. On the sifted
event their sum is the desired denominator. Orthogonality shows its second
moment is at most that same denominator, since each diagonal variance
has the extra factors 1 - p. No division by a prime probability is needed.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Association Association.Law

variable {Ω I : Type*} [Fintype Ω]

private theorem rough_expect_flags (μ : Law Ω) (S : Finset I)
    (p : I → ℝ) (E : I → Ω → Prop)
    (h : ∀ U ⊆ S, μ.prob (fun w => ∀ i ∈ U, E i w) = ∏ i ∈ U, p i)
    (f : I → ℝ → ℝ) :
    μ.expect (fun w => ∏ i ∈ S, f i (flag (E i w))) =
      ∏ i ∈ S, ((f i 1 - f i 0) * p i + f i 0) := by
  classical
  have ha (i : I) (w : Ω) : f i (flag (E i w)) =
      (f i 1 - f i 0) * flag (E i w) + f i 0 := by
    by_cases hw : E i w <;> simp [flag, hw]
  unfold expect
  simp_rw [ha, Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hu := h U (Finset.mem_powerset.mp hU)
  simp_rw [Finset.prod_mul_distrib, prod_flag]
  rw [← hu]
  unfold prob expect
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

private noncomputable def roughCentered (p : I → ℝ) (E : I → Ω → Prop)
    (A : Finset I) (w : Ω) : ℝ :=
  ∏ i ∈ A, (p i - flag (E i w))

variable [DecidableEq I]

private theorem rough_covariance (μ : Law Ω) (A B : Finset I)
    (p : I → ℝ) (E : I → Ω → Prop)
    (h : ∀ U ⊆ A ∪ B, μ.prob (fun w => ∀ i ∈ U, E i w) = ∏ i ∈ U, p i) :
    μ.expect (fun w => roughCentered p E A w * roughCentered p E B w) =
      if A = B then ∏ i ∈ A, (p i * (1 - p i)) else 0 := by
  let f := fun (i : I) (z : ℝ) =>
    (if i ∈ A then p i - z else 1) * (if i ∈ B then p i - z else 1)
  have hf (w) : roughCentered p E A w * roughCentered p E B w =
      ∏ i ∈ A ∪ B, f i (flag (E i w)) := by
    unfold f roughCentered
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
      Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right]
  simp_rw [hf]
  rw [rough_expect_flags μ (A ∪ B) p E h f]
  split
  · rename_i he
    subst B
    rw [Finset.union_idempotent]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [f, hi]
    ring
  · rename_i hne
    by_cases hab : A ⊆ B
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp (fun hba => hne (Finset.Subset.antisymm hab hba))
      apply Finset.prod_eq_zero (Finset.mem_union_right A hi)
      simp [f, hi, hi']
    · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hab
      apply Finset.prod_eq_zero (Finset.mem_union_left B hi)
      simp [f, hi, hi']

private theorem rough_second_moment (μ : Law Ω) (T : Finset (Finset I))
    (p : I → ℝ) (E : I → Ω → Prop)
    (h : ∀ A ∈ T, ∀ B ∈ T, ∀ U ⊆ A ∪ B,
      μ.prob (fun w => ∀ i ∈ U, E i w) = ∏ i ∈ U, p i) :
    μ.expect (fun w => (∑ A ∈ T, roughCentered p E A w) ^ 2) ≤
      ∑ A ∈ T, ∏ i ∈ A, p i := by
  unfold expect
  simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun A hA => ?_
  rw [Finset.sum_comm]
  change (∑ B ∈ T, μ.expect (fun w => roughCentered p E A w * roughCentered p E B w)) ≤ _
  rw [Finset.sum_eq_single_of_mem A hA]
  · rw [rough_covariance μ A A p E (h A hA A hA), if_pos rfl]
    have hp (i) (hi : i ∈ A) : 0 ≤ p i ∧ p i ≤ 1 := by
      have he : μ.prob (E i) = p i := by
        simpa using h A hA A hA {i} (Finset.singleton_subset_iff.mpr (Finset.mem_union_left A hi))
      rw [← he]
      have hn (F : Ω → Prop) : 0 ≤ μ.prob F :=
        μ.expect_nonneg (by intro w; unfold flag; split <;> norm_num)
      refine ⟨hn _, ?_⟩
      exact sub_nonneg.mp ((μ.prob_not (E i)) ▸ hn (fun w => ¬ E i w))
    exact Finset.prod_le_prod (fun i hi => mul_nonneg (hp i hi).1 (sub_nonneg.mpr (hp i hi).2))
      (fun i hi => mul_le_of_le_one_right (hp i hi).1 (sub_le_self _ (hp i hi).1))
  · intro B hB hne
    rw [rough_covariance μ A B p E (h A hA B hB), if_neg (Ne.symm hne)]

/-- A Selberg-type bound. Independence is needed only on the subsets
of a union of two members of the given family of supports. -/
theorem rough_orthogonal (μ : Law Ω) (T : Finset (Finset I))
    (p : I → ℝ) (E : I → Ω → Prop) (R : Ω → Prop)
    (h : ∀ A ∈ T, ∀ B ∈ T, ∀ U ⊆ A ∪ B,
      μ.prob (fun w => ∀ i ∈ U, E i w) = ∏ i ∈ U, p i)
    (hR : ∀ w, R w → ∀ A ∈ T, ∀ i ∈ A, ¬ E i w) :
    μ.prob R * (∑ A ∈ T, ∏ i ∈ A, p i) ≤ 1 := by
  let D := ∑ A ∈ T, ∏ i ∈ A, p i
  let X := fun w => ∑ A ∈ T, roughCentered p E A w
  have hM : μ.expect (fun w => (X w) ^ 2) ≤ D := rough_second_moment μ T p E h
  have hD : 0 ≤ D := (μ.expect_nonneg (fun w => sq_nonneg (X w))).trans hM
  change μ.prob R * D ≤ 1
  rcases hD.eq_or_lt with he | hd
  · rw [← he, mul_zero]
    norm_num
  have hx (w) (hw : R w) : X w = D := by
    refine Finset.sum_congr rfl fun A hA => Finset.prod_congr rfl fun i hi => ?_
    simp [flag, hR w hw A hA i hi]
  apply le_of_mul_le_mul_right _ hd
  rw [one_mul, mul_assoc, ← sq]
  refine le_trans ?_ hM
  unfold prob expect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg w)
  by_cases hw : R w
  · simp [flag, hw, hx w hw]
  · simp [flag, hw, sq_nonneg]

end FunctionFieldLRC.Quadratic.LinearRange
