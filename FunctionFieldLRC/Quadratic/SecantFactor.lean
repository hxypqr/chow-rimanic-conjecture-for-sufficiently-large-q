import FunctionFieldLRC.LinearProjection

/-!
# Removing inactive primes in the external point test

Inclusion-exclusion factors through the set J of prime labels that
change the residual height. All other prime labels give a common
multiplicative factor, even if the ambient degree is large.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
open Association Association.Law
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I J : Finset F[X]}
    {x z f g : F[X]}

variable {Ω ι : Type*} [Fintype Ω]

theorem prob_avoid_inside (μ : Law Ω) (A : Ω → Prop) (s : Finset ι) (E : ι → Ω → Prop) :
    μ.prob (fun x => A x ∧ ∀ j ∈ s, ¬ E j x) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card *
        μ.prob (fun x => A x ∧ ∀ j ∈ t, E j x) := by
  classical
  unfold Law.prob Law.expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := s.powerset)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x
  · simp only [hx, true_and]
    have he : Law.flag (∀ j ∈ s, ¬ E j x) =
        ∏ j ∈ s, (1 - Law.flag (E j x)) := by
      rw [← prod_flag]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : E j x <;> simp [flag_eq, hj]
    rw [he, Finset.prod_sub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [prod_flag]
    simp only [Finset.prod_const_one, mul_one]
    ring
  · simp [hx, flag_eq]

theorem avoid_factor [DecidableEq ι] (s J : Finset ι) (d : ι → ℕ) (p : ℝ) (G : Finset ι → ℝ)
    (h : J ⊆ s) :
    (∑ t ∈ s.powerset, (-1 : ℝ)^t.card * p ^ (∑ j ∈ t, d j) * G (t ∩ J)) =
    (∏ j ∈ s \ J, (1 - p^d j)) *
      (∑ t ∈ J.powerset, (-1 : ℝ)^t.card * p ^ (∑ j ∈ t, d j) * G t) := by
  classical
  suffices hh : ∀ R : Finset ι, Disjoint R J →
      (∑ t ∈ (R ∪ J).powerset, (-1 : ℝ)^t.card * p ^ (∑ j ∈ t, d j) * G (t ∩ J)) =
      (∏ j ∈ R, (1 - p^d j)) *
        (∑ t ∈ J.powerset, (-1 : ℝ)^t.card * p ^ (∑ j ∈ t, d j) * G t) by
    simpa only [Finset.sdiff_union_of_subset h] using hh (s \ J) Finset.sdiff_disjoint
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.empty_union, Finset.prod_empty, one_mul]
    exact Finset.sum_congr rfl fun t ht => by
      rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp ht)]
  | @insert a R ha ih =>
    intro had
    obtain ⟨haj,hr⟩ := Finset.disjoint_insert_left.mp had
    have hn : a ∉ R ∪ J := by simp [ha, haj]
    rw [Finset.insert_union, Finset.sum_powerset_insert hn, Finset.prod_insert ha,
      mul_assoc, ← ih hr, sub_mul, one_mul, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun he => hn (Finset.mem_powerset.mp ht he)
    have hi : insert a t ∩ J = t ∩ J := by
      ext j
      by_cases he : j = a <;> simp [he, haj]
    rw [hi, Finset.card_insert_of_notMem hat, Finset.sum_insert hat, pow_add, pow_add]
    ring

theorem avoid_base (μ : Law Ω) (A : Ω → Prop) (s : Finset ι) (E : ι → Ω → Prop)
    (d : ι → ℕ) (p b : ℝ)
    (hb : ∀ t ⊆ s, μ.prob (fun x => A x ∧ ∀ j ∈ t, E j x) = b * p ^ (∑ j ∈ t, d j)) :
    μ.prob (fun x => A x ∧ ∀ j ∈ s, ¬ E j x) = b * ∏ i ∈ s, (1 - p^d i) := by
  classical
  rw [prob_avoid_inside, Finset.prod_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [hb t (Finset.mem_powerset.mp ht), ← Finset.prod_pow_eq_pow_sum]
  simp only [Finset.prod_const_one]
  ring

theorem avoid_inside_split [DecidableEq ι] (μ : Law Ω) (A : Ω → Prop) (s J : Finset ι)
    (E : ι → Ω → Prop) (d : ι → ℕ) (p b : ℝ) (hJ : J ⊆ s) (G : Finset ι → ℕ)
    (hb : ∀ t ⊆ s, μ.prob (fun x => A x ∧ ∀ j ∈ t, E j x) =
      b * p ^ ((∑ j ∈ t, d j) + G (t ∩ J))) :
    μ.prob (fun x => A x ∧ ∀ j ∈ s, ¬ E j x) =
      b * (∏ j ∈ s \ J, (1 - p^d j)) *
        (∑ t ∈ J.powerset, (-1 : ℝ)^t.card * p ^ ((∑ j ∈ t, d j) + G t)) := by
  rw [prob_avoid_inside]
  simp_rw [pow_add, ← mul_assoc]
  rw [mul_assoc b, ← avoid_factor s J d p (fun t => p ^ G t) hJ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [hb t (Finset.mem_powerset.mp ht), pow_add]
  ring

/-- The restricted alternating sum is at most the mass of the joint base event. -/
theorem avoid_inside_le (μ : Law Ω) (A : Ω → Prop) (s : Finset ι) (E : ι → Ω → Prop) :
    μ.prob (fun x => A x ∧ ∀ j ∈ s, ¬ E j x) ≤ μ.prob A := by
  unfold Law.prob Law.expect
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
  classical
  dsimp only
  rw [Law.flag_eq, Law.flag_eq]
  split_ifs <;> norm_num
  tauto

end
end FunctionFieldLRC.Quadratic.LinearRange
