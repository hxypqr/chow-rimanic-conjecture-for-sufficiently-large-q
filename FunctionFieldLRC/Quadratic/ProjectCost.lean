import FunctionFieldLRC.LinearQuadratic

/-!
# Counting directions with several rational ratios

An extension of a fixed core test has to hit the family. If the core
misses, the active outer weights have sum almost one. Each class of
equal rational ratios leaves a positive probability of a miss. This
forces collisions with different classes.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable {ι Ω : Type*} [Fintype Ω]

theorem prob_miss_le_rest (μ : Association.Law Ω) (E : ι → Ω → Prop)
    {R T : Finset ι} (hw : ∀ x, ∃ i ∈ R, E i x) {w : ι → ℝ}
    (hb : ∀ i ∈ R, μ.prob (E i) ≤ w i) [DecidableEq ι] :
    μ.prob (fun x => ∀ i ∈ T, ¬ E i x) ≤ ∑ i ∈ R \ T, w i := by
  classical
  apply le_trans _ (Finset.sum_le_sum (s := R \ T) (fun i hi =>
    hb i (Finset.mem_sdiff.mp hi).1))
  unfold Association.Law.prob Association.Law.expect
  rw [Finset.sum_comm (s := R \ T)]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  dsimp only
  obtain ⟨i, hi, hx⟩ := hw x
  by_cases h : ∀ j ∈ T, ¬ E j x
  · have hm : i ∈ R \ T := Finset.mem_sdiff.mpr ⟨hi, fun ht => h i ht hx⟩
    apply le_trans _ (Finset.single_le_sum
      (f := fun j => Association.Law.flag (E j x))
      (fun j _ => by unfold Association.Law.flag; split <;> norm_num) hm)
    rw [Association.Law.flag_eq, if_pos h, Association.Law.flag_eq, if_pos hx]
  · rw [Association.Law.flag_eq, if_neg h]
    exact Finset.sum_nonneg fun j _ => by unfold Association.Law.flag; split <;> norm_num

theorem cross_cost {T : Finset ι} {w : ι → ℝ} {L : ι → ι → Prop} [DecidableRel L]
    (hpos : ∀ i ∈ T, 0 ≤ w i) (h1 : 9 / 10 ≤ ∑ i ∈ T, w i)
    (h2 : (∑ i ∈ T, w i) ≤ 2 → ∀ i ∈ T, 1 / 200 ≤ ∑ j ∈ T, if L i j then w j else 0) :
    1 ≤ 3 / 4 * (∑ i ∈ T, w i) +
      100 * (∑ i ∈ T, ∑ j ∈ T, if L i j then w i * w j else 0) := by
  by_cases h : (∑ i ∈ T, w i) ≤ 2
  · have h3 := Finset.sum_le_sum fun i (hi : i ∈ T) =>
      mul_le_mul_of_nonneg_left (h2 h i hi) (hpos i hi)
    rw [← Finset.sum_mul] at h3
    simp only [Finset.mul_sum, mul_ite, mul_zero] at h3
    linarith
  · have ht : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, if L i j then w i * w j else 0 :=
      Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
        ite_nonneg (mul_nonneg (hpos i hi) (hpos j hj)) le_rfl
    linarith


end
end FunctionFieldLRC.Quadratic.LinearRange
