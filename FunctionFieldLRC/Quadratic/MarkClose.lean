import FunctionFieldLRC.Quadratic.MarkUniform
import FunctionFieldLRC.Quadratic.MarkGroup

/-!
# Summing the positive low-degree relations

The constant is absolute. It bounds the per-type losses and guarantees
that the terminal degree lies in the uniform range of the label estimates.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
noncomputable section

universe u

def relationCost : ℕ := 10 ^ 1010 + ⌈Real.exp (10 ^ 1000)⌉₊

set_option exponentiation.threshold 4096 in
theorem small_relations : SmallRelationStep.{u} relationCost := by
  classical
  intro F _ _ k D N J S C G ν b f hJ hjk _ hD _ hlin _ _ hs ht hf
  have hbase : 10 ^ 1010 ≤ relationCost := Nat.le_add_right ..
  have hbig := (Nat.mul_le_mul_right k hbase).trans hlin
  have hk : 2 ≤ k := hJ.trans hjk
  have hD' : 10 ^ 1000 * D ≤ Fintype.card F ^ 2 := by
    have hp := Nat.pow_le_pow_left hbig 2
    rw [mul_pow] at hp
    refine (Nat.mul_le_mul_left _ hD).trans (le_trans ?_ hp)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  have hc : Real.exp (10 ^ 1000) ≤ (relationCost : ℝ) :=
    (Nat.le_ceil (Real.exp (10 ^ 1000))).trans (Nat.cast_le.mpr
      (Nat.le_add_left ⌈Real.exp (10 ^ 1000)⌉₊ (10 ^ 1010)))
  refine le_trans (smallSum_of_budget (J := J) hs ht hf hjk
    (K := Real.exp (10 ^ 1000) * (1 + (D : ℝ) / Fintype.card F)) (by positivity) ?_) ?_
  · intro x a Z row hne h r he hek hop
    exact uniform_label_bound row ht hs hD'
      ((Nat.mul_le_mul_right k (by norm_num)).trans hbig) hk hf rfl he hek hne hop
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

theorem function_field_linear_threshold : LinearThreshold.{u} :=
  linear_of_small small_relations

theorem function_field_real_slope :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      1 ≤ k → (k : ℝ) ≤ c * (Fintype.card F : ℝ) →
        coveringNumber F k = projectiveThreshold (Fintype.card F) k :=
  slope_of_small small_relations

end
end FunctionFieldLRC.Quadratic.LinearRange
