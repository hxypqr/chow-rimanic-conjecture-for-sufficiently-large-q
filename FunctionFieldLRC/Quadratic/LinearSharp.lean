import FunctionFieldLRC.Quadratic.MarkClose

/-!
# An explicit uniform slope and sharpness for Laurent times

All constants below are independent of the field, the speeds and k.
The bound is intended to be explicit, with no attempt at optimization.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial
noncomputable section
universe u

/-- The final descent on a minimum-degree regular model. -/
theorem uniform_descent :
    DescentStep.{u} (kernelCost (markCost relationCost)) := by
  have ha : 1 ≤ markCost relationCost :=
    le_trans (show 1 ≤ 10 ^ 60 + relationCost by omega) (Nat.le_add_right ..)
  exact descent_of_kernel ha (kernel_step_of_marking ha (marking_of_small small_relations))

def denominator (C : ℕ) : ℕ := 10 ^ 40 + (8200000000 + 4 * C * C)

theorem denominator_pos (C : ℕ) : 0 < denominator C := by
  unfold denominator
  positivity

private theorem exact_at_denominator {C : ℕ} (hC : 1 ≤ C) (h : DescentStep.{u} C)
    (F : Type u) [Field F] [Fintype F] (k : ℕ) (hk : 1 ≤ k)
    (hb : denominator C * k ≤ Fintype.card F) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k := by
  have hq : 10 ^ 40 ≤ Fintype.card F :=
    (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_right (denominator C) hk).trans hb)
  unfold denominator at hb
  rw [add_mul, add_mul] at hb
  by_cases hk' : k = 1
  · subst k
    rw [coveringNumber_one]
    simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
  by_contra hbad
  have h2 : 2 ≤ k := by omega
  obtain ⟨D,S,ho⟩ := exists_obstruction h2 (by omega) hbad
  obtain ⟨d,hd,hmin⟩ := exists_minimum_data h2 ho hq (by omega)
  have hlin : 4 * C * C * k ≤ Fintype.card F := by omega
  obtain ⟨hlo,e,he,he'⟩ := h F k D d S hq (by omega) hlin hd
  exact (descent_arithmetic hC hk hlin hlo he').not_ge (hmin e he)

def explicitDenominator : ℕ := denominator (kernelCost (markCost relationCost))

def explicitSlope : ℝ := (explicitDenominator : ℝ)⁻¹

theorem explicitDenominator_pos : 0 < explicitDenominator := denominator_pos _

theorem explicitSlope_pos : 0 < explicitSlope :=
  inv_pos.mpr (Nat.cast_pos.mpr explicitDenominator_pos)

theorem exact_linear_bound (F : Type u) [Field F] [Fintype F] (k : ℕ) (hk : 1 ≤ k)
    (hb : explicitDenominator * k ≤ Fintype.card F) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k := by
  have aux (A : ℕ) : 1 ≤ kernelCost (markCost A) := by
    unfold kernelCost markCost
    omega
  exact exact_at_denominator (aux _) uniform_descent F k hk hb

theorem exact_linear_slope (F : Type u) [Field F] [Fintype F] (k : ℕ) (hk : 1 ≤ k)
    (hb : (k : ℝ) ≤ explicitSlope * (Fintype.card F : ℝ)) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k := by
  apply exact_linear_bound F k hk
  rw [explicitSlope, le_inv_mul_iff₀ (Nat.cast_pos.mpr explicitDenominator_pos)] at hb
  exact_mod_cast hb

/-- Laurent-series statement with both directions of sharpness. The lower
bound has no degree condition and allows the threshold distance itself. -/
theorem sharp_laurent_threshold (F : Type u) [Field F] [Fintype F] (k : ℕ) (hk : 1 ≤ k)
    (hb : (k : ℝ) ≤ explicitSlope * (Fintype.card F : ℝ)) :
    (∀ S : Finset F[X], (∀ f ∈ S, f ≠ 0) →
      S.card < ∑ i ∈ Finset.range (k + 1), Fintype.card F ^ i →
      ∃ α : LaurentSeries F, IsTime α ∧
        ∀ f ∈ S, 1 / (Fintype.card F : ℝ) ^ k ≤ fracNorm (Fintype.card F) (α * speed f)) ∧
    (∃ S : Finset F[X], NormCover (Fintype.card F) k S ∧ (∀ f ∈ S, f.Monic) ∧
      S.card = ∑ i ∈ Finset.range (k + 1), Fintype.card F ^ i) := by
  have heq := exact_linear_slope F k hk hb
  constructor
  · intro S hS hn
    by_contra! h
    have hc : NormCover (Fintype.card F) k S := ⟨hS,h⟩
    exact hn.not_ge (heq.ge.trans (coveringNumber_le_card hc))
  · exact ⟨standardCover F k, standardCover_normCover F k,
      fun _ hf => ((mem_standardCover F).mp hf).1, card_standardCover F k⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
