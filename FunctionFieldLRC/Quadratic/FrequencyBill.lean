import FunctionFieldLRC.Quadratic.FrequencyLaw

/-!
# Paying for the intersection with the inner family

On a hit of I, every further hit in T contributes to the excess.
The argument also counts the excess already present in I.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {N C : ℕ} {T : Finset F[X]}

open Classical in
theorem joint_excess (hI : I ⊆ S) (hT : T ⊆ S \ I) (D k : ℕ) :
    totalExcess D k I + (∑ f ∈ T, Nat.card {x // hitSome D k I x ∧ InKernel D k f x}) ≤
      totalExcess D k S := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, totalExcess]
  rw [Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hu : coveringMultiplicity D k I x + coveringMultiplicity D k T x ≤
      coveringMultiplicity D k S x := by
    have hdis : Disjoint I T := Finset.disjoint_left.mpr fun f hi ht =>
      (Finset.mem_sdiff.mp (hT ht)).2 hi
    have hsub := Finset.union_subset hI (hT.trans Finset.sdiff_subset)
    unfold coveringMultiplicity
    rw [← Finset.card_union_of_disjoint
      (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ← Finset.filter_union]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  by_cases h : hitSome D k I x
  · simp only [h, true_and]
    rw [← Finset.card_filter]
    have hp : 0 < coveringMultiplicity D k I x := by
      obtain ⟨f,hf,hx⟩ := h
      exact Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨hf,hx⟩⟩
    unfold coveringMultiplicity at *
    omega
  · simp only [h, false_and, if_false, Finset.sum_const_zero]
    omega

open Classical in
theorem joint_budget (h : NearCover D k N C S)
    (hN : N ≤ projectiveThreshold (Fintype.card F) k)
    (hI : I ⊆ S) (hT : T ⊆ S \ I) :
    let μ := coeffLaw F (D + k)
    (I.card : ℝ) / (Fintype.card F : ℝ)^k - μ.prob (hitSome D k I) +
      (∑ f ∈ T, μ.prob (fun x => hitSome D k I x ∧ InKernel D k f x)) ≤
        1 / ((Fintype.card F : ℝ) - 1) := by
  classical
  dsimp only
  have hd : FamilyInDegree D I := fun f hf => h.degree _ (hI hf)
  have hj := (joint_excess hI hT D k).trans h.excess
  have hi := hitSome_card_add_excess k hd
  have hk : 1 < Fintype.card F := Fintype.one_lt_card
  have hq : (1:ℝ) < Fintype.card F := by exact_mod_cast hk
  have hb := size_excess_mul_le hk.le hN
  have hb' : (↑(N - Fintype.card F ^ k : ℕ) : ℝ) * ((Fintype.card F : ℝ) - 1) ≤
      (Fintype.card F : ℝ)^k := by
    rw [show (Fintype.card F : ℝ) - 1 = ↑(Fintype.card F - 1 : ℕ) by
      rw [Nat.cast_sub hk.le, Nat.cast_one]]
    exact_mod_cast hb.trans (Nat.sub_le _ _)
  simp only [coeffLaw_prob]
  rw [← Finset.sum_div, ← mul_div_mul_right (I.card : ℝ) _ (by positivity :
      (Fintype.card F : ℝ)^D ≠ 0), mul_comm (_ ^ k), ← pow_add, ← sub_div, ← add_div]
  have hi' : (I.card : ℝ) * (Fintype.card F : ℝ)^D -
      Nat.card {x // hitSome D k I x} = (totalExcess D k I : ℝ) := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact_mod_cast hi.symm
  rw [hi']
  refine (div_le_div_of_nonneg_right (b := ((N - Fintype.card F ^ k : ℕ) : ℝ) *
    (Fintype.card F : ℝ)^D) (by exact_mod_cast hj) (by positivity)).trans ?_
  rw [pow_add, mul_comm (_ ^ D), mul_div_mul_right _ _ (by positivity)]
  rwa [div_le_div_iff₀ (by positivity) (by linarith), one_mul]

end
end FunctionFieldLRC.Quadratic.LinearRange
