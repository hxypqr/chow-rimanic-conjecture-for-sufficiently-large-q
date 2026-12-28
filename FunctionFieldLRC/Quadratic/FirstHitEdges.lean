import FunctionFieldLRC.Quadratic.Issue

/-!
# The conditional edge estimate, in integer counts

The edge set can be any directed subset of J × J. We extend only the
nonnegative error terms to the whole square.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]} {g h : F[X]}
    {E : Finset (F[X] × F[X])}

theorem badMass_total (hS : FamilyInDegree D S) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ f ∈ J, Outside k W f) :
    ∑ g ∈ J, ∑ h ∈ J, badMass D k W J idx g h ≤ size (baseSpace D k W) * totalExcess D k S := by
  have hf : FamilyInDegree D J := fun f h => hS _ (hJ h)
  apply le_trans (Finset.sum_le_sum (fun g hg => badMass_row hf hi hg (ho g hg)))
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (sum_deletionEvent_le D k idx (fun _ _ => True) hJ)

open scoped Classical in
theorem pair_bound (hk : 0 < k) (hJ : FamilyInDegree D J)
    (hi : Set.InjOn idx (J : Set F[X])) (hg : g ∈ J) (hh : h ∈ J) (hw : Outside k W g) :
    joint (baseSpace D k W) (first D k J idx g) (first D k J idx h) * Fintype.card F ^ k ≤
      size (baseSpace D k W) * Fintype.card F ^ D +
      (badMass D k W J idx g h + badMass D k W J idx h g) * Fintype.card F ^ k +
      (if g = h then size (baseSpace D k W) * Fintype.card F ^ D *
        Fintype.card F ^ (k - 1) else 0) := by
  obtain ⟨hg0, hdg⟩ := hJ _ hg
  obtain ⟨hh0, hdh⟩ := hJ _ hh
  by_cases he : g = h
  · subst h
    rw [if_pos rfl]
    exact le_add_left (joint_diagonal_le hg0 hdg hk hw)
  rw [if_neg he, add_zero]
  by_cases hm : meets k W g h
  · apply le_add_left
    apply Nat.mul_le_mul_right
    have hne : idx g ≠ idx h := fun hi' => he (hi hg hh hi')
    unfold badMass
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [if_pos (show idx g < idx h ∧ meets k W h g from ⟨hlt, meets_symm hm⟩), joint_swap]
      exact Nat.le_add_left _ _
    · rw [if_pos ⟨hlt, hm⟩]
      exact Nat.le_add_right _ _
  · exact le_add_right (joint_independent_le hg0 hdg hh0 hdh hm)

theorem edge_count (hk : 0 < k) (hS : FamilyInDegree D S) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g)
    (hE : E ⊆ J ×ˢ J) :
    (∑ r ∈ E, joint (baseSpace D k W) (first D k J idx r.1) (first D k J idx r.2)) *
        Fintype.card F ^ k ≤
      size (baseSpace D k W) * (E.card * Fintype.card F ^ D +
        2 * totalExcess D k S * Fintype.card F ^ k +
        J.card * Fintype.card F ^ D * Fintype.card F ^ (k - 1)) := by
  classical
  let U := baseSpace D k W
  let q := Fintype.card F
  let B := badMass D k W J idx
  let L := size U * q ^ D * q ^ (k - 1)
  let T (r : F[X] × F[X]) := (B r.1 r.2 + B r.2 r.1) * q ^ k + if r.1 = r.2 then L else 0
  have herr : ∑ r ∈ E, T r ≤ 2 * (size U * totalExcess D k S) * q ^ k + J.card * L := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ => Nat.zero_le _))
    unfold T
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_product, Finset.sum_product, Finset.sum_product]
    apply Nat.add_le_add
    · apply Nat.mul_le_mul_right
      rw [two_mul]
      apply Nat.add_le_add (badMass_total hS hJ hi ho)
      rw [Finset.sum_comm]
      exact badMass_total hS hJ hi ho
    · simp [Finset.sum_ite_eq]
  rw [Finset.sum_mul]
  have hj : FamilyInDegree D J := fun f hf => hS _ (hJ hf)
  calc
    _ ≤ ∑ r ∈ E, (size U * q ^ D + T r) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hg, hh⟩ := Finset.mem_product.mp (hE hr)
      unfold T
      rw [← add_assoc]
      exact pair_bound hk hj hi hg hh (ho _ hg)
    _ ≤ E.card * (size U * q ^ D) + (2 * (size U * totalExcess D k S) * q ^ k + J.card * L) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      exact Nat.add_le_add_left herr _
    _ = _ := by unfold L U q; ring

omit [Fintype F] in
theorem joint_square [Finite F] (D k : ℕ) (W : Submodule F F[X])
    (hi : Set.InjOn idx (J : Set F[X])) :
    (∑ r ∈ J ×ˢ J, joint (baseSpace D k W) (first D k J idx r.1) (first D k J idx r.2)) =
      joint (baseSpace D k W) (hitSome D k J) (hitSome D k J) := by
  let U := baseSpace D k W
  have hf (A : CoeffSpace F (D + k) → Prop) :
      ∑ h ∈ J, joint U A (first D k J idx h) = joint U A (hitSome D k J) := by
    rw [joint_disjoint_sum U _ J (first D k J idx)
      (fun _ _ _ _ hne _ hx hy => first_disjoint hi hne hx hy)]
    exact congrArg (joint U A) (funext fun _ => propext (hitSome_iff idx).symm)
  rw [Finset.sum_product]
  apply Eq.trans _ (hf (hitSome D k J))
  apply Finset.sum_congr rfl
  intro g _
  exact (hf (first D k J idx g)).trans (joint_swap _ _ _)

theorem joint_square_upper (hk : 0 < k) (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) :
    joint (baseSpace D k W) (hitSome D k J) (hitSome D k J) * Fintype.card F ^ k ≤
      size (baseSpace D k W) * (J.card ^ 2 * Fintype.card F ^ D +
        2 * ((S.card - Fintype.card F ^ k) * Fintype.card F ^ D) * Fintype.card F ^ k +
        J.card * Fintype.card F ^ D * Fintype.card F ^ (k - 1)) := by
  have h := edge_count hk hS.1 hJ hi ho (Finset.Subset.refl (J ×ˢ J))
  rwa [joint_square D k W hi, Finset.card_product, ← sq, totalExcess_eq hS] at h

end
end FunctionFieldLRC.Quadratic.LinearRange
