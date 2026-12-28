import FunctionFieldLRC.Quadratic.Miss

/-!
# Lower bounds for a family missing part of the ambient space

An exceptional vector can appear in either coordinate of an ordered pair.
Each of these two error terms counts one fibre per missing vector.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Cleaning BlockIntersection

variable {F : Type*} [Field F] {D k N : ℕ} {T I J : Finset F[X]}
    {W : Submodule F F[X]}

/-- Charge a bad pair to a failure of `B` in one of its two coordinates. -/
theorem joint_near_miss [Finite F] {n : ℕ} (U : Submodule F (CoeffSpace F n))
    (A B C : CoeffSpace F n → Prop)
    (h : ∀ x y, agrees U x y → A x → B x → B y → C x ∧ C y) :
    size U * Nat.card {x // A x} ≤
      2 * size U * Nat.card {x // ¬ B x} + joint U C C := by
  classical
  letI := Fintype.ofFinite F
  calc
    _ = joint U A (fun _ => True) := (joint_univ_right U A).symm
    _ ≤ joint U (fun x => ¬ B x) (fun _ => True) +
        joint U (fun _ => True) (fun x => ¬ B x) + joint U C C := by
      simp only [joint_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      rintro ⟨x, y⟩ _
      by_cases ha : agrees U x y ∧ A x
      · by_cases hx : B x
        · by_cases hy : B y
          · obtain ⟨hc, hd⟩ := h x y ha.1 ha.2 hx hy
            simp [ha.1, ha.2, hx, hy, hc, hd]
          · simp [ha.1, ha.2, hx, hy]
        · rw [if_pos ⟨ha.1, ha.2, trivial⟩, if_pos ⟨ha.1, hx, trivial⟩]
          exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      · simp [ha]
    _ = _ := by
      rw [joint_swap U (fun _ => True), joint_univ_right, two_mul, Nat.add_mul]

variable [Fintype F]

theorem hitSome_card_add_miss (D k : ℕ) (T : Finset F[X]) :
    Nat.card {x // hitSome D k T x} + Nat.card {x // ¬hitSome D k T x} =
      Fintype.card F ^ (D + k) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  simp [CoeffSpace]

open scoped Classical in
/-- The two-coordinate lower bound with no covering hypothesis. -/
theorem joint_near_lower (hT : FamilyInDegree D T) (hI : I ⊆ T)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = T \ I) :
    size (coeffSubspace (D + k) W) * Fintype.card F ^ (D + k) ≤
      size (coeffSubspace (D + k) W) * I.card * Fintype.card F ^ D +
      2 * size (coeffSubspace (D + k) W) * Nat.card {x // ¬hitSome D k T x} +
      joint (coeffSubspace (D + k) W) (hitSome D k J) (hitSome D k J) := by
  classical
  have hd : FamilyInDegree D I := fun f hf => hT f (hI hf)
  have outer (x : CoeffSpace F (D + k)) (hx : ¬hitSome D k I x) (ht : hitSome D k T x) :
      hitSome D k J x := by
    obtain ⟨f, hf, hk⟩ := ht
    exact ⟨f, hJ ▸ Finset.mem_sdiff.mpr ⟨hf, fun hi => hx ⟨f, hi, hk⟩⟩, hk⟩
  rw [← hitSome_card_add_miss D k I, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (hitSome_upper k hd))
  apply joint_near_miss _ (fun x => ¬hitSome D k I x) (hitSome D k T) (hitSome D k J)
  intro x y he hx ht hu
  exact ⟨outer x hx ht, outer y (fun hy => hx (inner_hit_of_agrees hd hinner he hy)) hu⟩

/-- A budget for repeated hits bounds the number of vectors left uncovered. -/
theorem miss_card_le (hT : FamilyInDegree D T) (hN : Fintype.card F ^ k ≤ N)
    (ht : T.card ≤ N) (he : totalExcess D k T ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D) :
    Nat.card {x // ¬hitSome D k T x} ≤ (N - T.card) * Fintype.card F ^ D := by
  have hsum := hitSome_card_add_excess k hT
  have hsplit := hitSome_card_add_miss D k T
  have hq : Fintype.card F ^ (D + k) + (N - Fintype.card F ^ k) * Fintype.card F ^ D =
      N * Fintype.card F ^ D := by
    rw [Nat.add_comm D k, pow_add, ← Nat.add_mul, Nat.add_sub_of_le hN]
  have ht' : T.card * Fintype.card F ^ D + (N - T.card) * Fintype.card F ^ D =
      N * Fintype.card F ^ D := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ht]
  omega

end FunctionFieldLRC.Quadratic.LinearRange
