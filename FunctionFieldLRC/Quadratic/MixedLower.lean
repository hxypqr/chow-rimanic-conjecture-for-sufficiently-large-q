import FunctionFieldLRC.Quadratic.CheapIsolated
import FunctionFieldLRC.Quadratic.MixedCounts

/-!
# Lower bound for the mixed moment

For each label in the high class, omit its small neighbourhood in
the low class and count joint survival with isolation at the low end.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] {D k : ℕ} {S J Z : Finset F[X]} {idx : F[X] → ℕ}

def liveHigh (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f : F[X])
    (x : CoeffSpace F (D + k)) : Prop :=
  f ∈ survivors D k S idx (closePair k) x

def liveLow (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f : F[X])
    (x : CoeffSpace F (D + k)) : Prop :=
  f ∈ survivors D k S idx (closePair k) x ∧ isolated D k S f x

theorem mixed_lower [Fintype F] (hk : 1 ≤ k)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hs : smallSingletons k S)
    (hd : FamilyInDegree D S)
    (hJ : ∀ g ∈ J, g ∈ S ∧ Cheap k S idx g) (hZ : ∀ g ∈ Z, g ∈ S ∧ Cheap k S idx g)
    (hdj : Disjoint J Z) (hz : 9 * S.card ≤ 10 * Z.card) :
    3 / 4 * (J.card : ℝ) * S.card ≤ scale F D k * (∑ x,
      tests J (liveHigh D k S idx) x * tests Z (liveLow D k S idx) x) := by
  classical
  rw [tests_switch, show 3 / 4 * (J.card : ℝ) * S.card =
      ∑ _ ∈ J, (3 / 4 : ℝ) * S.card by rw [Finset.sum_const, nsmul_eq_mul]; ring]
  refine Finset.sum_le_sum fun f hf => ?_
  obtain ⟨hfS, hcf⟩ := hJ f hf
  let B := excluded (12 * k) S [f]
  let T := Z.filter fun g => g ∉ B
  have ht : 1000 * (Z.filter fun g => g ∈ B).card ≤ S.card :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card
      (show (Z.filter fun g => g ∈ B) ⊆ B from fun _ h => (Finset.mem_filter.mp h).2))).trans
      (hs f hfS)
  have hpart : (Z.filter fun g => g ∈ B).card + T.card = Z.card :=
    Finset.card_filter_add_card_filter_not (fun g => g ∈ B)
  have hsize : 899 * (S.card : ℝ) ≤ 1000 * T.card := by
    exact_mod_cast (show 899 * S.card ≤ 1000 * T.card by omega)
  calc
    _ ≤ ∑ _ ∈ T, (9 / 10 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [hsize, Nat.cast_nonneg (α := ℝ) S.card]
    _ ≤ ∑ g ∈ T, scale F D k * (∑ x, flag
        (liveHigh D k S idx f x ∧ liveLow D k S idx g x)) := by
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨hgZ, hgB⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgS, hcg⟩ := hZ g hgZ
      have h3 : 3 * k ≤ pairHeight f g := by
        by_contra! h
        exact hgB (near_mem hd hfS hgS (by omega))
      have hfar : far k f g := ⟨fun he => Finset.disjoint_left.mp hdj hf (he.symm ▸ hgZ),
        by omega⟩
      rw [pairHeight_comm (hd _ hfS).1 (hd _ hgS).1] at h3
      apply le_trans (cheap_isolated hN hs hd hfS hgS hfar hcf hcg h3)
      apply le_of_eq
      apply congrArg (scale F D k * ·)
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold flag liveHigh liveLow
      split_ifs <;> rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg scale_pos.le (Finset.sum_nonneg fun _ _ => flag_nonneg _))

end FunctionFieldLRC.Quadratic.LinearRange
