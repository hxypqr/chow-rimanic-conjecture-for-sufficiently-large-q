import FunctionFieldLRC.Quadratic.PairBill

/-!
# Unconditional expectations of the two lists of pairs

The square list charges a diagonal pair once and any distinct far pair
at its independent rate. The deletion list charges each label once per
speed. Its total weight is bounded by the excess of the original cover.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning Removal Rank

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S J : Finset F[X]}

/-- Interchange the sums over times and over pairs in the list. -/
theorem bill_total (D k : ℕ) (J : Finset F[X]) (R : F[X] → Finset F[X]) :
    (∑ x, bill D k J R x) = ∑ f ∈ J, ∑ g ∈ R f, pairHits D k f g := by
  classical
  unfold bill
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.card_filter, pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The square list only uses diagonal pairs and pairs farther apart than k. -/
theorem square_bill_total (k : ℕ) (hd : FamilyInDegree D J) :
    (∑ x, bill D k J (squareRows k J) x) * Fintype.card F ^ k ≤
      J.card * (Fintype.card F ^ D * Fintype.card F ^ k + J.card * Fintype.card F ^ D) := by
  classical
  let q := Fintype.card F
  rw [bill_total, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ J, (q ^ D * q ^ k + J.card * q ^ D) := by
      apply Finset.sum_le_sum
      intro f hf
      rw [Finset.sum_mul]
      have hsub : squareRows k J f ⊆ J := fun _ h => (squareRows_mem.mp h).1
      calc
        _ ≤ ∑ g ∈ squareRows k J f, ((if f = g then q ^ D * q ^ k else 0) + q ^ D) := by
          refine Finset.sum_le_sum fun g hg => ?_
          obtain ⟨hgj, h⟩ := squareRows_mem.mp hg
          by_cases hfg : f = g
          · subst g
            rw [if_pos rfl]
            simp only [pairHits, and_self, inKernel_card (hd f hf).1 (hd f hf).2]
            exact Nat.le_add_right _ _
          rw [if_neg hfg, zero_add]
          have hfar := (h.resolve_left hfg).le
          have hp := pairHits_mul_height (hd f hf).1 (hd f hf).2 (hd g hgj).1 (hd g hgj).2 k
          rw [min_eq_left hfar, pow_add, ← mul_assoc, pow_add] at hp
          exact (mul_right_cancel₀ (pow_ne_zero _ Fintype.card_ne_zero) hp).le
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
            if_pos (squareRows_mem.mpr ⟨hf, .inl rfl⟩), Finset.sum_const, smul_eq_mul]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)) _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- Summing over the subfamily's own deduplicated witnesses. -/
theorem deletion_bill_total (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hJ : J ⊆ S) (idx : F[X] → ℕ) :
    (∑ x, bill D k J (dedup k J idx) x) ≤ 12 * k * totalExcess D k S := by
  let q := Fintype.card F
  have hd : FamilyInDegree D J := fun f hf => hS.1 f (hJ hf)
  have hp := pointwise_dedup hk hd idx
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ k by positivity)
  rw [bill_total, Finset.sum_mul]
  calc
    _ ≤ ∑ f ∈ J, 12 * k * q ^ k * (deletionEvent D k J idx (closePair k) f).card := by
      refine Finset.sum_le_sum fun f hf => le_trans ?_ (hp f hf)
      rw [removalWeightNum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨hgj, _, hnear⟩ := (witnesses_dedup hd k idx).earlier f hf g hg
      have hw := pairHits_mul_height (hd f hf).1 (hd f hf).2 (hd g hgj).1 (hd g hgj).2 k
      rw [min_eq_right hnear, pow_add, ← mul_assoc, pow_add] at hw
      apply le_of_eq
      apply mul_right_cancel₀ (show Fintype.card F ^ pairHeight f g ≠ 0 by positivity)
      rw [mul_comm (Fintype.card F ^ (k - pairHeight f g)),
        mul_assoc (Fintype.card F ^ D), ← pow_add, Nat.sub_add_cancel hnear, hw]
    _ ≤ 12 * k * q ^ k * totalExcess D k S := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (sum_deletionEvent_le D k idx (closePair k) hJ)
    _ = _ := by rw [mul_right_comm]

theorem square_bill_bound (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) :
    (∑ x, (bill D k J (squareRows k J) x : ℝ)) ≤ 6 * (Fintype.card F : ℝ) ^ (D + k) := by
  have hd : FamilyInDegree D J := fun f hf => hS.1 f (hJ hf)
  have hj := (Finset.card_le_card hJ).trans (hN.trans (threshold_le_twice Fintype.one_lt_card k))
  have ht : (∑ x, bill D k J (squareRows k J) x) ≤ 6 * Fintype.card F ^ (D + k) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ k by positivity)
    apply (square_bill_total k hd).trans
    calc
      _ ≤ 2 * Fintype.card F ^ k * (Fintype.card F ^ D * Fintype.card F ^ k +
          2 * Fintype.card F ^ k * Fintype.card F ^ D) := by gcongr
      _ = _ := by rw [pow_add]; ring
  exact_mod_cast ht

theorem deletion_bill_bound (hk : 1 ≤ k) (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 12000 * k + 1 ≤ Fintype.card F) (idx : F[X] → ℕ) :
    (∑ x, (bill D k J (dedup k J idx) x : ℝ)) ≤ (Fintype.card F : ℝ) ^ (D + k) / 1000 := by
  have ht : (∑ x, bill D k J (dedup k J idx) x) * 1000 ≤ Fintype.card F ^ (D + k) := by
    apply (Nat.mul_le_mul_right 1000 (deletion_bill_total hk hS hJ idx)).trans
    rw [show 12 * k * totalExcess D k S * 1000 = totalExcess D k S * (12000 * k) by ring]
    exact (Nat.mul_le_mul_left _ (by omega : 12000 * k ≤ Fintype.card F - 1)).trans
      (totalExcess_mul_le hS hN)
  rw [le_div_iff₀ (by norm_num)]
  exact_mod_cast ht

end FunctionFieldLRC.Quadratic.LinearRange
