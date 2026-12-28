import FunctionFieldLRC.Quadratic.Association
import FunctionFieldLRC.Quadratic.Cleaning
import FunctionFieldLRC.Quadratic.Weight

/-!
# Summing the excess from disjoint numerator groups

For each coefficient vector, subtracting a first hit in every nonempty
group can only decrease the excess. This proves the summation step of (17).
Writing E for the sum of the excess over all coefficient vectors,
the estimate n² q^(-k-b) ≤ 512 E / q^(D+k) has integer form
n² q^(k-b) q^D ≤ 512 E q^k.
-/

namespace FunctionFieldLRC.Quadratic.Numerator

open Polynomial Cleaning Association

variable {F ι : Type*} [Field F] {D k : ℕ} {S : Finset F[X]}
  {G : Finset ι} {I : ι → Finset F[X]} {b : ι → ℕ}

theorem sum_card_le {α : Type*} {T : Finset α} {U : ι → Finset α}
    (hsub : ∀ j ∈ G, U j ⊆ T) (hdis : (G : Set ι).PairwiseDisjoint U) :
    (∑ j ∈ G, (U j).card) ≤ T.card := by
  classical
  rw [← Finset.card_biUnion hdis]
  refine Finset.card_le_card fun x hx ↦ ?_
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  exact hsub j hj hx

theorem sum_truncated_le (a : ι → ℕ) (G : Finset ι) :
    (∑ j ∈ G, (a j - 1)) ≤ (∑ j ∈ G, a j) - 1 := by
  classical
  induction G using Finset.induction_on with
  | empty => simp
  | @insert j G hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    omega

theorem sum_hit_excess_le (hsub : ∀ j ∈ G, I j ⊆ S)
    (hdis : (G : Set ι).PairwiseDisjoint I) (x : CoeffSpace F (D + k)) :
    (∑ j ∈ G, ((hits D k (I j) x).card - 1)) ≤ (hits D k S x).card - 1 := by
  refine (sum_truncated_le (fun j ↦ (hits D k (I j) x).card) G).trans
    (Nat.sub_le_sub_right (sum_card_le (fun j hj ↦ hits_mono (hsub j hj)) ?_) 1)
  intro i hi j hj hij
  exact Finset.disjoint_left.mpr fun _ hf hg ↦ Finset.disjoint_left.mp (hdis hi hj hij)
    (mem_hits.mp hf).1 (mem_hits.mp hg).1

variable [Fintype F]

theorem sum_totalExcess_le (D k : ℕ) (hsub : ∀ j ∈ G, I j ⊆ S)
    (hdis : (G : Set ι).PairwiseDisjoint I) :
    (∑ j ∈ G, totalExcess D k (I j)) ≤ totalExcess D k S := by
  unfold totalExcess
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun x _ ↦ sum_hit_excess_le hsub hdis x

/-- Integer form of the conditional estimate for one numerator group. -/
def GroupBound (D k b : ℕ) (T : Finset F[X]) : Prop :=
  T.card ^ 2 * Fintype.card F ^ (k - b) * Fintype.card F ^ D ≤
    512 * totalExcess D k T * Fintype.card F ^ k

/-- The bound in (17) for the repeated numerator groups. -/
theorem grouped_excess (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (h : ∀ j ∈ G, GroupBound D k (b j) (I j)) :
    (∑ j ∈ G, (I j).card ^ 2 * Fintype.card F ^ (k - b j)) * (Fintype.card F - 1) ≤
      512 * Fintype.card F ^ (2 * k) := by
  let q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  have he := (Nat.mul_le_mul_right (q - 1) (sum_totalExcess_le D k hsub hdis)).trans
    (totalExcess_mul_le hS hN)
  have hsum : (∑ j ∈ G, (I j).card ^ 2 * q ^ (k - b j)) * q ^ D ≤
      512 * (∑ j ∈ G, totalExcess D k (I j)) * q ^ k := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq D)
  calc
    _ = (∑ j ∈ G, (I j).card ^ 2 * q ^ (k - b j)) * q ^ D * (q - 1) :=
      mul_right_comm _ _ _
    _ ≤ 512 * (∑ j ∈ G, totalExcess D k (I j)) * q ^ k * (q - 1) :=
      Nat.mul_le_mul_right _ hsum
    _ = 512 * ((∑ j ∈ G, totalExcess D k (I j)) * (q - 1)) * q ^ k := by ring
    _ ≤ 512 * q ^ (D + k) * q ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 512 he)
    _ = 512 * q ^ (2 * k) * q ^ D := by rw [two_mul, pow_add, pow_add]; ring

/-- Singletons contribute at most q^(2k) after multiplication by q-1. -/
theorem singleton_contribution (hk : 1 ≤ k)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (hb : ∀ j ∈ G, 1 ≤ b j) (hs : ∀ j ∈ G, (I j).card ≤ 1) :
    (∑ j ∈ G, (I j).card ^ 2 * Fintype.card F ^ (k - b j)) * (Fintype.card F - 1) ≤
      Fintype.card F ^ (2 * k) := by
  let q := Fintype.card F
  have hq : 1 ≤ q := Fintype.one_lt_card.le
  have hn : S.card * (q - 1) ≤ q ^ (k + 1) := by
    apply (Nat.mul_le_mul_right _ hN).trans
    rw [projectiveThreshold, geom_sum_mul_of_one_le hq]
    exact Nat.sub_le _ _
  have ha : (∑ j ∈ G, (I j).card ^ 2 * q ^ (k - b j)) ≤ S.card * q ^ (k - 1) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (sum_card_le hsub hdis))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul ?_
      (Nat.pow_le_pow_right hq (Nat.sub_le_sub_left (hb j hj) k))
    rw [sq]
    exact (Nat.mul_le_mul_left _ (hs j hj)).trans_eq (mul_one _)
  refine (Nat.mul_le_mul_right _ ha).trans ?_
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
  rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega]

/-- Including singletons gives the constant 513. -/
theorem grouped_excess_all (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (hb : ∀ j ∈ G, 1 ≤ b j)
    (h : ∀ j ∈ G, 2 ≤ (I j).card → GroupBound D k (b j) (I j)) :
    (∑ j ∈ G, (I j).card ^ 2 * Fintype.card F ^ (k - b j)) * (Fintype.card F - 1) ≤
      513 * Fintype.card F ^ (2 * k) := by
  let P := fun j ↦ 2 ≤ (I j).card
  have hr := grouped_excess (G := G.filter P) (I := I) (b := b) hS hN
    (fun j hj ↦ hsub j (Finset.mem_filter.mp hj).1)
    (fun _ hi _ hj hij ↦ hdis (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij)
    (fun j hj ↦ h j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
  have hs := singleton_contribution (G := G.filter (fun j ↦ ¬ P j)) (I := I) (b := b) hk hN
    (fun j hj ↦ hsub j (Finset.mem_filter.mp hj).1)
    (fun _ hi _ hj hij ↦ hdis (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij)
    (fun j hj ↦ hb j (Finset.mem_filter.mp hj).1)
    (fun _ hj ↦ Nat.le_of_lt_succ (lt_of_not_ge (Finset.mem_filter.mp hj).2))
  rw [← Finset.sum_filter_add_sum_filter_not G P, add_mul]
  exact (Nat.add_le_add hr hs).trans_eq (by ring)

theorem grouped_excess_all_le (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (hb : ∀ j ∈ G, 1 ≤ b j)
    (h : ∀ j ∈ G, 2 ≤ (I j).card → GroupBound D k (b j) (I j)) :
    (∑ j ∈ G, (I j).card ^ 2 * Fintype.card F ^ (k - b j)) * (Fintype.card F - 1) ≤
      514 * Fintype.card F ^ (2 * k) :=
  (grouped_excess_all hk hS hN hsub hdis hb h).trans (Nat.mul_le_mul_right _ (by decide))

/-- The diagonal contribution D_J in (15), with a uniform bound for
any collection of disjoint numerator groups contained in the cover. -/
theorem diagonal_le (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (hb : ∀ j ∈ G, 1 ≤ b j)
    (h : ∀ j ∈ G, 2 ≤ (I j).card → GroupBound D k (b j) (I j)) :
    (∑ j ∈ G, ((I j).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (k + b j)) ≤
      513 / ((Fintype.card F : ℝ) - 1) := by
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by
    unfold q
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hi := grouped_excess_all hk hS hN hsub hdis hb h
  have hr : (∑ j ∈ G, ((I j).card : ℝ) ^ 2 * q ^ (k - b j)) * (q - 1) ≤ 513 * q ^ (2 * k) := by
    have hqsub : ((Fintype.card F - 1 : ℕ) : ℝ) = q - 1 := by
      rw [Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
    rw [← hqsub]
    unfold q
    exact_mod_cast hi
  calc
    _ ≤ (∑ j ∈ G, ((I j).card : ℝ) ^ 2 * q ^ (k - b j)) / q ^ (2 * k) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      change ((I j).card : ℝ) ^ 2 / q ^ (k + b j) ≤ _
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le (by omega)) (sq_nonneg _)
    _ ≤ 513 / (q - 1) := (div_le_div_iff₀ (by positivity) (sub_pos.mpr hq)).mpr hr

end FunctionFieldLRC.Quadratic.Numerator
