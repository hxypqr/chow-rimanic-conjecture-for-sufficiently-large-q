import FunctionFieldLRC.Quadratic.BillTangent
import FunctionFieldLRC.Quadratic.FibreAverage
import FunctionFieldLRC.Quadratic.BillMean

/-!
# Upper bound for conditional neighbour counts

A tangent estimate replaces conditional Cauchy-Schwarz. The shared-hit
term is summed without any factor from the reciprocal probability of a
hit. All square and deletion errors are paid only once on each fibre.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {W : Submodule F F[X]} {U : Submodule F (CoeffSpace F (D + k))}

def budgetAt (D k : ℕ) (J : Finset F[X]) (idx : F[X] → ℕ)
    (x : CoeffSpace F (D + k)) : ℝ :=
  (bill D k J (squareRows k J) x : ℝ) + 128 * (bill D k J (dedup k J idx) x : ℝ)

private theorem scaled_down {a b L H E : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (he : 0 ≤ E)
    (h : 128 * (b * L) ≤ b * H + 4096 * E) :
    128 * (a * L) ≤ a * H + 4096 * E := by
  by_cases hL : 128 * L ≤ H
  · linarith only [mul_le_mul_of_nonneg_left hL ha, he]
  · linarith only [mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (le_of_not_ge hL)), h]

theorem fibre_tangent (hd : FamilyInDegree D J) (hi : Set.InjOn idx (J : Set F[X]))
    (hg : g ∈ J) (hI : I ⊆ J) (hn : g ∉ I)
    (h : ∀ u ∈ I, ∀ v ∈ I, (U ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓
      shiftBlock D k g ≤ U)
    (y : CoeffSpace F (D + k)) :
    128 * (cond U (InKernel D k g) y * ∑ u ∈ I, cond U (InKernel D k u) y) ≤
      cond U (InKernel D k g) y * avgFibre U (budgetAt D k J idx) y +
        4096 * cond U (shared D k J g) y := by
  classical
  have h1 (u) (hu : u ∈ I) : (U ⊔ shiftBlock D k u) ⊓ shiftBlock D k g ≤ U := by
    simpa using h u hu u hu
  have h2 (u) (hu : u ∈ I) (v) (hv : v ∈ squareRows k I u) :=
    h u hu v (squareRows_mem.mp hv).1
  have h3 (u) (hu : u ∈ I) (v) (hv : v ∈ dedup k I idx u) :=
    h u hu v (Finset.mem_filter.mp (dedup_subset hv)).1
  have hsmall : avgFibre U (budgetAt D k I idx) y ≤ avgFibre U (budgetAt D k J idx) y := by
    apply avgFibre_mono
    intro x
    unfold budgetAt
    exact add_le_add (Nat.cast_le.mpr (square_bill_mono hI))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (deletion_bill_mono hd hI)) (by norm_num))
  apply le_trans _ (add_le_add_left
    (mul_le_mul_of_nonneg_left hsmall (cond_nonneg _ _ _)) _)
  rw [← avgFibre_hit_count U g I h1]
  unfold budgetAt
  rw [avgFibre_add, avgFibre_const_mul, mul_add, mul_left_comm _ (128 : ℝ),
    ← avgFibre_bill U g I (squareRows k I) h2, ← avgFibre_bill U g I (dedup k I idx) h3,
    ← avgFibre_flag U (shared D k J g) y,
    ← avgFibre_const_mul, ← avgFibre_const_mul, ← avgFibre_const_mul,
    ← avgFibre_add, ← avgFibre_add]
  apply avgFibre_mono
  intro x
  by_cases hx : InKernel D k g x
  · have ht := bill_tangent hd hi hg hI hn hx
    simp only [flag, if_pos hx, one_mul]
    split_ifs at ht ⊢ <;> exact_mod_cast ht
  · simp [flag, hx, shared]

theorem first_tangent (hd : FamilyInDegree D J) (hi : Set.InjOn idx (J : Set F[X]))
    (hg : g ∈ J) (hI : I ⊆ J) (hn : g ∉ I)
    (h : ∀ u ∈ I, ∀ v ∈ I,
      (coeffSubspace (D + k) W ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓ shiftBlock D k g ≤
        coeffSubspace (D + k) W)
    (y : CoeffSpace F (D + k)) :
    128 * (z D k W J idx g y * ∑ u ∈ I, p D k W u y) ≤
      z D k W J idx g y * avgFibre (coeffSubspace (D + k) W) (budgetAt D k J idx) y +
        4096 * cond (coeffSubspace (D + k) W) (shared D k J g) y :=
  scaled_down (z_nonneg _ _ _ _ _ _ _) (z_le_p _ _ _ _ _ _ _)
    (cond_nonneg _ _ _) (fibre_tangent hd hi hg hI hn h y)

theorem sum_cond_shared (U : Submodule F (CoeffSpace F (D + k))) (hS : IsCoveringFamily D k S)
    (hJ : J ⊆ S) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) :
    (∑ y, ∑ g ∈ J, cond U (shared D k J g) y) ≤ (Fintype.card F : ℝ) ^ (D + k) / 40000 := by
  classical
  rw [Finset.sum_comm]
  simp_rw [← avgFibre_flag, sum_avgFibre]
  rw [Finset.sum_comm]
  have ht : (∑ x, ∑ g ∈ J, flag (shared D k J g x)) ≤
      2 * (totalExcess D k S : ℝ) := by
    have h : (∑ x, ∑ g ∈ J, if shared D k J g x then 1 else 0) ≤
        2 * totalExcess D k S := by
      apply le_trans _ (Nat.mul_le_mul_left 2 (totalExcess_mono D k hJ))
      rw [totalExcess, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => count_shared J x
    unfold flag
    exact_mod_cast h
  refine ht.trans ?_
  rw [le_div_iff₀ (by norm_num), mul_comm (2 : ℝ), mul_assoc]
  have hq' : 2 * 40000 ≤ Fintype.card F - 1 := by omega
  exact_mod_cast (Nat.mul_le_mul_left _ hq').trans (totalExcess_mul_le hS hN)

theorem budgetAt_sum (hk : 1 ≤ k) (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 12000 * k + 1 ≤ Fintype.card F) (idx : F[X] → ℕ) :
    (∑ x, budgetAt D k J idx x) ≤ 7 * (Fintype.card F : ℝ) ^ (D + k) := by
  unfold budgetAt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith only [square_bill_bound hS hJ hN, deletion_bill_bound hk hS hJ hN hq idx,
    show 0 ≤ (Fintype.card F : ℝ) ^ (D + k) by positivity]

omit [Fintype F] in
theorem budgetAt_nonneg (J : Finset F[X]) (idx : F[X] → ℕ) (x : CoeffSpace F (D + k)) :
    0 ≤ budgetAt D k J idx x := by unfold budgetAt; positivity

end
end FunctionFieldLRC.Quadratic.LinearRange
