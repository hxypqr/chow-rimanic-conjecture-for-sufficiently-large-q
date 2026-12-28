import FunctionFieldLRC.Quadratic.IsolatedOutput
import FunctionFieldLRC.Quadratic.WideTriple

/-! # Cost of suppressing outputs at intermediate height -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S : Finset F[X]} {idx : F[X] → ℕ} {f g u : F[X]}

def shell (k : ℕ) (S : Finset F[X]) (u : F[X]) : Finset F[X] :=
  (excluded (12 * k) S [u]).filter fun v => k < pairHeight u v ∧ pairHeight u v ≤ 2 * k

def loss (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f u : F[X]) : ℝ :=
  ∑ g ∈ S, ((rationalKernel D k S idx).P f g u - thinP D k S idx f g u)

omit [Fintype F] in
private theorem column_time (A : Transition F D k) (x : CoeffSpace F (D + k)) :
    ∑ g ∈ A.S, A.weight f g u x ≤ (1 : ℝ) := by
  classical
  have hb : ∑ g ∈ A.S, A.weight f g u x ≤
      ∑ g ∈ A.S, if g ∈ A.live x then (1 : ℝ) / ((A.live x).card : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro g _
    unfold weight
    split
    · rename_i h
      rw [if_pos h.1.2.2.1]
    · split <;> positivity
  apply hb.trans
  rw [← Finset.sum_filter, show A.S.filter (· ∈ A.live x) = A.live x by
    ext v; exact Finset.mem_filter.trans ⟨And.right, fun hv ↦ ⟨A.live_sub hv, hv⟩⟩,
    Finset.sum_const, nsmul_eq_mul]
  by_cases h : (A.live x).card = 0
  · simp [h]
  have hh : ((A.live x).card : ℝ) ≠ 0 := by exact_mod_cast h
  exact le_of_eq (by field_simp)

open Classical in
private theorem time_loss (hd : FamilyInDegree D S) (hu : u ∈ S) (idx : F[X] → ℕ)
    (f : F[X]) (x : CoeffSpace F (D + k)) :
    ∑ g ∈ S, ((rationalKernel D k S idx).weight f g u x - thinWeight D k S idx f g u x) ≤
      ∑ v ∈ shell k S u,
        if InKernel D k u x ∧ InKernel D k v x ∧ InKernel D k f x then (1 : ℝ) else 0 := by
  classical
  by_cases hi : isolated D k S u x
  · simp only [thinWeight, if_pos hi, sub_self, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)
  simp only [thinWeight, if_neg hi, sub_zero]
  by_cases hp : InKernel D k u x ∧ InKernel D k f x
  · unfold isolated at hi
    push Not at hi
    obtain ⟨v, hv, hvk, hv2⟩ := hi
    obtain ⟨hvs, hvx⟩ := mem_hits.mp hv
    have hm : v ∈ shell k S u :=
      Finset.mem_filter.mpr ⟨near_mem hd hu hvs (by omega), hvk, hv2⟩
    apply le_trans (column_time (f := f) (u := u) (rationalKernel D k S idx) x)
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) hm)
    · simp [hp.1, hp.2, hvx]
    · split <;> positivity
  · have hz (g : F[X]) : (rationalKernel D k S idx).weight f g u x = 0 := by
      apply if_neg
      rintro ⟨ha, hx, _⟩
      exact hp ⟨live_hit _ hx, live_hit _ ha.2.1⟩
    simp only [hz, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun _ _ => by split <;> positivity)

theorem loss_far (hd : FamilyInDegree D S) (hf : f ∈ S) (hu : u ∈ S)
    (hfar : 3 * k ≤ pairHeight u f) (idx : F[X] → ℕ) :
    loss D k S idx f u ≤ ((shell k S u).card : ℝ) * (1 / (Fintype.card F : ℝ) ^ k) := by
  classical
  unfold loss thinP Transition.P
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun x _ => time_loss hd hu idx f x)) scale_pos.le)
  rw [Finset.sum_comm, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v hv => ?_
  obtain ⟨hvs, h₁, h₂⟩ := Finset.mem_filter.mp hv
  obtain ⟨hv0, hvD⟩ := hd v (excluded_spec.mp hvs).1
  exact (scaled_wide_triple (hd u hu).1 (hd u hu).2 hv0 hvD
    (hd f hf).1 (hd f hf).2 hfar h₂ h₁.le).le

theorem loss_per_output (hd : FamilyInDegree D S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X])) (hu : u ∈ S) :
    (∑ f ∈ S, loss D k S idx f u) ≤ 3 * (S.card : ℝ) / 1000 := by
  classical
  let B := excluded (12 * k) S [u]
  have hB : 1000 * (B.card : ℝ) ≤ S.card := by exact_mod_cast hs _ hu
  have hsub : B ⊆ S := fun _ hh => (excluded_spec.mp hh).1
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsize : (S.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ k := by
    exact_mod_cast hN.trans (threshold_le_twice hq k)
  have haux : ((shell k S u).card : ℝ) ≤ B.card := by
    exact_mod_cast Finset.card_le_card (show shell k S u ⊆ B from Finset.filter_subset _ _)
  have he : ((shell k S u).card : ℝ) * (1 / (Fintype.card F : ℝ) ^ k) ≤ 2 / 1000 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith only [hsize, hB, haux]
  have hpt (f) (hf : f ∈ S) :
      loss D k S idx f u ≤ (if f ∈ B then (1 : ℝ) else 0) + 2 / 1000 := by
    split
    · have hc := (rationalKernel D k S idx).column_le_one hd hi hf hu
      apply le_trans _ (le_add_of_le_of_nonneg hc (by norm_num : (0 : ℝ) ≤ 2 / 1000))
      exact Finset.sum_le_sum fun _ _ => sub_le_self _ (thinP_nonneg _ _ _ _ _ _ _)
    · rename_i hn
      rw [zero_add]
      have hfar : 3 * k ≤ pairHeight u f := by
        by_contra! hh
        exact hn (near_mem hd hu hf (by omega))
      exact (loss_far hd hf hu hfar idx).trans he
  apply (Finset.sum_le_sum hpt).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, show S.filter (· ∈ B) = B by
    ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith only [hB]

open Classical in
theorem thin_walk (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hlin : 2400 * k + 1 ≤ Fintype.card F)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X])) :
    Walk.Bounds S (thinP D k S idx) := by
  classical
  have hd := deletion_budget hk hc hN hlin idx
  have hb := walkBounds_of_deletionCost hc hN hq hs hi hd
  refine ⟨fun f _ g _ u _ => thinP_nonneg _ _ _ _ _ _ _, ?_, ?_, ?_⟩
  · intro f hf g hg
    exact (Finset.sum_le_sum fun _ _ => thinP_le _ _ _ _ _ _ _).trans (hb.first f hf g hg)
  · intro f hf u hu
    exact (Finset.sum_le_sum fun _ _ => thinP_le _ _ _ _ _ _ _).trans (hb.second f hf u hu)
  · have hcost := Finset.sum_le_sum (s := S) (fun _ hu => loss_per_output hc.1 hN hs hi hu)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at hcost
    have hrow (f : F[X]) : (∑ u ∈ S, loss D k S idx f u) =
        Walk.row S (rationalKernel D k S idx).P f - Walk.row S (thinP D k S idx) f := by
      unfold loss
      rw [Finset.sum_comm]
      simp only [Walk.row, Finset.sum_sub_distrib]
    simp only [hrow, Finset.sum_sub_distrib] at hcost
    have hbase := row_deficit_of_deletionCost hc hN hq hs hi hd
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Transition.row] at hbase
    simp only [Walk.row] at hcost
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Walk.row]
    linarith! only [hbase, hcost, sq_nonneg (S.card : ℝ)]

end
end FunctionFieldLRC.Quadratic.LinearRange
