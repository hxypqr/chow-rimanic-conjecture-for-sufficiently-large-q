import FunctionFieldLRC.Quadratic.GoodLabels
import FunctionFieldLRC.Quadratic.ThinLoss

/-!
# Isolating one endpoint of a cheap pair

At distance at least three times the window length, each possible
obstruction to isolation has normalized mass exactly one over q^k.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    {idx : F[X] → ℕ} {f g : F[X]}

open Classical in
private theorem scaled_surviving (hd : FamilyInDegree D S)
    (hf : f ∈ S) (hg : g ∈ S) (hfar : far k f g)
    (hcf : Cheap k S idx f) (hcg : Cheap k S idx g) :
    (98 / 100 : ℝ) ≤ scale F D k * (∑ x : CoeffSpace F (D + k),
      if f ∈ survivors D k S idx (closePair k) x ∧
        g ∈ survivors D k S idx (closePair k) x then (1 : ℝ) else 0) := by
  have hcount : scale F D k * (pairHits D k f g : ℝ) = 1 := by
    have h := scaled_pair (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2
      (show k ≤ pairHeight f g by have := hfar.2; omega)
    rw [Finset.sum_boole] at h
    rw [pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h
  have h := cheap_pair_survives hd hf hg hfar hcf hcg
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hr := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hr
  rw [Finset.sum_boole]
  linarith only [hcount, mul_le_mul_of_nonneg_left hr (scale_pos (F := F) (D := D) (k := k)).le]

open Classical in
private theorem scaled_shell (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hs : smallSingletons k S) (hd : FamilyInDegree D S)
    (hf : f ∈ S) (hg : g ∈ S) (h3 : 3 * k ≤ pairHeight g f) :
    scale F D k * (∑ x : CoeffSpace F (D + k), ∑ v ∈ shell k S g,
      if InKernel D k g x ∧ InKernel D k v x ∧ InKernel D k f x then (1 : ℝ) else 0) ≤
      2 / 1000 := by
  have hsize : (S.card : ℝ) ≤ 2 * (Fintype.card F : ℝ) ^ k := by
    exact_mod_cast hN.trans (threshold_le_twice Fintype.one_lt_card k)
  have hcard : 1000 * ((shell k S g).card : ℝ) ≤ S.card := by
    exact_mod_cast (Nat.mul_le_mul_left 1000 (Finset.card_filter_le _ _)).trans (hs g hg)
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ _ ∈ shell k S g, 1 / (Fintype.card F : ℝ) ^ k := by
      refine Finset.sum_congr rfl fun v hv => ?_
      obtain ⟨hvs, hsep, hnear⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv0, hvD⟩ := hd v (excluded_spec.mp hvs).1
      exact scaled_wide_triple (hd g hg).1 (hd g hg).2 hv0 hvD (hd f hf).1 (hd f hf).2
        h3 hnear hsep.le
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith only [hsize, hcard]

open Classical in
theorem cheap_isolated (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hs : smallSingletons k S) (hd : FamilyInDegree D S)
    (hf : f ∈ S) (hg : g ∈ S) (hfar : far k f g)
    (hcf : Cheap k S idx f) (hcg : Cheap k S idx g) (h3 : 3 * k ≤ pairHeight g f) :
    (9 / 10 : ℝ) ≤ scale F D k * (∑ x : CoeffSpace F (D + k),
      if f ∈ survivors D k S idx (closePair k) x ∧
        g ∈ survivors D k S idx (closePair k) x ∧ isolated D k S g x then (1 : ℝ) else 0) := by
  have hpoint (x : CoeffSpace F (D + k)) :
      (if f ∈ survivors D k S idx (closePair k) x ∧
        g ∈ survivors D k S idx (closePair k) x then (1 : ℝ) else 0) ≤
      (if f ∈ survivors D k S idx (closePair k) x ∧
        g ∈ survivors D k S idx (closePair k) x ∧ isolated D k S g x then (1 : ℝ) else 0) +
      ∑ v ∈ shell k S g, if InKernel D k g x ∧ InKernel D k v x ∧ InKernel D k f x
        then (1 : ℝ) else 0 := by
    split
    · rename_i h
      obtain ⟨hfx, hgx⟩ := h
      by_cases hi : isolated D k S g x
      · rw [if_pos ⟨hfx, hgx, hi⟩]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (by intros; split <;> positivity))
      · unfold isolated at hi
        push Not at hi
        obtain ⟨v, hv, hsep, hnear⟩ := hi
        obtain ⟨hvs, hvx⟩ := mem_hits.mp hv
        have hm : v ∈ shell k S g :=
          Finset.mem_filter.mpr ⟨near_mem hd hg hvs (by omega), hsep, hnear⟩
        apply le_add_of_nonneg_of_le (by split <;> positivity)
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => ?_) hm)
        · rw [if_pos ⟨(mem_hits.mp (survivors_subset hgx)).2, hvx,
            (mem_hits.mp (survivors_subset hfx)).2⟩]
        · split <;> positivity
    · exact add_nonneg (by split <;> positivity)
        (Finset.sum_nonneg (by intros; split <;> positivity))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpoint x)
  rw [Finset.sum_add_distrib] at h
  have hm := mul_le_mul_of_nonneg_left h (scale_pos (F := F) (D := D) (k := k)).le
  rw [mul_add] at hm
  linarith only [hm, scaled_surviving hd hf hg hfar hcf hcg, scaled_shell hN hs hd hf hg h3]

end FunctionFieldLRC.Quadratic.LinearRange
