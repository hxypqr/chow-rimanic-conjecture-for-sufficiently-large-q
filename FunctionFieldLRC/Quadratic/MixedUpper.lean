import FunctionFieldLRC.Quadratic.MixedLower

/-!
# Upper estimates for the mixed moment

All normalizations use the size of the original covering family.
The first-hit budget controls samples where both classes are present.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {Z : Finset F[X]}

omit [Fintype F] in
theorem liveHigh_far (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hf : liveHigh D k S idx f x) (hg : liveHigh D k S idx g x) (hne : f ≠ g) :
    k < pairHeight f g :=
  by
    have hfS := (mem_hits.mp (survivors_subset hf)).1
    have hgS := (mem_hits.mp (survivors_subset hg)).1
    apply lt_of_not_ge
    intro h
    rcases lt_trichotomy (idx f) (idx g) with hlt | heq | hgt
    · rw [pairHeight_comm (hd f hfS).1 (hd g hgS).1] at h
      exact (mem_survivors.mp hg).2 f (survivors_subset hf) hlt h
    · exact hne (hi hfS hgS heq)
    · exact (mem_survivors.mp hf).2 g (survivors_subset hg) hgt h

omit [Fintype F] in
theorem liveHigh_hit (hf : liveHigh D k S idx f x) : InKernel D k f x :=
  (mem_hits.mp (survivors_subset hf)).2

theorem high_diag (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hj : J ⊆ S) :
    scale F D k * (∑ x, (tests J (liveHigh D k S idx) x ^ 2 -
      tests J (liveHigh D k S idx) x)) ≤ (J.card : ℝ) ^ 2 := by
  classical
  rw [← mul_one ((J.card : ℝ) ^ 2)]
  apply tests_diag_bound
  intro u hu v hv
  by_cases hh : k < pairHeight u v
  · apply le_trans _ (scaled_pair (hd _ (hj hu)).1 (hd _ (hj hu)).2 (hd _ (hj hv)).1
      (hd _ (hj hv)).2 hh.le).le
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    refine Finset.sum_le_sum fun x _ => ?_
    unfold flag
    split
    · rename_i h
      rw [if_pos ⟨liveHigh_hit h.1, liveHigh_hit h.2.1⟩]
    · split <;> norm_num
  · have hz (x : CoeffSpace F (D + k)) :
        ¬(liveHigh D k S idx u x ∧ liveHigh D k S idx v x ∧ u ≠ v) :=
      fun h => hh (liveHigh_far hd hi h.1 h.2.1 h.2.2)
    simp [flag, hz]

omit [Fintype F] in
theorem mixed_excess (hj : J ⊆ S) (hz : Z ⊆ S) (hdj : Disjoint J Z)
    (x : CoeffSpace F (D + k)) :
    8 * (tests J (liveHigh D k S idx) x * tests Z (liveLow D k S idx) x) ≤
      16 * (tests J (liveHigh D k S idx) x ^ 2 - tests J (liveHigh D k S idx) x) +
      gated J (liveHigh D k S idx) Z (liveLow D k S idx) x +
      17 * (↑(coveringMultiplicity D k S x - 1 : ℕ) : ℝ) := by
  classical
  apply mixed_pointwise (by positivity)
  rintro ⟨g, hg, hg'⟩ ⟨u, hu, hu', _⟩
  have hcard {T : Finset F[X]} {A : F[X] → CoeffSpace F (D+k) → Prop}
      (hT : T ⊆ S) (hA : ∀ y, A y x → liveHigh D k S idx y x)
      {v : F[X]} (hv : liveHigh D k S idx v x) (hvT : v ∉ T) :
      tests T A x ≤ (↑(coveringMultiplicity D k S x - 1 : ℕ) : ℝ) := by
    have hu1 : (T.filter fun y => A y x) ⊂ hits D k S x := by
      refine ⟨?_, fun h => hvT (Finset.mem_filter.mp (h (survivors_subset hv))).1⟩
      intro y hy
      obtain ⟨hy, ha⟩ := Finset.mem_filter.mp hy
      exact mem_hits.mpr ⟨hT hy, liveHigh_hit (hA y ha)⟩
    have hc := Finset.card_lt_card hu1
    rw [tests_card, ← card_hits]
    exact_mod_cast (show (T.filter fun y => A y x).card ≤ (hits D k S x).card - 1 by omega)
  exact ⟨hcard hj (fun _ h => h) hu' (fun h => Finset.disjoint_left.mp hdj h hu),
    hcard hz (fun _ h => h.1) hg' (Finset.disjoint_left.mp hdj hg)⟩


end
end FunctionFieldLRC.Quadratic.LinearRange
