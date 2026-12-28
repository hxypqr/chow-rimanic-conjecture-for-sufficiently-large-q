import FunctionFieldLRC.Quadratic.PrimeUnion
import FunctionFieldLRC.Quadratic.MixedUpper

/-!
# The mixed moment restricted to a high hit

For a pair of distinct low survivors, isolation puts the two speeds
beyond the short-relation threshold. A high survivor must be far from
both. The union estimate for the common prime thus applies to the
subfamily of eligible high speeds.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S J Z : Finset F[X]} {idx : F[X] → ℕ} {P M : F[X]}

theorem mixed_gate (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hj : J ⊆ S) (hz : Z ⊆ S) (hdj : Disjoint J Z) (hP : Irreducible P) (hM : M ≠ 0)
    (hJ : ∀ g ∈ J, M ∣ g) (hZ : ∀ u ∈ Z, M ∣ u ∧ ¬ M * P ∣ u)
    (hlabel : ∀ g ∈ J, ∀ u ∈ Z, ∀ v ∈ Z, ∀ e : Edge F, e.Valid k u v g → P ∣ e.C) :
    scale F D k * (∑ x, gated J (liveHigh D k S idx) Z (liveLow D k S idx) x) ≤
      (Z.card : ℝ) ^ 2 * ((J.card : ℝ) / (Fintype.card F : ℝ) ^ k +
        1 / (Fintype.card F : ℝ)) := by
  classical
  apply gated_bound
  intro u hu v hv
  by_cases hh : 2 * k ≤ pairHeight u v
  · let I := J.filter fun g => k < pairHeight u g ∧ k < pairHeight v g
    have hI : I ⊆ J := Finset.filter_subset _ _
    have hPu : CommonFactor P u v I := by
      obtain ⟨a, ha⟩ := (hZ u hu).1
      obtain ⟨b, hb⟩ := (hZ v hv).1
      refine ⟨M, a, b, hM, ha, hb, ?_, fun g hg => hJ g (hI hg)⟩
      intro h
      exact (hZ u hu).2 (ha.symm ▸ mul_dvd_mul_left M h)
    have hbound := prime_union (J := I) (D := D) (fun g hg => hd _ (hj (hI hg)))
      (hd u (hz hu)).1 (hd u (hz hu)).2 (hd v (hz hv)).1 (hd v (hz hv)).2 hh hP hPu
      (fun g hg => hlabel g (hI hg) u hu v hv) (fun _ hg => (Finset.mem_filter.mp hg).2)
    refine le_trans ?_ (hbound.trans (add_le_add
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hI))
        (by positivity)) le_rfl))
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    refine Finset.sum_le_sum fun x _ => ?_
    unfold flag
    split
    next h =>
      obtain ⟨⟨hxu, hxv, _⟩, g, hg, hxg⟩ := h
      have hgu : u ≠ g := fun h => Finset.disjoint_left.mp hdj hg (h ▸ hu)
      have hgv : v ≠ g := fun h => Finset.disjoint_left.mp hdj hg (h ▸ hv)
      have hgI : g ∈ I := Finset.mem_filter.mpr ⟨hg,
        liveHigh_far hd hi hxu.1 hxg hgu, liveHigh_far hd hi hxv.1 hxg hgv⟩
      rw [if_pos ⟨liveHigh_hit hxu.1, liveHigh_hit hxv.1, g, hgI, liveHigh_hit hxg⟩]
    next => split <;> norm_num
  · have hn (x : CoeffSpace F (D + k)) :
        ¬ ((liveLow D k S idx u x ∧ liveLow D k S idx v x ∧ u ≠ v) ∧
          ∃ g ∈ J, liveHigh D k S idx g x) := by
      rintro ⟨⟨hxu, hxv, hne⟩, _⟩
      exact hh (hxu.2 v (survivors_subset hxv.1) (liveHigh_far hd hi hxu.1 hxv.1 hne)).le
    simp only [flag, if_neg (hn _), Finset.sum_const_zero, mul_zero]
    positivity

end FunctionFieldLRC.Quadratic.LinearRange
