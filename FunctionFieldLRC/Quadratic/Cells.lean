import FunctionFieldLRC.Quadratic.DivisorCount
import FunctionFieldLRC.Quadratic.Weight
import FunctionFieldLRC.Quadratic.Slope

/-!
# Weighted direction bounds from surviving divisors

For a fixed degree j the prescribed form is independent of the next output.
A degree-d factor surviving cancellation must divide both this form and the
denominator, including the factors at infinity. The number of denominators
and the mass per denominator give the two inputs to the binomial estimate.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F : Type*} [Field F] {k m j d : ℕ}

/-- C has homogeneous degree j and a surviving factor of homogeneous
degree d in the prescribed form f of assigned degree 3k. -/
def SurvivingDenominator (k j d : ℕ) (f C : F[X]) : Prop :=
  C.Monic ∧ C.natDegree ≤ j ∧
    ∃ p : F[X], p.Monic ∧ p ∣ f ∧ p.natDegree ≤ d ∧
      d - p.natDegree ≤ 3 * k - f.natDegree ∧ p ∣ C ∧ d - p.natDegree ≤ j - C.natDegree

variable [Fintype F]

/-- Aggregate the mass over the possible denominators of a cell. -/
theorem denominator_cell_mass_le {f : F[X]} (hf : f ≠ 0) (hdeg : f.natDegree ≤ 3 * k)
    (S : Finset F[X]) (hS : ∀ C ∈ S, SurvivingDenominator k j d f C)
    (w : F[X] → ℝ) (hw : ∀ C ∈ S,
      (m : ℝ) * w C * (Fintype.card F : ℝ) ^ j ≤ 1) :
    (m : ℝ) * (∑ C ∈ S, w C) * (Fintype.card F : ℝ) ^ j ≤
      ((3 * k).choose d : ℝ) * projectiveThreshold (Fintype.card F) (j - d) := by
  have hcard : S.card ≤ (3 * k).choose d * projectiveThreshold (Fintype.card F) (j - d) :=
    card_denominators_with_divisor_le hf hdeg hS
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ _C ∈ S, (1 : ℝ) := Finset.sum_le_sum hw
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard

/-- The weighted row bound applies to any allocation of mass satisfying
the individual denominator caps. It also holds for signed weights. -/
theorem weighted_direction_cells (hk : 1 ≤ k) (hm : 1 ≤ m)
    (f : ℕ → F[X]) (hf : ∀ j < k, f j ≠ 0 ∧ (f j).natDegree ≤ 3 * k)
    (S : ℕ → ℕ → Finset F[X])
    (hS : ∀ j < k, ∀ d ≤ j, ∀ C ∈ S j d, SurvivingDenominator k j d (f j) C)
    (w : ℕ → ℕ → F[X] → ℝ)
    (hw : ∀ j < k, ∀ d ≤ j, ∀ C ∈ S j d,
      (m : ℝ) * w j d C * (Fintype.card F : ℝ) ^ j ≤ 1) :
    (∑ j ∈ Finset.range k, ∑ d ∈ Finset.range (j + 1),
      ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ d * (∑ C ∈ S j d, w j d C)) ≤
      6 * k / (m : ℝ) := by
  exact weighted_direction_step (q := Fintype.card F) Fintype.one_lt_card hk hm
    (fun j d => ∑ C ∈ S j d, w j d C)
    (fun j hj d hd => denominator_cell_mass_le (hf j hj).1 (hf j hj).2
      (S j d) (hS j hj d hd) (w j d) (hw j hj d hd))

variable {ι : Type*} [DecidableEq F]

/-- Several outputs can have the same denominator. Only their total mass
in the fixed (j,d,C) fiber is bounded. -/
theorem weighted_direction_fibers (hk : 1 ≤ k) (hm : 1 ≤ m)
    (f : ℕ → F[X]) (hf : ∀ j < k, f j ≠ 0 ∧ (f j).natDegree ≤ 3 * k)
    (T : ℕ → ℕ → Finset ι) (C : ℕ → ℕ → ι → F[X])
    (hT : ∀ j < k, ∀ d ≤ j, ∀ i ∈ T j d, SurvivingDenominator k j d (f j) (C j d i))
    (w : ℕ → ℕ → ι → ℝ)
    (hw : ∀ j < k, ∀ d ≤ j, ∀ c ∈ (T j d).image (C j d),
      (m : ℝ) * (∑ i ∈ T j d with C j d i = c, w j d i) *
        (Fintype.card F : ℝ) ^ j ≤ 1) :
    (∑ j ∈ Finset.range k, ∑ d ∈ Finset.range (j + 1),
      ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ d * (∑ i ∈ T j d, w j d i)) ≤
      6 * k / (m : ℝ) := by
  let S := fun j d => (T j d).image (C j d)
  have hS : ∀ j < k, ∀ d ≤ j, ∀ c ∈ S j d, SurvivingDenominator k j d (f j) c := by
    intro j hj d hd c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact hT j hj d hd i hi
  refine le_of_eq_of_le ?_ (weighted_direction_cells hk hm f hf S hS
    (fun j d c => ∑ i ∈ T j d with C j d i = c, w j d i) hw)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  exact congrArg (fun a : ℝ => ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ d * a)
    (Finset.sum_fiberwise_of_maps_to (s := T j d) (t := S j d) (g := C j d)
      (fun _ hi => Finset.mem_image_of_mem (C j d) hi) (w j d)).symm

/-- A single output list with its assigned degrees and surviving denominators.
Each point appears once, even if several points share a denominator. -/
theorem weighted_direction_outputs (hk : 1 ≤ k) (hm : 1 ≤ m)
    (f : ℕ → F[X]) (hf : ∀ j < k, f j ≠ 0 ∧ (f j).natDegree ≤ 3 * k)
    (U : Finset ι) (J D : ι → ℕ) (C : ι → F[X]) (w : ι → ℝ)
    (hU : ∀ i ∈ U, J i < k ∧ D i ≤ J i ∧
      SurvivingDenominator k (J i) (D i) (f (J i)) (C i))
    (hw : ∀ j < k, ∀ d ≤ j, ∀ c : F[X],
      (m : ℝ) * (∑ i ∈ U with J i = j ∧ D i = d ∧ C i = c, w i) *
        (Fintype.card F : ℝ) ^ j ≤ 1) :
    (∑ i ∈ U, ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ D i * w i) ≤
      6 * k / (m : ℝ) := by
  let T := fun j d => (U.filter (fun i => J i = j)).filter (fun i => D i = d)
  have hT : ∀ j < k, ∀ d ≤ j, ∀ i ∈ T j d, SurvivingDenominator k j d (f j) (C i) := by
    intro j _ d _ i hi
    obtain ⟨h, hD⟩ := Finset.mem_filter.mp hi
    obtain ⟨hu, hJ⟩ := Finset.mem_filter.mp h
    rw [← hJ, ← hD]
    exact (hU i hu).2.2
  have hcap : ∀ j < k, ∀ d ≤ j, ∀ c ∈ (T j d).image C,
      (m : ℝ) * (∑ i ∈ T j d with C i = c, w i) * (Fintype.card F : ℝ) ^ j ≤ 1 := by
    intro j hj d hd c _
    simpa only [T, Finset.filter_filter, and_assoc] using hw j hj d hd c
  refine le_of_eq_of_le ?_ (weighted_direction_fibers hk hm f hf T
    (fun _ _ => C) hT (fun _ _ => w) hcap)
  let a := (Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)
  have hj : ∀ i ∈ U, J i ∈ Finset.range k :=
    fun i hi => Finset.mem_range.mpr (hU i hi).1
  rw [← Finset.sum_fiberwise_of_maps_to hj (fun i => a ^ D i * w i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : ∀ i ∈ U.filter (fun i => J i = j), D i ∈ Finset.range (j + 1) := by
    intro i hi
    obtain ⟨hu, hJ⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range, ← hJ]
    exact Nat.lt_succ_of_le (hU i hu).2.1
  rw [← Finset.sum_fiberwise_of_maps_to hd (fun i => a ^ D i * w i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- The bound in the paper is given for a fixed (j,C), before assigning the
surviving degree. Nonnegative transition weights pass this cap to every
subgroup obtained by choosing a surviving degree for each output. -/
theorem weighted_direction_of_fixed_denominator (hk : 1 ≤ k) (hm : 1 ≤ m)
    (f : ℕ → F[X]) (hf : ∀ j < k, f j ≠ 0 ∧ (f j).natDegree ≤ 3 * k)
    (U : Finset ι) (J D : ι → ℕ) (C : ι → F[X]) (w : ι → ℝ)
    (hU : ∀ i ∈ U, J i < k ∧ D i ≤ J i ∧
      SurvivingDenominator k (J i) (D i) (f (J i)) (C i))
    (hw : ∀ i ∈ U, 0 ≤ w i)
    (hcap : ∀ j < k, ∀ c : F[X],
      (m : ℝ) * (∑ i ∈ U with J i = j ∧ C i = c, w i) *
        (Fintype.card F : ℝ) ^ j ≤ 1) :
    (∑ i ∈ U, ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ D i * w i) ≤
      6 * k / (m : ℝ) := by
  apply weighted_direction_outputs hk hm f hf U J D C w hU
  intro j hj d _ c
  apply le_trans _ (hcap j hj c)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hu, hJ, _, hC⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hu, hJ, hC⟩
  · intro i hi _
    exact hw i (Finset.mem_filter.mp hi).1

end FunctionFieldLRC.Quadratic

namespace FunctionFieldLRC.Quadratic

open Polynomial Slope

variable {F : Type*} [Field F] [Fintype F] {k N j e : ℕ}
  (A : Transition F N k) {f g a b c : F[X]} {T : Finset F[X]}

open Classical in
private theorem group_weight_le (hT : ∀ u ∈ T, InGroup f g a b e j c u)
    (x : CoeffSpace F (N + k)) :
    (A.m : ℝ) * (∑ u ∈ T, A.weight f g u x) ≤
      (if x ∈ pairSamples N k f g then
        ((liveGroup N k A.S A.idx f g a b e j c x).card : ℝ) else 0) := by
  classical
  let L := liveGroup N k A.S A.idx f g a b e j c x
  rw [Finset.mul_sum]
  split
  · calc
      _ ≤ ∑ u ∈ T, if u ∈ L then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro u hu
        unfold Transition.weight
        split
        · rename_i h
          have hul : u ∈ L := mem_liveGroup.mpr ⟨h.2.1, hT u hu⟩
          rw [if_pos hul, ← mul_div_assoc, mul_one]
          have hpos : (0 : ℝ) < ((A.live x).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr ⟨u, h.2.1⟩
          apply (div_le_iff₀ hpos).mpr
          rw [one_mul]
          exact_mod_cast h.1.2.2.2
        · rw [mul_zero]
          split <;> norm_num
      _ ≤ (L.card : ℝ) := by
        rw [Finset.sum_boole]
        exact_mod_cast Finset.card_le_card (show T.filter (· ∈ L) ⊆ L from
          fun _ h => (Finset.mem_filter.mp h).2)
  · rename_i hx
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro u _
    unfold Transition.weight
    split
    · rename_i h
      exact (hx (mem_pairSamples.mpr ⟨A.live_hit h.1.2.1, A.live_hit h.1.2.2.1⟩)).elim
    · rw [mul_zero]

/-- The transition in (10) satisfies the denominator cap by the cleaned
triple-hit estimate. No separate bound on the number of outputs is needed. -/
theorem transition_group_cap (hS : FamilyInDegree N A.S)
    (hi : Set.InjOn A.idx (A.S : Set F[X])) (hf : f ∈ A.S) (hg : g ∈ A.S)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b) (hc : c ≠ 0)
    (he : max a.natDegree b.natDegree = e) (hj : j < k)
    (hT : ∀ u ∈ T, InGroup f g a b e j c u) :
    (A.m : ℝ) * (∑ u ∈ T, A.P f g u) * (Fintype.card F : ℝ) ^ j ≤ 1 := by
  classical
  by_cases hfar : Transition.far k f g
  · obtain ⟨hf0, hDf⟩ := hS f hf
    obtain ⟨hg0, hDg⟩ := hS g hg
    have h2 := hfar.2.le
    have hs : Transition.scale F N k * (pairHits N k f g : ℝ) = 1 := by
      have h := Transition.scaled_pair hf0 hDf hg0 hDg (show k ≤ pairHeight f g by omega)
      rw [Finset.sum_boole] at h
      rw [pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact h
    have hbound := groupMass_mul_le hS hi hf0 hDf hg0 hDg h2 ha hb hab hc he hj
    have hmass : (A.m : ℝ) * (∑ u ∈ T, A.P f g u) ≤ Transition.scale F N k *
        (groupMass N k A.S A.idx f g a b e j c : ℝ) := by
      unfold Transition.P
      rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ Transition.scale_pos.le
      apply (Finset.sum_le_sum (s := Finset.univ) (fun y _ => group_weight_le A hT y)).trans
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, groupMass,
        Nat.cast_sum]
    apply (mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ (Fintype.card F : ℝ) ^ j)).trans
    rw [mul_assoc, ← hs]
    apply mul_le_mul_of_nonneg_left _ Transition.scale_pos.le
    exact_mod_cast hbound
  · simp [Transition.P, Transition.weight, Transition.active, hfar]

/-- The actual cleaned transition obeys the weighted direction bound on
any subfamily with the fixed slope and the indicated surviving factors. -/
theorem transition_weighted_direction (hk : 1 ≤ k) (hm : 1 ≤ A.m)
    (hS : FamilyInDegree N A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hf : f ∈ A.S) (hg : g ∈ A.S)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (he : max a.natDegree b.natDegree = e)
    (H : ℕ → F[X]) (hH : ∀ j < k, H j ≠ 0 ∧ (H j).natDegree ≤ 3 * k)
    (J D : F[X] → ℕ) (C : F[X] → F[X])
    (hT : ∀ u ∈ T, J u < k ∧ D u ≤ J u ∧
      SurvivingDenominator k (J u) (D u) (H (J u)) (C u))
    (hgroup : ∀ u ∈ T, InGroup f g a b e (J u) (C u) u) :
    (∑ u ∈ T, ((Fintype.card F : ℝ) / ((3 * k : ℕ) : ℝ)) ^ D u * A.P f g u) ≤
      6 * k / (A.m : ℝ) := by
  classical
  apply weighted_direction_of_fixed_denominator hk hm H hH T J D C (A.P f g) hT
    (fun u _ => A.P_nonneg f g u)
  intro j hj c
  by_cases hc : c = 0
  · have hs : T.filter (fun u => J u = j ∧ C u = c) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu, _, hcu⟩ := Finset.mem_filter.mp hu
      exact (hT u hu).2.2.1.ne_zero (hcu.trans hc)
    rw [hs, Finset.sum_empty, mul_zero, zero_mul]
    exact zero_le_one
  · apply transition_group_cap A hS hi hf hg ha hb hab hc he hj
    intro u hu
    obtain ⟨hu, hju, hcu⟩ := Finset.mem_filter.mp hu
    rw [← hju, ← hcu]
    exact hgroup u hu

end FunctionFieldLRC.Quadratic
