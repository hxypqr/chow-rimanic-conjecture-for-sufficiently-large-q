import FunctionFieldLRC.Quadratic.Loss

/-!
# Bounding the loss of cleaned pairs by deletion witnesses

An earlier neighbour may be omitted from a witness list when its removal
event is already represented. The cost in this file counts only the chosen
witnesses. The loss on the left is that of the actual cleaned transition.
-/

namespace FunctionFieldLRC.Quadratic.Transition

open Polynomial Cleaning

noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S : Finset F[X]} {idx : F[X] → ℕ}
  {J : F[X] → Finset F[X]} {f g : F[X]}

/-- A sublist of earlier close speeds accounting for every removal. -/
structure Witnesses (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (J : F[X] → Finset F[X]) : Prop where
  earlier : ∀ f ∈ S, ∀ g ∈ J f, g ∈ S ∧ idx g < idx f ∧ pairHeight f g ≤ k
  catches : ∀ f ∈ S, ∀ x : CoeffSpace F (D + k), InKernel D k f x →
    f ∉ survivors D k S idx (closePair k) x → ∃ g ∈ J f, InKernel D k g x

open Classical in
/-- The full lists may later be shortened by identifying equal events. -/
def allEarlier (k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f : F[X]) : Finset F[X] :=
  S.filter fun g ↦ idx g < idx f ∧ pairHeight f g ≤ k

theorem witnesses_allEarlier (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) :
    Witnesses D k S idx (allEarlier k S idx) := by
  classical
  constructor
  · intro f _ g hg
    exact Finset.mem_filter.mp hg
  · intro f hf x hfx hdel
    have hr : f ∈ removed D k S idx (closePair k) x :=
      Finset.mem_sdiff.mpr ⟨mem_hits.mpr ⟨hf, hfx⟩, hdel⟩
    obtain ⟨g, hg, hlt, hclose⟩ := (mem_removed.mp hr).2
    exact ⟨g, Finset.mem_filter.mpr ⟨(mem_hits.mp hg).1, hlt, hclose⟩, (mem_hits.mp hg).2⟩

theorem Witnesses.survives (hj : Witnesses D k S idx J) (hf : f ∈ S)
    (x : CoeffSpace F (D + k)) (hfx : InKernel D k f x) :
    f ∈ survivors D k S idx (closePair k) x ↔ ∀ g ∈ J f, ¬ InKernel D k g x := by
  constructor
  · intro h g hg hgx
    obtain ⟨hgs, hlt, hclose⟩ := hj.earlier f hf g hg
    exact (mem_survivors.mp h).2 g (mem_hits.mpr ⟨hgs, hgx⟩) hlt hclose
  · intro h
    by_contra hdel
    obtain ⟨g, hg, hgx⟩ := hj.catches f hf x hfx hdel
    exact h g hg hgx

theorem Witnesses.near (hj : Witnesses D k S idx J) (hd : FamilyInDegree D S)
    (hf : f ∈ S) :
    ∀ g ∈ J f, g ≠ 0 ∧ g.natDegree ≤ D ∧ pairHeight f g ≤ k := by
  intro g hg
  obtain ⟨hgs, _, hclose⟩ := hj.earlier f hf g hg
  exact ⟨(hd g hgs).1, (hd g hgs).2, hclose⟩

variable [Fintype F]

/-- For a far ordered pair, its original event partitions into actual
deletions and simultaneous survival against the witness lists. -/
theorem deleted_add_surviving (hj : Witnesses D k S idx J) (hf : f ∈ S) (hg : g ∈ S)
    (hfar : far k f g) :
    (∑ x, (rationalKernel D k S idx).deleted f g x) +
        (survivingPairHits D k f g (J f) (J g) : ℝ) = (pairHits D k f g : ℝ) := by
  classical
  rw [survivingPairHits, pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, ← Finset.sum_boole,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : InKernel D k f x ∧ InKernel D k g x
  · have h1 : f ∈ (rationalKernel D k S idx).live x ↔
        ∀ a ∈ J f, ¬ InKernel D k a x := hj.survives hf x h.1
    have h2 : g ∈ (rationalKernel D k S idx).live x ↔
        ∀ b ∈ J g, ¬ InKernel D k b x := hj.survives hg x h.2
    simp only [deleted, hfar, h, true_and, h1, h2, if_true]
    split_ifs <;> norm_num
  · simp [deleted, h]

private theorem scaled_count (hd : FamilyInDegree D S) (hf : f ∈ S) (hg : g ∈ S)
    (hfar : far k f g) : scale F D k * (pairHits D k f g : ℝ) = 1 := by
  obtain ⟨hf0, hdf⟩ := hd f hf
  obtain ⟨hg0, hdg⟩ := hd g hg
  have ht : k ≤ pairHeight f g := by have := hfar.2; omega
  have h := pairHits_mul_of_disjoint hf0 hdf hg0 hdg (shiftBlock_inf_eq_bot hf0 hdf hg0 hdg ht)
  rw [scale, div_mul_eq_mul_div, div_eq_iff (by positivity), one_mul, mul_comm]
  exact_mod_cast h

/-- Clearing q^k leaves precisely the two witness weight numerators. -/
theorem deleted_pair_le (hd : FamilyInDegree D S) (hj : Witnesses D k S idx J)
    (hf : f ∈ S) (hg : g ∈ S) :
    scale F D k * (∑ x, (rationalKernel D k S idx).deleted f g x) * (Fintype.card F : ℝ) ^ k ≤
      (removalWeightNum k f (J f) : ℝ) + removalWeightNum k g (J g) := by
  by_cases hfar : far k f g
  · have he := deleted_add_surviving hj hf hg hfar
    have hsc := scaled_count hd hf hg hfar
    have hb : (pairHits D k f g : ℝ) * (Fintype.card F : ℝ) ^ k ≤
        (survivingPairHits D k f g (J f) (J g) : ℝ) * (Fintype.card F : ℝ) ^ k +
        (pairHits D k f g : ℝ) *
          ((removalWeightNum k f (J f) : ℝ) + removalWeightNum k g (J g)) := by
      exact_mod_cast survivingPairHits_lower (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2
        hfar.2.le (hj.near hd hf) (hj.near hd hg)
    rw [← he, add_mul] at hb
    rw [add_comm ((survivingPairHits D k f g (J f) (J g) : ℝ) * (Fintype.card F : ℝ) ^ k)] at hb
    have ht := le_of_add_le_add_right hb
    rw [he] at ht
    have hh := mul_le_mul_of_nonneg_left ht (scale_pos (F := F) (D := D) (k := k)).le
    rwa [← mul_assoc, ← mul_assoc _ (pairHits D k f g : ℝ), hsc, one_mul] at hh
  · simp only [deleted, hfar, false_and, if_false, Finset.sum_const_zero, mul_zero, zero_mul]
    positivity

/-- Both endpoints contribute the same sum, so the factor is exactly 2N. -/
theorem deletionCost_mul_le (hd : FamilyInDegree D S) (hj : Witnesses D k S idx J) :
    deletionCost D k S idx * (Fintype.card F : ℝ) ^ k ≤
      2 * (S.card : ℝ) * ((∑ f ∈ S, removalWeightNum k f (J f) : ℕ) : ℝ) := by
  rw [deletionCost]
  calc
    _ = ∑ f ∈ S, ∑ g ∈ S, scale F D k * (∑ x, (rationalKernel D k S idx).deleted f g x) *
        (Fintype.card F : ℝ) ^ k := by simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ ∑ f ∈ S, ∑ g ∈ S,
        ((removalWeightNum k f (J f) : ℝ) + removalWeightNum k g (J g)) :=
      Finset.sum_le_sum fun _ hf ↦ Finset.sum_le_sum fun _ hg ↦ deleted_pair_le hd hj hf hg
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        Nat.cast_sum]
      ring

theorem deletionCost_le (hd : FamilyInDegree D S) (hj : Witnesses D k S idx J) :
    deletionCost D k S idx ≤
      2 * (S.card : ℝ) / (Fintype.card F : ℝ) ^ k *
        ((∑ f ∈ S, removalWeightNum k f (J f) : ℕ) : ℝ) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact deletionCost_mul_le hd hj

/-- The integer numerator condition for the one-percent cleaning budget. -/
theorem deletionCost_one_percent (hd : FamilyInDegree D S) (hj : Witnesses D k S idx J)
    (hw : 200 * (∑ f ∈ S, removalWeightNum k f (J f)) ≤ S.card * Fintype.card F ^ k) :
    deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100 := by
  have hw' : 200 * ((∑ f ∈ S, removalWeightNum k f (J f) : ℕ) : ℝ) ≤
      (S.card : ℝ) * (Fintype.card F : ℝ) ^ k := by exact_mod_cast hw
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ k)
  refine (deletionCost_mul_le hd hj).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) S.card)]

theorem deletionCost_of_weight_le (hd : FamilyInDegree D S) (hj : Witnesses D k S idx J)
    (hw : (∑ f ∈ S, removalWeightNum k f (J f)) ≤ S.card * Fintype.card F ^ k / 200) :
    deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100 :=
  deletionCost_one_percent hd hj (by omega)

/-- Bridge from the deletion weights to the actual transition used by the walk. -/
theorem walkBounds_of_witnesses (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X]))
    (hj : Witnesses D k S idx J)
    (hw : 200 * (∑ f ∈ S, removalWeightNum k f (J f)) ≤ S.card * Fintype.card F ^ k) :
    Walk.Bounds S (rationalKernel D k S idx).P :=
  walkBounds_of_deletionCost hS hN hq hs hi (deletionCost_one_percent hS.1 hj hw)

end

end FunctionFieldLRC.Quadratic.Transition

