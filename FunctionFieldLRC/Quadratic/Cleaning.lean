import FunctionFieldLRC.Rank.CoveringMultiplicity

/-!
# Excess incidences and ordered cleaning

The counting measure on coefficient vectors has total mass q^(D+k).
All estimates below are integer versions of uniform probability bounds.
The cleaning comparisons use the original hits, including hits that
are themselves removed by an earlier speed.
-/

namespace FunctionFieldLRC.Quadratic.Cleaning

open Polynomial Rank

noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S J K : Finset F[X]}
  {x : CoeffSpace F (D + k)} {f g : F[X]}

/-- Original hit set for a fixed coefficient vector. -/
def hits (D k : ℕ) (S : Finset F[X]) (x : CoeffSpace F (D + k)) : Finset F[X] := by
  classical
  exact S.filter fun p ↦ InKernel D k p x

@[simp] theorem mem_hits : f ∈ hits D k S x ↔ f ∈ S ∧ InKernel D k f x := by
  classical
  exact Finset.mem_filter

theorem card_hits : (hits D k S x).card = coveringMultiplicity D k S x := rfl

theorem hits_mono (hJ : J ⊆ S) : hits D k J x ⊆ hits D k S x := by
  intro p hp
  exact mem_hits.mpr ⟨hJ (mem_hits.mp hp).1, (mem_hits.mp hp).2⟩

theorem hits_nonempty (hS : IsCoveringFamily D k S) (x : CoeffSpace F (D + k)) :
    (hits D k S x).Nonempty :=
  Finset.card_pos.mp (one_le_coveringMultiplicity hS x)

section Excess

variable [Fintype F]

/-- The total of the positive parts of the multiplicity minus one.
For a cover this is the ambient cardinality times Δ. -/
def totalExcess (D k : ℕ) (S : Finset F[X]) : ℕ :=
  ∑ x : CoeffSpace F (D + k), (coveringMultiplicity D k S x - 1)

theorem totalExcess_eq (hS : IsCoveringFamily D k S) :
    totalExcess D k S = (S.card - Fintype.card F ^ k) * Fintype.card F ^ D := by
  have hsum : totalExcess D k S + Fintype.card F ^ (D + k) =
      S.card * Fintype.card F ^ D := by
    rw [← sum_coveringMultiplicity (k := k) hS.1]
    have hone : (∑ _x : CoeffSpace F (D + k), (1 : ℕ)) =
        Fintype.card F ^ (D + k) := by simp
    rw [← hone, totalExcess, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (one_le_coveringMultiplicity hS x)
  rw [Nat.sub_mul, mul_comm (Fintype.card F ^ k), ← pow_add]
  exact (Nat.sub_eq_of_eq_add hsum.symm).symm

theorem totalExcess_mono (D k : ℕ) (hJ : J ⊆ S) :
    totalExcess D k J ≤ totalExcess D k S := by
  apply Finset.sum_le_sum
  intro x _
  exact Nat.sub_le_sub_right (Finset.card_le_card (hits_mono (x := x) hJ)) 1

/-- The exact numerator bound from the geometric series, including the -1. -/
theorem size_excess_mul_le {N q k : ℕ} (hq : 1 ≤ q) (hN : N ≤ projectiveThreshold q k) :
    (N - q ^ k) * (q - 1) ≤ q ^ k - 1 := by
  rw [projectiveThreshold, Finset.sum_range_succ] at hN
  have h : N - q ^ k ≤ ∑ i ∈ Finset.range k, q ^ i := by omega
  exact (Nat.mul_le_mul_right (q - 1) h).trans_eq (geom_sum_mul_of_one_le hq k)

/-- Formula (1), after multiplication by (q-1) times the sample size. -/
theorem totalExcess_mul_le (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) :
    totalExcess D k S * (Fintype.card F - 1) ≤ Fintype.card F ^ (D + k) := by
  rw [totalExcess_eq hS, mul_comm _ (Fintype.card F ^ D), mul_assoc, pow_add]
  exact Nat.mul_le_mul_left _ ((size_excess_mul_le Fintype.one_lt_card.le hN).trans
    (Nat.sub_le _ _))

/-- Every subfamily satisfies the same uniform positive-part bound. -/
theorem subfamily_excess_mul_le (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hJ : J ⊆ S) :
    totalExcess D k J * (Fintype.card F - 1) ≤ Fintype.card F ^ (D + k) :=
  (Nat.mul_le_mul_right _ (totalExcess_mono D k hJ)).trans (totalExcess_mul_le hS hN)

/-- The simultaneous-hit event for two subfamilies of speeds. -/
def simultaneous (D k : ℕ) (J K : Finset F[X]) : Finset (CoeffSpace F (D + k)) :=
  Finset.univ.filter fun x ↦ 0 < coveringMultiplicity D k J x ∧ 0 < coveringMultiplicity D k K x

theorem simultaneous_card_le (D k : ℕ) (hJ : J ⊆ S) (hK : K ⊆ S) (hd : Disjoint J K) :
    (simultaneous D k J K).card ≤ totalExcess D k S := by
  rw [simultaneous, Finset.card_filter, totalExcess]
  apply Finset.sum_le_sum
  intro x _
  split
  · rename_i h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (hits D k J x).card from h.1)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (hits D k K x).card from h.2)
    have hab : a ≠ b := by
      rintro rfl
      exact Finset.disjoint_left.mp hd (mem_hits.mp ha).1 (mem_hits.mp hb).1
    have ht : 1 < coveringMultiplicity D k S x :=
      Finset.one_lt_card_iff.mpr ⟨a, b, hits_mono hJ ha, hits_mono hK hb, hab⟩
    omega
  · exact Nat.zero_le _

theorem simultaneous_card_mul_le (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hJ : J ⊆ S) (hK : K ⊆ S) (hd : Disjoint J K) :
    (simultaneous D k J K).card * (Fintype.card F - 1) ≤ Fintype.card F ^ (D + k) :=
  (Nat.mul_le_mul_right _ (simultaneous_card_le D k hJ hK hd)).trans (totalExcess_mul_le hS hN)

end Excess

section Ordered

variable {idx : F[X] → ℕ} {near : F[X] → F[X] → Prop}

/-- Every finite family admits an injective numbering, extended arbitrarily
outside the family. -/
theorem exists_numbering (S : Finset F[X]) :
    ∃ idx : F[X] → ℕ, Set.InjOn idx (S : Set F[X]) := by
  classical
  refine ⟨fun p ↦ if h : p ∈ S then (S.equivFin ⟨p, h⟩).val else 0, ?_⟩
  intro p hp q hq he
  have hp' : p ∈ S := hp
  have hq' : q ∈ S := hq
  simp only [dif_pos hp', dif_pos hq'] at he
  exact congrArg Subtype.val (S.equivFin.injective (Fin.ext he))

/-- Survivors are compared against every earlier *original* hit. -/
def survivors (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (near : F[X] → F[X] → Prop) (x : CoeffSpace F (D + k)) : Finset F[X] := by
  classical
  exact (hits D k S x).filter fun p ↦ ∀ q ∈ hits D k S x, idx q < idx p → ¬ near p q

@[simp] theorem mem_survivors : f ∈ survivors D k S idx near x ↔
    f ∈ hits D k S x ∧ ∀ g ∈ hits D k S x, idx g < idx f → ¬ near f g := by
  classical
  exact Finset.mem_filter

theorem survivors_subset : survivors D k S idx near x ⊆ hits D k S x :=
  fun _ h ↦ (mem_survivors.mp h).1

theorem survivors_nonempty_iff :
    (survivors D k S idx near x).Nonempty ↔ (hits D k S x).Nonempty := by
  constructor
  · exact fun h ↦ h.mono survivors_subset
  · intro h
    obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image _ idx h
    exact ⟨p, mem_survivors.mpr ⟨hp, fun q hq hlt ↦
      False.elim ((not_lt_of_ge (hpmin q hq)) hlt)⟩⟩

theorem survivors_separated (hi : Set.InjOn idx (S : Set F[X])) (hs : ∀ ⦃p q⦄, near p q → near q p)
    (hf : f ∈ survivors D k S idx near x) (hg : g ∈ survivors D k S idx near x)
    (hne : f ≠ g) : ¬ near f g := by
  obtain ⟨hf₀, hf₁⟩ := mem_survivors.mp hf
  obtain ⟨hg₀, hg₁⟩ := mem_survivors.mp hg
  rcases lt_trichotomy (idx f) (idx g) with hlt | heq | hgt
  · exact fun h ↦ hg₁ f hf₀ hlt (hs h)
  · exact False.elim (hne (hi (mem_hits.mp hf₀).1 (mem_hits.mp hg₀).1 heq))
  · exact hf₁ g hg₀ hgt

/-- Cleaned multiplicity R. -/
def cleanCount (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (near : F[X] → F[X] → Prop) (x : CoeffSpace F (D + k)) : ℕ :=
  (survivors D k S idx near x).card

theorem cleanCount_le :
    cleanCount D k S idx near x ≤ coveringMultiplicity D k S x :=
  Finset.card_le_card survivors_subset

theorem cleanCount_pos_iff :
    0 < cleanCount D k S idx near x ↔ 0 < coveringMultiplicity D k S x := by
  rw [cleanCount, ← card_hits, Finset.card_pos, Finset.card_pos, survivors_nonempty_iff]

theorem cleanCount_bounds (hS : IsCoveringFamily D k S) :
    1 ≤ cleanCount D k S idx near x ∧ cleanCount D k S idx near x ≤ coveringMultiplicity D k S x :=
  ⟨cleanCount_pos_iff.mpr (one_le_coveringMultiplicity hS x), cleanCount_le⟩

/-- The removed hits, including hits covered by more than one deletion event. -/
def removed (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (near : F[X] → F[X] → Prop) (x : CoeffSpace F (D + k)) : Finset F[X] := by
  classical
  exact hits D k S x \ survivors D k S idx near x

theorem mem_removed : f ∈ removed D k S idx near x ↔
    f ∈ hits D k S x ∧ ∃ g ∈ hits D k S x, idx g < idx f ∧ near f g := by
  classical
  simp only [removed, Finset.mem_sdiff, mem_survivors]
  push Not
  tauto

theorem removed_card :
    (removed D k S idx near x).card =
      coveringMultiplicity D k S x - cleanCount D k S idx near x := by
  classical
  exact Finset.card_sdiff_of_subset survivors_subset

/-- Even for a subfamily which does not cover, deletion never costs
more than the positive excess at a single point. -/
theorem removed_card_le :
    (removed D k S idx near x).card ≤ coveringMultiplicity D k S x - 1 := by
  rw [removed_card]
  by_cases hp : 0 < coveringMultiplicity D k S x
  · have h : 0 < cleanCount D k S idx near x := cleanCount_pos_iff.mpr hp
    omega
  · omega

end Ordered

section Totals

variable [Fintype F]

/-- For a fixed speed, the union of all its deletion events. -/
def deletionEvent (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (near : F[X] → F[X] → Prop) (f : F[X]) : Finset (CoeffSpace F (D + k)) := by
  classical
  exact Finset.univ.filter fun x ↦ f ∈ removed D k S idx near x

theorem mem_deletionEvent {idx : F[X] → ℕ} {near : F[X] → F[X] → Prop} :
    x ∈ deletionEvent D k S idx near f ↔
      f ∈ hits D k S x ∧ ∃ g ∈ hits D k S x, idx g < idx f ∧ near f g := by
  classical
  simp only [deletionEvent, Finset.mem_filter, Finset.mem_univ, true_and, mem_removed]

variable (D k : ℕ) (idx : F[X] → ℕ) (near : F[X] → F[X] → Prop)

theorem sum_deletionEvent_card (J : Finset F[X]) :
    ∑ p ∈ J, (deletionEvent D k J idx near p).card =
      ∑ x : CoeffSpace F (D + k), (removed D k J idx near x).card := by
  classical
  simp only [deletionEvent, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.card_filter]
  apply congrArg Finset.card
  ext p
  rw [Finset.mem_filter]
  exact ⟨And.right, fun hp ↦ ⟨(mem_hits.mp (mem_removed.mp hp).1).1, hp⟩⟩

theorem total_removed_le (J : Finset F[X]) :
    ∑ x : CoeffSpace F (D + k), (removed D k J idx near x).card ≤ totalExcess D k J :=
  Finset.sum_le_sum fun _ _ ↦ removed_card_le

/-- The deletion side of (5), with the order and neighbourhoods chosen
independently on J. -/
theorem sum_deletionEvent_le (hJ : J ⊆ S) :
    ∑ p ∈ J, (deletionEvent D k J idx near p).card ≤ totalExcess D k S := by
  rw [sum_deletionEvent_card]
  exact (total_removed_le D k idx near J).trans (totalExcess_mono D k hJ)

/-- The unnormalised truncated second factorial moment. -/
def truncatedPairs (S : Finset F[X]) (m : ℕ) : ℕ :=
  ∑ x : CoeffSpace F (D + k),
    if cleanCount D k S idx near x < m then
      cleanCount D k S idx near x * (cleanCount D k S idx near x - 1)
    else 0

theorem truncatedPairs_le (J : Finset F[X]) (m : ℕ) :
    truncatedPairs D k idx near J m ≤ m * totalExcess D k J := by
  rw [totalExcess, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split
  · rename_i h
    exact Nat.mul_le_mul h.le (Nat.sub_le_sub_right cleanCount_le 1)
  · exact Nat.zero_le _

variable {D k}

theorem sum_deletionEvent_mul_le (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hJ : J ⊆ S) :
    (∑ p ∈ J, (deletionEvent D k J idx near p).card) * (Fintype.card F - 1) ≤
      Fintype.card F ^ (D + k) :=
  (Nat.mul_le_mul_right _ (sum_deletionEvent_le D k idx near hJ)).trans
    (totalExcess_mul_le hS hN)

theorem truncatedPairs_mul_le (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (m : ℕ) :
    truncatedPairs D k idx near S m * (Fintype.card F - 1) ≤
      m * Fintype.card F ^ (D + k) := by
  refine (Nat.mul_le_mul_right _ (truncatedPairs_le D k idx near S m)).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left m (totalExcess_mul_le hS hN)

end Totals

end

end FunctionFieldLRC.Quadratic.Cleaning

