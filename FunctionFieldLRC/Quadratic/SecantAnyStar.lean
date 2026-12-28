import FunctionFieldLRC.LinearProjection

/-!
# A typical row at arbitrary positive density

Select an anchor with a large edge to o and a sparse exceptional row.
All its other sufficiently large neighbours have size within a factor
of two of the anchored scale.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {ι : Type*}

theorem secant_star_any (S : Finset ι) (t : ι → ι → ℕ) (o : ι) (Bad : ι → ι → Prop)
    [DecidableRel Bad] {L : ℕ} {R : ℕ} (hr : 1 ≤ R) (_hL : 0 < L)
    (ht : ∀ f ∈ S, ∀ g ∈ S, ¬ Bad f g → 2 * L ≤ t o f → 2 * L ≤ t o g →
      t o f ≤ 2 * t o g ∧ t o g ≤ 2 * t o f ∧
      t o f ≤ 2 * t f g ∧ t f g ≤ 2 * t o f)
    (hdeg : S.card ≤ 100 * R * (S.filter fun f => 32 * L ≤ t o f).card)
    (hp : 0 < S.card)
    (hbad : 10 ^ 20 * R ^ 3 * ((S ×ˢ S).filter fun z => Bad z.1 z.2).card ≤ S.card ^ 2) :
    ∃ M : ℕ, ∃ C E : Finset ι, 32 * L ≤ M ∧ C ⊆ S ∧ S.card ≤ 200 * R * C.card ∧
      (∀ f ∈ C, M ≤ 2 * t o f ∧ t o f ≤ 2 * M) ∧ 10 ^ 15 * R ^ 2 * E.card ≤ S.card ∧
      (∀ f ∈ S, 2 * L ≤ t o f → f ∉ C → f ∈ E) := by
  classical
  let U := S.filter fun f => 32 * L ≤ t o f
  let row := fun f => S.filter (Bad f)
  have hU : U ⊆ S := Finset.filter_subset _ _
  have hrow : ∑ f ∈ S, (row f).card =
      ((S ×ˢ S).filter fun z => Bad z.1 z.2).card := by
    simp only [row, Finset.card_filter, Finset.sum_product]
  have hanchor : ∃ f ∈ U, 10 ^ 15 * R ^ 2 * (row f).card ≤ S.card := by
    by_contra! he
    have hsum : U.card * S.card ≤ 10 ^ 15 * R ^ 2 * ∑ f ∈ S, (row f).card := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ _ ∈ U, S.card := by simp
        _ ≤ ∑ f ∈ U, 10 ^ 15 * R ^ 2 * (row f).card :=
          Finset.sum_le_sum fun f hf => (he f hf).le
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => Nat.zero_le _
    rw [hrow] at hsum
    have hs := Nat.mul_le_mul_right S.card (show S.card ≤ 100 * R * U.card from hdeg)
    rw [mul_assoc (100 * R), ← sq] at hs
    have ht' : 1000 * S.card ^ 2 ≤ S.card ^ 2 := by
      calc
        _ ≤ 1000 * (100 * R * (U.card * S.card)) := Nat.mul_le_mul_left _ hs
        _ ≤ 1000 * (100 * R * (10 ^ 15 * R ^ 2 *
            ((S ×ˢ S).filter fun z => Bad z.1 z.2).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
        _ = 10 ^ 20 * R ^ 3 * ((S ×ˢ S).filter fun z => Bad z.1 z.2).card := by ring
        _ ≤ _ := hbad
    have := pow_pos hp 2
    omega
  obtain ⟨f,hf,hrow'⟩ := hanchor
  obtain ⟨hf',hl⟩ := Finset.mem_filter.mp hf
  let C := S.filter fun g => t o f ≤ 2 * t o g ∧ t o g ≤ 2 * t o f
  have hcover : ∀ g ∈ S, 2 * L ≤ t o g → g ∉ C → g ∈ row f := by
    intro g hg hg' hn
    refine Finset.mem_filter.mpr ⟨hg,?_⟩
    by_contra hnot
    have h := ht f hf' g hg hnot (by omega) hg'
    exact hn (Finset.mem_filter.mpr ⟨hg,h.1,h.2.1⟩)
  have hsub : U ⊆ C ∪ row f := by
    intro g hg
    obtain ⟨hg',hgl⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_union.mpr (or_iff_not_imp_left.mpr (hcover g hg' (by omega)))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine ⟨t o f,C,row f,hl,Finset.filter_subset _ _,?_,?_,hrow',hcover⟩
  · change S.card ≤ 100 * R * U.card at hdeg
    have hsmall : 200 * R * (row f).card ≤ S.card := by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hrow'
      refine Nat.mul_le_mul (by norm_num) ?_
      simpa only [pow_one] using Nat.pow_le_pow_right hr (by decide : 1 ≤ 2)
    have hs := hdeg.trans (Nat.mul_le_mul_left _ hc)
    rw [mul_add, mul_assoc 100, mul_assoc 100] at hs
    rw [mul_assoc 200] at hsmall ⊢
    omega
  · exact fun g hg => (Finset.mem_filter.mp hg).2
end FunctionFieldLRC.Quadratic.LinearRange
