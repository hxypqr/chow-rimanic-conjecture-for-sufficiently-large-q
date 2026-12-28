import FunctionFieldLRC.Quadratic.PairBill

/-! # Pointwise tangent inequality for neighbour hits -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

theorem deletion_bill_mono (hd : FamilyInDegree D J) (h : I ⊆ J) :
    bill D k I (dedup k I idx) x ≤ bill D k J (dedup k J idx) x := by
  classical
  unfold bill
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega))
  apply Finset.sum_le_sum
  intro f hf
  have hfJ := h hf
  let A (K : Finset F[X]) := (dedup k K idx f).filter
    (fun g => InKernel D k f x ∧ InKernel D k g x)
  rw [← Finset.card_filter, ← Finset.card_filter]
  change (A I).card ≤ (A J).card
  have hi : Set.InjOn (removalLabel f) (A I : Set F[X]) :=
    (dedup_injOn k I idx f).mono (fun _ hg => (Finset.mem_filter.mp hg).1)
  rw [← Finset.card_image_of_injOn hi]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := A J) (f := removalLabel f))
  intro t ht
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hgd, hx⟩ := Finset.mem_filter.mp hg
  have hgi := dedup_subset hgd
  obtain ⟨hgI, hlt, hnear⟩ := Finset.mem_filter.mp hgi
  have hgj : g ∈ allEarlier k J idx f := Finset.mem_filter.mpr ⟨h hgI, hlt, hnear⟩
  obtain ⟨u, hu, hcu, hhu⟩ := dedup_rep hgj
  have huJ := (Finset.mem_filter.mp (dedup_subset hu)).1
  have hiff := removed_congr (hd _ hfJ).1 (hd _ hfJ).2 (hd _ (h hgI)).1 (hd _ (h hgI)).2
    (hd _ huJ).1 (hd _ huJ).2 hnear hcu hhu x
  exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hiff.mp hx⟩,
    (removalLabel_eq.mpr ⟨hcu, hhu⟩).symm⟩

theorem deletion_bill (hd : FamilyInDegree D I) (idx : F[X] → ℕ)
    (x : CoeffSpace F (D + k)) :
    coveringMultiplicity D k I x ≤ cleanCount D k I idx (closePair k) x +
      bill D k I (dedup k I idx) x := by
  classical
  rw [add_comm, ← Nat.sub_le_iff_le_add, ← removed_card]
  have hsub : removed D k I idx (closePair k) x ⊆ I :=
    fun _ hf => (mem_hits.mp (mem_removed.mp hf).1).1
  have hh : (removed D k I idx (closePair k) x).card =
      ∑ u ∈ I, if u ∈ removed D k I idx (closePair k) x then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    exact Finset.ext fun _ => (Finset.mem_filter.trans
      ⟨And.right, fun he => ⟨hsub he, he⟩⟩).symm
  rw [hh, bill]
  refine Finset.sum_le_sum fun u hu => ?_
  split
  · rename_i hr
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hr
    have hux := (mem_hits.mp hm).2
    obtain ⟨g, hg, hgx⟩ := (witnesses_dedup hd k idx).catches u hu x hux hn
    rw [← Finset.card_filter]
    exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hux, hgx⟩⟩
  · exact Nat.zero_le _

theorem square_bill (hd : FamilyInDegree D I) (hi : Set.InjOn idx (I : Set F[X]))
    (x : CoeffSpace F (D + k)) :
    (cleanCount D k I idx (closePair k) x) ^ 2 ≤ bill D k I (squareRows k I) x := by
  classical
  let A := survivors D k I idx (closePair k) x
  have hsub : A ⊆ I := fun _ hm => (mem_hits.mp (survivors_subset hm)).1
  have hA : (A.card ^ 2) = bill D k A (fun _ => A) x := by
    have h (u) (hu : u ∈ A) := (mem_hits.mp (survivors_subset hu)).2
    rw [bill, sq]
    symm
    calc
      _ = ∑ _u ∈ A, ∑ _v ∈ A, 1 := by
        apply Finset.sum_congr rfl
        intro u hu
        exact Finset.sum_congr rfl fun v hv => if_pos ⟨h u hu, h v hv⟩
      _ = _ := by simp
  apply hA.le.trans
  apply bill_mono hsub
  intro u hu v hv
  apply squareRows_mem.mpr
  refine ⟨hsub hv, or_iff_not_imp_left.mpr fun hne => lt_of_not_ge fun hn => ?_⟩
  rcases lt_trichotomy (idx u) (idx v) with hlt | he | hgt
  · rw [pairHeight_comm (hd _ (hsub hu)).1 (hd _ (hsub hv)).1] at hn
    exact (mem_survivors.mp hv).2 u (survivors_subset hu) hlt hn
  · exact hne (hi (hsub hu) (hsub hv) he)
  · exact (mem_survivors.mp hu).2 v (survivors_subset hv) hgt hn

def shared (D k : ℕ) (J : Finset F[X]) (g : F[X]) (x : CoeffSpace F (D + k)) : Prop :=
  InKernel D k g x ∧ 2 ≤ coveringMultiplicity D k J x

open Classical in
theorem count_shared (J : Finset F[X]) (x : CoeffSpace F (D + k)) :
    (∑ g ∈ J, if shared D k J g x then 1 else 0) ≤ 2 * (coveringMultiplicity D k J x - 1) := by
  classical
  by_cases he : 2 ≤ coveringMultiplicity D k J x
  · simp only [shared, he, and_true]
    rw [← Finset.card_filter]
    change coveringMultiplicity D k J x ≤ _
    omega
  simp [shared, he]

private theorem shared_of_hit (hg : g ∈ J) (hI : I ⊆ J) (hn : g ∉ I)
    (hx : InKernel D k g x) (hy : 0 < cleanCount D k I idx (closePair k) x) :
    shared D k J g x := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (survivors D k I idx (closePair k) x).card
    from hy)
  obtain ⟨hvi, hvx⟩ := mem_hits.mp (survivors_subset hv)
  refine ⟨hx, ?_⟩
  rw [← card_hits]
  exact Finset.one_lt_card.mpr ⟨g, mem_hits.mpr ⟨hg, hx⟩, v, mem_hits.mpr ⟨hI hvi, hvx⟩,
    fun h => hn (h ▸ hvi)⟩

open Classical in
theorem bill_tangent (hd : FamilyInDegree D J) (hi : Set.InjOn idx (J : Set F[X]))
    (hg : g ∈ J) (hI : I ⊆ J) (hn : g ∉ I) (hx : InKernel D k g x) :
    128 * coveringMultiplicity D k I x ≤
      bill D k I (squareRows k I) x + 128 * bill D k I (dedup k I idx) x +
        4096 * (if shared D k J g x then 1 else 0) := by
  classical
  have hd' : FamilyInDegree D I := fun _ h => hd _ (hI h)
  have hi' : Set.InjOn idx (I : Set F[X]) := hi.mono (show (I : Set F[X]) ⊆ J from hI)
  have hl := deletion_bill hd' idx x
  have hu := square_bill hd' hi' x
  let Y := cleanCount D k I idx (closePair k) x
  have hh : 128 * Y ≤ Y ^ 2 + 4096 * (if shared D k J g x then 1 else 0) := by
    by_cases h : 0 < Y
    · rw [if_pos (shared_of_hit hg hI hn hx h)]
      have he : 128 * (Y : ℤ) ≤ (Y : ℤ) ^ 2 + 4096 * 1 := by nlinarith [sq_nonneg ((Y : ℤ) - 64)]
      exact_mod_cast he
    · have hh : Y = 0 := by omega
      simp [hh]
  unfold Y at hh
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
