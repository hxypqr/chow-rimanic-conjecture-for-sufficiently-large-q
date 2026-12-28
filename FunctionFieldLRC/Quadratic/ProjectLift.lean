import FunctionFieldLRC.LinearQuadratic

/-!
# Height balls under a relation-preserving model

A singleton direction is a two-term relation. At every radius below the
preservation cutoff, each member of the image ball has a preimage in the
original ball, even when the model is not injective.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {D : ℕ} {I S : Finset F[X]}

/-- A nontrivial two-term relation bounds the height by its coefficient degrees. -/
theorem height_of_singleton {r : ℕ} {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : InDirections r [f] g) : pairHeight f g ≤ r := by
  obtain ⟨B, A, hB, hb, ha, he⟩ := h
  change (∑ i : Fin 1, [f].get i * A i) = g * B at he
  rw [Fin.sum_univ_one] at he
  change f * A 0 = g * B at he
  have short {p : F[X]} (hp : p.natDegree ≤ r) : p ∈ degreeLT F (r + 1) := by
    rwa [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
  by_contra! hh
  exact hB (short_relation_zero hf hg (Nat.succ_le_of_lt hh)
    (short (ha 0)) (short hb) he).2

open Classical in
/-- A height ball in the model cannot contain more speeds than the
corresponding ball in the original family. -/
theorem Preserves.pull_ball {n r : ℕ} {τ : F[X] → F[X]} (hp : Preserves n I τ)
    (hI : I ⊆ S) (hd : FamilyInDegree D S) (hr : r < n) {f : F[X]} (hf : f ∈ I)
    (ht : ∀ g ∈ I, τ g ≠ 0) :
    ((I.image τ).filter (fun y => pairHeight (τ f) y ≤ r)).card ≤
      (S.filter (fun g => pairHeight f g ≤ r)).card := by
  apply le_trans _ (Finset.card_image_le (f := τ))
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy, hb⟩ := Finset.mem_filter.mp hy
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hI hg, ?_⟩, rfl⟩
  apply height_of_singleton (hd _ (hI hf)).1 (hd _ (hI hg)).1
  apply (hp.inDirections_iff (u := [f]) hr (by simpa using hf) hg).mp
  exact inDirections_singleton_of_height (ht _ hf) hb

end FunctionFieldLRC.Quadratic.LinearRange
