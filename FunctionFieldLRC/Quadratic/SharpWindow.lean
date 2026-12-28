import FunctionFieldLRC.Quadratic.LabelClearing
import FunctionFieldLRC.Quadratic.SecondWindow

/-!
# Compression with a linear directness horizon

Separated prime-power frequencies give a multiplier of assigned degree
at most 101 a. The same linear window suffices for concentration and for
the transport of all short relations into the packed model.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection Rank

variable {F ι : Type*} [Field F] [Fintype ι] {b : ι → F[X]} {w : ι → ℕ}
    {D k a L R : ℕ} {S U V : Finset F[X]} {B E : F[X] → F[X]}
    {e : F[X] → ℕ} {A : F[X] → ι → F[X]}

/-- Choose reduced labels on any subfamily of a rational block family. -/
theorem reduced_labels (hV : V ⊆ U) (h : RationalBlocks U b w B a) :
    ∃ (e : F[X] → ℕ) (E : F[X] → F[X]) (A : F[X] → ι → F[X]),
      ∀ g ∈ V, e g ≤ a ∧ Reduced b w 0 g (e g) (E g) (A g) := by
  classical
  have hred (g : F[X]) (hg : g ∈ V) :
      ∃ (m : ℕ) (C : F[X]) (H : ι → F[X]), m ≤ a ∧ Reduced b w 0 g m C H := by
    obtain ⟨hne, hd, T, ht, he⟩ := h g (hV hg)
    have hr : BlockIntersection.Rep b w 0 g a (B g) T :=
      ⟨hne, hd, by simpa using ht, he.symm.trans (mul_comm _ _)⟩
    obtain ⟨m, hm, C, H, hr'⟩ := hr.reduce
    exact ⟨m, C, H, hm, hr'⟩
  choose! e E A hr using hred
  exact ⟨e, E, A, hr⟩

theorem sharp_window [Fintype F] (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) (hV : V ⊆ S) (hv : 95 * S.card ≤ 100 * V.card)
    (ha : 0 < a) (hR : 1000 * a ≤ R) (hL : 104 * a + 2048 * k ≤ L)
    (hi : Function.Injective (blocks b w (L + 1)))
    (hw : (∑ i, (w i + (L + 1))) ≤ 2 * k * (L + 1))
    (hr : ∀ g ∈ V, e g ≤ a ∧ Reduced b w 0 g (e g) (E g) (A g))
    (hgap : ∀ P : F[X], Irreducible P → ∀ j : ℕ,
      let t := (denomIndices V E (P ^ (j + 1))).card
      R * t < V.card ∨ V.card ≤ 100 * t) :
    ∃ d ≤ 2 * k * (L + 1) + 101 * a, Model k (2048 * k + 1) d 32 S := by
  classical
  have hn := (pow_pos Fintype.card_pos k).trans_le (power_le_family_card_of_cover hc)
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hd : FamilyInDegree D V := fun g hg => hc.1 g (hV hg)
  obtain ⟨M, s, C, c, H, hm, hms, hs, _, hred, hp, ht⟩ :=
    label_primitive_image (label_rational_blocks hr) hne ha hR hgap hd
  let S' := S.image (fun g => M * g)
  let V' := V.image (fun g => M * g)
  have hc' : IsCoveringFamily (D + s) k S' := scale_cover hc hm hms
  have hcs : S'.card = S.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hcv : V'.card = V.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hsub : V' ⊆ S' := Finset.image_subset_image hV
  have hinner := primitive_window (by omega) hc' (by rwa [hcs]) (by omega) (by omega)
    hsub (by omega) (by omega : s + 3 * a + 2 * k ≤ L) hi hred hp ha ht
  obtain ⟨I, his, hic, him⟩ :=
    pullback_space (S := S) (s := s) (f := b) (w := w) hm
      (S'.filter fun g => g ∈ space b w (s + 1)) (Finset.filter_subset _ _)
      (fun _ hg => (Finset.mem_filter.mp hg).2)
  rw [hcs, ← hic] at hinner
  have hshort : s + (2048 * k + 1) ≤ L + 1 := by omega
  have hdim : (∑ i, (w i + (s + (2048 * k + 1)))) ≤ 2 * k * (L + 1) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.add_le_add_left hshort (w i))).trans hw
  exact ⟨_, Nat.add_le_add hdim hs, packed_model hc (by omega) (by omega)
    (ShiftDecomposition.injective_mono hshort hi) hm hms his hinner him⟩

end FunctionFieldLRC.Quadratic.LinearRange
