import FunctionFieldLRC.Quadratic.NeighbourUpper
import FunctionFieldLRC.Quadratic.PrimitiveThin
import FunctionFieldLRC.Quadratic.ScaleCover
import FunctionFieldLRC.Quadratic.WideSeed

/-!
# Concentration in an independent block window

No bound on the original degrees is imposed. The first pass uses a
frequency threshold of 1/(1000a), where a is the capture height.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ} {s a L : ℕ}
    {U : Finset F[X]} {E : F[X] → F[X]} {e : F[X] → ℕ} {A : F[X] → ι → F[X]}

open Classical in
theorem primitive_window (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hq' : 12000 * k + 1 ≤ Fintype.card F)
    (hU : U ⊆ S) (hu : 7 * S.card ≤ 8 * U.card)
    (hL : s + 3 * a + 2 * k ≤ L) (hi : Function.Injective (blocks b w (L + 1)))
    (hr : ∀ g ∈ U, e g ≤ a ∧ Reduced b w s g (e g) (E g) (A g))
    (hp : ∀ P : F[X], Irreducible P → 1000 * a * (denomIndices U E P).card < U.card)
    (ha : 0 < a) (ht : 1000 * a * (U.filter (fun g => (E g).natDegree < e g)).card < U.card) :
    (S.card - (S.filter fun g => g ∈ space b w (s + 1)).card) *
      (Fintype.card F - 1) ≤ 32 * S.card := by
  classical
  let I := S.filter fun g => g ∈ space b w (s + 1)
  let T := U.filter fun g => (E g).natDegree < e g
  let J := U.filter fun g => 0 < (E g).natDegree ∧ (E g).natDegree = e g
  have hsub : U ⊆ I ∪ (J ∪ T) := by
    intro g hg
    obtain ⟨hga, hgr⟩ := hr g hg
    by_cases he : e g = 0
    · have hm := (hgr.inner_iff (ShiftDecomposition.injective_mono (by omega) hi)).mpr he
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hU hg, hm⟩)
    · apply Finset.mem_union_right
      have hd := hgr.den
      rcases lt_or_eq_of_le hd with hl | hl
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg, hl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg, by omega, hl⟩)
  have hj : 2 * J.card < S.card := positive_small hk hc hN hq hq' hU hL hi hr hp ha
  have ht' : 1000 * T.card < U.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right T.card (show 1000 ≤ 1000 * a by omega)) ht
  have hn := Finset.card_le_card hsub
  have hn' := Finset.card_union_le I (J ∪ T)
  have hn'' := Finset.card_union_le J T
  have hu' := Finset.card_le_card hU
  have hsize : S.card ≤ 4 * I.card := by omega
  exact window_small hk hc hN (R := 4) (by decide) (by omega)
    (by omega : s + 2 * k ≤ L + 2) hi hsize

/-- Clear frequent factors and pull the large inner family back to S. -/
theorem rational_window {B : F[X] → F[X]} (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hq' : 12000 * k + 1 ≤ Fintype.card F)
    (hU : U ⊆ S) (hu : 7 * S.card ≤ 8 * U.card) (ha : 0 < a)
    (hL : 1000 * a * a + 3 * a + 2 * k ≤ L) (hi : Function.Injective (blocks b w (L + 1)))
    (hr : RationalBlocks U b w B a) :
    ∃ (M : F[X]) (s : ℕ) (I : Finset F[X]), M ≠ 0 ∧ M.natDegree ≤ s ∧ s ≤ 1000 * a * a ∧
      I ⊆ S ∧ (S.card - I.card) * (Fintype.card F - 1) ≤ 32 * S.card ∧
      ∀ g ∈ I, M * g ∈ space b w (s + 1) := by
  classical
  have hn := (pow_pos Fintype.card_pos k).trans_le (power_le_family_card_of_cover hc)
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hd : FamilyInDegree D U := fun g hg => hc.1 g (hU hg)
  obtain ⟨M, s, E, e, A, hm, hms, hs, _, hr', hp, ht⟩ :=
    primitive_thin_image (hr.thin hne (R := 1000 * a) (by omega)) hd
  let S' := S.image (fun g => M * g)
  let U' := U.image (fun g => M * g)
  have hc' : IsCoveringFamily (D + s) k S' := scale_cover hc hm hms
  have hcs : S'.card = S.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hcu : U'.card = U.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hus : U' ⊆ S' := Finset.image_subset_image hU
  have hw := primitive_window hk hc' (by rwa [hcs]) hq hq' hus (by rwa [hcs, hcu])
    (by omega : s + 3 * a + 2 * k ≤ L) hi hr' hp ha ht
  obtain ⟨I, his, hic, him⟩ :=
    pullback_space (S := S) (s := s) (f := b) (w := w) hm
      (S'.filter fun g => g ∈ space b w (s + 1)) (Finset.filter_subset _ _)
      (fun _ hg => (Finset.mem_filter.mp hg).2)
  rw [hcs, ← hic] at hw
  exact ⟨M, s, I, hm, hms, hs, his, hw, him⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
