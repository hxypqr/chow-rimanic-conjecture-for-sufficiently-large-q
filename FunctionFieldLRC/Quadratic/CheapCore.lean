import FunctionFieldLRC.Quadratic.GoodLabels
import FunctionFieldLRC.Quadratic.Reduction

/-!
# A large core with cheap labels and rare extra factors

Intersect the desired subfamily with the cheap labels and the original
multiples of the frequent factor. Extra irreducible factors are counted
after division, using the rare fibres of the reduced family.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S U : Finset F[X]}

open Classical in
theorem cheap_core (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 1200000 * k + 1 ≤ Fintype.card F) (idx : F[X] → ℕ)
    (hU : U ⊆ S) (hsize : (S.card - U.card) * (Fintype.card F - 1) ≤ 6000 * S.card) :
    ∃ (V : Finset F[X]) (M : F[X]), V ⊆ U ∧ 95 * S.card ≤ 100 * V.card ∧ M ≠ 0 ∧
      (∀ g ∈ V, Cheap k S idx g ∧ M ∣ g) ∧ ∀ P : F[X], Irreducible P →
        100 * (V.filter (fun g => M * P ∣ g)).card ≤ S.card := by
  obtain ⟨M, r, T, hM, _, he, ht, hr⟩ := remove_frequent hk hc hN (by omega)
  let A := S.filter (Cheap k S idx)
  let B := T.image (fun g => M * g)
  let V := (U ∩ A) ∩ B
  have hA : A ⊆ S := Finset.filter_subset _ _
  have hB : B ⊆ S := by rw [show B = _ from he]; exact homogeneousFibre_subset
  have hV : V ⊆ B := Finset.inter_subset_right
  refine ⟨V, M, fun _ hv => (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1,
    ?_, hM, ?_, ?_⟩
  · have hq' : 1200000 ≤ Fintype.card F - 1 := by omega
    have hu := (Nat.mul_le_mul_left (S.card - U.card) hq').trans hsize
    have ha : 99 * S.card ≤ 100 * A.card := many_cheap hk hc hN (by omega) idx
    have hb := (Nat.mul_le_mul_left (S.card - T.card) hq').trans ht.loss
    have heq : B.card = T.card := Finset.card_image_of_injective _ (mul_right_injective₀ hM)
    have h1 := Finset.card_le_card (Finset.union_subset hU hA)
    have h2 := Finset.card_le_card (Finset.union_subset
      (show U ∩ A ⊆ S from Finset.inter_subset_left.trans hU) hB)
    have h3 := Finset.card_union_add_card_inter U A
    have h4 := Finset.card_union_add_card_inter (U ∩ A) B
    unfold V
    omega
  · intro g hg
    have ha : g ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hg).1).2
    obtain ⟨t, _, ht'⟩ := Finset.mem_image.mp (hV hg)
    exact ⟨(Finset.mem_filter.mp ha).2, t, ht'.symm⟩
  · intro P hP
    let C := homogeneousFibre (D - (M.natDegree + r)) T P 0
    have hsub : V.filter (fun g => M * P ∣ g) ⊆ C.image (fun g => M * g) := by
      intro g hg
      obtain ⟨hgv, hdvd⟩ := Finset.mem_filter.mp hg
      obtain ⟨t, hT, rfl⟩ := Finset.mem_image.mp (hV hgv)
      obtain ⟨z, hz⟩ := hdvd
      have hpt : P ∣ t := ⟨z, mul_left_cancel₀ hM (by rw [hz, mul_assoc])⟩
      exact Finset.mem_image_of_mem _ (show t ∈ C from mem_homogeneousFibre.mpr
        ⟨hT, hpt, by simpa using (ht.degree t hT).2⟩)
    have hc' := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hrare := hr P hP.ne_zero 0 (by simpa using hP.natDegree_pos)
    have hb := (Nat.mul_le_mul_left C.card (show 1600 ≤ Fintype.card F - 1 by omega)).trans hrare
    omega

end FunctionFieldLRC.Quadratic.LinearRange
