import FunctionFieldLRC.Quadratic.PackedModel
import FunctionFieldLRC.Quadratic.Reduction

/-!
# Removal of frequent factors in a compressed model

Restrict the original index set to the preimage of the selected homogeneous
fibre. Dividing by its common factor preserves all short relations because
the same nonzero factor multiplies the whole sum.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Rank
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k n d : ℕ} {S : Finset F[X]}

open Classical in
/-- A model with uniformly bounded fibres for nontrivial homogeneous factors. -/
def RegularModel (k n d : ℕ) (S : Finset F[X]) : Prop :=
  ∃ (I : Finset F[X]) (τ : F[X] → F[X]), I ⊆ S ∧ Set.InjOn τ (I : Set F[X]) ∧
    Preserves n I τ ∧ NearCover d k S.card 180 (I.image τ) ∧
    ∀ P : F[X], P ≠ 0 → ∀ r : ℕ, 0 < P.natDegree + r →
      (homogeneousFibre d (I.image τ) P r).card * (Fintype.card F - 1) ≤ 148 * S.card

theorem Model.regularize (h : Model k n d 32 S) (hk : 2 ≤ k)
    (hc : IsCoveringFamily D k S) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) : ∃ e ≤ d, RegularModel k n e S := by
  classical
  obtain ⟨I, τ, hI, ht, hrel, hn⟩ := h
  obtain ⟨P, r, T, hP, _, he, hT, hrare⟩ :=
    hn.remove_frequent (by omega) (power_le_family_card_of_cover hc) hN (by omega)
  let J := I.filter (fun x => τ x ∈ T.image (fun t => P * t))
  have hj : J ⊆ I := Finset.filter_subset _ _
  have has (x : F[X]) : ∃ y : F[X], x ∈ J → y ∈ T ∧ P * y = τ x := by
    by_cases hx : x ∈ J
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).2
      exact ⟨y, fun _ => ⟨hy, hyx⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose σ hσ using has
  have heq : J.image σ = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hσ x hx).1
    · intro hy
      have hy' : P * y ∈ T.image (fun t => P * t) := Finset.mem_image_of_mem _ hy
      have hmem := hy'
      rw [he] at hmem
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp (homogeneousFibre_subset hmem)
      have hxj : x ∈ J := Finset.mem_filter.mpr ⟨hx, by rw [hxy]; exact hy'⟩
      exact Finset.mem_image.mpr ⟨x, hxj, mul_left_cancel₀ hP ((hσ x hxj).2.trans hxy)⟩
  refine ⟨d - (P.natDegree + r), Nat.sub_le _ _, J, σ, hj.trans hI, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    apply ht (hj hx) (hj hy)
    rw [← (hσ x hx).2, ← (hσ y hy).2, hxy]
  · intro m v c hv hdeg
    have hr := hrel m v c (fun i => hj (hv i)) hdeg
    have hm : (∑ i, τ (v i) * c i) = P * (∑ i, σ (v i) * c i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← (hσ (v i) (hv i)).2, mul_assoc]
    simp only [hm, mul_eq_zero, hP, false_or] at hr
    exact hr
  · rw [heq]
    exact hT
  · rw [heq]
    intro Q hQ s hs
    exact (hrare Q hQ s hs).trans (Nat.mul_le_mul_left _ hn.card)

end
end FunctionFieldLRC.Quadratic.LinearRange
