import FunctionFieldLRC.Quadratic.Overlap

/-!
# Saturating an arbitrary core

Before testing the outer speeds, add every speed whose first k shifts
already belong to the span. Only genuine partial intersections remain.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Module

variable {F : Type*} [Field F] {D k : ℕ} {S I : Finset F[X]}

noncomputable def saturation (k : ℕ) (I S : Finset F[X]) : Finset F[X] := by
  classical
  exact S.filter (fun g => ∀ j : Fin k, X ^ j.val * g ∈ shifts k I)

theorem mem_saturation {g : F[X]} :
    g ∈ saturation k I S ↔ g ∈ S ∧ ∀ j : Fin k, X ^ j.val * g ∈ shifts k I := by
  classical
  exact Finset.mem_filter

theorem saturation_sub : saturation k I S ⊆ S := fun _ hg => (mem_saturation.mp hg).1

theorem sub_saturation (h : I ⊆ S) : I ⊆ saturation k I S :=
  fun _ hg => mem_saturation.mpr ⟨h hg, shift_mem hg⟩

theorem shifts_saturation (h : I ⊆ S) :
    shifts k (saturation k I S) = shifts k I := by
  apply le_antisymm
  · exact shifts_le fun _ hg => (mem_saturation.mp hg).2
  · exact shifts_le fun _ hg => shift_mem (sub_saturation h hg)

open Classical in
theorem saturation_strict (hd : FamilyInDegree D S) {g : F[X]}
    (hg : g ∈ S \ saturation k I S) :
    finrank F ↥(shifts k I ⊓ polynomialBlock k g) < k := by
  obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp hg
  have h0 := (hd g hg).1
  let H := polynomialBlock k g
  have he : finrank F H = k := finrank_polynomialBlock h0 k
  haveI : FiniteDimensional F H :=
    by unfold H polynomialBlock; infer_instance
  by_contra! hm
  have heq : shifts k I ⊓ H = H :=
    Submodule.eq_of_le_of_finrank_le inf_le_right (he.le.trans hm)
  apply hn
  refine mem_saturation.mpr ⟨hg, fun j => ?_⟩
  have hj : X ^ j.val * g ∈ H := by
    refine mem_polynomialBlock.mpr ⟨X ^ j.val, ?_, mul_comm _ _⟩
    rw [mem_degreeLT, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr j.isLt
  exact (show X ^ j.val * g ∈ shifts k I ⊓ H from heq.symm ▸ hj).1

noncomputable def partialOverlaps (k : ℕ) (I S : Finset F[X]) :=
  overlaps k (saturation k I S) S

variable [Fintype F]

theorem many_partial_overlaps (hS : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k) (hk : 2 ≤ k)
    (hq : k ≤ Fintype.card F + 1) (hq' : 2001 ≤ Fintype.card F) (hI : I ⊆ S)
    (hi : S.card ≤ 1000 * I.card)
    (hshort : finrank F (shifts k I) + 2 ≤ Fintype.card F + (k - 1)) :
    Fintype.card F ≤ 2000 * (partialOverlaps k I S).card := by
  classical
  have hd : FamilyInDegree D I := fun f hf => hS.1 f (hI hf)
  haveI : FiniteDimensional F (shifts k I) :=
    Submodule.finiteDimensional_of_le (shifts_bound hd k)
  refine many_overlaps hS hN hk hq hq' saturation_sub
    (hi.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (sub_saturation hI)))) ?_ ?_
  · refine (Nat.add_le_add_right (Submodule.finrank_mono ?_) 2).trans hshort
    exact shifts_le fun g hg j => (mem_saturation.mp hg).2
      ⟨j.val, j.isLt.trans_le (Nat.sub_le _ _)⟩
  · intro g hg
    rw [shifts_saturation hI]
    exact saturation_strict hS.1 hg

theorem lower_of_few_partial_overlaps (hS : IsCoveringFamily D k S)
    (hk : 2 ≤ k) (hq : k ≤ Fintype.card F + 1) (hq' : 2001 ≤ Fintype.card F)
    (hI : I ⊆ S) (hi : S.card ≤ 1000 * I.card)
    (hshort : finrank F (shifts k I) + 2 ≤ Fintype.card F + (k - 1))
    (hfew : 2000 * (partialOverlaps k I S).card < Fintype.card F) :
    projectiveThreshold (Fintype.card F) k ≤ S.card :=
  le_of_not_gt fun hN =>
    hfew.not_ge (many_partial_overlaps hS hN hk hq hq' hI hi hshort)

end FunctionFieldLRC.Quadratic
