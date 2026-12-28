import FunctionFieldLRC.Quadratic.Distinct
import FunctionFieldLRC.Quadratic.Refinement
import FunctionFieldLRC.Quadratic.Capture

/-!
# The deletion budget for the actual transition

A local estimate holds for every family, even when it does not cover.
The total estimate uses the small excess of a cover of size at most Q.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Removal Cleaning

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]} {idx : F[X] → ℕ}

namespace Transition

theorem pointwise_dedup (hk : 1 ≤ k) (hd : FamilyInDegree D S) (idx : F[X] → ℕ) :
    PointwiseWeight D k S idx (dedup k S idx) := by
  intro f hf
  obtain ⟨hf0, hfD⟩ := hd f hf
  let q := Fintype.card F
  let J := dedup k S idx f
  calc
    removalWeightNum k f J * q ^ D ≤ ∑ g ∈ J, 12 * k * q ^ k * (piece D k f g).card := by
      rw [removalWeightNum, Finset.sum_mul]
      refine Finset.sum_le_sum fun g hg => ?_
      obtain ⟨hg0, hgD, hgk⟩ := (witnesses_dedup hd k idx).near hd hf g hg
      have hdeg := height_add_center hf0 hg0
      have hs : (center f g).natDegree + (k + pairHeight f g) ≤ D + k := by omega
      have hv : (samples (D + k) (k + pairHeight f g) (center f g)).card ≤
          12 * k * (piece D k f g).card :=
        avoidance_of_relevant (center_ne hf0 g) hs hk (fun _ hp => primesAt_spec.mp hp)
      rw [sample_weight hf0 hfD hg0 hgD hgk, mul_right_comm (12 * k)]
      exact Nat.mul_le_mul_right _ hv
    _ = 12 * k * q ^ k * ∑ g ∈ J, (piece D k f g).card := by rw [Finset.mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (pieces_le hd hf)

theorem deletion_budget (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 2400 * k + 1 ≤ Fintype.card F) (idx : F[X] → ℕ) :
    deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100 :=
  deletionCost_of_dedup hS hN hq (pointwise_dedup hk hS.1 idx)

theorem actual_walk_bounds (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X])) :
    Walk.Bounds S (rationalKernel D k S idx).P :=
  walkBounds_of_deletionCost hS hN (by nlinarith) hs hi
    (deletion_budget hk hS hN (by nlinarith) idx)

end Transition

/-- Only the upper bound on the stopped walk remains in the capture argument. -/
theorem capture_or_large_walk (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hs : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hi : Set.InjOn idx (S : Set F[X])) :
    Captured k S ∨ (S.card : ℝ) ^ (2 * k + 1) * stoppedBound (Fintype.card F) k S.card <
        survivalMass D k S idx := by
  rcases capture_or_excess hk hc hs hq hi with h | h | h
  · exact .inl h
  · exact (h.not_ge (Transition.deletion_budget hk hc hs (by nlinarith) idx)).elim
  · exact .inr h

end FunctionFieldLRC.Quadratic
