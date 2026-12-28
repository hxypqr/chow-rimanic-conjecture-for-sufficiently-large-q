import FunctionFieldLRC.Quadratic.PreservedRank
import FunctionFieldLRC.Quadratic.WeightedCapture
import FunctionFieldLRC.Quadratic.Saturation

/-!
# A large family of partial intersections is necessary

If a strict counterexample has a retained family of small shift rank,
saturate the family in the original space. Apart from at most 181 units
paid by the size of its complement, every unit of q must be accounted
for by an actual partial intersection.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

open Module

theorem loss_to_points {N t q : ℕ} (hk : 1 ≤ k) (hq : 100000 ≤ q)
    (hN : N ≤ projectiveThreshold q k) (hl : t * (q - 1) ≤ 180 * N) :
    t ≤ 181 * q ^ (k - 1) := by
  have h1 := threshold_mul (by omega : 1 ≤ q) k
  have h2 : N * (q - 1) ≤ q ^ (k + 1) := (Nat.mul_le_mul_right _ hN).trans (by omega)
  have h3 : 180 * q ^ 2 ≤ 181 * (q - 1) ^ 2 := by
    have he : q - 1 + 1 = q := by omega
    nlinarith [Nat.mul_le_mul_right (q - 1) (show 99999 ≤ q - 1 by omega)]
  have h4 : 0 < (q - 1) ^ 2 := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_right _ h4
  calc
    _ = t * (q - 1) * (q - 1) := by ring
    _ ≤ 180 * N * (q - 1) := Nat.mul_le_mul_right _ hl
    _ = 180 * (N * (q - 1)) := mul_assoc _ _ _
    _ ≤ 180 * q ^ (k + 1) := Nat.mul_le_mul_left _ h2
    _ = q ^ (k - 1) * (180 * q ^ 2) := by
      rw [show k + 1 = k - 1 + 2 by omega, pow_add]
      ring
    _ ≤ q ^ (k - 1) * (181 * (q - 1) ^ 2) := Nat.mul_le_mul_left _ h3
    _ = _ := by ring

variable [Fintype F]

theorem almost_q_intersections (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hkq : k ≤ Fintype.card F + 1)
    (hI : I ⊆ S) (hl : (S.card - I.card) * (Fintype.card F - 1) ≤ 180 * S.card)
    (hr : finrank F (shifts k I) + 3 ≤ Fintype.card F + k) :
    Fintype.card F ≤ 181 + (partialOverlaps k I S).card := by
  classical
  let q := Fintype.card F
  have hd : FamilyInDegree D I := fun f hf => hc.1 f (hI hf)
  haveI : FiniteDimensional F (shifts k I) :=
    Submodule.finiteDimensional_of_le (shifts_bound hd k)
  have hr' : finrank F (shifts (k - 1) (saturation k I S)) + 2 ≤ q + (k - 1) := by
    refine (Nat.add_le_add_right (Submodule.finrank_mono ?_) 2).trans
      (show finrank F (shifts k I) + 2 ≤ q + (k - 1) by unfold q; omega)
    exact shifts_le fun g hg j => (mem_saturation.mp hg).2
      ⟨j.val, j.isLt.trans_le (Nat.sub_le _ _)⟩
  have hcount := overlap_count hc hN hk hkq saturation_sub hr' (by
    intro g hg
    rw [shifts_saturation hI]
    exact saturation_strict hc.1 hg)
  have ht : (S \ saturation k I S).card ≤ 181 * q ^ (k - 1) := by
    rw [Finset.card_sdiff_of_subset saturation_sub]
    exact (Nat.sub_le_sub_left (Finset.card_le_card (sub_saturation hI)) _).trans
      (loss_to_points (by omega : 1 ≤ k) hq hN.le hl)
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hpos (k - 1))
  rw [add_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact hcount.trans (Nat.add_le_add_right ht _)

/-- Properties that can be checked directly on the original speeds. -/
def DenseCore (k : ℕ) (S I : Finset F[X]) : Prop :=
  I ⊆ S ∧ (S.card - I.card) * (Fintype.card F - 1) ≤ 180 * S.card ∧
    finrank F (shifts k I) ≤ 200000000000 * k ^ 3 + k

theorem dense_core (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F) :
    ∃ I, DenseCore k S I := by
  classical
  obtain ⟨d, hd, _, I, τ, hI, hi, hp, hn, _⟩ := cubic_model hk hc hN hq hlin
  have hl := hn.loss
  rw [Finset.card_image_of_injOn hi] at hl
  exact ⟨I, hI, hl, (hp.rank_le hi (by omega : k ≤ 2048 * k + 1) hn.degree).trans
    (Nat.add_le_add_right hd _)⟩

theorem near_full_partial_count (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F)
    (hwide : 200000000000 * k ^ 3 + 3 ≤ Fintype.card F) :
    ∃ I, DenseCore k S I ∧ Fintype.card F ≤ 181 + (partialOverlaps k I S).card := by
  obtain ⟨I, h⟩ := dense_core hk hc hN.le hq hlin
  exact ⟨I, h, almost_q_intersections hk hc hN (by omega) (by omega) h.1 h.2.1
    (by have hr := h.2.2; omega)⟩

theorem lower_of_missing_core (hk : 2 ≤ k) (hc : NormCover (Fintype.card F) k S)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F)
    (h : ∀ I, DenseCore k S I → finrank F (shifts k I) + 3 ≤ Fintype.card F + k ∧
      181 + (partialOverlaps k I S).card < Fintype.card F) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  by_contra! hn
  obtain ⟨D, hc'⟩ := normCover_iff_exists_isCoveringFamily.mp hc
  obtain ⟨I, hi⟩ := dense_core hk hc' hn.le hq hlin
  obtain ⟨hr, hl⟩ := h I hi
  exact hl.not_ge (almost_q_intersections hk hc' hn (by omega) (by omega) hi.1 hi.2.1 hr)


end
end FunctionFieldLRC.Quadratic.LinearRange
