import FunctionFieldLRC.Quadratic.Dichotomy
import FunctionFieldLRC.Quadratic.DivideFrequent
import FunctionFieldLRC.Quadratic.ScaleExcess

/-!
# Removal of frequent homogeneous factors

The degree of the new family can drop. Uniform restriction preserves
the normalized multiplicity law, so the same excess budget applies at
the new degree. The cardinality loss is tracked separately.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k N : ℕ}
    {S I J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]}

variable {C R : ℕ}

/-- The two budgets of a near cover, with reference size N. -/
structure NearCover (D k N C : ℕ) (S : Finset F[X]) : Prop where
  degree : FamilyInDegree D S
  card : S.card ≤ N
  loss : (N - S.card) * (Fintype.card F - 1) ≤ C * N
  excess : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D

theorem NearCover.of_cover (hc : IsCoveringFamily D k S) : NearCover D k S.card 0 S :=
  ⟨hc.1, le_rfl, by simp, (totalExcess_eq hc).le⟩

theorem NearCover.miss (h : NearCover D k N C S) (hN : Fintype.card F ^ k ≤ N) :
    Nat.card {x // ¬hitSome D k S x} ≤ (N - S.card) * Fintype.card F ^ D :=
  miss_card_le h.degree hN h.card h.excess

open Classical in
/-- The retained family consists of exactly the multiples of (P,r), after
division. Every positive-degree factor is rare in the retained family. -/
def ReducedFamily (D k N C R : ℕ) (S : Finset F[X]) : Prop :=
  ∃ (P : F[X]) (r : ℕ) (T : Finset F[X]), P ≠ 0 ∧ P.natDegree + r ≤ D ∧
    T.image (fun f => P * f) = homogeneousFibre D S P r ∧
    NearCover (D - (P.natDegree + r)) k N (C + R) T ∧
    ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre (D - (P.natDegree + r)) T Q s).card * (Fintype.card F - 1) ≤
        R * S.card

theorem NearCover.divide (h : NearCover D k N C S) (hpos : 0 < S.card) (hr : 0 < R)
    (hq : 4 * R + 1 ≤ Fintype.card F)
    (hd : ∀ P : F[X], P ≠ 0 → ∀ r : ℕ,
      (homogeneousFibre D S P r).card * (Fintype.card F - 1) ≤ R * S.card ∨
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤ R * S.card) :
    ReducedFamily D k N C R S := by
  classical
  obtain ⟨P, r, T, hP, ha, ht, hc, him, hb, hs⟩ := exists_divided_fibre h.degree hpos hr hq hd
  have hts : T.card ≤ S.card := hc.trans_le (Finset.card_le_card homogeneousFibre_subset)
  refine ⟨P, r, T, hP, ha, him, ⟨ht, hts.trans h.card, ?_, ?_⟩, hs⟩
  · have hn := h.card
    rw [show N - T.card = (N - S.card) + (S.card - T.card) by omega, add_mul, add_mul]
    exact Nat.add_le_add h.loss (hb.trans (Nat.mul_le_mul_left _ hn))
  · let d := D - (P.natDegree + r)
    have hsub : T.image (fun f => P * f) ⊆ S := him ▸ homogeneousFibre_subset
    have he := (totalExcess_mono D k hsub).trans h.excess
    have ha' : P.natDegree + d ≤ D := by unfold d; omega
    rw [scale_totalExcess k ht hP ha'] at he
    apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card F ^ (D - d) by positivity)
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (show d ≤ D by omega)]
    exact he

/-- Exact covers lose at most 16 N / (q - 1) members. -/
theorem remove_frequent (hk : 0 < k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 65 ≤ Fintype.card F) :
    ReducedFamily D k S.card 0 16 S := by
  have hp := lt_of_lt_of_le (pow_pos Fintype.card_pos k) (power_le_family_card_of_cover hc)
  exact (NearCover.of_cover hc).divide hp (by decide) hq
    (divisor_dichotomy hk hc hN (by omega))

/-- The same reduction for near covers, with an explicit dependence on C. -/
theorem NearCover.remove_frequent (h : NearCover D k N C S) (hk : 0 < k)
    (hN : Fintype.card F ^ k ≤ N) (hN₂ : N ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 4 * (4 * (5 + C)) + 1 ≤ Fintype.card F) :
    ReducedFamily D k N C (4 * (5 + C)) S := by
  have hp := lt_of_lt_of_le (pow_pos Fintype.card_pos k) hN
  have hn : N ≤ 2 * S.card := by
    have hf := fourth_bound (R := 4 * (5 + C)) (by omega) hq
      (h.loss.trans (Nat.mul_le_mul_right N (by omega)))
    omega
  have he : 2 * (5 + C) * N ≤ 4 * (5 + C) * S.card :=
    (Nat.mul_le_mul_left _ hn).trans_eq (by ring)
  apply h.divide (by omega) (by omega) hq
  intro P hP r
  exact (near_divisor_dichotomy hk h.degree hN hN₂ h.card h.loss h.excess P hP r).imp
    (fun hl => hl.trans he) (fun hl => hl.trans he)

end
end FunctionFieldLRC.Quadratic.LinearRange
