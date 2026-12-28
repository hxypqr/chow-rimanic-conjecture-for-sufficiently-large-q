import FunctionFieldLRC.Quadratic.Time
import FunctionFieldLRC.Quadratic.Upper
import FunctionFieldLRC.Rank.CoveringMultiplicity

/-!
# The unrestricted minimum in the Laurent-series model

The minimum runs over all finite covers, without a degree bound.
It is attained by a monic family, so the minimum agrees with counting
only one representative from each nonzero scalar class.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

noncomputable section

variable (F : Type*) [Field F] [Fintype F] (k : ℕ)

theorem standardCover_normCover :
    NormCover (Fintype.card F) k (standardCover F k) :=
  normCover_iff_exists_isCoveringFamily.mpr ⟨k, standardCover_covers F k⟩

theorem exists_normCover_size :
    ∃ n : ℕ, ∃ S : Finset F[X], NormCover (Fintype.card F) k S ∧ S.card = n :=
  ⟨_, standardCover F k, standardCover_normCover F k, rfl⟩

/-- The smallest number of nonzero polynomial speeds covering all Laurent times. -/
def coveringNumber : ℕ := by
  classical
  exact Nat.find (exists_normCover_size F k)

theorem coveringNumber_attained :
    ∃ S : Finset F[X], NormCover (Fintype.card F) k S ∧ S.card = coveringNumber F k := by
  classical
  exact Nat.find_spec (exists_normCover_size F k)

theorem coveringNumber_attained_finite :
    ∃ (D : ℕ) (S : Finset F[X]), IsCoveringFamily D k S ∧ S.card = coveringNumber F k := by
  obtain ⟨S, hc, hcard⟩ := coveringNumber_attained F k
  obtain ⟨D, hd⟩ := normCover_iff_exists_isCoveringFamily.mp hc
  exact ⟨D, S, hd, hcard⟩

variable {F k}

theorem coveringNumber_le_card {S : Finset F[X]} (hc : NormCover (Fintype.card F) k S) :
    coveringNumber F k ≤ S.card := by
  classical
  exact Nat.find_min' (exists_normCover_size F k) ⟨S, hc, rfl⟩

theorem coveringNumber_le_card_of_cover {S : Finset F[X]} {D : ℕ}
    (hc : IsCoveringFamily D k S) : coveringNumber F k ≤ S.card :=
  coveringNumber_le_card (normCover_iff_exists_isCoveringFamily.mpr ⟨D, hc⟩)

omit [Fintype F] in
/-- Scaling a speed preserves every homogeneous kernel equation. -/
theorem inKernel_monicScale {D : ℕ} {p : F[X]} {x : CoeffSpace F (D + k)}
    (hp : InKernel D k p x) : InKernel D k (p * C p.leadingCoeff⁻¹) x := by
  intro j
  rw [← mul_assoc]
  simp only [coeffPairing, coeffVector, coeff_mul_C, ← mul_assoc, ← Finset.sum_mul]
  exact mul_eq_zero_of_left (hp j) _

variable (F k)

/-- The minimum is also attained among monic representatives. -/
theorem coveringNumber_attained_monic :
    ∃ S : Finset F[X], NormCover (Fintype.card F) k S ∧
      (∀ p ∈ S, p.Monic) ∧ S.card = coveringNumber F k := by
  classical
  obtain ⟨D, S, hS, hcard⟩ := coveringNumber_attained_finite F k
  let T := S.image fun p ↦ p * C p.leadingCoeff⁻¹
  have hm (p : F[X]) (hp : p ∈ T) : p.Monic := by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    exact monic_mul_leadingCoeff_inv (hS.1 f hf).1
  have hc : IsCoveringFamily D k T := by
    constructor
    · intro p hp
      refine ⟨(hm p hp).ne_zero, ?_⟩
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
      exact (natDegree_mul_C_le f _).trans (hS.1 f hf).2
    · intro x
      obtain ⟨f, hf, he⟩ := hS.2 x
      exact ⟨_, Finset.mem_image_of_mem _ hf, inKernel_monicScale he⟩
  refine ⟨T, normCover_iff_exists_isCoveringFamily.mpr ⟨D, hc⟩, hm, ?_⟩
  exact le_antisymm (Finset.card_image_le.trans hcard.le) (coveringNumber_le_card_of_cover hc)

theorem coveringNumber_le_projectiveThreshold :
    coveringNumber F k ≤ projectiveThreshold (Fintype.card F) k :=
  (coveringNumber_le_card (standardCover_normCover F k)).trans (card_standardCover F k).le

theorem power_lt_coveringNumber (hk : 1 ≤ k) :
    Fintype.card F ^ k < coveringNumber F k := by
  obtain ⟨D, S, hS, hcard⟩ := coveringNumber_attained_finite F k
  exact (Rank.power_lt_family_card_of_cover hk hS).trans_le hcard.le

theorem coveringNumber_bounds (hk : 1 ≤ k) :
    Fintype.card F ^ k < coveringNumber F k ∧
      coveringNumber F k ≤ projectiveThreshold (Fintype.card F) k :=
  ⟨power_lt_coveringNumber F k hk, coveringNumber_le_projectiveThreshold F k⟩

theorem coveringNumber_one : coveringNumber F 1 = Fintype.card F + 1 := by
  obtain ⟨hl, hu⟩ := coveringNumber_bounds F 1 le_rfl
  simp [projectiveThreshold, Finset.sum_range_succ] at hl hu
  omega

/-- The exact remaining lower bound, with no degree restriction. -/
theorem coveringNumber_eq_iff :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
      ∀ (D : ℕ) (S : Finset F[X]), IsCoveringFamily D k S →
        projectiveThreshold (Fintype.card F) k ≤ S.card := by
  constructor
  · intro h D S hc
    exact h.ge.trans (coveringNumber_le_card_of_cover hc)
  · intro h
    obtain ⟨D, S, hS, hcard⟩ := coveringNumber_attained_finite F k
    exact le_antisymm (coveringNumber_le_projectiveThreshold F k) ((h D S hS).trans hcard.le)

/-- It suffices to prove the lower bound only for monic families. -/
theorem coveringNumber_eq_iff_monic :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
      ∀ (D : ℕ) (S : Finset F[X]), IsCoveringFamily D k S → (∀ p ∈ S, p.Monic) →
        projectiveThreshold (Fintype.card F) k ≤ S.card := by
  constructor
  · intro h D S hc _
    exact (coveringNumber_eq_iff F k).mp h D S hc
  · intro h
    obtain ⟨S, hS, hm, hcard⟩ := coveringNumber_attained_monic F k
    obtain ⟨D, hc⟩ := normCover_iff_exists_isCoveringFamily.mp hS
    exact le_antisymm (coveringNumber_le_projectiveThreshold F k) ((h D S hc hm).trans hcard.le)

end

end FunctionFieldLRC.Quadratic

