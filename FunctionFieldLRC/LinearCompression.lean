import FunctionFieldLRC.LinearCapture
import FunctionFieldLRC.Quadratic.PartialCount

/-!
# The remaining obstruction after the weighted walk

This file proves a reduction. In particular, the size hypotheses in
'linear_window_capture' do not yet imply the conjectural equality.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial
universe u

variable {F : Type*} [Field F] [Fintype F] {k D : ℕ} {S : Finset F[X]}

structure CompressedObstruction (k D : ℕ) (S : Finset F[X]) : Prop where
  original : Obstruction k D S
  order : 2 ≤ k
  capture : ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
    S.card ≤ 1000 * (excluded (2048 * k) S v).card ∧
    (S.card - (excluded (4097 * k) S v).card) * (Fintype.card F - 1) ≤ 6000 * S.card
  model : ∃ d ≤ 200000000000 * k ^ 3, d ≤ Fintype.card F ^ 3 ∧
    RegularModel k (2048 * k + 1) d S
  core : ∃ I, DenseCore k S I ∧
    (Module.finrank F (shifts k I) + 3 ≤ Fintype.card F + k →
      Fintype.card F ≤ 181 + (partialOverlaps k I S).card)

theorem compress_obstruction (hk : 2 ≤ k) (ho : Obstruction k D S)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F) :
    CompressedObstruction k D S := by
  classical
  have hc := ho.cover
  have hN := ho.small.le
  refine ⟨ho, hk, ?_, cubic_model hk hc hN hq hlin, ?_⟩
  · obtain ⟨v, hv, hs, hm⟩ := linear_window_capture hk hc hN hq hlin
    have he := wide_enlarge_of_bound (M := 4097 * k) (by omega) hc hN (by omega) hm
      (by omega)
    have hsub : excluded (4097 * k) S v ⊆ S := fun _ h => (excluded_spec.mp h).1
    rw [Finset.card_sdiff_of_subset hsub] at he
    exact ⟨v, hv, hs, hm, he⟩
  · obtain ⟨I, hi⟩ := dense_core hk hc hN hq hlin
    exact ⟨I, hi, almost_q_intersections hk hc ho.small (by omega) (by omega) hi.1 hi.2.1⟩

theorem equality_iff_no_compressed_obstruction (F : Type*) [Field F] [Fintype F]
    (hk : 1 ≤ k) (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 50000 * k ≤ Fintype.card F) :
    coveringNumber F k = projectiveThreshold (Fintype.card F) k ↔
    ¬ ∃ D : ℕ, ∃ S : Finset F[X], CompressedObstruction k D S := by
  constructor
  · rintro he ⟨D, S, ho⟩
    exact ho.original.small.not_ge
      ((coveringNumber_eq_iff F k).mp he D S ho.original.cover)
  · intro hn
    by_cases h1 : k = 1
    · subst k
      rw [coveringNumber_one]
      simp [projectiveThreshold, Finset.sum_range_succ, add_comm]
    by_contra hbad
    obtain ⟨D, S, ho⟩ := exists_obstruction (by omega) (by omega) hbad
    exact hn ⟨D, S, compress_obstruction (by omega) ho hq hlin⟩

/-- The slope constant is still existential. The forward implication
places no extra conditions on the field characteristic. -/
theorem linear_iff_no_compressed_obstruction :
    LinearThreshold.{u} ↔
    ∃ C : ℕ, 50000 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F] (k : ℕ),
      1 ≤ k → 6 ^ 16 ≤ Fintype.card F → C * k ≤ Fintype.card F →
      ¬ ∃ D : ℕ, ∃ S : Finset F[X], CompressedObstruction k D S := by
  constructor
  · rintro ⟨C, _, h⟩
    refine ⟨max 50000 C, le_max_left _ _, ?_⟩
    intro F _ _ k hk hq hlin
    have hs := (Nat.mul_le_mul_right k (le_max_left 50000 C)).trans hlin
    exact (equality_iff_no_compressed_obstruction F hk hq hs).mp
      (h F k hk ((Nat.mul_le_mul_right k (le_max_right 50000 C)).trans hlin))
  · rintro ⟨C, hC, h⟩
    refine linear_iff_eventual.mpr ⟨C, 6 ^ 16, by omega, ?_⟩
    intro F _ _ k hk hq hlin
    exact (equality_iff_no_compressed_obstruction F hk hq
      ((Nat.mul_le_mul_right k hC).trans hlin)).mpr (h F k hk hq hlin)

end FunctionFieldLRC.Quadratic.LinearRange
