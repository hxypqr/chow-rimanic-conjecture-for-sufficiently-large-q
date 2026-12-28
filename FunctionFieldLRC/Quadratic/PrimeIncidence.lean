import FunctionFieldLRC.Quadratic.PrimeSupport
import FunctionFieldLRC.Quadratic.Frequent

/-!
# Incidences with finite primes of a prescribed degree

Count incidences first by polynomial and then by monic divisor.
Each nonempty column is contained in a positive-degree homogeneous fibre.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F]

theorem prime_incidence {D N d : ℕ} {S : Finset F[X]} [Fintype F]
    (hd : FamilyInDegree D S)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ r : ℕ, 0 < Q.natDegree + r →
      (homogeneousFibre D S Q r).card * (Fintype.card F - 1) ≤ 148 * N) :
    (∑ f ∈ S, ((primeSupport f).filter fun P => P.natDegree = d).card) *
        (Fintype.card F - 1) ≤ Fintype.card F ^ d * (148 * N) := by
  classical
  have hrow (f) (hf : f ∈ S) :
      ((primeSupport f).filter fun P => P.natDegree = d).card =
        ∑ P ∈ monicLayer F d, if P ∈ primeSupport f then 1 else 0 := by
    rw [← Finset.card_filter]
    apply congrArg Finset.card
    ext P
    simp only [Finset.mem_filter, mem_monicLayer, mem_primeSupport (hd f hf).1]
    tauto
  have hcol (P : F[X]) : (S.filter fun f => P ∈ primeSupport f).card *
      (Fintype.card F - 1) ≤ 148 * N := by
    rcases (S.filter fun f => P ∈ primeSupport f).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨g, hg⟩ := h
    obtain ⟨hgS, hpg⟩ := Finset.mem_filter.mp hg
    have hp := ((mem_primeSupport (hd g hgS).1).mp hpg).2.1
    apply le_trans _ (hr P hp.ne_zero 0 (by simpa using hp.natDegree_pos))
    apply Nat.mul_le_mul_right
    apply Finset.card_le_card
    intro f hf
    obtain ⟨hfS, hpf⟩ := Finset.mem_filter.mp hf
    exact mem_homogeneousFibre.mpr
      ⟨hfS, ((mem_primeSupport (hd f hfS).1).mp hpf).2.2, by simpa using (hd f hfS).2⟩
  rw [Finset.sum_congr rfl hrow, Finset.sum_comm, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ monicLayer F d, 148 * N := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.card_filter]
      exact hcol P
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, card_monicLayer]

end FunctionFieldLRC.Quadratic.LinearRange
