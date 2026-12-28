import FunctionFieldLRC.Quadratic.PrimeCount
import FunctionFieldLRC.Quadratic.Sieve
import FunctionFieldLRC.Quadratic.RemovalEvents

/-!
# Refinements of homogeneous centres by a single prime

The constant 1 represents the prime at infinity. Its assigned degree is
one. Its use requires one unused position at the top of the block.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F : Type*} [Field F]

noncomputable def primeDegree (p : F[X]) : ℕ := max 1 p.natDegree

namespace Removal

def relevant (n r k : ℕ) (a p : F[X]) : Prop :=
  IsHomogeneousPrime (primeDegree p) p ∧ primeDegree p ≤ k ∧ p ∣ a ∧
  (p = 1 → a.natDegree + r < n)

def refineEvent {n : ℕ} (r : ℕ) (a p : F[X]) (x : CoeffSpace F n) : Prop :=
  event (a / p) (r + primeDegree p) x

variable [Fintype F]

noncomputable def samples (n r : ℕ) (a : F[X]) : Finset (CoeffSpace F n) := by
  classical
  exact Finset.univ.filter (event a r)

theorem samples_spec {n r : ℕ} {a : F[X]} {x : CoeffSpace F n} :
    x ∈ samples n r a ↔ event a r x := by
  classical
  simp [samples]

end Removal

theorem homogeneous_sieve [Fintype F] {Ω : Type*} {T : Finset F[X]} {k : ℕ}
    (hk : 1 ≤ k) (hT : ∀ p ∈ T, IsHomogeneousPrime (primeDegree p) p ∧ primeDegree p ≤ k)
    (E : Finset Ω) (B : F[X] → Ω → Prop)
    (h : ∀ U ⊆ T, (restrictAll E B U).card * Fintype.card F ^ (∑ p ∈ U, primeDegree p) =
      E.card) :
    E.card ≤ 12 * k * (avoidAll E B T).card := by
  have hcounts (j : ℕ) (hj : 1 ≤ j) :=
    card_homogeneous_primes_mul_le (S := T.filter (fun p => primeDegree p = j)) hj
      (fun p hp => by
        obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
        rw [← he]
        exact (hT p ht).1)
  refine prime_sieve (q := Fintype.card F) Fintype.one_lt_card hk primeDegree
    (fun p hp => ⟨le_max_left _ _, (hT p hp).2⟩) ?_ ?_ E B h
  · simpa using hcounts 1 le_rfl
  · intro j hj _
    simpa [show j ≠ 1 by omega, Nat.mul_comm] using hcounts j (by omega)

end FunctionFieldLRC.Quadratic
