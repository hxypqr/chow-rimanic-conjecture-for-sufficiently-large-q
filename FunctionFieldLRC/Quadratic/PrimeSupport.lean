import FunctionFieldLRC.Quadratic.PackedModel
import FunctionFieldLRC.Quadratic.Upper

/-!
# Distinct finite primes of a polynomial

We count one monic representative of each irreducible divisor, ignoring
multiplicity. The degree of the square-free product bounds the number
of primes, while an entire degree layer is bounded by coefficient count.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial UniqueFactorizationMonoid
noncomputable section

variable {F : Type*} [Field F] {f P : F[X]}

open Classical in
def primeSupport (f : F[X]) : Finset F[X] :=
  (normalizedFactors f).toFinset

theorem mem_primeSupport (hf : f ≠ 0) :
    P ∈ primeSupport f ↔ P.Monic ∧ Irreducible P ∧ P ∣ f := by
  classical
  rw [primeSupport, Multiset.mem_toFinset, mem_normalizedFactors_iff' hf]
  constructor
  · rintro ⟨hi, hn, hd⟩
    exact ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp hn, hi, hd⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨hi, hm.normalize_eq_self, hd⟩

theorem primeSupport_degree_le (hf : f ≠ 0) :
    (∑ P ∈ primeSupport f, P.natDegree) ≤ f.natDegree := by
  have hd : (∏ P ∈ primeSupport f, P) ∣ f := by
    apply Finset.prod_dvd_of_coprime
    · intro P hp Q hq hne
      obtain ⟨hpm, hpi, _⟩ := (mem_primeSupport hf).mp hp
      obtain ⟨hqm, hqi, _⟩ := (mem_primeSupport hf).mp hq
      exact hpi.coprime_iff_not_dvd.mpr fun h =>
        hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
    · exact fun _ hp => ((mem_primeSupport hf).mp hp).2.2
  have h := natDegree_le_of_dvd hd hf
  rwa [natDegree_prod_of_monic _ (fun P => P)
    (fun _ hp => ((mem_primeSupport hf).mp hp).1)] at h

theorem primeSupport_le (hf : f ≠ 0) :
    (primeSupport f).card ≤ f.natDegree := by
  calc
    _ = ∑ _ ∈ primeSupport f, (1 : ℕ) := by simp
    _ ≤ ∑ P ∈ primeSupport f, P.natDegree :=
      Finset.sum_le_sum fun _ hp => ((mem_primeSupport hf).mp hp).2.1.natDegree_pos
    _ ≤ _ := primeSupport_degree_le hf

theorem monic_card_le {S : Finset F[X]} {d : ℕ} [Fintype F]
    (h : ∀ P ∈ S, P.Monic ∧ P.natDegree = d) :
    S.card ≤ Fintype.card F ^ d := by
  rw [← card_monicLayer F d]
  exact Finset.card_le_card fun P hp => (mem_monicLayer F).mpr (h P hp)

end
end FunctionFieldLRC.Quadratic.LinearRange
