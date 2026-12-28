import FunctionFieldLRC.LinearProjection
import FunctionFieldLRC.Quadratic.PrimeCount
import FunctionFieldLRC.Quadratic.PrimeSupport

/-!
# Counting finite primes by the Frobenius polynomial

The degree of each irreducible factor of X^(q^j) - X divides j. Conversely,
each monic irreducible of such a degree divides this polynomial exactly
once. Grouping its factors by their degrees gives Gauss's identity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial UniqueFactorizationMonoid
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {j : ℕ} {p : F[X]}

open Classical in
def roughPrimes (F : Type*) [Field F] [Fintype F] (j : ℕ) : Finset F[X] :=
  (monicLayer F j).filter Irreducible

@[simp] theorem mem_roughPrimes :
    p ∈ roughPrimes F j ↔ p.Monic ∧ Irreducible p ∧ p.natDegree = j := by
  classical
  rw [roughPrimes, Finset.mem_filter, mem_monicLayer]
  tauto

private theorem frobenius_iff (hp : Irreducible p) :
    p ∣ (X ^ Fintype.card F ^ j - X : F[X]) ↔ p.natDegree ∣ j := by
  constructor
  · intro h
    exact hp.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (by rwa [Nat.card_eq_fintype_card])
  · rintro ⟨n, rfl⟩
    letI : Fact (Irreducible p) := ⟨hp⟩
    letI : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
    letI : Finite (AdjoinRoot p) := Module.finite_of_finite F
    letI : Fintype (AdjoinRoot p) := Fintype.ofFinite _
    have hcard : Fintype.card (AdjoinRoot p) = Fintype.card F ^ p.natDegree := by
      rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hp.ne_zero).finrank,
        AdjoinRoot.powerBasis_dim]
    apply AdjoinRoot.mk_eq_zero.mp
    rw [pow_mul (Fintype.card F), ← hcard, map_sub, map_pow, FiniteField.pow_card_pow, sub_self]

private theorem support_squarefree {K : Type*} [Field K] {f : K[X]}
    (hf : f ≠ 0) (hs : Squarefree f) :
    ∑ p ∈ primeSupport f, p.natDegree = f.natDegree := by
  classical
  have hn := (squarefree_iff_nodup_normalizedFactors hf).mp hs
  have hz := zero_notMem_normalizedFactors f
  have he := prod_normalizedFactors hf
  have hd : f.natDegree = (normalizedFactors f).prod.natDegree :=
    le_antisymm (natDegree_le_of_dvd he.symm.dvd (Multiset.prod_ne_zero hz))
      (natDegree_le_of_dvd he.dvd hf)
  rw [hd, natDegree_multiset_prod _ hz, Finset.sum_multiset_map_count, primeSupport]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Multiset.count_eq_one_of_mem hn (Multiset.mem_toFinset.mp hp), one_smul]

theorem rough_gauss (F : Type*) [Field F] [Fintype F] {j : ℕ} (hj : 1 ≤ j) :
    ∑ d ∈ j.divisors, d * (roughPrimes F d).card = Fintype.card F ^ j := by
  classical
  let f : F[X] := X ^ Fintype.card F ^ j - X
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hj0 : j ≠ 0 := by omega
  have hf : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero F hj0 hq
  have hd : f.natDegree = Fintype.card F ^ j :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hj0 hq
  have hs : Squarefree f := by
    obtain ⟨r, hr⟩ := CharP.exists F
    have hrq : r ∣ Fintype.card F ^ j := by
      rw [← CharP.cast_eq_zero_iff F r, Nat.cast_pow, Nat.cast_card_eq_zero F, zero_pow hj0]
    exact (galois_poly_separable r _ hrq).squarefree
  have hm (p) (hp : p ∈ primeSupport f) : p.natDegree ∈ j.divisors := by
    obtain ⟨_, hi, hp⟩ := (mem_primeSupport hf).mp hp
    exact Nat.mem_divisors.mpr ⟨(frobenius_iff hi).mp hp, hj0⟩
  rw [← hd, ← support_squarefree hf hs, ← Finset.sum_fiberwise_of_maps_to hm natDegree]
  refine Finset.sum_congr rfl fun d hd => ?_
  have heq : ((primeSupport f).filter fun p => p.natDegree = d) = roughPrimes F d := by
    ext p
    rw [Finset.mem_filter, mem_primeSupport hf, mem_roughPrimes]
    constructor
    · rintro ⟨⟨hpm, hpi, _⟩, hp⟩
      exact ⟨hpm, hpi, hp⟩
    · rintro ⟨hpm, hpi, hp⟩
      exact ⟨⟨hpm, hpi, (frobenius_iff hpi).mpr (by rw [hp]; exact (Nat.mem_divisors.mp hd).1)⟩,
        hp⟩
  rw [heq]
  calc
    _ = ∑ _ ∈ roughPrimes F d, d := by simp [Nat.mul_comm]
    _ = _ := Finset.sum_congr rfl fun _ hp => (mem_roughPrimes.mp hp).2.2.symm

private theorem half_geometric {q : ℕ} (hq : 4 ≤ q) (n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), q ^ d ≤ 2 * q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : 2 * q ^ n ≤ q ^ n * q := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

theorem rough_prime_error (hj : 2 ≤ j) (hq : 4 ≤ Fintype.card F) :
    Fintype.card F ^ j - j * (roughPrimes F j).card ≤ 2 * Fintype.card F ^ (j / 2) := by
  have hj0 : j ≠ 0 := by omega
  have hmem : j ∈ j.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hj0⟩
  have hsub : j.divisors.erase j ⊆ Finset.range (j / 2 + 1) := by
    intro d hd
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    obtain ⟨n, hn⟩ := (Nat.mem_divisors.mp hm).1
    have hn2 : 2 ≤ n := by
      by_contra! h
      interval_cases n <;> simp_all
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact (Nat.mul_le_mul_left d hn2).trans_eq hn.symm
  rw [← rough_gauss F (show 1 ≤ j by omega), ← Finset.sum_erase_add _ _ hmem, Nat.add_sub_cancel]
  refine le_trans ?_ (half_geometric hq (j / 2))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  refine Finset.sum_le_sum fun d hd => ?_
  have hd1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    (show 0 < j by omega)
  rw [Nat.mul_comm]
  exact card_monic_irreducibles_mul_le hd1 fun _ hp => mem_roughPrimes.mp hp

end
end FunctionFieldLRC.Quadratic.LinearRange
