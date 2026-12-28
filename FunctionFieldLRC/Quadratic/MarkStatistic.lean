import FunctionFieldLRC.Quadratic.MarkEnergy
import FunctionFieldLRC.Quadratic.MarkTypicalCount

/-!
# Weighted prime statistics of marked vertices

All prime sums use the union of supports of the ambient family. Any
missing prime would contribute zero to the cubic energy and to every
weighted shared-factor count.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal

variable {F : Type*} [Field F] {S C : Finset F[X]} {x f p : F[X]} {d : ℕ}
  {ν : F[X] → ℝ}

open Classical in
noncomputable def markPrimes (S : Finset F[X]) (d : ℕ) : Finset F[X] :=
  (S.biUnion primeSupport).filter fun p => min p.natDegree 4 = d

open Classical in
noncomputable def markPrimeProb (C : Finset F[X]) (ν : F[X] → ℝ) : F[X] → ℝ :=
  markProb C (fun f p => p ∣ f) ν

open Classical in
noncomputable def markMoment (S C : Finset F[X]) (ν : F[X] → ℝ) (d : ℕ) : F[X] → ℝ :=
  markMean (markPrimes S d) (fun f p => p ∣ f) (markPrimeProb C ν)

noncomputable def markTotal (S C : Finset F[X]) (ν : F[X] → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ markPrimes S d, markPrimeProb C ν p

noncomputable def markSquare (S C : Finset F[X]) (ν : F[X] → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ markPrimes S d, (markPrimeProb C ν p) ^ 2

theorem mem_markPrimes :
    p ∈ markPrimes S d ↔ (∃ g ∈ S, p ∈ primeSupport g) ∧ min p.natDegree 4 = d := by
  classical
  rw [markPrimes, Finset.mem_filter, Finset.mem_biUnion]

theorem markPrimes_spec (hn : ∀ f ∈ S, f ≠ 0) (hp : p ∈ markPrimes S d) :
    p.Monic ∧ Irreducible p ∧ min p.natDegree 4 = d := by
  obtain ⟨⟨g, hg, hpg⟩, hd⟩ := mem_markPrimes.mp hp
  obtain ⟨hm, hi, _⟩ := (mem_primeSupport (hn g hg)).mp hpg
  exact ⟨hm, hi, hd⟩

theorem markPrimes_cubic [Fintype F] (hn : ∀ f ∈ S, f ≠ 0) :
    (markPrimes S 3).card ≤ Fintype.card F ^ 3 := by
  refine monic_card_le fun p hp => ?_
  obtain ⟨hm, _, hd⟩ := markPrimes_spec hn hp
  exact ⟨hm, by omega⟩

theorem markPrimeProb_nonneg (C : Finset F[X]) (hν : ∀ f, 0 ≤ ν f) (p : F[X]) :
    0 ≤ markPrimeProb C ν p := by
  refine Finset.sum_nonneg fun f _ => ?_
  split
  · exact hν f
  · exact le_rfl

open Classical in
private theorem markOmega_eq (hn : ∀ f ∈ S, f ≠ 0) (hx : x ∈ S) (d : ℕ) :
    (markOmega d x : ℝ) = ∑ p ∈ markPrimes S d, if p ∣ x then (1 : ℝ) else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold markOmega
  congr 2
  ext p
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨mem_markPrimes.mpr ⟨⟨x, hx, hp⟩, hd⟩,
      ((mem_primeSupport (hn x hx)).mp hp).2.2⟩
  · rintro ⟨hp, hd⟩
    obtain ⟨hm, hi, hd'⟩ := markPrimes_spec hn hp
    exact ⟨(mem_primeSupport (hn x hx)).mpr ⟨hm, hi, hd⟩, hd'⟩

open Classical in
private theorem markOmega_center_eq (hn : ∀ f ∈ S, f ≠ 0) (hx : x ∈ S) (hf : f ∈ S)
    (d : ℕ) : (markOmega d (center f x) : ℝ) =
      ∑ p ∈ markPrimes S d, if p ∣ x then (if p ∣ f then (1 : ℝ) else 0) else 0 := by
  classical
  have hi (p : F[X]) : (if p ∣ x then (if p ∣ f then (1 : ℝ) else 0) else 0) =
      if p ∣ center f x then (1 : ℝ) else 0 := by
    by_cases h : p ∣ x <;> simp [dvd_center, h]
  simp_rw [hi]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold markOmega
  congr 2
  ext p
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨hm, hi, hpx⟩ := (mem_primeSupport (center_ne (hn f hf) x)).mp hp
    have hps := (mem_primeSupport (hn x hx)).mpr ⟨hm, hi, (dvd_center.mp hpx).2⟩
    exact ⟨mem_markPrimes.mpr ⟨⟨x, hx, hps⟩, hd⟩, hpx⟩
  · rintro ⟨hp, hpx⟩
    obtain ⟨hm, hi, hd⟩ := markPrimes_spec hn hp
    exact ⟨(mem_primeSupport (center_ne (hn f hf) x)).mpr ⟨hm, hi, hpx⟩, hd⟩

theorem markTotal_eq (hn : ∀ f ∈ S, f ≠ 0) (hc : C ⊆ S) (ν : F[X] → ℝ) (d : ℕ) :
    (∑ f ∈ C, ν f * (markOmega d f : ℝ)) = markTotal S C ν d := by
  classical
  unfold markTotal markPrimeProb markProb
  rw [Finset.sum_comm (s := markPrimes S d)]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [markOmega_eq hn (hc hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p ∣ f <;> simp [h]

theorem markMoment_eq (hn : ∀ f ∈ S, f ≠ 0) (hc : C ⊆ S) (ν : F[X] → ℝ) (d : ℕ)
    (hx : x ∈ S) :
    (∑ f ∈ C, ν f * (markOmega d (center f x) : ℝ)) = markMoment S C ν d x := by
  classical
  unfold markMoment markMean markPrimeProb markProb
  have hi (p) : (if p ∣ x then ∑ f ∈ C, if p ∣ f then ν f else 0 else 0) =
      ∑ f ∈ C, if p ∣ x then (if p ∣ f then ν f else 0) else 0 := by
    by_cases h : p ∣ x <;> simp [h]
  simp_rw [hi]
  rw [Finset.sum_comm (s := markPrimes S d)]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [markOmega_center_eq hn hx (hc hf), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p ∣ x <;> by_cases h' : p ∣ f <;> simp [h, h']

end FunctionFieldLRC.Quadratic.LinearRange
