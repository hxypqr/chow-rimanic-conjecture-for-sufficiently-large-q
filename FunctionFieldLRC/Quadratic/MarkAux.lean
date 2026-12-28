import FunctionFieldLRC.Quadratic.MarkTypical

/-!
# Auxiliary prime factors in a marked neighbor

The capped center distribution and the homogeneous fibre bound control
each prime's probability. When a shared factor occurs, typicality bounds
the number of shared factors by the corresponding moment. This leaves
at least half the mass even after removing all shared and used primes.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal

variable {F : Type*} [Field F] {D k N i : ℕ}
  {S C G : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f y R : F[X]}

open Classical in
theorem markMoment_filter (S C : Finset F[X]) (ν : F[X] → ℝ) (i : ℕ) (y : F[X]) :
    markMoment S C ν i y =
      ∑ p ∈ (markPrimes S i).filter (fun p => p ∣ y), markPrimeProb C ν p := by
  classical
  rw [markMoment, markMean, Finset.sum_filter]

theorem markOmega_le (i : ℕ) (hy : y ≠ 0) : markOmega i y ≤ y.natDegree :=
  (Finset.card_filter_le _ _).trans (primeSupport_le hy)

open Classical in
theorem markPrimes_dvd_subset (hn : ∀ x ∈ S, x ≠ 0) (hy : y ≠ 0) (i : ℕ) :
    (markPrimes S i).filter (fun p => p ∣ y) ⊆
      (primeSupport y).filter (fun p => min p.natDegree 4 = i) := by
  classical
  intro p hp
  obtain ⟨hp, hpy⟩ := Finset.mem_filter.mp hp
  obtain ⟨hm, hi, hd⟩ := markPrimes_spec hn hp
  exact Finset.mem_filter.mpr ⟨(mem_primeSupport hy).mpr ⟨hm, hi, hpy⟩, hd⟩

variable [Fintype F]

theorem TypicalFamily.primeProb_le (h : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hq : 1000000 ≤ Fintype.card F) (hR : 0 < R.natDegree) :
    markPrimeProb C ν R ≤ 10 ^ 8 / (Fintype.card F : ℝ) := by
  classical
  have hn : 0 < S.card := by
    by_contra! hz
    have he : C = ∅ := Finset.card_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((Finset.card_le_card h.core).trans hz))
    have ht := h.total
    simp [he] at ht
  have hn' : (0 : ℝ) < S.card := by exact_mod_cast hn
  have hr : R ≠ 0 := by intro he; simp [he] at hR
  let A := C.filter fun g => R ∣ g
  have ha : A ⊆ homogeneousFibre D S R 0 := by
    intro g hg
    obtain ⟨hg, hrg⟩ := Finset.mem_filter.mp hg
    exact mem_homogeneousFibre.mpr ⟨h.core hg, hrg, (hs.near.degree g (h.core hg)).2⟩
  have hm := (Nat.mul_le_mul_right _ (Finset.card_le_card ha)).trans
    (hs.rare R hr 0 (by omega))
  have hh : A.card * Fintype.card F ≤ 400 * S.card := by
    have hl := near_full_size hs.near hq
    have hu := Nat.mul_le_mul_left A.card (show Fintype.card F ≤
      2 * (Fintype.card F - 1) by omega)
    rw [Nat.mul_left_comm] at hu
    omega
  have hcap : markPrimeProb C ν R * S.card ≤ (A.card : ℝ) * 10000 := by
    rw [markPrimeProb, markProb, ← Finset.sum_filter, Finset.sum_mul]
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum (s := A) (fun g hg => h.cap g (Finset.mem_filter.mp hg).1)
  have hh' : (A.card : ℝ) * Fintype.card F ≤ 400 * (S.card : ℝ) := by exact_mod_cast hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hn'
  linarith only [mul_le_mul_of_nonneg_right hcap
    (show 0 ≤ (Fintype.card F : ℝ) by positivity), hh', hn']

theorem TypicalFamily.markTotal_le (h : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (i : ℕ) :
    markTotal S C ν i ≤ (D : ℝ) := by
  rw [← markTotal_eq (fun f hf => (hs.near.degree f hf).1) h.core]
  calc
    _ ≤ ∑ f ∈ C, ν f * (D : ℝ) := by
      refine Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (h.nonneg f)
      obtain ⟨hf0, hd⟩ := hs.near.degree f (h.core hf)
      exact_mod_cast (markOmega_le i hf0).trans hd
    _ = _ := by rw [← Finset.sum_mul, h.total, one_mul]

theorem TypicalFamily.prime_sum_le (h : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hq : 1000000 ≤ Fintype.card F)
    {A : Finset F[X]} (ha : A ⊆ markPrimes S i) :
    (∑ p ∈ A, markPrimeProb C ν p) ≤ (A.card : ℝ) * (10 ^ 8 / (Fintype.card F : ℝ)) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => h.primeProb_le hs hq ?_
  exact (markPrimes_spec (fun f hf => (hs.near.degree f hf).1) (ha hp)).2.1.natDegree_pos

theorem TypicalFamily.markMoment_le (h : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hq : 1000000 ≤ Fintype.card F) (i : ℕ) (hy : y ∈ S) :
    markMoment S C ν i y ≤ 10 ^ 8 * (D : ℝ) / (Fintype.card F : ℝ) := by
  classical
  rw [markMoment_filter]
  refine (h.prime_sum_le hs hq (Finset.filter_subset _ _)).trans ?_
  obtain ⟨hy0, hd⟩ := hs.near.degree y hy
  have hc := (Finset.card_le_card (markPrimes_dvd_subset
    (fun f hf => (hs.near.degree f hf).1) hy0 i)).trans ((markOmega_le i hy0).trans hd)
  rw [mul_comm (10 ^ 8 : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

private theorem mark_loss_half {q t u : ℕ} {m : ℝ}
    (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ q) (ht : 0 < t)
    (hu : u ≤ t + 2 * k) (hm : (t : ℝ) ≤ 10 ^ 14 * m) :
    (u : ℝ) * (10 ^ 8 / (q : ℝ)) ≤ m / 2 := by
  have hk' : (0 : ℝ) < k := by positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hu' : (u : ℝ) ≤ 3 * (k : ℝ) * t := by
    have hkt := Nat.mul_le_mul_left k ht
    have htk := Nat.mul_le_mul_right t (show 1 ≤ k by omega)
    exact_mod_cast (show u ≤ 3 * k * t by rw [mul_assoc]; omega)
  have hm' : 0 ≤ m := by linarith only [hm, Nat.cast_nonneg (α := ℝ) t]
  have hq'' : (10 : ℝ) ^ 40 * k ≤ q := by exact_mod_cast hq
  rw [← mul_div_assoc, div_le_div_iff₀ hq' (by norm_num)]
  have h1 := mul_le_mul_of_nonneg_left hm hk'.le
  have h2 := mul_le_mul_of_nonneg_left hq'' hm'
  linarith only [hu', h1, h2, mul_nonneg hm' hk'.le]

open Classical in
theorem TypicalFamily.mark_aux (h : TypicalFamily D k S C G ν b)
    (hs : Screened D k N S) (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ S) (_hy : y ∈ S) (ht : TypicalNeighbor D k S C ν b f y)
    (hi : i = 3 ∨ i = 4) (hpos : 0 < markOmega i (center f y))
    (U : Finset F[X]) (hu : U.card ≤ 2 * k) :
    markMoment S C ν i y / 2 ≤ ∑ p ∈ (markPrimes S i).filter
      (fun p => p ∣ y ∧ ¬ p ∣ f ∧ p ∉ U), markPrimeProb C ν p := by
  classical
  let A := (markPrimes S i).filter fun p => p ∣ y ∧ (p ∣ f ∨ p ∈ U)
  have hsupp : A ⊆ ((primeSupport (center f y)).filter
      (fun p => min p.natDegree 4 = i)) ∪ U := by
    intro p hp
    obtain ⟨hp, hpy, hpf | hpu⟩ := Finset.mem_filter.mp hp
    · refine Finset.mem_union_left _ ?_
      apply markPrimes_dvd_subset (fun g hg => (hs.near.degree g hg).1)
        (center_ne (hs.near.degree f hf).1 y) i
      exact Finset.mem_filter.mpr ⟨hp, dvd_center.mpr ⟨hpf, hpy⟩⟩
    · exact Finset.mem_union_right _ hpu
  have ha : A.card ≤ markOmega i (center f y) + 2 * k :=
    (Finset.card_le_card hsupp).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hu _))
  have hm : (markOmega i (center f y) : ℝ) ≤ 10 ^ 14 * markMoment S C ν i y := by
    rcases hi with rfl | rfl
    · exact ht.cubic
    · exact ht.high
  have hl : (∑ p ∈ A, markPrimeProb C ν p) ≤ markMoment S C ν i y / 2 := by
    refine (h.prime_sum_le hs (by omega) (show A ⊆ markPrimes S i from
      Finset.filter_subset _ _)).trans ?_
    exact mark_loss_half hk hq hpos ha hm
  have he : markMoment S C ν i y = (∑ p ∈ A, markPrimeProb C ν p) +
      ∑ p ∈ (markPrimes S i).filter (fun p => p ∣ y ∧ ¬ p ∣ f ∧ p ∉ U),
        markPrimeProb C ν p := by
    unfold A
    rw [markMoment, markMean, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p ∣ y <;> by_cases h2 : p ∣ f <;> by_cases h3 : p ∈ U <;> simp [h1, h2, h3]
  linarith only [hl, he]

end FunctionFieldLRC.Quadratic.LinearRange
