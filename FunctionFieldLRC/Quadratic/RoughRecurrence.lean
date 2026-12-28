import FunctionFieldLRC.Quadratic.RoughLayer

/-!
# Prime-power recurrence for rough polynomials

Each prime power dividing a monic polynomial contributes the degree
of its base prime. The sum of these degrees is the polynomial degree.
We group the contributions by prime-power degree and then count the
allowed quotients, which are again rough.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] [Fintype F] {J r d h : ℕ} {p f : F[X]}

private theorem rough_mul_iff (hp : p ∈ roughPrimes F d) (hd : J ≤ d)
    (hdh : d ∣ h) (hr : h ≤ r) :
    p ^ (h / d) * f ∈ roughLayer F J r ↔ f ∈ roughLayer F J (r - h) := by
  obtain ⟨hm, hi, he⟩ := mem_roughPrimes.mp hp
  have hpow := hm.pow (h / d)
  have hdeg : (p ^ (h / d)).natDegree = h := by rw [natDegree_pow, he, Nat.div_mul_cancel hdh]
  rw [mem_roughLayer, mem_roughLayer]
  constructor
  · rintro ⟨hM, hD, hR⟩
    have hfm := hpow.of_mul_monic_left hM
    rw [natDegree_mul hpow.ne_zero hfm.ne_zero, hdeg] at hD
    exact ⟨hfm, by omega, fun a ha haf => hR a ha (dvd_mul_of_dvd_right haf _)⟩
  · rintro ⟨hM, hD, hR⟩
    refine ⟨hpow.mul hM, ?_, ?_⟩
    · rw [natDegree_mul hpow.ne_zero hM.ne_zero, hdeg, hD, Nat.add_sub_of_le hr]
    intro a ha haf
    rcases ha.prime.dvd_or_dvd haf with hap | haf
    · have hap' := ha.prime.dvd_of_dvd_pow hap
      exact hd.trans (he.symm.le.trans (natDegree_le_of_dvd
        (ha.associated_of_dvd hi hap').symm.dvd ha.ne_zero))
    · exact hR a ha haf

open Classical in
private theorem rough_count_multiples (hp : p ∈ roughPrimes F d) (hd : J ≤ d)
    (hdh : d ∣ h) (hr : h ≤ r) :
    ((roughLayer F J r).filter fun f => p ^ (h / d) ∣ f).card =
      (roughLayer F J (r - h)).card := by
  symm
  refine Finset.card_bij (fun f _ => p ^ (h / d) * f) ?_ ?_ ?_
  · intro f hf
    exact Finset.mem_filter.mpr ⟨(rough_mul_iff hp hd hdh hr).mpr hf, dvd_mul_right _ _⟩
  · intro f _ g _ he
    exact mul_left_cancel₀ (pow_ne_zero _ (mem_roughPrimes.mp hp).1.ne_zero) he
  · intro f hf
    obtain ⟨hf, g, rfl⟩ := Finset.mem_filter.mp hf
    exact ⟨g, (rough_mul_iff hp hd hdh hr).mp hf, rfl⟩

open Classical in
private theorem power_count_iff (hp : p ∈ roughPrimes F d) (hf : f ≠ 0) {e : ℕ} :
    p ^ e ∣ f ↔ e ≤ (normalizedFactors f).count p := by
  obtain ⟨hm, hi, _⟩ := mem_roughPrimes.mp hp
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi hf,
    hm.normalize_eq_self]
  exact_mod_cast Iff.rfl

open Classical in
private theorem rough_power_count (hf : f ∈ roughLayer F J r)
    (hp : p ∈ roughPrimes F d) (hd : J ≤ d) (hJ : 2 ≤ J) :
    ∑ h ∈ Finset.Icc J r, (if d ∣ h ∧ p ^ (h / d) ∣ f then d else 0) =
      (normalizedFactors f).count p * d := by
  obtain ⟨hfm, hfr, _⟩ := mem_roughLayer.mp hf
  have hd0 : 0 < d := by omega
  have hpdeg := (mem_roughPrimes.mp hp).2.2
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  apply congrArg (· * d)
  have hc : (Finset.Icc 1 ((normalizedFactors f).count p)).card =
      (normalizedFactors f).count p := by rw [Nat.card_Icc]; omega
  refine Eq.trans ?_ hc
  refine Finset.card_bij' (fun h _ => h / d) (fun e _ => e * d) ?_ ?_ ?_ ?_
  · intro h hh
    obtain ⟨hr, hd, hf⟩ := Finset.mem_filter.mp hh
    have hjh := (Finset.mem_Icc.mp hr).1
    refine Finset.mem_Icc.mpr ⟨?_, (power_count_iff hp hfm.ne_zero).mp hf⟩
    exact Nat.div_pos (Nat.le_of_dvd (show 0 < h by omega) hd) hd0
  · intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_Icc.mp he
    have hdiv := (power_count_iff hp hfm.ne_zero).mpr he2
    have hdeg := natDegree_le_of_dvd hdiv hfm.ne_zero
    rw [natDegree_pow, hpdeg, hfr] at hdeg
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hd.trans (Nat.le_mul_of_pos_left _ he1), hdeg⟩, dvd_mul_left _ _, ?_⟩
    rwa [Nat.mul_div_cancel _ hd0]
  · exact fun h hh => Nat.div_mul_cancel (Finset.mem_filter.mp hh).2.1
  · exact fun e _ => Nat.mul_div_cancel _ hd0

open Classical in
private theorem rough_degree_count (hf : f ∈ roughLayer F J r) :
    ∑ d ∈ Finset.Icc J r, ∑ p ∈ roughPrimes F d, (normalizedFactors f).count p * d = r := by
  obtain ⟨hm, hd, hr⟩ := mem_roughLayer.mp hf
  have hn := hm.ne_zero
  have hsum : ∑ p ∈ primeSupport f, (normalizedFactors f).count p * p.natDegree = r := by
    have hz := zero_notMem_normalizedFactors f
    have he := prod_normalizedFactors hn
    have heq : f.natDegree = (normalizedFactors f).prod.natDegree :=
      le_antisymm (natDegree_le_of_dvd he.symm.dvd (Multiset.prod_ne_zero hz))
        (natDegree_le_of_dvd he.dvd hn)
    rw [← hd, heq, natDegree_multiset_prod _ hz, Finset.sum_multiset_map_count, primeSupport]
    exact Finset.sum_congr rfl fun _ _ => (smul_eq_mul _ _).symm
  have hmap (p) (hp : p ∈ primeSupport f) : p.natDegree ∈ Finset.Icc J r := by
    obtain ⟨_, hi, hpf⟩ := (mem_primeSupport hn).mp hp
    exact Finset.mem_Icc.mpr ⟨hr p hi hpf, (natDegree_le_of_dvd hpf hn).trans_eq hd⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) hsum
  have hsub : ((primeSupport f).filter fun p => p.natDegree = d) ⊆ roughPrimes F d := by
    intro p hp
    obtain ⟨hps, hpd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpm, hpi, _⟩ := (mem_primeSupport hn).mp hps
    exact mem_roughPrimes.mpr ⟨hpm, hpi, hpd⟩
  symm
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (Finset.sum_subset hsub ?_)
  · rw [(Finset.mem_filter.mp hp).2]
  · intro p hp hnp
    have hpn : p ∉ normalizedFactors f := fun h =>
      hnp (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr h, (mem_roughPrimes.mp hp).2.2⟩)
    rw [Multiset.count_eq_zero_of_notMem hpn, zero_mul]

open Classical in
private theorem rough_decomposition (hf : f ∈ roughLayer F J r) (hJ : 2 ≤ J) :
    ∑ h ∈ Finset.Icc J r, ∑ d ∈ h.divisors.filter (J ≤ ·),
      ∑ p ∈ roughPrimes F d, (if p ^ (h / d) ∣ f then d else 0) = r := by
  have haux (h) (hh : h ∈ Finset.Icc J r) :
      (∑ d ∈ h.divisors.filter (J ≤ ·),
        ∑ p ∈ roughPrimes F d, (if p ^ (h / d) ∣ f then d else 0)) =
      ∑ d ∈ Finset.Icc J r, ∑ p ∈ roughPrimes F d,
        (if d ∣ h ∧ p ^ (h / d) ∣ f then d else 0) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
    have hp : 0 < h := by omega
    have hset : h.divisors.filter (J ≤ ·) = (Finset.Icc J r).filter (· ∣ h) := by
      ext d
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨fun h => ⟨⟨h.2, (Nat.le_of_dvd hp h.1.1).trans hhi⟩, h.1.1⟩,
        fun h => ⟨⟨h.2, hp.ne'⟩, h.1.1⟩⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∣ h <;> simp [hd]
  rw [Finset.sum_congr rfl haux, Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun d hd => ?_) (rough_degree_count hf)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p hp => rough_power_count hf hp (Finset.mem_Icc.mp hd).1 hJ

theorem rough_recurrence (F : Type*) [Field F] [Fintype F] {J : ℕ} (hJ : 2 ≤ J) (r : ℕ) :
    r * (roughLayer F J r).card =
      ∑ h ∈ Finset.Icc J r, (∑ d ∈ h.divisors.filter (J ≤ ·), d * (roughPrimes F d).card) *
        (roughLayer F J (r - h)).card := by
  classical
  have hsum :
      (∑ f ∈ roughLayer F J r, ∑ h ∈ Finset.Icc J r, ∑ d ∈ h.divisors.filter (J ≤ ·),
        ∑ p ∈ roughPrimes F d, (if p ^ (h / d) ∣ f then d else 0)) =
      r * (roughLayer F J r).card := by
    rw [Finset.sum_congr rfl (fun _ hf => rough_decomposition hf hJ)]
    simp [Nat.mul_comm]
  rw [← hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdh, hdJ⟩ := Finset.mem_filter.mp hd
  rw [Finset.sum_comm]
  have hs (p) (hp : p ∈ roughPrimes F d) :
      (∑ f ∈ roughLayer F J r, if p ^ (h / d) ∣ f then d else 0) =
        (roughLayer F J (r - h)).card * d := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      rough_count_multiples hp hdJ (Nat.mem_divisors.mp hdh).1 (Finset.mem_Icc.mp hh).2]
  rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul]
  ring

end FunctionFieldLRC.Quadratic.LinearRange
