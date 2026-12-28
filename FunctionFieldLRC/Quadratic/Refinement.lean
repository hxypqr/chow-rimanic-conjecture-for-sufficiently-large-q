import FunctionFieldLRC.Quadratic.RemovalEvents
import FunctionFieldLRC.Quadratic.PrimeSieve

/-!
# Independence of prime refinements at a fixed centre

The common multiplier after imposing several distinct refinements is
the original polynomial divided by the product of their affine factors.
The homogeneous width increases by the sum of the assigned degrees.
The sole prime at infinity is represented by 1. It increases the width
by one while leaving the affine product unchanged.
-/

namespace FunctionFieldLRC.Quadratic.Removal

open Polynomial

variable {F : Type*} [Field F] {n r k : ℕ} {a p t : F[X]} {U : Finset F[X]}

private theorem distinct_primes {q : F[X]}
    (hp : IsHomogeneousPrime (primeDegree p) p)
    (hq : IsHomogeneousPrime (primeDegree q) q) (hne : p ≠ q) : IsCoprime p q := by
  rcases hp with ⟨hpm, hpi, _⟩ | ⟨_, rfl⟩
  · rcases hq with ⟨hqm, hqi, _⟩ | ⟨_, rfl⟩
    · exact hpi.coprime_iff_not_dvd.mpr fun h ↦
        hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
    · exact isCoprime_one_right
  · exact isCoprime_one_left

private theorem prime_product_dvd
    (hU : ∀ q ∈ U, IsHomogeneousPrime (primeDegree q) q ∧ q ∣ a) :
    (∏ q ∈ U, q) ∣ a := by
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact distinct_primes (hU p hp).1 (hU q hq).1 hne
  · exact fun q hq ↦ (hU q hq).2

open Classical in
/-- The assigned degree counts the prime 1 at infinity exactly once. -/
theorem refinement_degree (hU : ∀ q ∈ U, IsHomogeneousPrime (primeDegree q) q) :
    (∑ q ∈ U, primeDegree q) = (∏ q ∈ U, q).natDegree + if (1 : F[X]) ∈ U then 1 else 0 := by
  classical
  have hm : ∀ q ∈ U, q.Monic := by
    intro q hq
    rcases hU q hq with ⟨hm, _⟩ | ⟨_, rfl⟩
    · exact hm
    · exact monic_one
  rw [natDegree_prod_of_monic U (fun q ↦ q) hm,
    ← Finset.sum_ite_eq' U (1 : F[X]) (fun _ ↦ (1 : ℕ)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rcases hU q hq with ⟨_, hi, hd⟩ | ⟨hd, rfl⟩
  · rw [if_neg (show q ≠ 1 from fun h ↦ hi.not_isUnit (h ▸ isUnit_one)), Nat.add_zero, hd]
  · simp [hd]

/-- Merge an existing product t and a new prime p. Only one of the
two factors can have a deficit in its affine degree. -/
private theorem combine_refinements {s j : ℕ}
    (ha : a ≠ 0) (hdvd : p * t ∣ a) (hcop : IsCoprime p t)
    (hts : t.natDegree ≤ s) (hpj : p.natDegree ≤ j)
    (heq : t.natDegree = s ∨ p.natDegree = j) (x : CoeffSpace F n) :
    (event (a / t) (r + s) x ∧ event (a / p) (r + j) x) ↔
      event (a / (p * t)) (r + (j + s)) x := by
  have hpt := ne_zero_of_dvd_ne_zero ha hdvd
  obtain ⟨hp, ht⟩ := mul_ne_zero_iff.mp hpt
  let d := a / (p * t)
  have hda : p * t * d = a := EuclideanDomain.mul_div_cancel' hpt hdvd
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hda
    exact ha hda.symm
  have ht' : a / t = d * p := by
    apply (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ ht
      ((dvd_mul_left _ _).trans hdvd)).mpr
    exact hda.symm.trans (by ring)
  have hp' : a / p = d * t := by
    apply (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ hp
      ((dvd_mul_right _ _).trans hdvd)).mpr
    exact hda.symm.trans (by ring)
  have hs := block_sum (n := r + s) (m := r + j) hd hp ht hcop (by omega) (by omega)
  rw [show max (r + s + p.natDegree) (r + j + t.natDegree) = r + (j + s) by omega] at hs
  rw [ht', hp']
  exact event_sum hs x

/-- Equality of events, before passing to cardinalities. -/
theorem refinements_iff (ha : a ≠ 0)
    (hU : ∀ p ∈ U, IsHomogeneousPrime (primeDegree p) p ∧ p ∣ a) (x : CoeffSpace F n) :
    (event a r x ∧ ∀ p ∈ U, refineEvent r a p x) ↔
      event (a / ∏ p ∈ U, p) (r + ∑ p ∈ U, primeDegree p) x := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [EuclideanDomain.div_one]
  | @insert p U hp ih =>
    have hp' := hU p (Finset.mem_insert_self _ _)
    have hU' : ∀ q ∈ U, IsHomogeneousPrime (primeDegree q) q ∧ q ∣ a :=
      fun q hq ↦ hU q (Finset.mem_insert_of_mem hq)
    have hprod := prime_product_dvd hU
    rw [Finset.prod_insert hp] at hprod
    have hcop : IsCoprime p (∏ q ∈ U, q) := IsCoprime.prod_right fun q hq ↦
      distinct_primes hp'.1 (hU' q hq).1 (fun he ↦ hp (he ▸ hq))
    have ht := refinement_degree (U := U) fun q hq ↦ (hU' q hq).1
    have ht' : (∏ q ∈ U, q).natDegree ≤ ∑ q ∈ U, primeDegree q := by omega
    have hq : (∏ q ∈ U, q).natDegree = ∑ q ∈ U, primeDegree q ∨ p.natDegree = primeDegree p := by
      rcases hp'.1 with ⟨_, _, he⟩ | ⟨_, rfl⟩
      · exact .inr he
      · exact .inl (by rw [ht, if_neg hp, Nat.add_zero])
    rw [Finset.forall_mem_insert, Finset.prod_insert hp, Finset.sum_insert hp,
      ← and_assoc, and_right_comm, ih hU']
    exact combine_refinements ha hprod hcop ht' (le_max_right 1 p.natDegree) hq x

variable [Fintype F]

theorem refined_samples_eq (ha : a ≠ 0)
    (hU : ∀ p ∈ U, IsHomogeneousPrime (primeDegree p) p ∧ p ∣ a) :
    restrictAll (samples n r a) (refineEvent r a) U =
      samples n (r + ∑ p ∈ U, primeDegree p) (a / ∏ p ∈ U, p) := by
  ext x
  rw [restrictAll_spec, samples_spec, samples_spec, refinements_iff ha hU]

private theorem base_count (ha : a ≠ 0) (hsize : a.natDegree + r ≤ n) :
    (samples n r a).card = Fintype.card F ^ (n - r) := by
  classical
  rw [← event_card ha hsize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Exact independence holds for all widths, even for a threshold
larger than the initial width. -/
theorem refinement_independent_any_width (ha : a ≠ 0) (hsize : a.natDegree + r ≤ n)
    (hU : ∀ p ∈ U, relevant n r k a p) :
    (restrictAll (samples n r a) (refineEvent r a) U).card *
      Fintype.card F ^ (∑ p ∈ U, primeDegree p) = (samples n r a).card := by
  classical
  have hU' : ∀ p ∈ U, IsHomogeneousPrime (primeDegree p) p ∧ p ∣ a :=
    fun p hp ↦ ⟨(hU p hp).1, (hU p hp).2.2.1⟩
  let t := ∏ q ∈ U, q
  have hdvd : t ∣ a := prime_product_dvd hU'
  have ht := ne_zero_of_dvd_ne_zero ha hdvd
  have hprod : t * (a / t) = a := EuclideanDomain.mul_div_cancel' ht hdvd
  have hdiv : a / t ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact ha hprod.symm
  have hdeg : t.natDegree + (a / t).natDegree = a.natDegree := by
    rw [← natDegree_mul ht hdiv, hprod]
  have hs : (a / t).natDegree + (r + ∑ p ∈ U, primeDegree p) ≤ n := by
    have hw : (∑ p ∈ U, primeDegree p) = t.natDegree + if (1 : F[X]) ∈ U then 1 else 0 :=
      refinement_degree fun p hp ↦ (hU p hp).1
    by_cases h1 : (1 : F[X]) ∈ U
    · have hr := (hU 1 h1).2.2.2 rfl
      rw [if_pos h1] at hw
      omega
    · rw [if_neg h1] at hw
      omega
  rw [refined_samples_eq ha hU', base_count hdiv hs, base_count ha hsize, ← pow_add]
  congr 1
  omega

/-- A form with the width hypothesis used in the common-centre argument. -/
theorem refinement_independent (ha : a ≠ 0) (hsize : a.natDegree + r ≤ n)
    (_hk : k ≤ r) (hU : ∀ p ∈ U, relevant n r k a p) :
    (restrictAll (samples n r a) (refineEvent r a) U).card *
      Fintype.card F ^ (∑ p ∈ U, primeDegree p) = (samples n r a).card :=
  refinement_independent_any_width ha hsize hU

/-- At least a 1/(12k) fraction of the initial event avoids every
listed prime refinement. -/
theorem avoidance_of_relevant (ha : a ≠ 0) (hsize : a.natDegree + r ≤ n) (hk : 1 ≤ k)
    (hU : ∀ p ∈ U, relevant n r k a p) :
    (samples n r a).card ≤ 12 * k * (avoidAll (samples n r a) (refineEvent r a) U).card := by
  refine homogeneous_sieve hk (fun p hp ↦ ⟨(hU p hp).1, (hU p hp).2.1⟩) _ _ ?_
  exact fun V hV ↦ refinement_independent_any_width ha hsize (fun p hp ↦ hU p (hV hp))

end FunctionFieldLRC.Quadratic.Removal

