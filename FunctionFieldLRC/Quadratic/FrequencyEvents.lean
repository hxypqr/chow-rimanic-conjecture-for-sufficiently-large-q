import FunctionFieldLRC.LinearQuadratic

/-!
# Two refined events in the frequency estimate

Clearing the two denominators gives a relation of width r + i + j.
Separated centres thus yield independent events even for different
refinement degrees. At one centre, two distinct primes combine by taking
their product, with a possible single degree of slack at infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection Removal

variable {F : Type*} [Field F] {f g a b P Q : F[X]} {D r i j k n : ℕ}

private theorem frequency_short {z : F[X]} (ha : a.natDegree ≤ i)
    (hz : z ∈ degreeLT F j) (hs : i + j ≤ n) : a * z ∈ degreeLT F n := by
  by_cases he : a * z = 0
  · simp [he]
  have h := (natDegree_lt_iff_degree_lt (mul_ne_zero_iff.mp he).2).mpr (mem_degreeLT.mp hz)
  exact mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt he).mp
    (natDegree_mul_le.trans_lt (by omega)))

/-- Disjointness survives arbitrary homogeneous refinements up to
the height cutoff, including equality at the cutoff. -/
theorem frequency_disjoint (hf : f ≠ 0) (hg : g ≠ 0) (ha : a ∣ f) (hb : b ∣ g)
    (hi : a.natDegree ≤ i) (hj : b.natDegree ≤ j) (hh : r + i + j ≤ pairHeight f g) :
    polynomialBlock (r + i) (f / a) ⊓ polynomialBlock (r + j) (g / b) = ⊥ := by
  have ha0 := ne_zero_of_dvd_ne_zero hf ha
  have hb0 := ne_zero_of_dvd_ne_zero hg hb
  have he := EuclideanDomain.mul_div_cancel' ha0 ha
  have he' := EuclideanDomain.mul_div_cancel' hb0 hb
  apply le_bot_iff.mp
  intro p hp
  obtain ⟨u, hu, hpu⟩ := mem_polynomialBlock.mp hp.1
  obtain ⟨v, hv, hpv⟩ := mem_polynomialBlock.mp hp.2
  have hrel : f * (b * u) = g * (a * v) := by
    calc
      _ = (a * (f / a)) * (b * u) := by rw [he]
      _ = a * b * (f / a * u) := by ac_rfl
      _ = a * b * (g / b * v) := by rw [hpu, hpv]
      _ = (b * (g / b)) * (a * v) := by ac_rfl
      _ = _ := by rw [he']
  have hz := (short_relation_zero hf hg hh (frequency_short hj hu (by omega))
    (frequency_short hi hv (by omega)) hrel).1
  change p = 0
  rw [← hpu, (mul_eq_zero.mp hz).resolve_left hb0, mul_zero]

private theorem frequency_quot (hf : f ≠ 0) (ha : a ∣ f) :
    f / a ≠ 0 ∧ a.natDegree + (f / a).natDegree = f.natDegree := by
  have h0 := ne_zero_of_dvd_ne_zero hf ha
  have he := EuclideanDomain.mul_div_cancel' h0 ha
  have hq : f / a ≠ 0 := fun h => hf (by rw [← he, h, mul_zero])
  exact ⟨hq, by rw [← natDegree_mul h0 hq, he]⟩

private theorem frequency_zero (hf : f.natDegree + i ≤ n) (x : CoeffSpace F n) :
    agrees (coeffSubspace n (polynomialBlock i f)) 0 x ↔ event f i x := by
  have h : polynomialBlock i f ≤ degreeLT F n := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_polynomialBlock.mp hp
    exact frequency_short le_rfl hu hf
  rw [agrees_polynomial_iff h, event_iff]
  simp only [coeffPairing, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  refine ⟨fun h z hz => h _ (mem_polynomialBlock.mpr ⟨z, hz, rfl⟩), ?_⟩
  intro h p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  exact h z hz

/-- Exact joint count for disjoint blocks of different widths. -/
theorem frequency_independent [Fintype F] (hf : f ≠ 0) (hg : g ≠ 0)
    (hfi : f.natDegree + i ≤ n) (hgj : g.natDegree + j ≤ n)
    (hd : polynomialBlock i f ⊓ polynomialBlock j g = ⊥) :
    Nat.card {x : CoeffSpace F n // event f i x ∧ event g j x} *
      Fintype.card F ^ (i + j) = Fintype.card F ^ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + j := ⟨n - j, by omega⟩
  have hg' : g.natDegree ≤ d := by omega
  have hc := conditional_free hg hg' hd 0
  simp_rw [frequency_zero hfi, ← event_iff_inKernel hg hg'] at hc
  rw [Nat.add_comm i j, pow_add, ← mul_assoc, hc, event_card hf hfi,
    ← pow_add, Nat.sub_add_cancel (by omega)]

/-- Normalized count for a single extension, permitting the trivial divisor. -/
theorem frequency_extension_count [Fintype F] (hf : f ≠ 0) (ha : a ∣ f)
    (hi : a.natDegree ≤ i) (haD : f.natDegree + (i - a.natDegree) ≤ D) :
    Nat.card {x : CoeffSpace F (D + r) // event (f / a) (r + i) x} *
      Fintype.card F ^ (r + i) = Fintype.card F ^ (D + r) := by
  obtain ⟨ha0, ea⟩ := frequency_quot hf ha
  have hs : (f / a).natDegree + (r + i) ≤ D + r := by omega
  rw [event_card ha0 hs, ← pow_add, Nat.sub_add_cancel (by omega)]

theorem frequency_count [Fintype F] (hf : f ≠ 0) (hg : g ≠ 0) (ha : a ∣ f) (hb : b ∣ g)
    (hi : a.natDegree ≤ i) (hj : b.natDegree ≤ j)
    (haD : f.natDegree + (i - a.natDegree) ≤ D)
    (hbD : g.natDegree + (j - b.natDegree) ≤ D) (hh : r + i + j ≤ pairHeight f g) :
    Nat.card {x : CoeffSpace F (D + r) //
      event (f / a) (r + i) x ∧ event (g / b) (r + j) x} *
        Fintype.card F ^ (r + i + (r + j)) = Fintype.card F ^ (D + r) := by
  obtain ⟨ha0, ea⟩ := frequency_quot hf ha
  obtain ⟨hb0, eb⟩ := frequency_quot hg hb
  exact frequency_independent ha0 hb0 (by omega) (by omega)
    (frequency_disjoint hf hg ha hb hi hj hh)

/-- A refinement implies the original event without any truncation hypothesis. -/
theorem frequency_base (hf : f ≠ 0) (ha : a ∣ f) (hi : a.natDegree ≤ i)
    (x : CoeffSpace F n) (hx : event (f / a) (r + i) x) : event f r x := by
  have he := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero hf ha) ha
  have hq := (frequency_quot hf ha).2
  exact event_of_dvd hf (show f / a ∣ f from ⟨a, he.symm.trans (mul_comm _ _)⟩)
    (by omega) x hx

/-- Two distinct primes at a single centre merge into one product. -/
theorem frequency_primes (hf : f ≠ 0)
    (hP : relevant (D + r) r k f P) (hQ : relevant (D + r) r k f Q)
    (hne : P ≠ Q) (x : CoeffSpace F (D + r)) :
    (refineEvent r f P x ∧ refineEvent r f Q x) ↔
      event (f / (P * Q)) (r + (primeDegree P + primeDegree Q)) x := by
  classical
  have hU : ∀ p ∈ ({P, Q} : Finset F[X]), IsHomogeneousPrime (primeDegree p) p ∧ p ∣ f := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨hP.1, hP.2.2.1⟩, hQ.1, hQ.2.2.1⟩
  have h := refinements_iff (r := r) hf hU x
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq,
    Finset.prod_pair hne, Finset.sum_pair hne] at h
  rw [← h]
  exact ⟨fun hr => ⟨frequency_base hf hP.2.2.1 (le_max_right 1 P.natDegree) x hr.1, hr⟩,
    And.right⟩

theorem frequency_prime_bound (hD : f.natDegree ≤ D) (hP : relevant (D + r) r k f P) :
    f.natDegree + (primeDegree P - P.natDegree) ≤ D := by
  rcases hP.1 with ⟨_, _, he⟩ | ⟨he, h⟩
  · omega
  · have := hP.2.2.2 h
    omega

theorem frequency_primes_bound (hf : f ≠ 0) (hD : f.natDegree ≤ D)
    (hP : relevant (D + r) r k f P) (hQ : relevant (D + r) r k f Q) (hne : P ≠ Q) :
    P * Q ∣ f ∧ (P * Q).natDegree ≤ primeDegree P + primeDegree Q ∧
      f.natDegree + (primeDegree P + primeDegree Q - (P * Q).natDegree) ≤ D := by
  have hcop : IsCoprime P Q := by
    rcases hP.1 with ⟨pm, pi, _⟩ | ⟨_, rfl⟩
    · rcases hQ.1 with ⟨qm, qi, _⟩ | ⟨_, rfl⟩
      · exact pi.coprime_iff_not_dvd.mpr fun h =>
          hne (eq_of_monic_of_associated pm qm (pi.associated_of_dvd qi h))
      · exact isCoprime_one_right
    · exact isCoprime_one_left
  have hpd := hP.2.2.1
  have hqd := hQ.2.2.1
  have hp := frequency_prime_bound hD hP
  have hq := frequency_prime_bound hD hQ
  refine ⟨hcop.mul_dvd hpd hqd, natDegree_mul_le.trans (Nat.add_le_add
    (le_max_right 1 _) (le_max_right 1 _)), ?_⟩
  rw [natDegree_mul (ne_zero_of_dvd_ne_zero hf hpd) (ne_zero_of_dvd_ne_zero hf hqd)]
  rcases hP.1 with ⟨_, _, he⟩ | ⟨_, h1⟩
  · omega
  rcases hQ.1 with ⟨_, _, he⟩ | ⟨_, h2⟩
  · omega
  exact (hne (h1.trans h2.symm)).elim

end FunctionFieldLRC.Quadratic.LinearRange
