import FunctionFieldLRC.LinearProjection

/-!
# Loss of relative height after a squarefree refinement

The primes of the homogeneous quotient z / gcd(z,x) are exactly those
that lower the relative height. The other affine primes divide the
common centre and cancel on both sides of the comparison.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal
noncomputable section

variable {F : Type*} [Field F] {z x P Q : F[X]} {U : Finset F[X]} {D k : ℕ}

open Classical in
def secantSupport (D k : ℕ) (z x : F[X]) : Finset F[X] :=
  (sievePrimes D k z).filter fun P =>
    P ∣ z / center z x ∧ (P = 1 → (z / center z x).natDegree < pairHeight z x)

theorem secantSupport_subset (D k : ℕ) (z x : F[X]) :
    secantSupport D k z x ⊆ sievePrimes D k z := by
  classical
  exact Finset.filter_subset _ _

theorem mem_secantSupport :
    P ∈ secantSupport D k z x ↔ P ∈ sievePrimes D k z ∧
      P ∣ z / center z x ∧ (P = 1 → (z / center z x).natDegree < pairHeight z x) := by
  classical
  exact Finset.mem_filter

private theorem secant_distinct (hp : IsHomogeneousPrime (primeDegree P) P)
    (hq : IsHomogeneousPrime (primeDegree Q) Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rcases hp with ⟨hpm, hpi, _⟩ | ⟨_, rfl⟩
  · rcases hq with ⟨hqm, hqi, _⟩ | ⟨_, rfl⟩
    · exact hpi.coprime_iff_not_dvd.mpr fun h =>
        hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
    · exact isCoprime_one_right
  · exact isCoprime_one_left

private theorem sieve_product {y : F[X]}
    (hz : z ≠ 0) (hu : U ⊆ sievePrimes D k z) (hp : ∀ P ∈ U, P ∣ y) :
    (∏ P ∈ U, P) ∣ y := by
  classical
  apply Finset.prod_dvd_of_coprime _ hp
  intro P hP Q hQ hne
  exact secant_distinct ((mem_sievePrimes hz).mp (hu hP)).1
    ((mem_sievePrimes hz).mp (hu hQ)).1 hne

theorem secantSupport_weight (D k : ℕ) (hz : z ≠ 0) (hx : x ≠ 0) :
    (∑ P ∈ secantSupport D k z x, primeDegree P) ≤ pairHeight z x := by
  classical
  have hs := secantSupport_subset D k z x
  have hd := sieve_product hz hs (y := z / center z x)
    (fun _ hp => (mem_secantSupport.mp hp).2.1)
  have eh := EuclideanDomain.mul_div_cancel' (center_ne hz x) (center_left z x)
  have h0 : z / center z x ≠ 0 := fun h => hz (eh.symm.trans (by rw [h, mul_zero]))
  have hle := natDegree_le_of_dvd hd h0
  have hc := congrArg natDegree eh
  rw [natDegree_mul (center_ne hz x) h0] at hc
  have hh := height_add_center hz hx
  rw [refinement_degree (fun _ hp => ((mem_sievePrimes hz).mp (hs hp)).1)]
  split
  · rename_i hi
    have := (mem_secantSupport.mp hi).2.2 rfl
    omega
  · omega

private theorem center_strip {a b c : F[X]} (hz : z ≠ 0) (hx : x ≠ 0)
    (ha : a = b * c) (hb : b ∣ z / center z x) (hc : IsCoprime c (z / center z x))
    (hdiv : a ∣ z) :
    (center (z / a) x).natDegree + c.natDegree = (center z x).natDegree := by
  have e₁ := EuclideanDomain.mul_div_cancel' (center_ne hz x) (center_left z x)
  have e₂ := EuclideanDomain.mul_div_cancel' (center_ne hz x) (center_right z x)
  have hco : IsCoprime (z / center z x) (x / center z x) := by
    letI := coeffPolyGCD F
    exact isCoprime_div_gcd_div_gcd hx
  have hca : c ∣ a := by rw [ha]; exact dvd_mul_left _ _
  obtain ⟨t,ht⟩ := hc.dvd_of_dvd_mul_right
    (show c ∣ center z x * (z / center z x) by rw [e₁]; exact hca.trans hdiv)
  have hct := mul_ne_zero_iff.mp (show c * t ≠ 0 by rw [← ht]; exact center_ne hz x)
  obtain ⟨s,hs⟩ := hb
  have hn := ne_zero_of_dvd_ne_zero hz hdiv
  have ez : z / a = t * s := by
    apply (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ hn hdiv).mpr
    exact e₁.symm.trans (by rw [hs, ht, ha]; ac_rfl)
  have ex : x = t * (c * (x / center z x)) :=
    e₂.symm.trans (by rw [ht]; ac_rfl)
  have hs' : s ∣ z / center z x := ⟨b, hs.trans (mul_comm _ _)⟩
  have hsc := (hc.symm.mul_right hco).of_isCoprime_of_dvd_left hs'
  have htd : t ∣ center (z / a) x :=
    dvd_center.mpr ⟨⟨s, ez⟩, ⟨c * (x / center z x), ex⟩⟩
  have hdt : center (z / a) x ∣ t := by
    obtain ⟨p,q,hpq⟩ := hsc
    have ht1 := dvd_add ((center_left (z / a) x).trans (dvd_mul_left _ p))
      ((center_right (z / a) x).trans (dvd_mul_left _ q))
    exact ht1.trans (dvd_of_eq (show p * (z / a) + q * x = t by
      rw [ez]
      calc
        _ = p * (t * s) + q * (t * (c * (x / center z x))) := by rw [← ex]
        _ = t * (p * s + q * (c * (x / center z x))) := by ring
        _ = _ := by rw [hpq, mul_one]))
  have e := Nat.le_antisymm (natDegree_le_of_dvd hdt hct.2)
    (natDegree_le_of_dvd htd (ne_zero_of_dvd_ne_zero hct.2 hdt))
  rw [e, ht, natDegree_mul hct.1 hct.2, add_comm]

open Classical in
theorem secant_factors (hz : z ≠ 0) (hd : z.natDegree ≤ D) (hx : x ≠ 0)
    (hu : U ⊆ sievePrimes D k z) :
    let a := ∏ P ∈ U, P
    let i := ∑ P ∈ U, primeDegree P
    let f := z / a
    a ∣ z ∧ a.natDegree ≤ i ∧ z.natDegree + (i - a.natDegree) ≤ D ∧
      max f.natDegree (x.natDegree - i) - (center f x).natDegree =
        pairHeight z x - ∑ P ∈ U ∩ secantSupport D k z x, primeDegree P := by
  classical
  let J := secantSupport D k z x
  let a := ∏ P ∈ U, P
  let b := ∏ P ∈ U ∩ J, P
  let c := ∏ P ∈ U \ J, P
  have hsub : U ∩ J ⊆ sievePrimes D k z := (Finset.inter_subset_left).trans hu
  have ha : a = b * c := (Finset.prod_inter_mul_prod_sdiff U J (fun P => P)).symm
  have hp : ∀ P ∈ U, relevant (D + k) k k z P :=
    fun _ h => (mem_sievePrimes hz).mp (hu h)
  have hdiv : a ∣ z := sieve_product hz hu fun _ h => (hp _ h).2.2.1
  have hb : b ∣ z / center z x := sieve_product hz hsub fun _ h =>
    (mem_secantSupport.mp (Finset.mem_inter.mp h).2).2.1
  have hc : IsCoprime c (z / center z x) := by
    apply IsCoprime.prod_left
    intro P hP
    obtain ⟨hP',hP''⟩ := Finset.mem_sdiff.mp hP
    rcases (hp _ hP').1 with ⟨_,hir,_⟩ | ⟨_,rfl⟩
    · exact hir.coprime_iff_not_dvd.mpr fun h =>
        hP'' (mem_secantSupport.mpr ⟨hu hP',h,fun he =>
          (hir.not_isUnit (he ▸ isUnit_one)).elim⟩)
    · exact isCoprime_one_left
  have hs := center_strip hz hx ha hb hc hdiv
  have ha0 := ne_zero_of_dvd_ne_zero hz hdiv
  have hbc := mul_ne_zero_iff.mp (show b * c ≠ 0 by rwa [← ha])
  have hdeg := congrArg natDegree ha
  rw [natDegree_mul hbc.1 hbc.2] at hdeg
  have ef := EuclideanDomain.mul_div_cancel' ha0 hdiv
  have hf0 := (mul_ne_zero_iff.mp (show a * (z / a) ≠ 0 by rwa [ef])).2
  have hf := congrArg natDegree ef
  rw [natDegree_mul ha0 hf0] at hf
  have hh := height_add_center hz hx
  have eh := EuclideanDomain.mul_div_cancel' (center_ne hz x) (center_left z x)
  have hh0 := (mul_ne_zero_iff.mp (show center z x * (z / center z x) ≠ 0 by rwa [eh])).2
  have hh' := congrArg natDegree eh
  rw [natDegree_mul (center_ne hz x) hh0] at hh'
  have hU : (∑ P ∈ U, primeDegree P) =
      a.natDegree + if (1 : F[X]) ∈ U then 1 else 0 :=
    refinement_degree fun _ h => (hp _ h).1
  have hJ : (∑ P ∈ U ∩ J, primeDegree P) =
      b.natDegree + if (1 : F[X]) ∈ U ∩ J then 1 else 0 :=
    refinement_degree fun _ h => (hp _ (Finset.mem_inter.mp h).1).1
  have hinf : (1 : F[X]) ∈ U ∩ J ↔ (1 : F[X]) ∈ U ∧ z.natDegree < x.natDegree := by
    rw [Finset.mem_inter]
    refine and_congr_right fun h => ?_
    unfold J
    rw [mem_secantSupport]
    simp only [hu h, true_and, one_dvd, forall_const]
    omega
  have hgap : (1 : F[X]) ∈ U → z.natDegree < D := by
    intro h
    have := (hp _ h).2.2.2 rfl
    omega
  dsimp only
  change a ∣ z ∧ a.natDegree ≤ _ ∧ z.natDegree + (_ - a.natDegree) ≤ D ∧
    max (z / a).natDegree _ - (center (z / a) x).natDegree =
      pairHeight z x - ∑ P ∈ U ∩ J, primeDegree P
  rw [hU, hJ]
  simp only [hinf]
  refine ⟨hdiv, ?_, ?_, ?_⟩
  · omega
  · split
    · rename_i h1
      have := hgap h1
      omega
    · omega
  · by_cases h1 : (1 : F[X]) ∈ U
    · by_cases h2 : z.natDegree < x.natDegree
      · simp only [h1, h2, true_and, if_true]
        omega
      · simp only [h1, h2, true_and, if_true, if_false]
        omega
    · simp only [h1, false_and, if_false]
      omega

end
end FunctionFieldLRC.Quadratic.LinearRange
