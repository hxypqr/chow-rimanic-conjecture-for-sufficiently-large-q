import FunctionFieldLRC.Quadratic.PrimeSieve

/-!
# Witnessing a strict refinement by one homogeneous prime

Compare the endpoints of the two blocks. A spare coefficient allows
the prime at infinity. Otherwise a nonconstant affine quotient supplies
a prime. The chosen prime works simultaneously for every coefficient
vector in the smaller event.
-/

namespace FunctionFieldLRC.Quadratic.Removal

open Polynomial

variable {F : Type*} [Field F] {a d : F[X]} {n r s k : ℕ}

/-- Divisibility and the endpoint inequality imply inclusion of the
annihilator events, without any finiteness hypothesis on the field. -/
theorem event_of_dvd (ha : a ≠ 0) (hd : d ∣ a)
    (hadd : a.natDegree + r ≤ d.natDegree + s)
    (x : CoeffSpace F n) (hx : event d s x) : event a r x := by
  obtain ⟨w, rfl⟩ := hd
  obtain ⟨hd0, hw⟩ := mul_ne_zero_iff.mp ha
  rw [natDegree_mul hd0 hw] at hadd
  rw [event_iff] at hx ⊢
  intro z hz
  rw [mul_assoc]
  apply hx
  by_cases hz0 : z = 0
  · simp [hz0]
  have hz' := (natDegree_lt_iff_degree_lt hz0).mpr (mem_degreeLT.mp hz)
  apply mem_degreeLT.mpr
  apply (natDegree_lt_iff_degree_lt (mul_ne_zero hw hz0)).mp
  rw [natDegree_mul hw hz0]
  omega

/-- A strict increase of at most k in the width admits a one-prime
intermediate refinement. -/
theorem choose_refinement (ha : a ≠ 0) (hd : d ∣ a)
    (hadd : a.natDegree + r ≤ d.natDegree + s)
    (hsize : d.natDegree + s ≤ n) (hlt : r < s) (hle : s ≤ r + k) :
    ∃ p : F[X], relevant n r k a p ∧ d ∣ a / p ∧
      (a / p).natDegree + (r + primeDegree p) ≤ d.natDegree + s := by
  rcases hadd.lt_or_eq with hgap | heq
  · have hone : primeDegree (1 : F[X]) = 1 := by simp [primeDegree]
    refine ⟨1, ⟨Or.inr ⟨hone, rfl⟩, by omega, one_dvd _, fun _ => hgap.trans_le hsize⟩, ?_, ?_⟩
    · rwa [EuclideanDomain.div_one]
    · rw [EuclideanDomain.div_one, hone]
      omega
  · obtain ⟨w, hw⟩ := hd
    obtain ⟨hd0, hw0⟩ := mul_ne_zero_iff.mp (show d * w ≠ 0 by rwa [← hw])
    have hdeg := congrArg Polynomial.natDegree hw
    rw [natDegree_mul hd0 hw0] at hdeg
    have hpos : 0 < w.natDegree := by omega
    obtain ⟨p, hpm, hpi, hpw⟩ :=
      exists_monic_irreducible_factor w (not_isUnit_of_natDegree_pos w hpos)
    have hpd : p * d ∣ a := by
      rw [hw, mul_comm p d]
      exact mul_dvd_mul dvd_rfl hpw
    have hp : p ∣ a := (dvd_mul_right p d).trans hpd
    have hpdeg : primeDegree p = p.natDegree :=
      max_eq_right hpi.natDegree_pos
    have hbound : primeDegree p ≤ k := by
      rw [hpdeg]
      exact (natDegree_le_of_dvd hpw hw0).trans (by omega)
    have hrel : relevant n r k a p :=
      ⟨Or.inl ⟨hpm, hpi, hpdeg.symm⟩, hbound, hp,
        fun he => (hpi.not_isUnit (he.symm ▸ isUnit_one)).elim⟩
    refine ⟨p, hrel, EuclideanDomain.dvd_div_of_mul_dvd hpd, ?_⟩
    have hfac := EuclideanDomain.mul_div_cancel' hpi.ne_zero hp
    have hne : a / p ≠ 0 := (mul_ne_zero_iff.mp (show p * (a / p) ≠ 0 by rwa [hfac])).2
    have hh := congrArg Polynomial.natDegree hfac
    rw [natDegree_mul hpi.ne_zero hne] at hh
    omega

/-- The witnessing prime is independent of the point in the refined event. -/
theorem event_subset_refinement (ha : a ≠ 0) (hd : d ∣ a)
    (hadd : a.natDegree + r ≤ d.natDegree + s)
    (hsize : d.natDegree + s ≤ n) (hlt : r < s) (hle : s ≤ r + k) :
    ∃ p : F[X], relevant n r k a p ∧
      ∀ x : CoeffSpace F n, event d s x → refineEvent r a p x := by
  obtain ⟨p, hp, hd', hadd'⟩ := choose_refinement ha hd hadd hsize hlt hle
  have hpa := hp.2.2.1
  have hfac := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_ne_zero ha hpa) hpa
  have hne : a / p ≠ 0 := (mul_ne_zero_iff.mp (show p * (a / p) ≠ 0 by rwa [hfac])).2
  exact ⟨p, hp, event_of_dvd hne hd' hadd'⟩

end FunctionFieldLRC.Quadratic.Removal
