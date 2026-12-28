import FunctionFieldLRC.Quadratic.MarkKernel

/-!
# Simultaneous marks impose two polynomial identities

We discard centers vanishing at infinity. The quotient and remainder
of z x by a full-degree center f then transform together, even when
the relation coefficients are not monic.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal
noncomputable section

variable {F : Type*} [Field F] {k J : ℕ} {x y f z a b p r s : F[X]} {e : Edge F}

structure ResidueMark (k J : ℕ) (f z x Q R : F[X]) : Prop where
  nonzero : x ≠ 0
  degree : x.natDegree ≤ f.natDegree
  divide : z * x = f * Q + R
  top : R.natDegree + k + 1 = f.natDegree
  nz : R ≠ 0
  rough : ∃ u : F[X], R = center f x * u ∧
    ∀ P : F[X], Irreducible P → P ∣ u → J ≤ P.natDegree
  clean : ∀ p : F[X], Irreducible p → p.natDegree ≤ k → p ∣ x → ¬ p ∣ Q

variable {Q R T U : F[X]}

theorem residue_identities (hf : f ≠ 0)
    (hx : ResidueMark k J f z x Q R) (hy : ResidueMark k J f z y T U)
    (ha : a.natDegree ≤ k) (hc : p.natDegree ≤ k) (h : x * a + f * b = y * p) :
    R * a = U * p ∧ Q * a + z * b = T * p := by
  have he : f * (Q * a + z * b - T * p) = U * p - R * a := by
    linear_combination z * h - a * hx.divide + p * hy.divide
  have hn : (U * p - R * a).natDegree < f.natDegree := by
    have h1 : (U * p).natDegree ≤ _ := natDegree_mul_le
    have h2 : (R * a).natDegree ≤ _ := natDegree_mul_le
    have h3 := hx.top
    have h4 := hy.top
    exact (natDegree_sub_le ..).trans_lt (by omega)
  have hz : U * p - R * a = 0 := by
    by_contra h'
    exact hn.not_ge (natDegree_le_of_dvd ⟨_,he.symm⟩ h')
  rw [hz] at he
  exact ⟨(sub_eq_zero.mp hz).symm, sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hf)⟩

theorem mark_coprime (ha : a ≠ 0)
    (h : ∀ p : F[X], Irreducible p → p ∣ a → ¬ p ∣ b) : IsCoprime a b := by
  apply isCoprime_of_dvd _ _ (fun he => ha he.1)
  intro d hd hd' hda hdb
  obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd'
  exact h p hp (hpd.trans hda) (hpd.trans hdb)

theorem mark_coeff_coprime (he : e.Valid k x f y) (hz : IsCoprime f z)
    (h : Q * e.A + z * e.B = T * e.C) : IsCoprime e.A e.C := by
  apply mark_coprime he.A_ne
  intro p hi ha hc
  have hd (x f y : F[X]) (h : x * e.A + f * e.B = y * e.C) : p ∣ f * e.B := by
    rw [show f * e.B = y * e.C - x * e.A by rw [← h, add_sub_cancel_left]]
    exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right ha _)
  have hb : p ∣ e.B := by
    rcases hi.prime.dvd_or_dvd (hd _ _ _ he.relation) with hf | hb
    · exact (hz.of_isCoprime_of_dvd_left hf).dvd_of_dvd_mul_left (hd _ _ _ h)
    exact hb
  obtain ⟨u,v,w,hw⟩ := he.primitive
  apply hi.not_isUnit
  apply isUnit_of_dvd_one
  rw [← hw]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
    (dvd_mul_of_dvd_right hc _)

theorem ResidueMark.dvd_center (hx : ResidueMark k J f z x Q R) (ha : a ≠ 0)
    (hj : a.natDegree < J) (hd : a ∣ R) : a ∣ center f x := by
  obtain ⟨u,he,hu⟩ := hx.rough
  have hc : IsCoprime a u := mark_coprime ha fun p hp hpa hpu =>
    hj.not_ge ((hu p hp hpu).trans (natDegree_le_of_dvd hpa ha))
  rw [he] at hd
  exact hc.dvd_of_dvd_mul_right hd

theorem mark_shape (hf : f ≠ 0) (hz : IsCoprime f z)
    (hx : ResidueMark k J f z x Q R) (hy : ResidueMark k J f z y T U)
    (he : e.Valid k x f y) (hj : e.j < J) :
    e.A.natDegree = e.j ∧ e.C.natDegree = e.j ∧
    IsCoprime e.A e.C ∧ e.A ∣ center f y ∧ e.C ∣ center f x ∧
    IsCoprime e.A e.B ∧ IsCoprime e.C e.B := by
  obtain ⟨hr,hq⟩ := residue_identities hf hx hy (he.A_le.trans he.lt.le)
    (he.C_le.trans he.lt.le) he.relation
  have hac := mark_coeff_coprime he hz hq
  have ha := hy.dvd_center he.A_ne (he.A_le.trans_lt hj)
    (hac.dvd_of_dvd_mul_right (by rw [← hr]; exact dvd_mul_left _ _))
  have hc := hx.dvd_center he.C_ne (he.C_le.trans_lt hj)
    (hac.symm.dvd_of_dvd_mul_right (by rw [hr]; exact dvd_mul_left _ _))
  have hd : e.A.natDegree = e.C.natDegree := by
    have h := congrArg natDegree hr
    rw [natDegree_mul hx.nz he.A_ne, natDegree_mul hy.nz he.C_ne] at h
    have := hx.top
    have := hy.top
    omega
  have hbj : e.B.natDegree ≤ e.A.natDegree := by
    have hb : f * e.B = y * e.C - x * e.A := by rw [← he.relation, add_sub_cancel_left]
    have h := (natDegree_sub_le (y * e.C) (x * e.A))
    rw [← hb,natDegree_mul hf he.B_ne,natDegree_mul hy.nonzero he.C_ne,
      natDegree_mul hx.nonzero he.A_ne] at h
    have := hx.degree
    have := hy.degree
    omega
  have hja : e.A.natDegree = e.j := by have := he.degree_eq; omega
  refine ⟨hja,hd.symm.trans hja,hac,ha,hc,?_,?_⟩
  · apply mark_coprime he.A_ne
    intro p hi hpa hpb
    have hpT : p ∣ T := by
      apply (hac.of_isCoprime_of_dvd_left hpa).dvd_of_dvd_mul_right
      rw [← hq]
      exact dvd_add (dvd_mul_of_dvd_right hpa _) (dvd_mul_of_dvd_right hpb _)
    exact hy.clean p hi ((natDegree_le_of_dvd hpa he.A_ne).trans (he.A_le.trans he.lt.le))
      (hpa.trans (ha.trans (center_right f y))) hpT
  · apply mark_coprime he.C_ne
    intro p hi hpc hpb
    have hpQ : p ∣ Q := by
      apply (hac.symm.of_isCoprime_of_dvd_left hpc).dvd_of_dvd_mul_right
      rw [show Q * e.A = T * e.C - z * e.B by rw [← hq, add_sub_cancel_right]]
      exact dvd_sub (dvd_mul_of_dvd_right hpc _) (dvd_mul_of_dvd_right hpb _)
    exact hx.clean p hi ((natDegree_le_of_dvd hpc he.C_ne).trans (he.C_le.trans he.lt.le))
      (hpc.trans (hc.trans (center_right f x))) hpQ

end
end FunctionFieldLRC.Quadratic.LinearRange
