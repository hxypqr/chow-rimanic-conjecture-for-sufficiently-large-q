import FunctionFieldLRC.Quadratic.MarkRelation

/-! # The common and coprime parts of two simultaneous marks -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal
noncomputable section

variable {F : Type*} [Field F] {k J : ℕ} {x y f z a b p r s : F[X]} {e : Edge F}

attribute [local instance] coeffPolyGCD

variable {Q R T U : F[X]}

theorem mark_separated (hf : f ≠ 0)
    (hx : ResidueMark k J f z x Q R) (hy : ResidueMark k J f z y T U)
    (h : pairHeight x y ≤ k) : pairHeight x y = 0 := by
  let a := x / center x y
  let b := y / center x y
  have ha : a ≠ 0 := left_div_gcd_ne_zero hx.nonzero
  have hb : b ≠ 0 := right_div_gcd_ne_zero hy.nonzero
  have hab : IsCoprime a b := isCoprime_div_gcd_div_gcd hy.nonzero
  have hd := center_ne hx.nonzero y
  have he : center x y * a = x := EuclideanDomain.mul_div_cancel' hd (center_left ..)
  have he' : center x y * b = y := EuclideanDomain.mul_div_cancel' hd (center_right ..)
  change max a.natDegree b.natDegree ≤ k at h
  have hr : x * b + f * 0 = y * a := by
    rw [mul_zero,add_zero]
    exact (congrArg (· * b) he.symm).trans
      ((mul_right_comm _ _ _).trans (congrArg (· * a) he'))
  have hq := (residue_identities hf hx hy (by omega) (by omega) hr).2
  rw [mul_zero,add_zero] at hq
  have haQ := hab.dvd_of_dvd_mul_right (show a ∣ Q * b by rw [hq]; exact dvd_mul_left ..)
  have hbT := hab.symm.dvd_of_dvd_mul_right (show b ∣ T * a by rw [← hq]; exact dvd_mul_left ..)
  have hua : IsUnit a := by
    by_contra hn
    obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hn ha
    exact hx.clean p hi ((natDegree_le_of_dvd hp ha).trans (by omega))
      (hp.trans ⟨center x y, by rw [mul_comm,he]⟩) (hp.trans haQ)
  have hub : IsUnit b := by
    by_contra hn
    obtain ⟨p,hi,hp⟩ := WfDvdMonoid.exists_irreducible_factor hn hb
    exact hy.clean p hi ((natDegree_le_of_dvd hp hb).trans (by omega))
      (hp.trans ⟨center x y, by rw [mul_comm,he']⟩) (hp.trans hbT)
  change max a.natDegree b.natDegree = 0
  rw [natDegree_eq_zero_of_isUnit hua, natDegree_eq_zero_of_isUnit hub, max_self]

private theorem mark_dvd_common (hd : p ∣ a * r) (he : p ∣ b * r)
    (hc : IsCoprime a b) : p ∣ r := by
  obtain ⟨u,v,h⟩ := hc
  have h1 := dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_right he v)
  rwa [← mul_assoc, ← mul_assoc, ← add_mul, h, one_mul] at h1

theorem mark_center_shape (hf : f ≠ 0) (hz : IsCoprime f z)
    (hx : ResidueMark k J f z x Q R) (hy : ResidueMark k J f z y T U)
    (he : e.Valid k x f y) (hj : e.j < J) :
    Associated (center f x) (e.C * center (center f x) (center f y)) ∧
    Associated (center f y) (e.A * center (center f x) (center f y)) := by
  obtain ⟨haj,hcj,hac,ha,hc,_⟩ := mark_shape hf hz hx hy he hj
  have hr := (residue_identities hf hx hy (he.A_le.trans he.lt.le)
    (he.C_le.trans he.lt.le) he.relation).1
  obtain ⟨u,hu,hru⟩ := hx.rough
  obtain ⟨v,hv,hrv⟩ := hy.rough
  let G := center (center f x) (center f y)
  have h₁ : G ∣ center f x := center_left ..
  have h₂ : G ∣ center f y := center_right ..
  have hR : G ∣ R := h₁.trans ⟨u,hu⟩
  have hU : G ∣ U := h₂.trans ⟨v,hv⟩
  have hxG : center f x ∣ e.C * G := by
    obtain ⟨p,hp⟩ := hc
    have hd : p ∣ center f x := ⟨e.C,by rw [hp,mul_comm]⟩
    have hfy := hd.trans (center_left f x)
    have hy' : e.C * p ∣ y * e.C := by
      rw [← hp, ← he.relation]
      exact dvd_add (dvd_mul_of_dvd_left (center_right ..) _)
        (dvd_mul_of_dvd_left (center_left ..) _)
    rw [mul_comm y] at hy'
    rw [hp]
    exact mul_dvd_mul_left _ (dvd_center.mpr ⟨hd,dvd_center.mpr
      ⟨hfy,(mul_dvd_mul_iff_left he.C_ne).mp hy'⟩⟩)
  have hyG : center f y ∣ e.A * G := by
    obtain ⟨p,hp⟩ := ha
    have hd : p ∣ center f y := ⟨e.A,by rw [hp,mul_comm]⟩
    have hfy := hd.trans (center_left f y)
    have hx' : e.A * p ∣ x * e.A := by
      rw [← hp, show x * e.A = y * e.C - f * e.B by rw [← he.relation, add_sub_cancel_right]]
      exact dvd_sub (dvd_mul_of_dvd_left (center_right ..) _)
        (dvd_mul_of_dvd_left (center_left ..) _)
    rw [mul_comm x] at hx'
    rw [hp]
    exact mul_dvd_mul_left _ (dvd_center.mpr ⟨dvd_center.mpr
      ⟨hfy,(mul_dvd_mul_iff_left he.A_ne).mp hx'⟩,hd⟩)
  refine ⟨associated_of_dvd_dvd hxG ?_,associated_of_dvd_dvd hyG ?_⟩
  · have hcu : IsCoprime e.C u := mark_coprime he.C_ne fun p hi hpc hpu =>
      hj.not_ge ((hru p hi hpu).trans ((natDegree_le_of_dvd hpc he.C_ne).trans hcj.le))
    apply mark_dvd_common (mul_dvd_mul_left _ h₁) _ hcu
    rw [mul_comm u, ← hu]
    apply mark_dvd_common _ (mul_dvd_mul_left _ hR) hac
    rw [mul_comm e.A, hr, mul_comm U]
    exact mul_dvd_mul_left _ hU
  · have hav : IsCoprime e.A v := mark_coprime he.A_ne fun p hi hpa hpv =>
      hj.not_ge ((hrv p hi hpv).trans ((natDegree_le_of_dvd hpa he.A_ne).trans haj.le))
    apply mark_dvd_common (mul_dvd_mul_left _ h₂) _ hav
    rw [mul_comm v, ← hv]
    apply mark_dvd_common (mul_dvd_mul_left _ hU) _ hac
    rw [mul_comm e.C, ← hr, mul_comm R]
    exact mul_dvd_mul_left _ hR

end
end FunctionFieldLRC.Quadratic.LinearRange
