import FunctionFieldLRC.Quadratic.MarkChart

/-!
# The reduced numerator on a full-degree chart

Writing f = H a and x = H b, the remainder of z x modulo f equals
H times the remainder of z b modulo a. The latter numerator fills every
polynomial of degree below the relative height because a and b are coprime.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal
attribute [local instance] coeffPolyGCD
noncomputable section

variable {F : Type*} [Field F] {f x z a b H : F[X]} {D k : ℕ}

def numerator (f x : F[X]) : F[X] →ₗ[F] F[X] :=
  let a := f / center f x
  let b := x / center f x
  (modByMonicHom (a * C a.leadingCoeff⁻¹)).comp (LinearMap.mulRight F b)

theorem numerator_apply (f x z : F[X]) :
    numerator f x z = (z * (x / center f x)) % (f / center f x) := rfl

theorem pairHeight_full (hf : f ≠ 0) (hx : x ≠ 0) (hd : x.natDegree ≤ f.natDegree) :
    pairHeight f x = (f / center f x).natDegree := by
  have hH := center_ne hf x
  have ha : f / center f x ≠ 0 := left_div_gcd_ne_zero hf
  have hb : x / center f x ≠ 0 := right_div_gcd_ne_zero hx
  have hf' := congrArg natDegree (EuclideanDomain.mul_div_cancel' hH (center_left f x))
  have hx' := congrArg natDegree (EuclideanDomain.mul_div_cancel' hH (center_right f x))
  rw [natDegree_mul hH ha] at hf'
  rw [natDegree_mul hH hb] at hx'
  change max (f / center f x).natDegree (x / center f x).natDegree = _
  exact max_eq_left (by omega)

theorem center_add_pairHeight (hf : f ≠ 0) (hx : x ≠ 0) (hd : x.natDegree ≤ f.natDegree) :
    (center f x).natDegree + pairHeight f x = f.natDegree := by
  have hH := center_ne hf x
  have ha : f / center f x ≠ 0 := left_div_gcd_ne_zero hf
  rw [pairHeight_full hf hx hd, ← natDegree_mul hH ha,
    EuclideanDomain.mul_div_cancel' hH (center_left f x)]

private theorem chart_dvd_sub (a b : F[X]) : a ∣ b - b % a :=
  ⟨b / a, sub_eq_iff_eq_add'.mpr (EuclideanDomain.mod_add_div b a).symm⟩

private theorem chart_cancel (hH : H ≠ 0) (ha : a ≠ 0) (p : F[X]) :
    (H * p) % (H * a) = H * (p % a) := by
  have hdeg : (H * (p % a)).degree < (H * a).degree := by
    rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_left (degree_ne_bot.mpr hH) (degree_mod_lt p ha)
  refine Eq.trans ?_ ((Polynomial.mod_eq_self_iff (mul_ne_zero hH ha)).mpr hdeg)
  apply Polynomial.mod_eq_of_dvd_sub
  rw [← mul_sub]
  exact mul_dvd_mul_left H (chart_dvd_sub _ _)

theorem mod_eq_center_mul_numerator (hf : f ≠ 0) (x z : F[X]) :
    (z * x) % f = center f x * numerator f x z := by
  have hH := center_ne hf x
  have ha : f / center f x ≠ 0 := left_div_gcd_ne_zero hf
  rw [numerator_apply, ← chart_cancel hH ha, mul_left_comm (center f x) z,
    EuclideanDomain.mul_div_cancel' hH (center_left f x),
    EuclideanDomain.mul_div_cancel' hH (center_right f x)]

theorem mem_ker_numerator (hx : x ≠ 0) :
    z ∈ LinearMap.ker (numerator f x) ↔ f / center f x ∣ z := by
  have hc : IsCoprime (f / center f x) (x / center f x) := isCoprime_div_gcd_div_gcd hx
  rw [LinearMap.mem_ker, numerator_apply, EuclideanDomain.mod_eq_zero]
  exact ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

private theorem chart_mod_short (ha : a ≠ 0) (p : F[X]) :
    p % a ∈ degreeLT F a.natDegree := by
  rw [mem_degreeLT, ← degree_eq_natDegree ha]
  exact degree_mod_lt p ha

private theorem chart_mod_surjective (ha : a ≠ 0) (hc : IsCoprime a b)
    (p : F[X]) (hp : p ∈ degreeLT F a.natDegree) :
    ∃ z ∈ degreeLT F a.natDegree, (z * b) % a = p := by
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨(v * p) % a, chart_mod_short ha _, ?_⟩
  have hp' : p % a = p := by
    rw [Polynomial.mod_eq_self_iff ha, degree_eq_natDegree ha]
    exact mem_degreeLT.mp hp
  symm
  refine hp'.symm.trans (Polynomial.mod_eq_of_dvd_sub ?_)
  have he : p - (v * p) % a * b = a * (u * p) + (v * p - (v * p) % a) * b := by
    linear_combination -p * huv
  rw [he]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (chart_dvd_sub _ _) _)

theorem numerator_map_degreeLT (hf : f ≠ 0) (hx : x ≠ 0) (hfD : f.natDegree = D)
    (hxD : x.natDegree ≤ D) :
    (degreeLT F D).map (numerator f x) = degreeLT F (pairHeight f x) := by
  subst D
  have ha : f / center f x ≠ 0 := left_div_gcd_ne_zero hf
  have hc : IsCoprime (f / center f x) (x / center f x) := isCoprime_div_gcd_div_gcd hx
  have hd : (f / center f x).natDegree ≤ f.natDegree := by
    have h := center_add_pairHeight hf hx hxD
    rw [pairHeight_full hf hx hxD] at h
    omega
  rw [pairHeight_full hf hx hxD]
  ext p
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, _, rfl⟩
    exact chart_mod_short ha _
  · intro hp
    obtain ⟨z, hz, he⟩ := chart_mod_surjective ha hc p hp
    exact ⟨z, degreeLT_mono hd hz, he⟩

theorem chartPoint_numerator_iff (hfD : f.natDegree = D) (hD : 0 < D)
    (hx : x ≠ 0) (hxD : x.natDegree ≤ D) :
    InKernel D k x (chartPoint f D k z) ↔
      numerator f x z ∈ degreeLT F (pairHeight f x - k) := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfD; omega
  have hd := center_add_pairHeight hf hx (hxD.trans_eq hfD.symm)
  rw [chartPoint_inKernel_iff hfD hD hxD, mod_eq_center_mul_numerator hf]
  by_cases hz : numerator f x z = 0
  · simp [hz]
  have hH := center_ne hf x
  have hs {p : F[X]} (hp : p ≠ 0) (n : ℕ) :
      p ∈ degreeLT F n ↔ p.natDegree < n := by
    rw [mem_degreeLT, degree_eq_natDegree hp]
    exact WithBot.coe_lt_coe
  rw [hs (mul_ne_zero hH hz), hs hz, natDegree_mul hH hz]
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
