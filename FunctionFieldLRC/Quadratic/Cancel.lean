import FunctionFieldLRC.Quadratic.Edge

/-!
# Homogeneous cancellation along a stopped path

The affine gcd and the smaller of the two multiplicities at infinity
give the degree canceled at an edge. A fixed ratio controls both the
finite and infinite parts of the surviving denominator.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

attribute [local instance] coeffPolyGCD

/-- The last denominator C has assigned degree j. Earlier surviving
factors have accumulated degree d. -/
structure State (F : Type*) [Field F] where
  C : F[X]
  j : ℕ
  d : ℕ

variable {F : Type*} [Field F] {k : ℕ} {l : List F[X]} {x g u g' u' : F[X]}
  {s : State F} {e w : Edge F}

def State.Valid (s : State F) (k : ℕ) (l : List F[X]) (x : F[X]) : Prop :=
  Prefix l x s.C s.j s.d ∧ s.j < k ∧ s.j + s.d ≤ 6 * k

noncomputable section

/-- The common homogeneous degree includes the prime at infinity. -/
def State.cancelDegree (s : State F) (e : Edge F) : ℕ :=
  (gcd s.C e.A).natDegree + min (s.j - s.C.natDegree) (e.j - e.A.natDegree)

def State.delta (s : State F) (e : Edge F) : ℕ := s.j - s.cancelDegree e

def State.next (s : State F) (e : Edge F) : State F :=
  ⟨e.C, e.j, s.d + s.delta e⟩

def advanceState (k : ℕ) (x g u : F[X]) (s : State F) : State F :=
  s.next (edge k x g u)

theorem State.delta_le (s : State F) (e : Edge F) : s.delta e ≤ s.j :=
  Nat.sub_le _ _

theorem State.next_delta_le (s : State F) (e w : Edge F) : (s.next e).delta w ≤ e.j :=
  (s.next e).delta_le w

/-- The last identity records the multiplicity left at infinity in c. -/
private theorem State.cancellation (hC : s.C ≠ 0) (hCd : s.C.natDegree ≤ s.j)
    (hA : e.A ≠ 0) (hAd : e.A.natDegree ≤ e.j) :
    ∃ G c a : F[X], G ≠ 0 ∧ c ≠ 0 ∧ s.C = G * c ∧ e.A = G * a ∧ IsCoprime c a ∧
      c.natDegree + s.cancelDegree e ≤ s.j ∧ a.natDegree + s.cancelDegree e ≤ e.j ∧
      s.delta e - c.natDegree = s.j - s.C.natDegree - (e.j - e.A.natDegree) := by
  let G := gcd s.C e.A
  let c := s.C / G
  let a := e.A / G
  have hG : G ≠ 0 := gcd_ne_zero_of_left hC
  have hc : c ≠ 0 := left_div_gcd_ne_zero hC
  have ha : a ≠ 0 := right_div_gcd_ne_zero hA
  have hGc : G * c = s.C := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_left _ _)
  have hGa : G * a = e.A := EuclideanDomain.mul_div_cancel' hG (gcd_dvd_right _ _)
  have hcdeg := congrArg Polynomial.natDegree hGc
  have hadeg := congrArg Polynomial.natDegree hGa
  rw [natDegree_mul hG hc] at hcdeg
  rw [natDegree_mul hG ha] at hadeg
  refine ⟨G, c, a, hG, hc, hGc.symm, hGa.symm, isCoprime_div_gcd_div_gcd hA, ?_⟩
  have hdegree : s.cancelDegree e =
      G.natDegree + min (s.j - s.C.natDegree) (e.j - e.A.natDegree) := rfl
  unfold State.delta
  rw [hdegree]
  omega

theorem State.Valid.next (hs : s.Valid k l x) (hd : s.d < 4 * k)
    (he : e.Valid k x g u) : (s.next e).Valid k (g :: l) u := by
  obtain ⟨G, c, a, _, _, hC, hA, _, hc, ha, _⟩ :=
    State.cancellation hs.1.1 hs.1.2.1 he.A_ne he.A_le
  have hstep : u * e.C = x * (G * a) + g * e.B := by rw [← hA, he.relation]
  exact ⟨hs.1.advance hC hc ha he.B_le he.C_ne he.C_le hstep, he.lt,
    (stop_degree (g := s.cancelDegree e) hd hs.2.1 he.lt).le⟩

/-- In the adjacent ratio T/U, bounding the degree of T controls the
unmatched multiplicity at infinity. -/
private theorem infinity_budget {b H T U : F[X]}
    (he : e.Valid k x g u) (hw : w.Valid k u g' u')
    (hb : b ≠ 0) (hH : H ≠ 0) (hB : e.B = b * H)
    (hu : U ≠ 0) (huD : U.natDegree ≤ 2 * k) (ht : T ≠ 0) (htD : T.natDegree ≤ 2 * k)
    (hratio : T * (e.C * w.B) = U * (e.B * w.A)) :
    e.j - e.C.natDegree - (w.j - w.A.natDegree) ≤ 3 * k - (U * b).natDegree := by
  have hr := congrArg Polynomial.natDegree hratio
  rw [natDegree_mul ht (mul_ne_zero he.C_ne hw.B_ne), natDegree_mul he.C_ne hw.B_ne,
    natDegree_mul hu (mul_ne_zero he.B_ne hw.A_ne), natDegree_mul he.B_ne hw.A_ne,
    hB, natDegree_mul hb hH] at hr
  have hb' := he.B_le
  rw [hB, natDegree_mul hb hH] at hb'
  rw [natDegree_mul hu hb]
  have := hw.A_le
  have := hw.B_le
  have := he.lt
  omega

/-- The reduced slope denominator costs at most j, so the fixed product
has room inside the assigned degree 3k. -/
theorem Edge.Valid.fixed_degree (he : e.Valid k x g u)
    {a b U : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (hslope : e.A * b = e.B * a) (huD : U.natDegree ≤ 2 * k) :
    (U * b).natDegree ≤ 3 * k := by
  obtain ⟨H, _, _, _, hB, _⟩ := he.factor ha hb hab hslope
  have hbd := natDegree_le_of_dvd (show b ∣ e.B from ⟨H, hB⟩) he.B_ne
  have := he.B_le
  have := he.lt
  exact natDegree_mul_le.trans (by omega)

/-- The surviving degree is realized by an actual projective divisor of
U * b. In particular it can be fed to the weighted direction estimate. -/
theorem State.surviving (s : State F) (he : e.Valid k x g u) (hw : w.Valid k u g' u')
    {a b U T : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (hslope : e.A * b = e.B * a)
    (hu : U ≠ 0) (huD : U.natDegree ≤ 2 * k) (ht : T ≠ 0) (htD : T.natDegree ≤ 2 * k)
    (hratio : T * (e.C * w.B) = U * (e.B * w.A)) :
    SurvivingDenominator k e.j ((s.next e).delta w) (U * b) e.C := by
  obtain ⟨H, hH, hcop, _, hB, _⟩ := he.factor ha hb hab hslope
  obtain ⟨G, c, a', hG, hc, hC, hA, hca, hcdeg, _, hinf⟩ :=
    State.cancellation (s := s.next e) (e := w) he.C_ne he.C_le hw.A_ne hw.A_le
  change e.C = G * c at hC
  have hdiv : c ∣ U * b :=
    surviving_factor (T := T) (B' := w.B) hC hA hG hca hcop.symm (by rw [← hB]; exact hratio)
  have hdivC : c ∣ e.C := hC.symm ▸ dvd_mul_left c G
  have hcdeg' : c.natDegree ≤ (s.next e).delta w := by
    unfold State.delta
    omega
  have hinfC : (s.next e).delta w - c.natDegree ≤ e.j - e.C.natDegree := by
    rw [hinf]
    exact Nat.sub_le _ _
  have hinfU : (s.next e).delta w - c.natDegree ≤ 3 * k - (U * b).natDegree := by
    rw [hinf]
    exact infinity_budget he hw hb hH hB hu huD ht htD hratio
  let z := Polynomial.C c.leadingCoeff⁻¹
  have hscale : c * z ∣ c := by
    refine ⟨Polynomial.C c.leadingCoeff, ?_⟩
    unfold z
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hc), C_1, mul_one]
  have hdeg : (c * z).natDegree = c.natDegree :=
    natDegree_mul_C (p := c) (inv_ne_zero (leadingCoeff_ne_zero.mpr hc))
  exact ⟨he.C_monic, he.C_le, c * z, monic_mul_leadingCoeff_inv hc, hscale.trans hdiv,
    hdeg.trans_le hcdeg', by rw [hdeg]; exact hinfU, hscale.trans hdivC,
    by rw [hdeg]; exact hinfC⟩

end

end FunctionFieldLRC.Quadratic
