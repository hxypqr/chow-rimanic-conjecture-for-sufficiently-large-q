import FunctionFieldLRC.Quadratic.Edge

/-!
# A common extra equation for denominators divisible by a prime

A representative of degree below deg P transfers the equation from any
one hit to a fixed witness. The short-relation lemma shows that this
witness is independent of the equations on the pair.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Rank
noncomputable section

variable {F : Type*} [Field F] {k D : ℕ} {u v g g' P : F[X]} {e e' : Edge F}

def primeWitness (P : F[X]) (e : Edge F) (g : F[X]) : F[X] := g * (e.C / P)

private theorem short_of_natDegree {a : F[X]} (h : a.natDegree < k) :
    a ∈ degreeLT F k := by
  by_cases hz : a = 0
  · simp [hz]
  rw [mem_degreeLT, degree_eq_natDegree hz]
  exact WithBot.coe_lt_coe.mpr h

private theorem quotient_degree (hP : Irreducible P) (he : e.Valid k u v g) (hc : P ∣ e.C) :
    P.natDegree + (e.C / P).natDegree = e.C.natDegree := by
  have hq := EuclideanDomain.mul_div_cancel' hP.ne_zero hc
  have h0 : e.C / P ≠ 0 := by
    intro h
    rw [h, mul_zero] at hq
    exact he.C_ne hq.symm
  rw [← natDegree_mul hP.ne_zero h0, hq]

private theorem witness_relation (hP : Irreducible P) (he : e.Valid k u v g) (hc : P ∣ e.C) :
    u * e.A + v * e.B = P * primeWitness P e g := by
  rw [he.relation, primeWitness, mul_left_comm P g, EuclideanDomain.mul_div_cancel' hP.ne_zero hc]

theorem primeWitness_notMem (hP : Irreducible P) (hu : u ≠ 0) (hv : v ≠ 0)
    (hh : 2 * k ≤ pairHeight u v) (he : e.Valid k u v g) (hc : P ∣ e.C) :
    primeWitness P e g ∉ polynomialBlock k u ⊔ polynomialBlock k v := by
  have hq := quotient_degree hP he hc
  have hdeg := he.C_le.trans_lt he.lt
  intro hm
  obtain ⟨_, ha, _, hb, hsum⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a, hra, rfl⟩ := mem_polynomialBlock.mp ha
  obtain ⟨b, hrb, rfl⟩ := mem_polynomialBlock.mp hb
  obtain ⟨z, _, _, hz⟩ := short_relation_multiple hu hv hh
    (short_of_natDegree (he.A_le.trans_lt he.lt)) (short_of_natDegree (he.B_le.trans_lt he.lt))
    (short_of_natDegree hdeg) he.C_ne he.primitive he.relation hra hrb
    (short_of_natDegree (show (e.C / P).natDegree < k by omega)) hsum
  have hd : e.C / P ≠ 0 := by
    intro h
    have h' := EuclideanDomain.mul_div_cancel' hP.ne_zero hc
    rw [h, mul_zero] at h'
    exact he.C_ne h'.symm
  have hl := natDegree_le_of_dvd (show e.C ∣ e.C / P from ⟨z, hz⟩) hd
  have hp := hP.natDegree_pos
  omega

private theorem second_coprime (hP : Irreducible P) (hPu : ¬ P ∣ u)
    (he : e.Valid k u v g) (hc : P ∣ e.C) : IsCoprime P e.B := by
  apply hP.coprime_iff_not_dvd.mpr
  intro hb
  have ha : P ∣ e.A := by
    have h : P ∣ u * e.A := by
      rw [← add_sub_cancel_right (u * e.A) (v * e.B), he.relation]
      exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hb _)
    exact (hP.prime.dvd_or_dvd h).resolve_left hPu
  obtain ⟨r, s, t, ht⟩ := he.primitive
  apply hP.not_isUnit
  apply isUnit_of_dvd_one
  rw [← ht]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
    (dvd_mul_of_dvd_right hc _)

private theorem short_difference {a a' H z : F[X]} (hP : Irreducible P)
    (hH : H.natDegree < P.natDegree) (ha : a.natDegree < k) (ha' : a'.natDegree < k)
    (hz : a' - H * a = P * z) : z ∈ degreeLT F k := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have h := natDegree_sub_le a' (H * a)
  rw [hz, natDegree_mul hP.ne_zero hz0] at h
  have hm : (H * a).natDegree ≤ H.natDegree + a.natDegree := natDegree_mul_le
  apply short_of_natDegree
  omega

theorem primeWitness_mem (hP : Irreducible P) (hPu : ¬ P ∣ u)
    (he : e.Valid k u v g) (he' : e'.Valid k u v g') (hc : P ∣ e.C) (hc' : P ∣ e'.C) :
    primeWitness P e' g' ∈ (polynomialBlock k u ⊔ polynomialBlock k v) ⊔ polynomialBlock k g := by
  obtain ⟨r, s, hrs⟩ := second_coprime hP hPu he hc
  let H := (s * e'.B) % P
  have hH : H.natDegree < P.natDegree := natDegree_mod_lt _ hP.natDegree_pos.ne'
  have hB : P ∣ e'.B - H * e.B := by
    refine ⟨r * e'.B + (s * e'.B / P) * e.B, ?_⟩
    have hm : H + P * (s * e'.B / P) = s * e'.B := EuclideanDomain.mod_add_div _ _
    linear_combination -e'.B * hrs - e.B * hm
  obtain ⟨b, hb⟩ := hB
  have hw := witness_relation hP he hc
  have hw' := witness_relation hP he' hc'
  have hA : P ∣ e'.A - H * e.A := by
    have h : P ∣ u * (e'.A - H * e.A) := by
      refine ⟨primeWitness P e' g' - H * primeWitness P e g - v * b, ?_⟩
      linear_combination hw' - H * hw - v * hb
    exact (hP.prime.dvd_or_dvd h).resolve_left hPu
  obtain ⟨a, ha⟩ := hA
  have ha' := short_difference hP hH (he.A_le.trans_lt he.lt) (he'.A_le.trans_lt he'.lt) ha
  have hb' := short_difference hP hH (he.B_le.trans_lt he.lt) (he'.B_le.trans_lt he'.lt) hb
  have ht : (e.C / P) * H ∈ degreeLT F k := by
    have hq := quotient_degree hP he hc
    have hd := he.C_le.trans_lt he.lt
    exact short_of_natDegree (natDegree_mul_le.trans_lt (by omega))
  refine Submodule.mem_sup.mpr ⟨u * a + v * b, Submodule.mem_sup.mpr
    ⟨u * a, mem_polynomialBlock.mpr ⟨a, ha', rfl⟩,
     v * b, mem_polynomialBlock.mpr ⟨b, hb', rfl⟩, rfl⟩,
    primeWitness P e g * H, mem_polynomialBlock.mpr ⟨_, ht, (mul_assoc _ _ _).symm⟩, ?_⟩
  apply mul_left_cancel₀ hP.ne_zero
  linear_combination hw' - H * hw - u * ha - v * hb

theorem primeWitness_mem_self (hP : Irreducible P) (he : e.Valid k u v g) (hc : P ∣ e.C) :
    primeWitness P e g ∈ polynomialBlock k g := by
  have hq := quotient_degree hP he hc
  have hdeg := he.C_le.trans_lt he.lt
  exact mem_polynomialBlock.mpr ⟨e.C / P, short_of_natDegree (by omega), rfl⟩

private theorem cancel_edge {M : F[X]} (hM : M ≠ 0)
    (he : e.Valid k (M * u) (M * v) (M * g)) : e.Valid k u v g := by
  refine ⟨he.A_ne, he.B_ne, he.C_monic, he.primitive, ?_, he.degree_eq, he.lt⟩
  apply mul_left_cancel₀ hM
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, he.relation]

/-- Cancel the common factor before reducing the relations modulo P. -/
theorem primeWitness_mem_mul {M a b : F[X]} (hP : Irreducible P) (hM : M ≠ 0)
    (hu : u = M * a) (hv : v = M * b) (hPa : ¬ P ∣ a) (hg : M ∣ g) (hg' : M ∣ g')
    (he : e.Valid k u v g) (he' : e'.Valid k u v g') (hc : P ∣ e.C) (hc' : P ∣ e'.C) :
    primeWitness P e' g' ∈ (polynomialBlock k u ⊔ polynomialBlock k v) ⊔ polynomialBlock k g := by
  subst u v
  obtain ⟨z, rfl⟩ := hg
  obtain ⟨z', rfl⟩ := hg'
  have h := primeWitness_mem hP hPa (cancel_edge hM he) (cancel_edge hM he') hc hc'
  obtain ⟨w, hw, p, hp, heq⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp hw
  have hm (f q : F[X]) (hq : q ∈ polynomialBlock k f) :
      M * q ∈ polynomialBlock k (M * f) := by
    obtain ⟨t, ht, rfl⟩ := mem_polynomialBlock.mp hq
    exact mem_polynomialBlock.mpr ⟨t, ht, mul_assoc _ _ _⟩
  refine Submodule.mem_sup.mpr ⟨M * r + M * s, Submodule.mem_sup.mpr
    ⟨_, hm a r hr, _, hm b s hs, rfl⟩, _, hm z p hp, ?_⟩
  rw [← mul_add, hrs, ← mul_add, heq, primeWitness, primeWitness, mul_assoc]

end
end FunctionFieldLRC.Quadratic.LinearRange
