import FunctionFieldLRC.Quadratic.Cells
import FunctionFieldLRC.Quadratic.Loss
import FunctionFieldLRC.Quadratic.Path

/-!
# Choosing a normalized relation for each transition

The chosen coefficients depend only on the speeds and k. They do not
depend on the cleaning order, ambient degree or later steps. A common
reduced slope then recovers the primitive multiplier and the fixed
denominator group used in the weighted direction estimate.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Transition

/-- Coefficients of a relation with the assigned homogeneous degree j. -/
structure Edge (F : Type*) [Field F] where
  A : F[X]
  B : F[X]
  C : F[X]
  j : ℕ

variable {F : Type*} [Field F] {k : ℕ} {x g u : F[X]} {e : Edge F}

def Edge.Valid (e : Edge F) (k : ℕ) (x g u : F[X]) : Prop :=
  e.A ≠ 0 ∧ e.B ≠ 0 ∧ e.C.Monic ∧ PrimitiveRelation e.A e.B e.C ∧
    x * e.A + g * e.B = u * e.C ∧
    max e.A.natDegree (max e.B.natDegree e.C.natDegree) = e.j ∧ e.j < k

/-- Scale all three coefficients by the same nonzero constant so that
the denominator is monic. The inverse constant scales the Bézout witness. -/
theorem exists_valid_edge (h : related k x g u) :
    ∃ e : Edge F, e.Valid k x g u := by
  obtain ⟨a, b, c, ha, hb, hc, hp, heq, hj⟩ := h
  let t := C c.leadingCoeff
  let z := C c.leadingCoeff⁻¹
  have htz : t * z = 1 := by
    unfold t z
    rw [← C_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hc), C_1]
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htz
    exact zero_ne_one htz
  let j := max a.natDegree (max b.natDegree c.natDegree)
  refine ⟨⟨a * z, b * z, c * z, j⟩, mul_ne_zero ha hz, mul_ne_zero hb hz,
    monic_mul_leadingCoeff_inv hc, ?_, ?_, ?_, hj⟩
  · obtain ⟨r, s, w, hr⟩ := hp
    refine ⟨r * t, s * t, w * t, ?_⟩
    change r * t * (a * z) + s * t * (b * z) + w * t * (c * z) = 1
    calc
      _ = (r * a + s * b + w * c) * (t * z) := by ring
      _ = 1 := by rw [hr, htz, mul_one]
  · change x * (a * z) + g * (b * z) = u * (c * z)
    rw [← mul_assoc, ← mul_assoc, ← add_mul, heq, mul_assoc]
  · change max (a * z).natDegree (max (b * z).natDegree (c * z).natDegree) = j
    have hzd : z.natDegree = 0 := natDegree_C _
    rw [natDegree_mul ha hz, natDegree_mul hb hz, natDegree_mul hc hz, hzd,
      add_zero, add_zero, add_zero]

open Classical in
/-- A fixed choice on every admissible triple, with a default value off support. -/
noncomputable def edge (k : ℕ) (x g u : F[X]) : Edge F :=
  if h : ∃ e : Edge F, e.Valid k x g u then h.choose else ⟨0, 0, 0, 0⟩

theorem edge_valid_of_related (h : related k x g u) : (edge k x g u).Valid k x g u := by
  have hex := exists_valid_edge h
  rw [edge, dif_pos hex]
  exact hex.choose_spec

/-- Every positive entry of (10) passes the short-relation test. -/
theorem edge_valid [Fintype F] {D : ℕ} {S : Finset F[X]} {idx : F[X] → ℕ}
    (h : 0 < (rationalKernel D k S idx).P x g u) : (edge k x g u).Valid k x g u := by
  apply edge_valid_of_related
  by_contra hn
  simp [Transition.P, Transition.weight, Transition.allowed, rationalKernel, ofRelated, hn] at h

namespace Edge.Valid

theorem A_ne (he : e.Valid k x g u) : e.A ≠ 0 := he.1
theorem B_ne (he : e.Valid k x g u) : e.B ≠ 0 := he.2.1
theorem C_monic (he : e.Valid k x g u) : e.C.Monic := he.2.2.1
theorem C_ne (he : e.Valid k x g u) : e.C ≠ 0 := he.C_monic.ne_zero
theorem primitive (he : e.Valid k x g u) : PrimitiveRelation e.A e.B e.C := he.2.2.2.1
theorem relation (he : e.Valid k x g u) : x * e.A + g * e.B = u * e.C := he.2.2.2.2.1
theorem degree_eq (he : e.Valid k x g u) :
    max e.A.natDegree (max e.B.natDegree e.C.natDegree) = e.j := he.2.2.2.2.2.1
theorem lt (he : e.Valid k x g u) : e.j < k := he.2.2.2.2.2.2
theorem A_le (he : e.Valid k x g u) : e.A.natDegree ≤ e.j :=
  le_trans (le_max_left _ _) he.degree_eq.le
theorem B_le (he : e.Valid k x g u) : e.B.natDegree ≤ e.j :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) he.degree_eq.le)
theorem C_le (he : e.Valid k x g u) : e.C.natDegree ≤ e.j :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) he.degree_eq.le)

/-- Reduce a reference slope by its affine gcd. -/
theorem slope (he : e.Valid k x g u) :
    ∃ a b : F[X], a ≠ 0 ∧ b ≠ 0 ∧ IsCoprime a b ∧ e.A * b = e.B * a := by
  classical
  let R := gcd e.A e.B
  have hr : R ≠ 0 := gcd_ne_zero_of_left he.A_ne
  have hA : R * (e.A / R) = e.A := EuclideanDomain.mul_div_cancel' hr (gcd_dvd_left _ _)
  have hB : R * (e.B / R) = e.B := EuclideanDomain.mul_div_cancel' hr (gcd_dvd_right _ _)
  refine ⟨e.A / R, e.B / R, ?_, ?_, isCoprime_div_gcd_div_gcd he.B_ne, ?_⟩
  · exact (mul_ne_zero_iff.mp (show R * (e.A / R) ≠ 0 by rw [hA]; exact he.A_ne)).2
  · exact (mul_ne_zero_iff.mp (show R * (e.B / R) ≠ 0 by rw [hB]; exact he.B_ne)).2
  · apply mul_left_cancel₀ hr
    rw [mul_left_comm R e.A, hB, mul_left_comm R e.B, hA, mul_comm]

/-- Every edge on a fixed reduced slope has a common multiplier H.
Primitivity makes H coprime to the denominator. -/
theorem factor (he : e.Valid k x g u) {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b) (h : e.A * b = e.B * a) :
    ∃ H : F[X], H ≠ 0 ∧ IsCoprime H e.C ∧ e.A = a * H ∧ e.B = b * H ∧
      Slope.InGroup x g a b (max a.natDegree b.natDegree) e.j e.C u := by
  have had : a ∣ e.A := hab.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  obtain ⟨H, hA⟩ := had
  have hH : H ≠ 0 := fun hz => he.A_ne (by rw [hA, hz, mul_zero])
  have hB : e.B = b * H := by
    apply mul_right_cancel₀ ha
    rw [← h, hA]
    ac_rfl
  have hcop : IsCoprime H e.C := by
    obtain ⟨r, s, t, hr⟩ := he.primitive
    refine ⟨r * a + s * b, t, ?_⟩
    rw [hA, hB] at hr
    rw [add_mul, mul_assoc, mul_assoc s]
    exact hr
  refine ⟨H, hH, hcop, hA, hB, H, hH, hcop, ?_, ?_⟩
  · rw [← he.degree_eq, hA, hB, natDegree_mul ha hH, natDegree_mul hb hH,
      ← max_add_add_right, max_assoc]
  · rw [add_mul, mul_assoc, mul_assoc g, ← hA, ← hB]
    exact he.relation

/-- Transfer a reduced slope from the reference edge using only the
cross-multiplied ratio equality. -/
theorem transfer_slope (he : e.Valid k x g u) {e' : Edge F} {a b : F[X]}
    (href : e.A * b = e.B * a) (hratio : e'.A * e.B = e'.B * e.A) :
    e'.A * b = e'.B * a := by
  apply mul_right_cancel₀ he.B_ne
  calc
    _ = (e'.A * e.B) * b := by ac_rfl
    _ = e'.B * (e.B * a) := by rw [hratio, mul_assoc, href]
    _ = _ := by ac_rfl

end Edge.Valid

end FunctionFieldLRC.Quadratic
