import FunctionFieldLRC.Quadratic.Directions

/-!
# Cancellation in a path of short relations

For a prefix ending at x, keep the last denominator C separate from
the product R of the surviving parts of earlier denominators. This
makes cancellation an induction on one edge, even for repeated factors.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial
variable {F : Type*} [Field F]

/-- d is the accumulated degree after cancellation. j is the assigned
homogeneous degree of the most recent edge. -/
def Prefix (v : List F[X]) (x C : F[X]) (j d : ℕ) : Prop :=
  C ≠ 0 ∧ C.natDegree ≤ j ∧ ∃ (R : F[X]) (A : Fin v.length → F[X]),
  R ≠ 0 ∧ R.natDegree ≤ d ∧ (∀ i, (A i).natDegree ≤ j + d) ∧
    (∑ i, v.get i * A i) = x * (C * R)

variable {v : List F[X]} {x y C f : F[X]} {j d : ℕ}

theorem prefix_one (x : F[X]) : Prefix [x] x 1 0 0 := by
  refine ⟨one_ne_zero, by simp, 1, fun _ => 1, one_ne_zero, by simp, by simp, ?_⟩
  simp

theorem Prefix.direction (h : Prefix v x C j d) {L : ℕ} (hl : j + d ≤ L) :
    InDirections L v x := by
  obtain ⟨hc, hcd, R, A, hr, hrd, ha, he⟩ := h
  exact ⟨C * R, A, mul_ne_zero hc hr, natDegree_mul_le.trans
    ((Nat.add_le_add hcd hrd).trans hl), fun i => (ha i).trans hl, he⟩

/-- G is a common factor of the previous denominator C and the new
coefficient of x. Its homogeneous degree g can account for infinity. -/
theorem Prefix.advance (h : Prefix v x C j d) {G c a B E : F[X]} {g l : ℕ}
    (hC : C = G * c) (hc : c.natDegree + g ≤ j)
    (ha : a.natDegree + g ≤ l) (hb : B.natDegree ≤ l)
    (he : E ≠ 0) (hed : E.natDegree ≤ l)
    (step : y * E = x * (G * a) + f * B) :
    Prefix (f :: v) y E l (d + (j - g)) := by
  obtain ⟨hco, _, R, A, hr, hrd, hA, hsum⟩ := h
  have hn : c ≠ 0 := by intro hz; simp [hC, hz] at hco
  have hnew : (c * R).natDegree ≤ d + (j - g) := by
    exact natDegree_mul_le.trans (by omega)
  let A' : Fin (v.length + 1) → F[X] :=
    Fin.cons (B * (c * R)) (fun i => A i * a)
  refine ⟨he, hed, c * R, A', mul_ne_zero hn hr, hnew, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · change (B * (c * R)).natDegree ≤ _
      exact natDegree_mul_le.trans (Nat.add_le_add hb hnew)
    · change (A t * a).natDegree ≤ _
      have hu := hA t
      exact natDegree_mul_le.trans (by omega)
  · change (∑ i : Fin (v.length + 1), (f :: v).get i * A' i) = _
    rw [Fin.sum_univ_succ]
    change f * (B * (c * R)) + (∑ t : Fin v.length, v.get t * (A t * a)) =
      y * (E * (c * R))
    simp only [← mul_assoc, ← Finset.sum_mul, hsum, hC, step]
    ring

/-- The surviving part c of C divides the fixed polynomial U * B₀.
Here the adjacent coordinate ratio is T/U and the old slope
coefficient B has the form B₀ * H. -/
theorem surviving_factor {T U B₀ H A B' G c a : F[X]}
    (hC : C = G * c) (hA : A = G * a) (hG : G ≠ 0)
    (hca : IsCoprime c a) (hCH : IsCoprime C H)
    (ratio : T * (C * B') = U * ((B₀ * H) * A)) :
    c ∣ U * B₀ := by
  have hdiv : C ∣ (U * B₀ * A) * H := by
    refine ⟨T * B', ?_⟩
    calc
      _ = U * ((B₀ * H) * A) := by ring
      _ = T * (C * B') := ratio.symm
      _ = _ := by ring
  have hdiv' : C ∣ U * B₀ * A := hCH.dvd_of_dvd_mul_right hdiv
  rw [hC, hA, mul_left_comm (U * B₀) G] at hdiv'
  exact hca.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hG).mp hdiv')

/-- A stopped prefix stays within the cross-multiplication range. -/
theorem stop_degree {k e g : ℕ} (h : d < 4 * k) (hj : j < k)
    (he : e < k) :
    e + (d + (j - g)) < 6 * k := by omega

end FunctionFieldLRC.Quadratic
