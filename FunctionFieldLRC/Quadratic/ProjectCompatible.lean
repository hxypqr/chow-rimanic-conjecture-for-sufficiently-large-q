import FunctionFieldLRC.Quadratic.ProjectLabel

/-!
# Extending a prescribed restriction to a common hit

Let all labels of the class have the same fraction U / A = H / C.
If M z lies in the span of their k shifts, first clear every denominator
and then use the individual coprimalities to obtain C ∣ H z. The degree
bound on the quotient follows either from the core width or, when this
is insufficient, from tightness of every assigned denominator degree.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection Rank

variable {F : Type*} [Field F] {M C H z : F[X]} {J : Finset F[X]}
    {A B U : F[X] → F[X]} {b : F[X] → ℕ} {m d k : ℕ}

private theorem strip_labels (hl : ∀ g ∈ J, IsCoprime (A g) (B g))
    (he : ∀ g ∈ J, H * A g = C * U g) (h : C ∣ H * z * ∏ g ∈ J, B g) :
    C ∣ H * z := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using h
  | @insert f T hf ih =>
    have hA : C ∣ H * z * (∏ g ∈ T, B g) * A f := by
      rw [show H * z * (∏ g ∈ T, B g) * A f = (H * A f) * (z * ∏ g ∈ T, B g) by ac_rfl,
        he f (Finset.mem_insert_self _ _), mul_assoc]
      exact dvd_mul_right _ _
    rw [Finset.prod_insert hf, mul_comm (B f), ← mul_assoc] at h
    obtain ⟨a, c, hac⟩ := hl f (Finset.mem_insert_self _ _)
    refine ih (fun g hg => hl _ (Finset.mem_insert_of_mem hg))
      (fun g hg => he _ (Finset.mem_insert_of_mem hg)) ?_
    convert dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right h c) using 1
    rw [mul_left_comm a, mul_left_comm c, ← mul_add, hac, mul_one]

private theorem project_divides (hM : M ≠ 0)
    (hl : ∀ g ∈ J, ProjectLabel M g (A g) (B g) m d (b g))
    (he : ∀ g ∈ J, H * A g = C * U g) (hz : M * z ∈ shifts k J) :
    C ∣ H * z := by
  classical
  let T := ∏ g ∈ J, B g
  let W := (Ideal.span ({M * C} : Set F[X])).restrictScalars F
  have hle : shifts k J ≤ W.comap (LinearMap.mulLeft F (H * T)) := by
    apply shifts_le
    intro g hg j
    change H * T * (X ^ j.val * g) ∈ Ideal.span ({M * C} : Set F[X])
    rw [Ideal.mem_span_singleton]
    obtain ⟨R, hr⟩ := (show B g ∣ T from Finset.dvd_prod_of_mem B hg)
    rw [hr, show H * (B g * R) * (X ^ j.val * g) =
      M * C * (U g * R * X ^ j.val) from by
      calc
        _ = H * (g * B g) * (R * X ^ j.val) := by ac_rfl
        _ = M * (H * A g) * (R * X ^ j.val) := by rw [(hl g hg).cross, mul_left_comm H M]
        _ = _ := by rw [he g hg]; ac_rfl]
    exact dvd_mul_right _ _
  have hh := hle hz
  change H * T * (M * z) ∈ Ideal.span ({M * C} : Set F[X]) at hh
  rw [Ideal.mem_span_singleton, show H * T * (M * z) = M * (H * z * T) by ac_rfl,
    mul_dvd_mul_iff_left hM] at hh
  exact strip_labels (fun g hg => (hl g hg).coprime) he hh


private theorem proj_short {p : F[X]} {n : ℕ} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

/-- The projected common fraction has a multiplier of admissible shift degree. -/
theorem project_quotient (hM : M ≠ 0) (hC : C ≠ 0) (hH : H ≠ 0)
    (hl : ∀ g ∈ J, ProjectLabel M g (A g) (B g) m d (b g))
    (he : ∀ g ∈ J, H * A g = C * U g)
    (hu : ∀ g ∈ J, U g ≠ 0 ∧ (U g).natDegree ≤ b g)
    (hz : z ∈ degreeLT F (d + k)) (hsh : M * z ∈ shifts k J) :
    ∃ w ∈ degreeLT F k, H * z = C * w := by
  obtain ⟨w, hw⟩ := project_divides hM hl he hsh
  refine ⟨w, ?_, hw⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  have hz0 : z ≠ 0 := fun he => mul_ne_zero hC hw0 (by rw [← hw, he, mul_zero])
  have heq := congrArg natDegree hw
  rw [natDegree_mul hH hz0, natDegree_mul hC hw0] at heq
  rw [proj_short hz0] at hz
  rw [proj_short hw0]
  by_cases h : H.natDegree + d ≤ C.natDegree
  · omega
  have hgdeg (g : F[X]) (hg : g ∈ J) :
      g.natDegree + H.natDegree ≤ M.natDegree + C.natDegree := by
    have hA := congrArg natDegree (he g hg)
    have hB := congrArg natDegree (hl g hg).cross
    rw [natDegree_mul hH (hl g hg).A_ne, natDegree_mul hC (hu g hg).1] at hA
    rw [natDegree_mul (hl g hg).g_ne (hl g hg).B_ne,
      natDegree_mul hM (hl g hg).A_ne] at hB
    have ht := (hl g hg).tight
    have hus := (hu g hg).2
    omega
  have hJ : J.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hsh
    have h0 : shifts k (∅ : Finset F[X]) ≤ ⊥ :=
      shifts_le fun f hf => (Finset.notMem_empty _ hf).elim
    exact mul_ne_zero hM hz0 (by simpa using h0 hsh)
  obtain ⟨g, hg⟩ := hJ
  have hq := hgdeg g hg
  let N := M.natDegree + C.natDegree - H.natDegree
  have hd : FamilyInDegree N J := by
    intro f hf
    refine ⟨(hl f hf).g_ne, ?_⟩
    unfold N
    have := hgdeg f hf
    omega
  have ht := (proj_short (mul_ne_zero hM hz0)).mp (shifts_bound hd k hsh)
  rw [natDegree_mul hM hz0] at ht
  unfold N at ht
  omega

/-- All speeds sharing the projected fraction can be killed by one extension
of the prescribed restriction on the core block. -/
theorem project_compatible (hM : M ≠ 0) (hC : C ≠ 0) (hH : H ≠ 0)
    (hl : ∀ g ∈ J, ProjectLabel M g (A g) (B g) m d (b g))
    (he : ∀ g ∈ J, H * A g = C * U g)
    (hu : ∀ g ∈ J, U g ≠ 0 ∧ (U g).natDegree ≤ b g)
    {x : CoeffSpace F (m + d + k)}
    (hx : ∀ z ∈ degreeLT F (d + k), (∃ w ∈ degreeLT F k, H * z = C * w) →
      coeffPairing x (coeffVector (m + d + k) (M * z)) = 0) :
    ∃ y, agrees (coeffSubspace (m + d + k) (polynomialBlock (d + k) M)) x y ∧
      ∀ g ∈ J, InKernel (m + d) k g y := by
  let W := coeffSubspace (m + d + k) (polynomialBlock (d + k) M)
  let T := coeffSubspace (m + d + k) (shifts k J)
  have hp : kills (W ⊓ T) x := by
    rw [kills, Submodule.mem_dualAnnihilator]
    intro v hv
    change coeffPairing x v = 0
    have h1 : coefficientPolynomialLinear (m + d + k) v ∈ polynomialBlock (d + k) M := hv.1
    have h2 : coefficientPolynomialLinear (m + d + k) v ∈ shifts k J := hv.2
    obtain ⟨z, hz, heq⟩ := mem_polynomialBlock.mp h1
    rw [← heq] at h2
    have hval := hx z hz (project_quotient hM hC hH hl he hu hz h2)
    rwa [heq, coeffVector_coefficientPolynomialLinear] at hval
  obtain ⟨y, hy, hy'⟩ := compatible_iff.mp hp
  refine ⟨y, hy, ?_⟩
  have hd : FamilyInDegree (m + d) J := by
    intro f hf
    have h1 := congrArg natDegree (hl f hf).cross
    rw [natDegree_mul (hl f hf).g_ne (hl f hf).B_ne, natDegree_mul hM (hl f hf).A_ne] at h1
    have hr := (hl f hf).room
    have hn := (hl f hf).num
    exact ⟨(hl f hf).g_ne, by omega⟩
  have ha : agrees T 0 y := by rwa [agrees, sub_zero]
  intro g hg j
  have hval := (agrees_polynomial_iff (shifts_bound hd k) 0 y).mp ha _ (shift_mem hg j)
  simpa [coeffPairing] using hval

end FunctionFieldLRC.Quadratic.LinearRange
