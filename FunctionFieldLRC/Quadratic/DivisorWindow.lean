import FunctionFieldLRC.Quadratic.Interlock
import FunctionFieldLRC.Quadratic.BlockIntersection

/-!
# Divisibility as a window of polynomial shifts

An assigned degree a specifies the multiplicity a - deg M at infinity.
The intersection with a speed block is computed before restricting the
ambient functional. A single maximum accounts for both the finite
denominator and the unused positions at the top.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Module

attribute [local instance] coeffPolyGCD

variable {F : Type*} [Field F] {D k a n : ℕ} {M g : F[X]}

/-- The window of all homogeneous multiples of M at ambient degree D+k-1. -/
noncomputable def divisorWindow (D k a : ℕ) (M : F[X]) : Submodule F F[X] :=
  polynomialBlock (D + k - a) M

private theorem short_iff {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

theorem divisor_bound (hM : M ≠ 0) (hd : M.natDegree ≤ a) (_ha : a ≤ D) :
    divisorWindow D k a M ≤ degreeLT F (D + k) := by
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  by_cases hz0 : z = 0
  · simp [hz0]
  rw [short_iff (mul_ne_zero hM hz0), natDegree_mul hM hz0]
  rw [short_iff hz0] at hz
  omega

/-- Both divisibility conditions are necessary. The constant test gives
the finite condition and the last shift gives the condition at infinity. -/
theorem divisor_inner (hM : M ≠ 0) (hd : M.natDegree ≤ a) (ha : a ≤ D)
    (hg : g ≠ 0) (_hDg : g.natDegree ≤ D) (hk : 1 ≤ k) :
    polynomialBlock k g ≤ divisorWindow D k a M ↔
      M ∣ g ∧ g.natDegree + (a - M.natDegree) ≤ D := by
  constructor
  · intro h
    have h0 : g ∈ polynomialBlock k g :=
      mem_polynomialBlock.mpr ⟨1, (short_iff one_ne_zero).mpr (by simp; omega), mul_one _⟩
    obtain ⟨r, _, hr⟩ := mem_polynomialBlock.mp (h h0)
    refine ⟨⟨r, hr.symm⟩, ?_⟩
    have htop : g * X ^ (k - 1) ∈ polynomialBlock k g := by
      refine mem_polynomialBlock.mpr ⟨X ^ (k - 1), ?_, rfl⟩
      rw [short_iff (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
      omega
    obtain ⟨z, hz, he⟩ := mem_polynomialBlock.mp (h htop)
    have hx : (X : F[X]) ^ (k - 1) ≠ 0 := pow_ne_zero _ X_ne_zero
    have hz0 : z ≠ 0 := fun h0 => mul_ne_zero hg hx (by rw [← he, h0, mul_zero])
    rw [short_iff hz0] at hz
    have hdeg := congrArg natDegree he
    rw [natDegree_mul hM hz0, natDegree_mul hg hx, natDegree_X_pow] at hdeg
    omega
  · rintro ⟨⟨r, hr⟩, ht⟩ p hp
    obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
    refine mem_polynomialBlock.mpr ⟨r * z, ?_, by rw [← mul_assoc, ← hr]⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    have hr0 : r ≠ 0 := fun h0 => hg (by rw [hr, h0, mul_zero])
    rw [short_iff (mul_ne_zero hr0 hz0), natDegree_mul hr0 hz0]
    rw [short_iff hz0] at hz
    rw [hr, natDegree_mul hM hr0] at ht
    omega

/-- Different lengths of the two blocks give different upper bounds
for the quotient. The shorter bound determines the intersection. -/
private theorem divisor_intersection_aux {d A B : F[X]}
    (hd : d ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hab : IsCoprime A B) (D k a : ℕ) :
    polynomialBlock (D + k - a) (d * B) ⊓ polynomialBlock k (d * A) =
      polynomialBlock (k - max B.natDegree (a + A.natDegree - D)) (d * A * B) := by
  ext p
  rw [Submodule.mem_inf, mem_polynomialBlock, mem_polynomialBlock, mem_polynomialBlock]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, ⟨s, hs, he⟩⟩
    have he' : A * s = B * r := by
      apply mul_left_cancel₀ hd
      rwa [← mul_assoc, ← mul_assoc]
    have hbs : B ∣ s :=
      hab.symm.dvd_of_dvd_mul_left (by rw [he']; exact dvd_mul_right _ _)
    obtain ⟨t, rfl⟩ := hbs
    have hr' : r = A * t := mul_left_cancel₀ hB (he'.symm.trans (mul_left_comm A B t))
    subst r
    refine ⟨t, ?_, by ring⟩
    by_cases ht : t = 0
    · simp [ht]
    rw [short_iff (mul_ne_zero hA ht), natDegree_mul hA ht] at hr
    rw [short_iff (mul_ne_zero hB ht), natDegree_mul hB ht] at hs
    rw [short_iff ht]
    omega
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨A * t, ?_, by ring⟩, ⟨B * t, ?_, (mul_assoc _ _ _).symm⟩⟩
    · by_cases ht0 : t = 0
      · simp [ht0]
      rw [short_iff (mul_ne_zero hA ht0), natDegree_mul hA ht0]
      rw [short_iff ht0] at ht
      omega
    · by_cases ht0 : t = 0
      · simp [ht0]
      rw [short_iff (mul_ne_zero hB ht0), natDegree_mul hB ht0]
      rw [short_iff ht0] at ht
      omega

/-- The formula is valid also for a free or inner speed. -/
theorem divisor_intersection (hM : M ≠ 0) (hg : g ≠ 0) (D k a : ℕ) :
    let B := M / center g M
    let A := g / center g M
    divisorWindow D k a M ⊓ polynomialBlock k g =
      polynomialBlock (k - max B.natDegree (a + A.natDegree - D)) (g * B) := by
  have hd := center_ne hg M
  have hA : g / center g M ≠ 0 := left_div_gcd_ne_zero hg
  have hB : M / center g M ≠ 0 := right_div_gcd_ne_zero hM
  have he := divisor_intersection_aux hd hA hB (isCoprime_div_gcd_div_gcd hM) D k a
  rw [EuclideanDomain.mul_div_cancel' hd (center_right _ _),
      EuclideanDomain.mul_div_cancel' hd (center_left _ _)] at he
  exact he

/-- Every outer speed is either free or admits a single short block
with a positive assigned denominator degree. -/
theorem divisor_outer (hM : M ≠ 0) (_hd : M.natDegree ≤ a) (_ha : a ≤ D)
    (hg : g ≠ 0) (_hDg : g.natDegree ≤ D)
    (hout : ¬ polynomialBlock k g ≤ divisorWindow D k a M) :
    divisorWindow D k a M ⊓ polynomialBlock k g = ⊥ ∨
      ∃ (b : ℕ) (B : F[X]), 0 < b ∧ b < k ∧ B ≠ 0 ∧ B.natDegree ≤ b ∧
        divisorWindow D k a M ⊓ polynomialBlock k g = polynomialBlock (k - b) (g * B) := by
  by_cases hfree : divisorWindow D k a M ⊓ polynomialBlock k g = ⊥
  · exact Or.inl hfree
  let B := M / center g M
  let A := g / center g M
  let b := max B.natDegree (a + A.natDegree - D)
  have hB : B ≠ 0 := right_div_gcd_ne_zero hM
  have he : divisorWindow D k a M ⊓ polynomialBlock k g =
      polynomialBlock (k - b) (g * B) := divisor_intersection hM hg D k a
  refine Or.inr ⟨b, B, ?_, ?_, hB, le_max_left _ _, he⟩
  · by_contra! hz
    haveI : FiniteDimensional F (polynomialBlock k g) := by
      unfold polynomialBlock
      infer_instance
    have hfull : divisorWindow D k a M ⊓ polynomialBlock k g = polynomialBlock k g := by
      apply Submodule.eq_of_le_of_finrank_le inf_le_right
      rw [he, finrank_polynomialBlock (mul_ne_zero hg hB), finrank_polynomialBlock hg]
      omega
    exact hout (hfull.ge.trans inf_le_left)
  · rw [inf_comm] at hfree
    obtain ⟨h₁, h₂⟩ := intersection_degrees hg hM hfree
    change A.natDegree < D + k - a at h₁
    change B.natDegree < k at h₂
    unfold b
    omega

end FunctionFieldLRC.Quadratic.LinearRange
