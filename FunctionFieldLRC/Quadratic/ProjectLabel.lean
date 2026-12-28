import FunctionFieldLRC.LinearQuadratic

/-!
# Reduced labels for projection from a homogeneous factor

For an arbitrary speed g and core multiplier M we record the reduced affine
ratio g/M = A/B and the least assigned denominator degree b that allows
the numerator degree d+b. The extra slack in b accounts for infinity.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

variable {F : Type*} [Field F] {M g A B : F[X]} {m d b k : ℕ}

structure ProjectLabel (M g A B : F[X]) (m d b : ℕ) : Prop where
  M_ne : M ≠ 0
  g_ne : g ≠ 0
  A_ne : A ≠ 0
  B_ne : B ≠ 0
  M_deg : M.natDegree ≤ m
  dvd : B ∣ M
  coprime : IsCoprime A B
  eqn : g = (M / B) * A
  den : B.natDegree ≤ b
  num : A.natDegree ≤ d + b
  room : M.natDegree + (b - B.natDegree) ≤ m
  tight : B.natDegree = b ∨ A.natDegree = d + b

theorem project_label (hM : M ≠ 0) (hm : M.natDegree ≤ m) (hg : g ≠ 0)
    (hd : g.natDegree ≤ m + d) : ∃ A B b, ProjectLabel M g A B m d b := by
  classical
  let H := center M g
  let A := g / H
  let B := M / H
  have hH : H ≠ 0 := center_ne hM g
  have heM : H * B = M := EuclideanDomain.mul_div_cancel' hH (center_left M g)
  have heg : H * A = g := EuclideanDomain.mul_div_cancel' hH (center_right M g)
  have hB : B ≠ 0 := fun he => hM (by rw [← heM, he, mul_zero])
  have hA : A ≠ 0 := fun he => hg (by rw [← heg, he, mul_zero])
  have hdv : B ∣ M := ⟨H, heM.symm.trans (mul_comm _ _)⟩
  have hq : M / B = H := mul_left_cancel₀ hB
    ((EuclideanDomain.mul_div_cancel' hB hdv).trans (heM.symm.trans (mul_comm _ _)))
  have hc : IsCoprime A B := by
    letI := coeffPolyGCD F
    exact (isCoprime_div_gcd_div_gcd (p := M) hg).symm
  have h1 := congrArg natDegree heM
  have h2 := congrArg natDegree heg
  rw [natDegree_mul hH hB] at h1
  rw [natDegree_mul hH hA] at h2
  refine ⟨A, B, max B.natDegree (A.natDegree - d), hM, hg, hA, hB, hm, hdv, hc, ?_,
    le_max_left _ _, ?_, ?_, ?_⟩
  · rw [hq, heg]
  all_goals omega

namespace ProjectLabel

variable (h : ProjectLabel M g A B m d b)
include h

theorem quot_mul : M / B * B = M := by
  rw [mul_comm, EuclideanDomain.mul_div_cancel' h.B_ne h.dvd]

theorem quot_ne : M / B ≠ 0 := fun h0 => h.M_ne (by rw [← h.quot_mul, h0, zero_mul])

theorem cross : g * B = M * A := by
  rw [h.eqn, mul_right_comm, h.quot_mul]

theorem zero_iff {S : Finset F[X]} (hgS : g ∈ S) :
    b = 0 ↔ g ∈ homogeneousFibre (m + d) S M (m - M.natDegree) := by
  have h1 := congrArg natDegree h.cross
  rw [natDegree_mul h.g_ne h.B_ne, natDegree_mul h.M_ne h.A_ne] at h1
  have hm := h.M_deg
  rw [mem_homogeneousFibre]
  constructor
  · intro hb
    have hd := h.den
    have hn := h.num
    have hu : IsUnit B := by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree h.B_ne,
        show B.natDegree = 0 by omega]
      rfl
    refine ⟨hgS, ?_, by omega⟩
    obtain ⟨r, hr⟩ := (show B ∣ A from hu.dvd)
    refine ⟨r, mul_right_cancel₀ h.B_ne ?_⟩
    rw [h.cross, hr, mul_right_comm M r, mul_assoc]
  · rintro ⟨_, ⟨r, he⟩, hd⟩
    have hr : r * B = A := by
      apply mul_left_cancel₀ h.M_ne
      rw [← mul_assoc, ← he, h.cross]
    have hdeg : B.natDegree = 0 := by
      have hu := h.coprime.symm.isUnit_of_dvd (show B ∣ A by rw [← hr]; exact dvd_mul_left _ _)
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree h.B_ne] at hu
      exact WithBot.coe_eq_coe.mp hu
    have ht := h.tight
    omega

theorem block_sup (hk : b ≤ k) :
    polynomialBlock (d + k) M ⊔ polynomialBlock k g =
      polynomialBlock (d + k + b) (M / B) := by
  have ht := h.tight
  have hn := h.num
  have hb := h.den
  have he := block_sum (n := d + k) (m := k) h.quot_ne h.B_ne h.A_ne h.coprime.symm
    (by omega) (by omega)
  rw [h.quot_mul, ← h.eqn] at he
  rwa [show max (d + k + B.natDegree) (k + A.natDegree) = d + k + b by omega] at he

omit h in
private theorem short_label {p : F[X]} {n : ℕ} (hp : p ≠ 0) :
    p ∈ degreeLT F n ↔ p.natDegree < n := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

theorem block_inf (k : ℕ) :
    polynomialBlock (d + k) M ⊓ polynomialBlock k g =
      polynomialBlock (k - b) (M * A) := by
  have ht := h.tight
  have hn := h.num
  have hb := h.den
  ext p
  rw [Submodule.mem_inf, mem_polynomialBlock, mem_polynomialBlock, mem_polynomialBlock]
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, ⟨s, hs, he⟩⟩
    have ha : A * s = B * r := by
      apply mul_left_cancel₀ h.M_ne
      rw [← mul_assoc, ← h.cross, mul_right_comm, he, mul_right_comm M r, mul_assoc]
    have hbr : B ∣ s := h.coprime.symm.dvd_of_dvd_mul_left
      (by rw [ha]; exact dvd_mul_right _ _)
    obtain ⟨t, rfl⟩ := hbr
    have hrt : r = A * t := mul_left_cancel₀ h.B_ne (ha.symm.trans (mul_left_comm _ _ _))
    subst r
    refine ⟨t, ?_, mul_assoc _ _ _⟩
    by_cases h0 : t = 0
    · simp [h0]
    rw [short_label (mul_ne_zero h.A_ne h0), natDegree_mul h.A_ne h0] at hr
    rw [short_label (mul_ne_zero h.B_ne h0), natDegree_mul h.B_ne h0] at hs
    rw [short_label h0]
    omega
  · rintro ⟨t, ht', rfl⟩
    refine ⟨⟨A * t, ?_, (mul_assoc _ _ _).symm⟩,
      ⟨B * t, ?_, by rw [← mul_assoc, h.cross]⟩⟩
    · by_cases h0 : t = 0
      · simp [h0]
      rw [short_label (mul_ne_zero h.A_ne h0), natDegree_mul h.A_ne h0]
      rw [short_label h0] at ht'
      omega
    · by_cases h0 : t = 0
      · simp [h0]
      rw [short_label (mul_ne_zero h.B_ne h0), natDegree_mul h.B_ne h0]
      rw [short_label h0] at ht'
      omega

theorem block_disjoint (hk : k ≤ b) :
    polynomialBlock (d + k) M ⊓ polynomialBlock k g = ⊥ := by
  rw [h.block_inf, Nat.sub_eq_zero_of_le hk]
  apply le_bot_iff.mp
  intro p hp
  obtain ⟨z, hz, rfl⟩ := mem_polynomialBlock.mp hp
  have hz0 : z = 0 := by
    by_contra hne
    exact Nat.not_lt_zero _ ((short_label hne).mp hz)
  simp [hz0]

end ProjectLabel

theorem project_labels {S : Finset F[X]} (hM : M ≠ 0) (hm : M.natDegree ≤ m)
    (hd : FamilyInDegree (m + d) S) :
    ∃ (A B : F[X] → F[X]) (b : F[X] → ℕ),
      ∀ g ∈ S, ProjectLabel M g (A g) (B g) m d (b g) := by
  classical
  have h : ∀ g : F[X], ∃ (A B : F[X]) (b : ℕ), g ∈ S → ProjectLabel M g A B m d b := by
    intro g
    by_cases hg : g ∈ S
    · obtain ⟨A, B, b, h⟩ := project_label hM hm (hd g hg).1 (hd g hg).2
      exact ⟨A, B, b, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => (hg h).elim⟩
  choose A B b h using h
  exact ⟨A, B, b, h⟩

end FunctionFieldLRC.Quadratic.LinearRange
