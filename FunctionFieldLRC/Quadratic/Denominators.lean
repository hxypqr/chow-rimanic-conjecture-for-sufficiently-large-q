import FunctionFieldLRC.Basic

/-!
# Clearing polynomial denominators at an integer frequency threshold

Start with 1 and multiply by any prime still dividing at least t reduced
denominators. Each multiplication of degree e raises the sum of the
degrees of the captured gcds by at least t * e. The resulting multiplier
has exactly the prime powers reaching the threshold, up to units.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F ι : Type*} [Field F]

noncomputable section

/-- The indices whose denominator is divisible by P. -/
def denomIndices (U : Finset ι) (B : ι → F[X]) (P : F[X]) : Finset ι := by
  classical
  exact U.filter (fun u => P ∣ B u)

@[simp] theorem mem_denomIndices {U : Finset ι} {B : ι → F[X]} {P : F[X]} {u : ι} :
    u ∈ denomIndices U B P ↔ u ∈ U ∧ P ∣ B u := by
  classical
  simp [denomIndices]

variable [DecidableEq F]

/-- Cancel exactly the part supplied by the common multiplier. -/
def reducedDenom (B : ι → F[X]) (L : F[X]) (u : ι) : F[X] :=
  B u / gcd (B u) L

/-- The total degree canceled by L in the indexed family. -/
def capturedDegree (U : Finset ι) (B : ι → F[X]) (L : F[X]) : ℕ :=
  ∑ u ∈ U, (gcd (B u) L).natDegree

variable {U : Finset ι} {B : ι → F[X]} {L P Q : F[X]} {t b : ℕ}

theorem capturedDegree_le (hB : ∀ u ∈ U, B u ≠ 0) (L : F[X]) :
    capturedDegree U B L ≤ ∑ u ∈ U, (B u).natDegree :=
  Finset.sum_le_sum fun u hu => natDegree_le_of_dvd (gcd_dvd_left _ _) (hB u hu)

/-- Every newly canceled copy of Q pays for one more degree increment. -/
theorem capturedDegree_step (hB : ∀ u ∈ U, B u ≠ 0) (L : F[X]) (hQ : Q ≠ 0) :
    capturedDegree U B L + (denomIndices U (reducedDenom B L) Q).card * Q.natDegree ≤
      capturedDegree U B (L * Q) := by
  classical
  have heq : (denomIndices U (reducedDenom B L) Q).card * Q.natDegree =
      ∑ u ∈ U, if Q ∣ reducedDenom B L u then Q.natDegree else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rfl
  rw [heq, capturedDegree, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  have hne := hB u hu
  have hg : gcd (B u) L ≠ 0 := gcd_ne_zero_of_left hne
  split
  next h =>
    have hd : gcd (B u) L * Q ∣ B u := by
      have hd' := mul_dvd_mul (dvd_refl (gcd (B u) L)) h
      unfold reducedDenom at hd'
      rwa [EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)] at hd'
    rw [← natDegree_mul hg hQ]
    exact natDegree_le_of_dvd
      (dvd_gcd hd (mul_dvd_mul (gcd_dvd_right _ _) dvd_rfl)) (gcd_ne_zero_of_left hne)
  next =>
    rw [Nat.add_zero]
    exact natDegree_le_of_dvd
      (dvd_gcd (gcd_dvd_left _ _) ((gcd_dvd_right _ _).trans (dvd_mul_right L Q)))
      (gcd_ne_zero_of_left hne)

/-- Prime powers newly acquired on multiplying by Q occur in every
denominator whose reduced part contains Q. -/
theorem new_power_dvd {A : F[X]} {e : ℕ}
    (hL : L ≠ 0) (hP : Irreducible P)
    (hnew : P ^ e ∣ L * Q) (hold : ¬ P ^ e ∣ L) (hQ : Q ∣ A / gcd A L) :
    P ^ e ∣ A := by
  have hPQ : P ∣ Q := by
    by_contra hn
    exact hold (hP.prime.pow_dvd_of_dvd_mul_right e hn hnew)
  have hcop : IsCoprime (A / gcd A L) (L / gcd A L) := isCoprime_div_gcd_div_gcd hL
  have hnot : ¬ P ∣ L / gcd A L :=
    fun h => hP.not_isUnit (hcop.isUnit_of_dvd' (hPQ.trans hQ) h)
  have hg : gcd A L ≠ 0 := gcd_ne_zero_of_right hL
  have hdiv : P ^ e ∣ (L / gcd A L) * (gcd A L * Q) := by
    rw [← mul_assoc, mul_comm (L / gcd A L), EuclideanDomain.mul_div_cancel' hg
      (gcd_dvd_right _ _)]
    exact hnew
  have hdiv' := hP.prime.pow_dvd_of_dvd_mul_left e hnot hdiv
  have ha := mul_dvd_mul (dvd_refl (gcd A L)) hQ
  rw [EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)] at ha
  exact hdiv'.trans ha

/-- A missing prime power can only occur on indices carrying the
corresponding prime in the reduced denominator. -/
theorem denomIndices_subset_of_missing_power (U : Finset ι) (B : ι → F[X])
    {e : ℕ} (hL : L ≠ 0) (hP : Irreducible P) (hmiss : ¬ P ^ e ∣ L) :
    denomIndices U B (P ^ e) ⊆ denomIndices U (reducedDenom B L) P := by
  intro u hu
  obtain ⟨hu, hd⟩ := mem_denomIndices.mp hu
  refine mem_denomIndices.mpr ⟨hu, ?_⟩
  by_contra h
  have hg : gcd (B u) L ≠ 0 := gcd_ne_zero_of_right hL
  have hprod : P ^ e ∣ gcd (B u) L * reducedDenom B L u := by
    rw [reducedDenom, EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)]
    exact hd
  exact hmiss ((hP.prime.pow_dvd_of_dvd_mul_right e h hprod).trans (gcd_dvd_right _ _))

/-- Exact selection of prime powers and the stronger average degree bound.
This also handles t greater than the number of indices. -/
theorem clear_denominators_exact (hB : ∀ u ∈ U, B u ≠ 0) (ht : 0 < t) :
    ∃ L : F[X], L ≠ 0 ∧ t * L.natDegree ≤ capturedDegree U B L ∧
      (∀ P : F[X], Irreducible P → (denomIndices U (reducedDenom B L) P).card < t) ∧
      (∀ (P : F[X]) (e : ℕ), Irreducible P → 0 < e →
        (P ^ e ∣ L ↔ t ≤ (denomIndices U B (P ^ e)).card)) := by
  classical
  let N := ∑ u ∈ U, (B u).natDegree
  let good (n : ℕ) := ∃ L : F[X], L ≠ 0 ∧ L.natDegree = n ∧
    t * L.natDegree ≤ capturedDegree U B L ∧
    ∀ (P : F[X]) (e : ℕ), Irreducible P → 0 < e →
      P ^ e ∣ L → t ≤ (denomIndices U B (P ^ e)).card
  have hzero : good 0 := by
    refine ⟨1, one_ne_zero, natDegree_one, by simp, ?_⟩
    intro P e hP he hd
    exact (hP.not_dvd_one ((dvd_pow_self _ he.ne').trans hd)).elim
  obtain ⟨L, hL, hdeg, hcost, hgood⟩ := Nat.findGreatest_spec (Nat.zero_le N) hzero
  have hrare : ∀ P : F[X], Irreducible P →
      (denomIndices U (reducedDenom B L) P).card < t := by
    intro Q hQ
    by_contra! hmany
    have hcost' : t * (L * Q).natDegree ≤ capturedDegree U B (L * Q) := by
      rw [natDegree_mul hL hQ.ne_zero, Nat.mul_add]
      exact (Nat.add_le_add hcost (Nat.mul_le_mul_right Q.natDegree hmany)).trans
        (capturedDegree_step hB L hQ.ne_zero)
    have hbound : (L * Q).natDegree ≤ N := by
      exact (Nat.le_mul_of_pos_left _ ht).trans (hcost'.trans (capturedDegree_le hB _))
    have hlarger : Nat.findGreatest good N < (L * Q).natDegree := by
      rw [← hdeg, natDegree_mul hL hQ.ne_zero]
      exact Nat.lt_add_of_pos_right hQ.natDegree_pos
    apply Nat.findGreatest_is_greatest hlarger hbound
    refine ⟨L * Q, mul_ne_zero hL hQ.ne_zero, rfl, hcost', ?_⟩
    intro P e hP he hdiv
    by_cases hd : P ^ e ∣ L
    · exact hgood P e hP he hd
    apply hmany.trans
    apply Finset.card_le_card
    intro u hu
    obtain ⟨hu, hQu⟩ := mem_denomIndices.mp hu
    exact mem_denomIndices.mpr ⟨hu, new_power_dvd hL hP hdiv hd hQu⟩
  refine ⟨L, hL, hcost, hrare, ?_⟩
  intro P e hP he
  refine ⟨hgood P e hP he, ?_⟩
  intro hcount
  by_contra hmiss
  exact (hrare P hP).not_ge (hcount.trans (Finset.card_le_card
    (denomIndices_subset_of_missing_power U B hL hP hmiss)))

open Classical in
/-- The bounded-degree form of denominator clearing for an arbitrary finite family. -/
theorem clear_denominators (hB : ∀ u ∈ U, B u ≠ 0)
    (hb : ∀ u ∈ U, (B u).natDegree ≤ b) (ht : 0 < t) :
    ∃ L : F[X], L ≠ 0 ∧ t * L.natDegree ≤ U.card * b ∧
      ∀ P : F[X], Irreducible P →
        (U.filter (fun u => P ∣ B u / gcd (B u) L)).card < t := by
  obtain ⟨L, hL, hcost, hrare, _⟩ := clear_denominators_exact hB ht
  refine ⟨L, hL, ?_, hrare⟩
  calc
    t * L.natDegree ≤ ∑ u ∈ U, (B u).natDegree := hcost.trans (capturedDegree_le hB L)
    _ ≤ ∑ _u ∈ U, b := Finset.sum_le_sum hb
    _ = U.card * b := by rw [Finset.sum_const, smul_eq_mul]

/-- A frequency cutoff of 1/R, with the exact degree cost even when the
number of indices is not divisible by R. -/
theorem clear_denominators_reciprocal (hU : U.Nonempty) (hB : ∀ u ∈ U, B u ≠ 0)
    (hb : ∀ u ∈ U, (B u).natDegree ≤ b) {R : ℕ} (hR : 0 < R) :
    ∃ L : F[X], L ≠ 0 ∧ L.natDegree ≤ R * b ∧ ∀ P : F[X], Irreducible P →
      R * (denomIndices U (reducedDenom B L) P).card < U.card := by
  let t := (U.card - 1) / R + 1
  have ht : 0 < t := Nat.succ_pos _
  have htcard : U.card ≤ t * R := by
    have h : (U.card - 1) / R < t := Nat.lt_succ_self _
    exact Nat.le_of_pred_lt ((Nat.div_lt_iff_lt_mul hR).mp h)
  obtain ⟨L, hL, hcost, hrare⟩ := clear_denominators hB hb ht
  refine ⟨L, hL, ?_, ?_⟩
  · apply (Nat.mul_le_mul_left_iff ht).mp
    rw [← Nat.mul_assoc]
    exact hcost.trans (Nat.mul_le_mul_right b htcard)
  · intro P hP
    have h : (denomIndices U (reducedDenom B L) P).card ≤ (U.card - 1) / R :=
      Nat.le_of_lt_succ (hrare P hP)
    rw [Nat.mul_comm]
    exact lt_of_le_of_lt ((Nat.le_div_iff_mul_le hR).mp h)
      (Nat.sub_lt (Finset.card_pos.mpr hU) Nat.one_pos)

/-- With numerator A and denominator D, multiplying by L and canceling the
common divisor increases the excess degree by at most the degree of L. -/
theorem numerator_after_clearing {A D : F[X]} {s : ℕ} (hD : D ≠ 0) (hL : L ≠ 0)
    (hA : A.natDegree ≤ s + D.natDegree) :
    D / gcd D L ≠ 0 ∧
    (A * (L / gcd D L)) * D = (A * L) * (D / gcd D L) ∧
    (A * (L / gcd D L)).natDegree ≤ s + L.natDegree + (D / gcd D L).natDegree := by
  have hg : gcd D L ≠ 0 := gcd_ne_zero_of_left hD
  have h₁ := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left D L)
  have h₂ := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right D L)
  have hd : D / gcd D L ≠ 0 := by
    intro h
    rw [h, mul_zero] at h₁
    exact hD h₁.symm
  have hl : L / gcd D L ≠ 0 := by
    intro h
    rw [h, mul_zero] at h₂
    exact hL h₂.symm
  refine ⟨hd, ?_, ?_⟩
  · calc
      (A * (L / gcd D L)) * D =
          (A * (L / gcd D L)) * (gcd D L * (D / gcd D L)) := by rw [h₁]
      _ = (A * (gcd D L * (L / gcd D L))) * (D / gcd D L) := by ac_rfl
      _ = (A * L) * (D / gcd D L) := by rw [h₂]
  · have hdegD := congrArg Polynomial.natDegree h₁
    have hdegL := congrArg Polynomial.natDegree h₂
    rw [natDegree_mul hg hd] at hdegD
    rw [natDegree_mul hg hl] at hdegL
    apply le_trans natDegree_mul_le
    omega

end

end FunctionFieldLRC.Quadratic
