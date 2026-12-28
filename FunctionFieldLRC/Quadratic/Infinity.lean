import FunctionFieldLRC.Quadratic.Denominators

/-!
# Clearing homogeneous denominators, including the prime at infinity

A nonzero polynomial D with assigned homogeneous degree b has multiplicity
b - natDegree D at infinity. The affine and infinite parts can be cleared
independently. Their degree costs add, as do their canceled degrees.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {ι : Type*} {U : Finset ι} {t : ℕ}

/-- If e copies occur on at least t indices, the first e copies account
for at least t * e units of degree in total. -/
theorem threshold_cost (w : ι → ℕ) {e : ℕ}
    (h : t ≤ (U.filter (fun i => e ≤ w i)).card) :
    t * e ≤ ∑ i ∈ U, min (w i) e := by
  calc
    t * e ≤ (U.filter (fun i => e ≤ w i)).card * e := Nat.mul_le_mul_right _ h
    _ = ∑ _i ∈ U.filter (fun i => e ≤ w i), e := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ U, min (w i) e := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split
      next hi => exact le_min hi le_rfl
      next => exact Nat.zero_le _

/-- The exponent at infinity is the greatest positive multiplicity
attained at least t times, or zero when no such multiplicity exists. -/
theorem infinity_threshold (U : Finset ι) (w : ι → ℕ) (ht : 0 < t) :
    ∃ v : ℕ, t * v ≤ ∑ i ∈ U, min (w i) v ∧
      (U.filter (fun i => 0 < w i - v)).card < t ∧
      ∀ e : ℕ, 0 < e → (e ≤ v ↔ t ≤ (U.filter (fun i => e ≤ w i)).card) := by
  classical
  let N := ∑ i ∈ U, w i
  let good (e : ℕ) := e = 0 ∨ t ≤ (U.filter (fun i => e ≤ w i)).card
  let v := Nat.findGreatest good N
  have hv : good v := Nat.findGreatest_spec (Nat.zero_le N) (show good 0 from Or.inl rfl)
  have hiff (e : ℕ) (he : 0 < e) :
      e ≤ v ↔ t ≤ (U.filter (fun i => e ≤ w i)).card := by
    constructor
    · intro hev
      have hvpos := he.trans_le hev
      apply (hv.resolve_left hvpos.ne').trans
      apply Finset.card_le_card
      exact Finset.monotone_filter_right _ (fun i _ hi => hev.trans hi)
    · intro hcount
      have heN : e ≤ N := by
        apply (Nat.le_mul_of_pos_left e ht).trans
        apply (threshold_cost w hcount).trans
        exact Finset.sum_le_sum fun i _ => min_le_left (w i) e
      exact Nat.le_findGreatest heN (show good e from Or.inr hcount)
  refine ⟨v, ?_, ?_, hiff⟩
  · rcases hv with hv | hv
    · rw [hv, Nat.mul_zero]
      exact Nat.zero_le _
    · exact threshold_cost w hv
  · have hnext : (U.filter (fun i => v + 1 ≤ w i)).card < t :=
      lt_of_not_ge (fun h => (Nat.not_succ_le_self v) ((hiff (v + 1) (Nat.succ_pos _)).mpr h))
    apply lt_of_le_of_lt _ hnext
    exact Finset.card_le_card (Finset.monotone_filter_right U (fun i _ hi => by omega))

variable {F : Type*} [Field F] [DecidableEq F]
  {B : ι → F[X]} {b : ι → ℕ}

/-- Simultaneous clearing at every finite prime and at infinity. The bounds
are uniform in the assigned homogeneous degrees, which may vary with i. -/
theorem clear_homogeneous_denominators (hB : ∀ i ∈ U, B i ≠ 0)
    (hb : ∀ i ∈ U, (B i).natDegree ≤ b i) (ht : 0 < t) :
    ∃ (L : F[X]) (v : ℕ), L ≠ 0 ∧
      t * (L.natDegree + v) ≤ ∑ i ∈ U, b i ∧
      (∀ P : F[X], Irreducible P → (denomIndices U (reducedDenom B L) P).card < t) ∧
      (U.filter (fun i => 0 < b i - (B i).natDegree - v)).card < t ∧
      (∀ (P : F[X]) (e : ℕ), Irreducible P → 0 < e →
        (P ^ e ∣ L ↔ t ≤ (denomIndices U B (P ^ e)).card)) ∧
      (∀ e : ℕ, 0 < e → (e ≤ v ↔
        t ≤ (U.filter (fun i => e ≤ b i - (B i).natDegree)).card)) := by
  obtain ⟨L, hL, hcost, hrare, hpow⟩ := clear_denominators_exact hB ht
  obtain ⟨v, hv, hrareInf, hpowInf⟩ :=
    infinity_threshold U (fun i => b i - (B i).natDegree) ht
  refine ⟨L, v, hL, ?_, hrare, hrareInf, hpow, hpowInf⟩
  rw [Nat.mul_add]
  apply (Nat.add_le_add (hcost.trans (capturedDegree_le hB L)) hv).trans
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have := hb i hi
  omega

/-- Exact 1/R frequency cutoff. In particular the integer rounding of the
threshold costs no extra degree, even for very small index sets. -/
theorem clear_homogeneous_reciprocal (hU : U.Nonempty) (hB : ∀ i ∈ U, B i ≠ 0)
    (hb : ∀ i ∈ U, (B i).natDegree ≤ b i) {b₀ R : ℕ} (hcap : ∀ i ∈ U, b i ≤ b₀)
    (hR : 0 < R) :
    ∃ (L : F[X]) (v : ℕ), L ≠ 0 ∧ L.natDegree + v ≤ R * b₀ ∧
      (∀ P : F[X], Irreducible P →
        R * (denomIndices U (reducedDenom B L) P).card < U.card) ∧
      R * (U.filter (fun i => 0 < b i - (B i).natDegree - v)).card < U.card ∧
      (∀ (P : F[X]) (e : ℕ), Irreducible P → 0 < e →
        (P ^ e ∣ L ↔ U.card ≤ R * (denomIndices U B (P ^ e)).card)) ∧
      (∀ e : ℕ, 0 < e → (e ≤ v ↔
        U.card ≤ R * (U.filter (fun i => e ≤ b i - (B i).natDegree)).card)) := by
  let t := (U.card - 1) / R + 1
  have ht : 0 < t := Nat.succ_pos _
  have hiff (n : ℕ) : t ≤ n ↔ U.card ≤ R * n := by
    have hu := Finset.card_pos.mpr hU
    change (U.card - 1) / R < n ↔ U.card ≤ R * n
    rw [Nat.div_lt_iff_lt_mul hR, Nat.mul_comm n R]
    omega
  have hlt (n : ℕ) (h : n < t) : R * n < U.card :=
    lt_of_not_ge fun hc => h.not_ge ((hiff n).mpr hc)
  obtain ⟨L, v, hL, hcost, hfin, hinf, hpf, hpi⟩ :=
    clear_homogeneous_denominators hB hb ht
  refine ⟨L, v, hL, ?_, fun P hP => hlt _ (hfin P hP), hlt _ hinf,
    fun P e hP he => (hpf P e hP he).trans (hiff _),
    fun e he => (hpi e he).trans (hiff _)⟩
  apply (Nat.mul_le_mul_left_iff ht).mp
  calc
    t * (L.natDegree + v) ≤ ∑ _i ∈ U, b₀ := hcost.trans (Finset.sum_le_sum hcap)
    _ = U.card * b₀ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (R * t) * b₀ := Nat.mul_le_mul_right _ ((hiff t).mp le_rfl)
    _ = t * (R * b₀) := by ac_rfl

/-- A homogeneous denominator loses the finite gcd degree and the smaller
of the two multiplicities at infinity, with no other degree loss. -/
theorem homogeneous_degree_after_clearing {D : F[X]} {n : ℕ}
    (hD : D ≠ 0) (hn : D.natDegree ≤ n) (L : F[X]) (v : ℕ) :
    (D / gcd D L).natDegree + (n - D.natDegree - v) +
      ((gcd D L).natDegree + min (n - D.natDegree) v) = n := by
  have hg : gcd D L ≠ 0 := gcd_ne_zero_of_left hD
  have heq := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left D L)
  have hd : D / gcd D L ≠ 0 := by
    intro h
    rw [h, mul_zero] at heq
    exact hD heq.symm
  have hdeg := congrArg Polynomial.natDegree heq
  rw [natDegree_mul hg hd] at hdeg
  omega

/-- Multiplication by a homogeneous multiplier of degree natDegree L + v
preserves the required numerator bound after all common factors are canceled. -/
theorem homogeneous_numerator_after_clearing {A D L : F[X]} {n s : ℕ}
    (hD : D ≠ 0) (hL : L ≠ 0) (hn : D.natDegree ≤ n)
    (hA : A.natDegree ≤ s + n) (v : ℕ) :
    D / gcd D L ≠ 0 ∧
    (A * (L / gcd D L)) * D = (A * L) * (D / gcd D L) ∧
    (A * (L / gcd D L)).natDegree ≤
      s + (L.natDegree + v) + ((D / gcd D L).natDegree + (n - D.natDegree - v)) := by
  obtain ⟨hd, heq, hdeg⟩ := numerator_after_clearing (A := A)
    (s := s + (n - D.natDegree)) hD hL (by omega)
  exact ⟨hd, heq, by omega⟩

end FunctionFieldLRC.Quadratic
