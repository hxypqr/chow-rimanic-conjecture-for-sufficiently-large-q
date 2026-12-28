import FunctionFieldLRC.LinearProjection
import FunctionFieldLRC.Quadratic.PrimeSupport

/-!
# The large energy bound for marked incidences

The second moment of the incidence count is the sum of pairwise
intersection sizes. The diagonal costs at most D per vertex and the
off-diagonal costs at most 2e per pair. Cauchy–Schwarz absorbs this
second term when the energy is at least 16e.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
variable {α β : Type*} {e D : ℕ} {Y : Finset α}

section

variable [DecidableEq β] {R : Finset β} {v : α → Finset β}

private theorem mark_incidence_sum (Y : Finset α) (R : Finset β) (v : α → Finset β)
    (p : β → ℝ) :
    ∑ i ∈ R, p i * ((Y.filter fun y => i ∈ v y).card : ℝ) =
      ∑ y ∈ Y, ∑ i ∈ R ∩ v y, p i := by
  calc
    _ = ∑ i ∈ R, ∑ y ∈ Y, if i ∈ v y then p i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter]
      have hs : R.filter (fun i => i ∈ v y) = R ∩ v y := by ext; simp
      rw [hs]

private theorem mark_incidence_square (hv : ∀ y ∈ Y, v y ⊆ R)
    (hd : ∀ y ∈ Y, (v y).card ≤ D)
    (hi : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → (v y ∩ v z).card ≤ 2 * e) :
    ∑ i ∈ R, ((Y.filter fun y => i ∈ v y).card : ℝ) ^ 2 ≤
      (Y.card : ℝ) * ((D : ℝ) + 2 * e * Y.card) := by
  let c (i : β) := ((Y.filter fun y => i ∈ v y).card : ℝ)
  simp only [sq]
  rw [mark_incidence_sum]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [Finset.inter_eq_right.mpr (hv y hy)]
  have hs : (∑ i ∈ v y, c i) = ∑ z ∈ Y, ((v y ∩ v z).card : ℝ) := by
    simpa [c] using mark_incidence_sum Y (v y) v (fun _ => 1)
  change (∑ i ∈ v y, c i) ≤ _
  rw [hs]
  classical
  calc
    _ ≤ ∑ z ∈ Y, ((if z = y then (D : ℝ) else 0) + 2 * e) := by
      refine Finset.sum_le_sum fun z hz => ?_
      by_cases h : z = y
      · subst z
        rw [if_pos rfl, Finset.inter_self]
        exact le_add_of_le_of_nonneg (by exact_mod_cast hd y hy) (by positivity)
      · rw [if_neg h, zero_add]
        exact_mod_cast hi y hy z hz (Ne.symm h)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem' _ _ (fun _ => (D : ℝ)) hy,
        Finset.sum_const, nsmul_eq_mul, mul_comm (Y.card : ℝ)]

theorem mark_large {p : β → ℝ} (he : 1 ≤ e) (hv : ∀ y ∈ Y, v y ⊆ R)
    (hd : ∀ y ∈ Y, (v y).card ≤ D)
    (hi : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → (v y ∩ v z).card ≤ 2 * e)
    (hs : 16 * (e : ℝ) ≤ ∑ i ∈ R, (p i) ^ 2)
    (hm : ∀ y ∈ Y, (∑ i ∈ R, (p i) ^ 2) / 2 ≤ ∑ i ∈ v y, p i) :
    (Y.card : ℝ) * (∑ i ∈ R, (p i) ^ 2) ≤ 8 * (D : ℝ) := by
  let c (i : β) := ((Y.filter fun y => i ∈ v y).card : ℝ)
  let S := ∑ i ∈ R, (p i) ^ 2
  have hs0 : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hmass : (Y.card : ℝ) * (S / 2) ≤ ∑ i ∈ R, p i * c i := by
    unfold c
    rw [mark_incidence_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    rw [Finset.inter_eq_right.mpr (hv y hy)]
    exact hm y hy
  have hu : ((Y.card : ℝ) * (S / 2)) ^ 2 ≤
      S * ((Y.card : ℝ) * ((D : ℝ) + 2 * e * Y.card)) :=
    (pow_le_pow_left₀ (by positivity) hmass 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq R p c).trans
        (mul_le_mul_of_nonneg_left (mark_incidence_square hv hd hi) hs0.le))
  rcases (Nat.cast_nonneg (α := ℝ) Y.card).eq_or_lt with hz | hz
  · rw [← hz, zero_mul]
    positivity
  have h₁ : (Y.card : ℝ) * S ≤ 4 * D + 8 * e * Y.card := by
    apply le_of_mul_le_mul_left _ (show 0 < S * Y.card by positivity)
    linarith only [hu]
  change (Y.card : ℝ) * S ≤ _
  change 16 * (e : ℝ) ≤ S at hs
  linarith only [h₁, mul_le_mul_of_nonneg_right hs hz.le]

end

/-- Eliminating x in the two congruences leaves a nonzero determinant
whose degree bounds the number of common monic prime divisors. -/
theorem mark_large_inter {F : Type*} [Field F] [DecidableEq F[X]] {x f : F[X]}
    {v : α → Finset F[X]} {A L : α → F[X]}
    (ha : ∀ y ∈ Y, (A y).natDegree ≤ e) (hl : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hne : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → A y * L z - A z * L y ≠ 0)
    (hv : ∀ y ∈ Y, ∀ p ∈ v y, p.Monic ∧ Irreducible p ∧ ¬ p ∣ f ∧ p ∣ x * A y + f * L y)
    (y : α) (hy : y ∈ Y) (z : α) (hz : z ∈ Y) (hyz : y ≠ z) :
    (v y ∩ v z).card ≤ 2 * e := by
  let w := A y * L z - A z * L y
  have hn : w ≠ 0 := hne y hy z hz hyz
  have hd : w.natDegree ≤ 2 * e := by
    rw [two_mul]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (ha y hy) (hl z hz))
    · exact natDegree_mul_le.trans (Nat.add_le_add (ha z hz) (hl y hy))
  refine (Finset.card_le_card ?_).trans ((primeSupport_le hn).trans hd)
  intro p hp
  obtain ⟨hpy, hpz⟩ := Finset.mem_inter.mp hp
  obtain ⟨hpm, hpi, hpf, h₁⟩ := hv y hy p hpy
  have h₂ := (hv z hz p hpz).2.2.2
  refine (mem_primeSupport hn).mpr ⟨hpm, hpi, ?_⟩
  apply (hpi.coprime_iff_not_dvd.mpr hpf).dvd_of_dvd_mul_left
  have he : f * w =
      A y * (x * A z + f * L z) - A z * (x * A y + f * L y) := by unfold w; ring
  rw [he]
  exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_right h₁ _)

end FunctionFieldLRC.Quadratic.LinearRange
