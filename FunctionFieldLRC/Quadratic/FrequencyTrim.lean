import FunctionFieldLRC.Quadratic.FrequencyWeight

/-!
# Removing the high-load rows

The first moment of the sieve load controls the loss from the cutoff.
The original losses and the excluded rows are counted separately.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {r D N : ℕ} {S I T : Finset F[X]}

private theorem frequency_trim_mass (hq : 10 ^ 40 ≤ Fintype.card F)
    (ht : 999996 * Fintype.card F ^ (r + 2) ≤ 1000000 * T.card)
    (hl : ∀ f ∈ T, sieveLoad D r f ≤ 10 ^ 9 / (Fintype.card F : ℝ)) :
    9999 / 10000 ≤ ((Fintype.card F : ℝ)⁻¹) ^ 2 *
      (∑ f ∈ T, ((Fintype.card F : ℝ)⁻¹) ^ r * (1 - sieveLoad D r f)) := by
  let q : ℝ := Fintype.card F
  have hp : 0 < q := by unfold q; positivity
  have hq' : (10 : ℝ) ^ 40 ≤ q := by unfold q; exact_mod_cast hq
  have hcut : 10 ^ 9 / q ≤ 1 / 1000000 := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith only [hq']
  have ht' : 999996 * q ^ (r + 2) ≤ 1000000 * (T.card : ℝ) := by
    unfold q
    exact_mod_cast ht
  calc
    (9999 / 10000 : ℝ) ≤ (T.card : ℝ) * (999999 / 1000000) / q ^ (r + 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [ht', pow_pos hp (r + 2)]
    _ = (q⁻¹) ^ 2 * ∑ _f ∈ T, (q⁻¹) ^ r * (999999 / 1000000) := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_add, div_eq_mul_inv, mul_inv, inv_pow, inv_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [(hl f hf).trans hcut]

open Classical in
theorem frequency_trim (h : NearCover D (r + 2) N 180 S) (hq : 10 ^ 40 ≤ Fintype.card F)
    (hn : Fintype.card F ^ (r + 2) ≤ N) (hN : N ≤ projectiveThreshold (Fintype.card F) (r + 2))
    (hD : D ≤ Fintype.card F ^ 2)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre D S Q s).card * (Fintype.card F - 1) ≤ 148 * N)
    (hI : I ⊆ S) (hi : I.card * (Fintype.card F - 1) ≤ 148 * N) :
    ∃ T ⊆ S \ I, (∀ f ∈ T, sieveLoad D r f ≤ 10 ^ 9 / (Fintype.card F : ℝ)) ∧
      9999 / 10000 ≤ ((Fintype.card F : ℝ)⁻¹) ^ 2 *
        (∑ f ∈ T, ((Fintype.card F : ℝ)⁻¹) ^ r * (1 - sieveLoad D r f)) := by
  classical
  let B := S.filter fun f => 10 ^ 9 / (Fintype.card F : ℝ) < sieveLoad D r f
  let T := (S \ I) \ B
  have hl : ∀ f ∈ T, sieveLoad D r f ≤ 10 ^ 9 / (Fintype.card F : ℝ) := by
    intro f hf
    obtain ⟨hf, hb⟩ := Finset.mem_sdiff.mp hf
    exact le_of_not_gt fun h' => hb (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1, h'⟩)
  refine ⟨T, Finset.sdiff_subset, hl, frequency_trim_mass hq ?_ hl⟩
  have hB : 1000000 * B.card ≤ N := by
    have hb : (B.card : ℝ) * (10 ^ 9 / (Fintype.card F : ℝ)) ≤
        1000 * (N : ℝ) / Fintype.card F := by
      calc
        _ = ∑ _f ∈ B, 10 ^ 9 / (Fintype.card F : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ B, sieveLoad D r f :=
          Finset.sum_le_sum fun f hf => (Finset.mem_filter.mp hf).2.le
        _ ≤ ∑ f ∈ S, sieveLoad D r f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun f _ _ => sieveLoad_nonneg D r f
        _ ≤ _ := sieve_avg r h.degree h.card hD hr
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at hb
    have hb' : 1000000 * (B.card : ℝ) ≤ N := by linarith only [hb]
    exact_mod_cast hb'
  have hN' := hN.trans (threshold_le_twice (by omega) (r + 2))
  have hsmall (n : ℕ) (hh : n * (Fintype.card F - 1) ≤ 180 * N) :
      1000000 * n ≤ Fintype.card F ^ (r + 2) := by
    have hs := Nat.mul_le_mul_left n (show 360000000 ≤ Fintype.card F - 1 by omega)
    linarith only [hs, hh, hN']
  have hs := hsmall _ h.loss
  have hi' := hsmall I.card (by omega)
  have he := Finset.card_sdiff_add_card_inter (S \ I) B
  change T.card + ((S \ I) ∩ B).card = (S \ I).card at he
  have hc := Finset.card_le_card (show (S \ I) ∩ B ⊆ B from Finset.inter_subset_right)
  rw [Finset.card_sdiff_of_subset hI] at he
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
