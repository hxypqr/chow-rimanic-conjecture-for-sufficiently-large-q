import FunctionFieldLRC.Quadratic.Association
import FunctionFieldLRC.Quadratic.Thin
import FunctionFieldLRC.Quadratic.BlockIntersection

/-! # Converting the conditional group estimate to an unconditional excess -/

namespace FunctionFieldLRC.Quadratic.Numerator
open Polynomial Cleaning Association Removal

variable {F : Type*} [Field F] [Fintype F] {D k b : ℕ} {I : Finset F[X]}

theorem denominator_count {M : F[X]} (hM : M ≠ 0) (B : F[X] → F[X])
    (h : ∀ f ∈ I, f.Monic ∧ f * B f = M ∧ (B f).natDegree ≤ b) :
    I.card ≤ 2 * Fintype.card F ^ b := by
  classical
  let C₀ := C M.leadingCoeff⁻¹
  have hc : C₀ ≠ 0 := C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hM))
  apply le_trans _ (threshold_le_twice Fintype.one_lt_card b)
  rw [← card_standardCover]
  refine Finset.card_le_card_of_injOn (fun f => B f * C₀) ?_ ?_
  · intro f hf
    obtain ⟨hm, he, hd⟩ := h f hf
    have hb : B f ≠ 0 := fun hz => hM (by rw [← he, hz, mul_zero])
    have hl := congrArg leadingCoeff he
    rw [leadingCoeff_mul, hm.leadingCoeff, one_mul] at hl
    apply (mem_standardCover F).mpr
    refine ⟨?_, natDegree_mul_le.trans ?_⟩
    · unfold C₀
      rw [← hl]
      exact monic_mul_leadingCoeff_inv hb
    · simpa [C₀] using hd
  · intro f hf g hg he
    have he' : B f = B g := mul_right_cancel₀ hc he
    have h₁ := (h f hf).2.1
    have h₂ := (h g hg).2.1
    have hb : B g ≠ 0 := fun hz => hM (by rw [← h₂, hz, mul_zero])
    rw [he'] at h₁
    exact mul_right_cancel₀ hb (h₁.trans h₂.symm)

private theorem clear_powers {n q a : ℕ} (hq : 2 ≤ q) (hbk : b ≤ k)
    (h : (n : ℝ) ^ 2 * (((q : ℝ)⁻¹) ^ b) ^ 2 ≤
        512 * ((a : ℝ) / (q : ℝ) ^ (D + b))) :
    n ^ 2 * q ^ (k - b) * q ^ D ≤ 512 * a * q ^ k := by
  have hq' : 0 < (q : ℝ) := by positivity
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, pow_add] at h
  have hc : (n : ℝ) ^ 2 * (q : ℝ) ^ D ≤ 512 * a * (q : ℝ) ^ b := by
    field_simp at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have hnat : n ^ 2 * q ^ D ≤ 512 * a * q ^ b := by exact_mod_cast hc
  have hx := Nat.mul_le_mul_right (q ^ (k - b)) hnat
  rwa [mul_right_comm (n^2), mul_assoc (512 * a), ← pow_add, Nat.add_sub_of_le hbk] at hx

theorem grouped_estimate {τ : Type*} [Fintype τ] (d : τ → ℕ) (e : F[X] → τ → ℕ)
    {T : Finset (CoeffSpace F (D + k))} (ht : T.Nonempty)
    (hsize : T.card = Fintype.card F ^ (D + b))
    (hb : 1 ≤ b) (hbk : b ≤ k) (hn : 2 ≤ I.card)
    (hcount : I.card ≤ 2 * Fintype.card F ^ b)
    (he : ∀ g ∈ I, ∑ j, d j * e g j = b)
    (hc : ∀ J ⊆ I,
      (Association.Law.uniformOn T ht).prob (fun x => ∀ g ∈ J, InKernel D k g x) =
        ((Fintype.card F : ℝ)⁻¹) ^ (∑ j, d j * J.sup (fun g => e g j))) :
    I.card ^ 2 * Fintype.card F ^ (k - b) * Fintype.card F ^ D ≤
      512 * (∑ x, ((hits D k I x).card - 1)) * Fintype.card F ^ k := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqr : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
  have hq0 : 0 < (Fintype.card F : ℝ) := by positivity
  have hpr : (Fintype.card F : ℝ)⁻¹ ^ b ≤ 1 / 2 := by
    rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact hqr.trans (le_self_pow₀ (by linarith) (by omega))
  have hpc : (I.card : ℝ) * (Fintype.card F : ℝ)⁻¹ ^ b ≤ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact_mod_cast hcount
  have hh := (Law.uniformOn T ht).excess_of_maxima_const (by positivity)
    (by apply inv_le_one_of_one_le₀; linarith) d e I (fun g x => InKernel D k g x)
    hc he hn hpr hpc
  rw [Law.expect_uniformOn, hsize, Nat.cast_pow] at hh
  have ht' : (∑ x ∈ T, (((hits D k I x).card - 1 : ℕ) : ℝ)) ≤
      ((∑ x, ((hits D k I x).card - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  apply clear_powers hq hbk
  exact hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht' (by positivity))
    (by norm_num))

end FunctionFieldLRC.Quadratic.Numerator
