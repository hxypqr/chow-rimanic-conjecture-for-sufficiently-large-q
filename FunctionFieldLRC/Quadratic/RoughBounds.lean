import FunctionFieldLRC.LinearProjection

/-!
# Uniform bounds for the normalized counts of rough polynomials

The recurrence has one contribution of size one at the endpoint, followed
by a gap of length J - 1. The total loss from its lower bound is at most
one half, using a geometric majorant uniform in the degree.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {J q r : ℕ}

private theorem rough_error_sum (hJ : 2 ≤ J) (hq : 16 ≤ q) (hr : J ≤ r)
    (θ : ℕ → ℝ) (hθ : ∀ s < r, θ s ≤ 1) :
    (∑ d ∈ Finset.Icc J r, 2 / (q : ℝ) ^ ((d + 1) / 2) * θ (r - d)) ≤ 1 / 2 := by
  let f := fun n : ℕ => -2 * (1 / 2 : ℝ) ^ n
  have hq' : (2 : ℝ) ^ 4 ≤ q := by norm_num; exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := by positivity
  calc
    _ ≤ ∑ d ∈ Finset.Icc J r, (f (d + 1) - f d) := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hdJ, hdr⟩ := Finset.mem_Icc.mp hd
      refine (mul_le_of_le_one_right (by positivity) (hθ (r - d) (by omega))).trans ?_
      have he : (2 : ℝ) ^ (d + 1) ≤ (q : ℝ) ^ ((d + 1) / 2) := by
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hq' ((d + 1) / 2))
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hf : f (d + 1) - f d = (1 / 2 : ℝ) ^ d := by
        unfold f
        rw [pow_succ]
        ring
      rw [hf, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, mul_comm, ← pow_succ]
      exact he
    _ = f (r + 1) - f J := Finset.sum_Icc_sub hr f
    _ ≤ 1 / 2 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hJ
      unfold f
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ (r + 1) by positivity]

private theorem rough_sum_split (hJ : 2 ≤ J) (hr : J ≤ r)
    (θ : ℕ → ℝ) (h0 : θ 0 = 1) (hz : ∀ s, 0 < s → s < J → θ s = 0) :
    (∑ d ∈ Finset.Icc J r, θ (r - d)) =
      1 + ∑ d ∈ Finset.Icc J (r - J), θ (r - d) := by
  have h1 : (∑ d ∈ Finset.Icc J r, if d = r then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩)]
  have he : Finset.Icc J (r - J) = (Finset.Icc J r).filter (fun d => d ≤ r - J) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_filter, ← h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdJ, hdr⟩ := Finset.mem_Icc.mp hd
  by_cases h : d = r
  · subst d
    rw [if_pos rfl, if_neg (by omega), Nat.sub_self, h0, add_zero]
  rw [if_neg h, zero_add]
  by_cases h' : d ≤ r - J
  · rw [if_pos h']
  · rw [if_neg h', hz _ (by omega) (by omega)]

/-- Uniform upper and lower bounds from the two counting recurrences.
Even nonnegativity of the unknown sequence follows from these hypotheses. -/
theorem rough_bounds (θ : ℕ → ℝ) (hJ : 2 ≤ J) (hq : 16 ≤ q)
    (h0 : θ 0 = 1) (hz : ∀ r, 0 < r → r < J → θ r = 0)
    (hu : ∀ r, J ≤ r → (r : ℝ) * θ r ≤ ∑ d ∈ Finset.Icc J r, θ (r - d))
    (hl : ∀ r, J ≤ r → (∑ d ∈ Finset.Icc J r,
      (1 - 2 / (q : ℝ) ^ ((d + 1) / 2)) * θ (r - d)) ≤ (r : ℝ) * θ r)
    (r : ℕ) (hr : J ≤ r) :
    1 / (4 * (J : ℝ)) ≤ θ r ∧ θ r ≤ 1 / (J : ℝ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hJ1 : 1 ≤ (J : ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
    have hJ0 : 0 < (J : ℝ) := by positivity
    have hr0 : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hθ : ∀ s < r, θ s ≤ 1 := by
      intro s hs
      rcases eq_or_ne s 0 with rfl | hs0
      · exact h0.le
      rcases lt_or_ge s J with h | h
      · rw [hz _ (by omega) h]
        norm_num
      · exact (ih s hs h).2.trans ((div_le_iff₀ hJ0).mpr (by simpa using hJ1))
    let U := Finset.Icc J (r - J)
    have hh : ∀ d ∈ U, 1 / (4 * (J : ℝ)) ≤ θ (r - d) ∧ θ (r - d) ≤ 1 / (J : ℝ) := by
      intro d hd
      obtain ⟨hdJ, hdr⟩ := Finset.mem_Icc.mp hd
      exact ih (r - d) (by omega) (by omega)
    have hsplit := rough_sum_split hJ hr θ h0 hz
    constructor
    · have hmin : (r : ℝ) ≤ 2 * (J : ℝ) + U.card := by
        exact_mod_cast (show r ≤ 2 * J + U.card by unfold U; rw [Nat.card_Icc]; omega)
      have hcount : (U.card : ℝ) * (1 / (4 * (J : ℝ))) ≤ ∑ d ∈ U, θ (r - d) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := U) fun d hd => (hh d hd).1)
      have h := hl r hr
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hsplit] at h
      have herror := rough_error_sum hJ hq hr θ hθ
      apply le_of_mul_le_mul_left _ hr0
      calc
        _ ≤ 1 + (U.card : ℝ) * (1 / (4 * (J : ℝ))) - 1 / 2 := by
          field_simp
          linarith only [hmin]
        _ ≤ _ := by linarith only [hcount, herror, h]
    · have hmax : (J : ℝ) + U.card ≤ r := by
        exact_mod_cast (show J + U.card ≤ r by unfold U; rw [Nat.card_Icc]; omega)
      have hcount : (∑ d ∈ U, θ (r - d)) ≤ (U.card : ℝ) * (1 / (J : ℝ)) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum (s := U) fun d hd => (hh d hd).2)
      apply le_of_mul_le_mul_left _ hr0
      refine (hu r hr).trans ?_
      rw [hsplit]
      refine (add_le_add_right hcount 1).trans ?_
      field_simp
      linarith only [hmax]

end FunctionFieldLRC.Quadratic.LinearRange
