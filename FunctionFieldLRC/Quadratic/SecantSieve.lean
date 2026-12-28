import FunctionFieldLRC.LinearProjection

/-!
# Inclusion-exclusion for a distant secant

Only the terms whose total degree exceeds h-k are truncated. Each such
term changes the alternating sum by at most q^(-h), and there are at
most 2^h terms. Comparing with a lower bound for the Euler product
gives a relative error at most 16/q for h > 2k.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {ι : Type*} {J : Finset ι} {d : ι → ℕ} {q h k : ℕ}

private theorem degree_card (hd : ∀ i ∈ J, 1 ≤ d i) (hs : ∑ i ∈ J, d i ≤ h) :
    J.card ≤ h := by
  simpa using (Finset.sum_le_sum hd).trans hs

private theorem degree_product (hd : ∀ i ∈ J, 1 ≤ d i) (hs : ∑ i ∈ J, d i ≤ h)
    (hq : 1000 ≤ q) :
    (1 - (q : ℝ)⁻¹)^h ≤ ∏ i ∈ J, (1 - ((q : ℝ)⁻¹)^(d i)) := by
  have hu : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hp : 0 ≤ (q : ℝ)⁻¹ := by positivity
  have hz : 0 ≤ 1 - (q : ℝ)⁻¹ := sub_nonneg.mpr hu
  apply le_trans (pow_le_pow_of_le_one hz (sub_le_self _ hp) (degree_card hd hs))
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => hz) fun i hi => sub_le_sub_left ?_ _
  simpa using pow_le_pow_of_le_one hp hu (hd i hi)

theorem secant_small_product (hd : ∀ i ∈ J, 1 ≤ d i) (hs : ∑ i ∈ J, d i ≤ h)
    (hq : 1000 ≤ q) (hlin : 1000 * k ≤ q) (hh : h ≤ 2 * k) :
    (1 / 2 : ℝ) ≤ ∏ i ∈ J, (1 - ((q : ℝ)⁻¹)^(d i)) := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hu : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
  have hb : (h : ℝ) / q ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hp (by norm_num), one_mul]
    exact_mod_cast (by omega : h * 2 ≤ q)
  have he : 1 - (h : ℝ) / q ≤ (1 - (q : ℝ)⁻¹)^h := by
    simpa [sub_eq_add_neg, div_eq_mul_inv] using
      one_add_mul_le_pow (a := -(q : ℝ)⁻¹) (by linarith) h
  exact (show 1 / 2 ≤ 1 - (h : ℝ) / q by linarith).trans (he.trans (degree_product hd hs hq))

private theorem error_powers (hk : 1 ≤ k) (hq : 1000 ≤ q) (hh : 2 * k < h) :
    (2 : ℝ)^h * ((q : ℝ)⁻¹)^h ≤ ((q : ℝ)⁻¹)^k * (1/2)^h * (16/q) := by
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast (by omega : 16 ≤ q)
  have hp : (0 : ℝ) < q := by linarith
  let t := h - k - 1
  have he : (4 : ℝ)^h ≤ 16 * (q : ℝ)^t := by
    calc
      _ ≤ 4 ^ (2 + 2 * t) :=
        pow_le_pow_right₀ (by norm_num) (by unfold t; omega)
      _ = 16 * (16 : ℝ)^t := by rw [pow_add, pow_mul]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq' t) (by norm_num)
  have hv : h = k + 1 + t := by unfold t; omega
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow] at he
  rw [inv_pow, show (q : ℝ)^h = (q : ℝ)^k * q * (q : ℝ)^t by
    rw [hv, pow_add, pow_succ], inv_pow, div_pow, one_pow]
  field_simp
  linarith

private theorem error_term {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (u m : ℕ) (hu : u ≤ h) :
    (-1 : ℝ)^m * r^(u + min k (h - u)) ≤ r^k * ((-1 : ℝ)^m * r^u) + r^h := by
  rcases le_total k (h - u) with hk | hk
  · rw [min_eq_left hk, pow_add]
    linarith [pow_nonneg hr h]
  · rw [min_eq_right hk, Nat.add_sub_of_le hu]
    have h0 := pow_le_pow_of_le_one hr hr' (by omega : h ≤ u + k)
    have h1 : (-1 : ℝ)^m ≤ 1 := (le_abs_self _).trans_eq (abs_neg_one_pow _)
    have hx := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h0)
    rw [pow_add] at hx
    linarith [pow_nonneg hr (u + k), pow_add r u k]

theorem secant_sieve (hd : ∀ i ∈ J, 1 ≤ d i) (hs : ∑ i ∈ J, d i ≤ h)
    (hk : 1 ≤ k) (hq : 1000 ≤ q) (hh : 2 * k < h) :
    (∑ U ∈ J.powerset, (-1 : ℝ)^U.card * ((q : ℝ)⁻¹)^
      ((∑ i ∈ U, d i) + min k (h - ∑ i ∈ U, d i))) ≤
      ((q : ℝ)⁻¹)^k * (∏ i ∈ J, (1 - ((q : ℝ)⁻¹)^(d i))) * (1 + 16 / (q : ℝ)) := by
  classical
  have hq' : (1000 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  let r := (q : ℝ)⁻¹
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 1 / 2 := by
    unfold r
    rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num)]
    linarith
  have hz : (1/2 : ℝ)^h ≤ ∏ i ∈ J, (1 - r^(d i)) :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : 1/2 ≤ 1 - r) _).trans
      (degree_product hd hs hq)
  have h1 := error_powers hk hq hh
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (pow_nonneg hr k)) (by positivity : (0 : ℝ) ≤ 16 / q)
  have h3 : (J.powerset.card : ℝ) ≤ 2^h := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (degree_card hd hs)
  have h4 := (mul_le_mul_of_nonneg_right h3 (pow_nonneg hr h)).trans (h1.trans h2)
  rw [mul_add, mul_one]
  refine le_trans ?_ (add_le_add le_rfl h4)
  rw [Finset.prod_sub, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro U hU
  simp only [Finset.prod_const_one, mul_one, Finset.prod_pow_eq_pow_sum]
  exact error_term hr (by linarith) _ _ ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.mem_powerset.mp hU) (by intros; omega)).trans hs)

end FunctionFieldLRC.Quadratic.LinearRange
