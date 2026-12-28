import FunctionFieldLRC.LinearProjection

/-!
# Numerical decay of the marked label costs

Each high factor and each repeated cubic factor pays for a fixed large
constant from the degree restriction. For distinct cubic factors the
two factorials absorb the degree and the remaining constant separately.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {q D T M : ℝ} {e h r t : ℕ}

private theorem mark_decay_price (he : e ≤ 7 * (h + t)) (hr : r ≤ h) (hre : r ≤ e) :
    ((e : ℝ) + 1) ^ 2 * ((10 : ℝ) ^ 80) ^ e * (16 * (e : ℝ)) ^ r ≤
      ((10 : ℝ) ^ 1000) ^ (h - r + t) * Real.exp (10 ^ 1000) * (r.factorial : ℝ) ^ 2 := by
  have h₁ : ((e : ℝ) + 1) ^ 2 ≤ 4 ^ e := by
    have hh : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
      clear he hre
      induction e with
      | zero => norm_num
      | succ n ih =>
        rw [Nat.cast_succ, pow_succ]
        linarith [Nat.cast_nonneg (α := ℝ) n]
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h₂ : (e : ℝ) ^ r ≤ (3 : ℝ) ^ e * r.factorial := by
    refine ((div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (by positivity) r)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hf.le
    have hl := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le e
    rwa [← Real.exp_nat_mul, mul_one] at hl
  have h₃ : (16 * (e : ℝ)) ^ r ≤ 16 ^ e * (3 ^ e * (r.factorial : ℝ)) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hre) h₂ (by positivity) (by positivity)
  have h₄ : (4 * (10 : ℝ) ^ 80 * (16 * 3)) ^ e ≤ ((10 : ℝ) ^ 1000) ^ (h + t) := by
    refine (pow_le_pow_left₀ (by norm_num) (by norm_num :
      4 * (10 : ℝ) ^ 80 * (16 * 3) ≤ 10 ^ 83) e).trans ?_
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₅ : ((10 : ℝ) ^ 1000) ^ r ≤ Real.exp (10 ^ 1000) * r.factorial :=
    (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ (by positivity) r)
  calc
    _ ≤ 4 ^ e * ((10 : ℝ) ^ 80) ^ e * (16 ^ e * (3 ^ e * (r.factorial : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₃ (by positivity) (by positivity)
    _ = (4 * (10 : ℝ) ^ 80 * (16 * 3)) ^ e * r.factorial := by
      simp only [mul_pow, mul_assoc]
    _ ≤ ((10 : ℝ) ^ 1000) ^ (h + t) * r.factorial := mul_le_mul_of_nonneg_right h₄ hf.le
    _ = ((10 : ℝ) ^ 1000) ^ (h - r + t) * ((10 : ℝ) ^ 1000) ^ r * r.factorial := by
      rw [← pow_add, show h - r + t + r = h + t by omega]
    _ ≤ _ := by
      rw [sq, ← mul_assoc, mul_assoc _ (Real.exp _)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (by positivity)) hf.le

private theorem mark_decay_gain {A E : ℝ}
    (ha : 1 ≤ A) (hq : A ≤ q) (hd : 0 ≤ D) (hdq : A * D ≤ q ^ 2)
    (ht : 0 ≤ T) (htd : T ≤ D) (_hm : 0 ≤ M) (he : 0 ≤ E)
    (hsq : 0 < h → T ^ 2 ≤ E * q ^ 3) (hmul : 0 < h → M * T ≤ E * q * D)
    (hr : r ≤ h) (hr0 : r = 0 ↔ h = 0) (hn : 1 ≤ h + t) :
    A ^ (h - r + t) * (q ^ 2 * ((if h = 0 then 1 else M * T ^ (h - 1)) *
      D ^ t * (T ^ r * D ^ t))) ≤ D * q ^ (3 * h + 4 * t) * E ^ r := by
  have ha' := zero_lt_one.trans_le ha
  have hq' := ha'.trans_le hq
  have hd' : D ≤ q ^ 2 := (le_mul_of_one_le_left hd ha).trans hdq
  by_cases hh : h = 0
  · have hr' := hr0.mpr hh
    have hlt : 1 ≤ t := by omega
    have hu : q ^ 2 * D ^ t ≤ D * (q ^ 2) ^ t := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hlt
      rw [pow_add, pow_add, pow_one, pow_one, ← mul_assoc, mul_comm (q ^ 2) D, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hd' j) (by positivity)) hd
    simp only [hh, hr', if_true, Nat.sub_self, zero_add, mul_zero,
      pow_zero, one_mul, mul_one]
    calc
      _ = (A * D) ^ t * (q ^ 2 * D ^ t) := by rw [mul_pow]; ring
      _ ≤ (q ^ 2) ^ t * (D * (q ^ 2) ^ t) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hdq _) hu (by positivity) (by positivity)
      _ = D * q ^ (4 * t) := by rw [pow_mul, show q ^ 4 = q ^ 2 * q ^ 2 by ring, mul_pow]; ring
  · have hh' : 0 < h := Nat.pos_of_ne_zero hh
    have hr' : 0 < r := Nat.pos_of_ne_zero (mt hr0.mp hh)
    have h₁ : M * T * q ^ 2 ≤ E * q ^ 3 * D := by
      refine (mul_le_mul_of_nonneg_right (hmul hh') (sq_nonneg q)).trans_eq ?_
      ring
    have h₂ : A * T ≤ q ^ 3 := by
      rw [show q ^ 3 = q * q ^ 2 by ring]
      exact mul_le_mul hq (htd.trans hd') ht hq'.le
    have h₃ : A * D * D ≤ q ^ 4 := by
      rw [show q ^ 4 = q ^ 2 * q ^ 2 by ring]
      exact mul_le_mul hdq hd' hd (sq_nonneg q)
    calc
      _ = M * T * q ^ 2 * (T ^ 2) ^ (r - 1) * (A * T) ^ (h - r) * (A * D * D) ^ t := by
        rw [if_neg hh, pow_add A, show h - 1 = (r - 1) + (h - r) by omega,
          pow_add T, show T ^ r = T * T ^ (r - 1) by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr']]
        simp only [mul_pow]
        rw [← pow_mul, Nat.mul_comm 2 (r - 1), pow_mul]
        ring
      _ ≤ E * q ^ 3 * D * (E * q ^ 3) ^ (r - 1) * (q ^ 3) ^ (h - r) * (q ^ 4) ^ t :=
        mul_le_mul (mul_le_mul (mul_le_mul h₁
          (pow_le_pow_left₀ (sq_nonneg _) (hsq hh') _) (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity))
          (pow_le_pow_left₀ (by positivity) h₃ _) (by positivity) (by positivity)
      _ = D * q ^ (3 * h + 4 * t) * E ^ r := by
        rw [pow_add q, pow_mul q 3, pow_mul q 4, mul_pow (E) (q ^ 3)]
        rw [show E ^ r = E * E ^ (r - 1) by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr']]
        have heq : (q ^ 3) ^ h = q ^ 3 * (q ^ 3) ^ (r - 1) * (q ^ 3) ^ (h - r) := by
          rw [mul_comm (q ^ 3), ← pow_succ, ← pow_add, show r - 1 + 1 + (h - r) = h by omega]
        rw [heq]
        ring

private theorem mark_decay_finish {s u : ℕ} {A P E X F : ℝ}
    (ha : 0 < A) (hp : 0 ≤ P) (hd : 0 ≤ D) (hq : 0 < q) (hf : 0 < F) (hs : s ≤ e)
    (hprice : P * E ≤ A ^ u * Real.exp A * F ^ 2)
    (hgain : A ^ u * (q ^ 2 * X) ≤ D * q ^ s * E) :
    P * q ^ (e + 1 - s) * X / F ^ 2 / q ^ e ≤ Real.exp A * (1 + D / q) := by
  have hkey : P * q ^ 2 * X ≤ Real.exp A * D * F ^ 2 * q ^ s := by
    apply le_of_mul_le_mul_left _ (pow_pos ha u)
    calc
      _ = P * (A ^ u * (q ^ 2 * X)) := by ring
      _ ≤ P * (D * q ^ s * E) := mul_le_mul_of_nonneg_left hgain hp
      _ = (P * E) * (D * q ^ s) := by ring
      _ ≤ A ^ u * Real.exp A * F ^ 2 * (D * q ^ s) :=
        mul_le_mul_of_nonneg_right hprice (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) (Real.exp_pos A).le)
  rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hq]
  apply le_of_mul_le_mul_left _ (pow_pos hq s)
  have heq : q ^ s * q ^ (e + 1 - s) = q ^ e * q := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : s ≤ e + 1), pow_succ]
  calc
    _ = (q ^ s * q ^ (e + 1 - s)) * (P * X * q) := by ring
    _ = P * q ^ 2 * X * q ^ e := by rw [heq]; ring
    _ ≤ Real.exp A * D * F ^ 2 * q ^ s * q ^ e := mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = _ := by ring

/-- Numerical bound after grouping the labels by total degree, cubic
multiplicity, distinct cubic count and residual high-factor budget. -/
theorem mark_decay (hq : (10 : ℝ) ^ 1000 ≤ q)
    (hd : 0 ≤ D) (hdq : 10 ^ 1000 * D ≤ q ^ 2) (ht : 0 ≤ T) (htd : T ≤ D)
    (hm : 0 ≤ M) (hsq : 0 < h → T ^ 2 ≤ 16 * (e : ℝ) * q ^ 3)
    (hmul : 0 < h → M * T ≤ 16 * (e : ℝ) * q * D)
    (_he : 3 ≤ e) (hl : 3 * h + 4 * t ≤ e) (hu : e ≤ 3 * h + 4 * t + 3)
    (hr : r ≤ h) (hr0 : r = 0 ↔ h = 0) (hn : 1 ≤ h + t) :
    ((e : ℝ) + 1) ^ 2 * ((10 : ℝ) ^ 80) ^ e * q ^ (e + 1 - (3 * h + 4 * t)) *
      (if h = 0 then 1 else M * T ^ (h - 1)) * D ^ t * (T ^ r * D ^ t) /
      (r.factorial : ℝ) ^ 2 / q ^ e ≤ Real.exp (10 ^ 1000) * (1 + D / q) := by
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hprice := mark_decay_price (by omega : e ≤ 7 * (h + t)) hr (by omega)
  have hgain := mark_decay_gain (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 1000)
    hq hd hdq ht htd hm (by positivity : 0 ≤ 16 * (e : ℝ)) hsq hmul hr hr0 hn
  have h := mark_decay_finish (by positivity) (by positivity) hd hq' hf hl hprice hgain
  simpa only [mul_assoc] using h

end FunctionFieldLRC.Quadratic.LinearRange
