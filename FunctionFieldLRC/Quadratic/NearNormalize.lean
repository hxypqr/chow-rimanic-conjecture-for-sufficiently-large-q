import FunctionFieldLRC.Quadratic.Normalize

/-!
# Normalization for a nearly covering subfamily

Removing N - n speeds leaves at most (N - n) q^D uncovered points.
In a pair of extensions each of the two coordinates may miss the subfamily.
The reduction in the inside count offsets one of these two error terms.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {q k N n t D A s m C : ℕ}

/-- The lower estimate with the loss from the omitted speeds. -/
theorem normalize_near_lower (hq : 1 ≤ q) (_hk : 1 ≤ k) (hs : 0 < s)
    (hN : q ^ k ≤ N) (hn : n ≤ N) (ht : t ≤ n)
    (hm : m ≤ (N - n) * q ^ D)
    (hl : s * q ^ (D + k) ≤ s * (n - t) * q ^ D + 2 * s * m + A) :
    (t : ℝ) / (q : ℝ) ^ k - (((N - q ^ k : ℕ) : ℝ) / (q : ℝ) ^ k) -
      (((N - n : ℕ) : ℝ) / (q : ℝ) ^ k) ≤
      (A : ℝ) / ((s : ℝ) * (q : ℝ) ^ (D + k)) := by
  have h : s * q ^ (D + k) ≤
      s * (n - t) * q ^ D + 2 * s * ((N - n) * q ^ D) + A :=
    hl.trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hm)) le_rfl)
  have hq' : 0 < (q : ℝ) := by positivity
  have hs' : 0 < (s : ℝ) := by positivity
  rw [← Nat.cast_le (α := ℝ)] at h
  push_cast [Nat.cast_sub hN, Nat.cast_sub hn, Nat.cast_sub ht] at h ⊢
  rw [pow_add] at h ⊢
  field_simp
  linarith only [h]

/-- The gap inequality after removing N - n speeds and clearing denominators. -/
def NearGap (q k N n t : ℕ) : Prop :=
  t * q ^ k ≤ t ^ 2 + 3 * (N - q ^ k) * q ^ k + (N - n) * q ^ k + t * q ^ (k - 1)

theorem near_gap_of_bounds (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : 0 < s)
    (hN : q ^ k ≤ N) (hn : n ≤ N) (ht : t ≤ n)
    (hm : m ≤ (N - n) * q ^ D)
    (hl : s * q ^ (D + k) ≤ s * (n - t) * q ^ D + 2 * s * m + A)
    (hu : A * q ^ k ≤ s * (t ^ 2 * q ^ D + 2 * ((N - q ^ k) * q ^ D) * q ^ k +
      t * q ^ D * q ^ (k - 1))) : NearGap q k N n t := by
  have h := (normalize_near_lower hq hk hs hN hn ht hm hl).trans
    (normalize_upper hq hk hs hu)
  have hq' : 0 < (q : ℝ) := by positivity
  have hp : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ k / q := by
    exact (eq_div_iff hq'.ne').mpr (by rw [← pow_succ, Nat.sub_add_cancel hk])
  unfold NearGap
  rw [← Nat.cast_le (α := ℝ)]
  push_cast at h ⊢
  rw [hp]
  field_simp at h ⊢
  linarith only [h]

/-- Keep the full complement N - t, including the omitted speeds. -/
theorem NearGap.full_product (h : NearGap q k N n t) (hk : 1 ≤ k) (hN : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (ht : t ≤ N) (hq : 1 ≤ q)
    (hC : (N - n) * (q - 1) ≤ C * N) :
    t * (N - t) * (q - 1) ≤ (5 + C) * N * N := by
  have he : (N - q ^ k) * (q - 1) ≤ q ^ k :=
    (Cleaning.size_excess_mul_le hq hN₂).trans (Nat.sub_le _ _)
  have hp : q ^ (k - 1) * (q - 1) ≤ q ^ k :=
    (Nat.mul_le_mul_left _ (Nat.sub_le q 1)).trans_eq (by
      rw [← pow_succ, Nat.sub_add_cancel hk])
  have hu : t * (N - t) ≤
      (3 * q ^ k + t) * (N - q ^ k) + t * q ^ (k - 1) + q ^ k * (N - n) := by
    unfold NearGap at h
    have h₁ := congrArg (t * ·) (Nat.sub_add_cancel hN)
    have h₂ := congrArg (t * ·) (Nat.sub_add_cancel ht)
    nlinarith only [h, h₁, h₂]
  calc
    _ ≤ ((3 * q ^ k + t) * (N - q ^ k) + t * q ^ (k - 1) + q ^ k * (N - n)) *
        (q - 1) := Nat.mul_le_mul_right _ hu
    _ = (3 * q ^ k + t) * ((N - q ^ k) * (q - 1)) + t * (q ^ (k - 1) * (q - 1)) +
        q ^ k * ((N - n) * (q - 1)) := by simp only [add_mul, mul_assoc]
    _ ≤ (3 * N + N) * N + N * N + N * (C * N) :=
      Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ hN) ht)
          (he.trans hN)) (Nat.mul_le_mul ht (hp.trans hN)))
        (Nat.mul_le_mul hN hC)
    _ = _ := by ring

/-- The product of the two parts of the retained subfamily. -/
theorem NearGap.product (h : NearGap q k N n t) (hk : 1 ≤ k) (hN : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (hn : n ≤ N) (ht : t ≤ n) (hq : 1 ≤ q)
    (hC : (N - n) * (q - 1) ≤ C * N) :
    t * (n - t) * (q - 1) ≤ (5 + C) * N * N :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn t))).trans
    (h.full_product hk hN hN₂ (ht.trans hn) hq hC)

end FunctionFieldLRC.Quadratic.LinearRange
