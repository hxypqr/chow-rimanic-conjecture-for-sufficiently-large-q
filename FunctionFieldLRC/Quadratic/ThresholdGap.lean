import FunctionFieldLRC.Quadratic.Cleaning

/-!
# A finite form of the inner and outer size dichotomy

For N speeds with t on the outside, the second moment gives a bound on
t times the gap between t and q^k. Replacing q^k by N adds one more
excess term. The resulting product estimate treats the sides symmetrically.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

/-- Equation (3) after multiplying by q^(2k). -/
def Gap (q k N t : ℕ) : Prop :=
  t * q ^ k ≤ t ^ 2 + 3 * (N - q ^ k) * q ^ k + t * q ^ (k - 1)

namespace Gap

variable {q k N t R : ℕ}

/-- The normalized form with β = t / q^k and Δ = N / q^k - 1. -/
theorem real_iff (hk : 1 ≤ k) (hq : 1 ≤ q) (hN₁ : q ^ k ≤ N) :
    Gap q k N t ↔
      let β := (t : ℝ) / (q : ℝ) ^ k
      let Δ := (N : ℝ) / (q : ℝ) ^ k - 1
      β * (1 - β) ≤ 3 * Δ + β / (q : ℝ) := by
  have hq' : 0 < (q : ℝ) := by positivity
  have hp : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ k / q := by
    exact (eq_div_iff hq'.ne').mpr (by rw [← pow_succ, Nat.sub_add_cancel hk])
  unfold Gap
  rw [← Nat.cast_le (α := ℝ)]
  push_cast [Nat.cast_sub hN₁]
  rw [hp]
  field_simp
  constructor <;> intro h <;> linarith

/-- This bound is uniform even when t exceeds q^k. -/
theorem product (h : Gap q k N t) (hk : 1 ≤ k) (hN₁ : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (ht : t ≤ N) (hq : 1 ≤ q) :
    t * (N - t) * (q - 1) ≤ 5 * N * N := by
  have he : (N - q ^ k) * (q - 1) ≤ q ^ k :=
    (Cleaning.size_excess_mul_le hq hN₂).trans (Nat.sub_le _ _)
  have hp : q ^ (k - 1) * (q - 1) ≤ q ^ k :=
    (Nat.mul_le_mul_left _ (Nat.sub_le q 1)).trans_eq (by
      rw [← pow_succ, Nat.sub_add_cancel hk])
  have hu : t * (N - t) ≤ (3 * q ^ k + t) * (N - q ^ k) + t * q ^ (k - 1) := by
    unfold Gap at h
    have h₁ := congrArg (t * ·) (Nat.sub_add_cancel hN₁)
    have h₂ := congrArg (t * ·) (Nat.sub_add_cancel ht)
    nlinarith only [h, h₁, h₂]
  calc
    _ ≤ ((3 * q ^ k + t) * (N - q ^ k) + t * q ^ (k - 1)) * (q - 1) :=
      Nat.mul_le_mul_right _ hu
    _ = (3 * q ^ k + t) * ((N - q ^ k) * (q - 1)) + t * (q ^ (k - 1) * (q - 1)) := by
      rw [add_mul, mul_assoc, mul_assoc t]
    _ ≤ (3 * N + N) * N + N * N :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul_left _ hN₁) ht)
        (he.trans hN₁)) (Nat.mul_le_mul ht (hp.trans hN₁))
    _ = _ := by ring


private theorem from_product {x y : ℕ} (hpos : 0 < N)
    (hp : x * y * (q - 1) ≤ 5 * N * N) (hi : N ≤ R * y) :
    x * (q - 1) ≤ 5 * R * N := by
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ x * (q - 1) * (R * y) := Nat.mul_le_mul_left _ hi
    _ = R * (x * y * (q - 1)) := by ring
    _ ≤ R * (5 * N * N) := Nat.mul_le_mul_left _ hp
    _ = _ := by ring

/-- If the inside has density at least 1/R, the outside is small. -/
theorem small (h : Gap q k N t) (hk : 1 ≤ k) (hN₁ : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (ht : t ≤ N) (hi : N ≤ R * (N - t))
    (hr : 1 ≤ R) (hq : 4 * R + 1 ≤ q) :
    t * (q - 1) ≤ 8 * R * N := by
  have hq' : 1 ≤ q := by omega
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN₁
  exact (from_product hn (h.product hk hN₁ hN₂ ht hq') hi).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem left_half (h : Gap q k N t) (hk : 1 ≤ k) (hN₁ : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (ht : t ≤ N) (hq : 9 ≤ q)
    (hlt : t < N / 2) : t * (q - 1) ≤ 16 * N :=
  h.small hk hN₁ hN₂ ht (R := 2) (by omega) (by decide) hq

/-- For odd N the floor N/2 may be strictly smaller than half the mass.
The factor 3 absorbs this rounding cost. -/
theorem right_half (h : Gap q k N t) (hk : 1 ≤ k) (hN₁ : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (ht : t ≤ N) (hq : 9 ≤ q)
    (hle : N / 2 ≤ t) : (N - t) * (q - 1) ≤ 16 * N := by
  have hqk : q ≤ q ^ k := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < q) hk)
  have hn := hq.trans (hqk.trans hN₁)
  have hp := h.product hk hN₁ hN₂ ht (by omega)
  rw [mul_comm t (N - t)] at hp
  exact (from_product (by omega) hp (R := 3) (by omega)).trans
    (Nat.mul_le_mul_right _ (by decide))

theorem either_half (h : Gap q k N t) (hk : 1 ≤ k) (hN₁ : q ^ k ≤ N)
    (hN₂ : N ≤ projectiveThreshold q k) (ht : t ≤ N) (hq : 9 ≤ q) :
    t * (q - 1) ≤ 16 * N ∨ (N - t) * (q - 1) ≤ 16 * N := by
  rcases lt_or_ge t (N / 2) with hlt | hle
  · exact Or.inl (h.left_half hk hN₁ hN₂ ht hq hlt)
  · exact Or.inr (h.right_half hk hN₁ hN₂ ht hq hle)

end Gap
end FunctionFieldLRC.Quadratic.LinearRange
