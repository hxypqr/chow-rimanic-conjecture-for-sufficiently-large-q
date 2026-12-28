import FunctionFieldLRC.Quadratic.ThresholdGap

/-!
# Normalization of the two counting estimates

The common denominator is the number of choices of an index and a point
in coefficient space. The upper estimate retains the pair count e, so the
replacement by t² can be postponed to the final comparison.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {q k D s N t e A : ℕ}

/-- Upper estimate with the pair count retained. -/
theorem normalize_upper (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : 0 < s)
    (h : A * q ^ k ≤ s * (e * q ^ D + 2 * ((N - q ^ k) * q ^ D) * q ^ k +
      t * q ^ D * q ^ (k - 1))) :
    (A : ℝ) / ((s : ℝ) * (q : ℝ) ^ (D + k)) ≤
      (e : ℝ) / ((q : ℝ) ^ k) ^ 2 + 2 * (((N - q ^ k : ℕ) : ℝ) / (q : ℝ) ^ k) +
      ((t : ℝ) / (q : ℝ) ^ k) / (q : ℝ) := by
  have hq' : 0 < (q : ℝ) := by positivity
  have hs' : 0 < (s : ℝ) := by positivity
  have hp : (q : ℝ) ^ (k - 1) = (q : ℝ) ^ k / q := by
    exact (eq_div_iff hq'.ne').mpr (by rw [← pow_succ, Nat.sub_add_cancel hk])
  rw [← Nat.cast_le (α := ℝ)] at h
  push_cast at h
  rw [hp] at h
  rw [pow_add]
  field_simp at h ⊢
  linarith only [h]

/-- Lower estimate from covering by the inside and outside families. -/
theorem normalize_lower (hq : 1 ≤ q) (_hk : 1 ≤ k) (hs : 0 < s)
    (hN : q ^ k ≤ N) (ht : t ≤ N)
    (hl : s * q ^ (D + k) ≤ s * (N - t) * q ^ D + A) :
    (t : ℝ) / (q : ℝ) ^ k - (((N - q ^ k : ℕ) : ℝ) / (q : ℝ) ^ k) ≤
      (A : ℝ) / ((s : ℝ) * (q : ℝ) ^ (D + k)) := by
  have hq' : 0 < (q : ℝ) := by positivity
  have hs' : 0 < (s : ℝ) := by positivity
  rw [← Nat.cast_le (α := ℝ)] at hl
  push_cast [Nat.cast_sub hN, Nat.cast_sub ht] at hl ⊢
  rw [pow_add] at hl ⊢
  field_simp
  linarith only [hl]

/-- Comparing the two estimates with the trivial pair bound gives (3). -/
theorem gap_of_bounds (hq : 1 ≤ q) (hk : 1 ≤ k) (hs : 0 < s)
    (hN : q ^ k ≤ N) (ht : t ≤ N)
    (hl : s * q ^ (D + k) ≤ s * (N - t) * q ^ D + A)
    (hu : A * q ^ k ≤ s * (t ^ 2 * q ^ D + 2 * ((N - q ^ k) * q ^ D) * q ^ k +
      t * q ^ D * q ^ (k - 1))) : Gap q k N t := by
  have h := (normalize_lower hq hk hs hN ht hl).trans (normalize_upper hq hk hs hu)
  have hp : (q : ℝ) ^ k ≠ 0 := by positivity
  push_cast [Nat.cast_sub hN] at h
  rw [sub_div, div_self hp, ← div_pow] at h
  apply (Gap.real_iff hk hq hN).mpr
  dsimp only
  linarith only [h]

end FunctionFieldLRC.Quadratic.LinearRange
