import FunctionFieldLRC.Quadratic.MixedUpper

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {Z : Finset F[X]}

theorem scaled_excess_upper (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) :
    scale F D k * (totalExcess D k S : ℝ) ≤ 2 * (S.card : ℝ)^2 / Fintype.card F := by
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by
    unfold q
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hq0 : 0 < q := by linarith
  have he : (totalExcess D k S : ℝ) * (q - 1) ≤ q ^ (D + k) := by
    simpa only [q, Nat.cast_mul, Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.one_lt_card.le),
        Nat.cast_one, Nat.cast_pow]
      using (Nat.cast_le (α := ℝ)).mpr (totalExcess_mul_le hc hN)
  have h1 : (totalExcess D k S : ℝ) * q ≤ 2 * q ^ (D+k) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (totalExcess D k S)]
  have h2 : q ^ k ≤ (S.card : ℝ) := by
    unfold q
    exact_mod_cast power_le_family_card_of_cover hc
  change q ^ (2*k) / q ^ (D+k) * _ ≤ _ / q
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hq0, mul_assoc, mul_comm 2 k, pow_mul]
  calc
    _ ≤ (S.card : ℝ) ^ 2 * (2 * q ^ (D+k)) := by gcongr
    _ = _ := by ring

private theorem label_gap_arith {q n m z Q : ℝ}
    (hq : 0 < q) (hn : 0 < n) (hQ : 0 < Q) (hm : 0 ≤ m) (hz : 0 ≤ z)
    (hz' : z ≤ n) (hm' : 100 * m ≤ n) (hN : n ≤ 2 * Q)
    (h : 6 * m * n ≤ 16 * m ^ 2 + z ^ 2 * (m / Q + 1 / q) + 17 * (2 * n ^ 2 / q)) :
    m * q ≤ 10 * n := by
  have h1 : z ^ 2 * (m / Q + 1 / q) ≤ 2 * m * n + n ^ 2 / q := by
    have h2 : n ^ 2 * (m / Q) ≤ 2 * m * n := by
      rw [← mul_div_assoc, div_le_iff₀ hQ]
      nlinarith only [mul_le_mul_of_nonneg_left hN (mul_nonneg hm hn.le)]
    calc
      _ ≤ n ^ 2 * (m / Q + 1 / q) := by gcongr
      _ ≤ _ := by rw [mul_add, mul_one_div]; exact add_le_add_left h2 _
  have h2 : 35 * (m * n) ≤ 350 * n ^ 2 / q := by
    simp only [div_eq_mul_inv] at h h1 ⊢
    linarith only [h, h1, mul_le_mul_of_nonneg_right hm' hm, mul_nonneg hm hn.le]
  rw [le_div_iff₀ hq] at h2
  apply le_of_mul_le_mul_right _ hn
  linarith only [h2]

theorem mixed_budget (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hs : smallSingletons k S)
    (hi : Set.InjOn idx (S : Set F[X]))
    (hJ : ∀ g ∈ J, g ∈ S ∧ Cheap k S idx g) (hZ : ∀ g ∈ Z, g ∈ S ∧ Cheap k S idx g)
    (hdj : Disjoint J Z) (hz : 9 * S.card ≤ 10 * Z.card) (hj : 100 * J.card ≤ S.card)
    (hgate : scale F D k * (∑ x, gated J (liveHigh D k S idx) Z (liveLow D k S idx) x) ≤
      (Z.card : ℝ) ^ 2 * ((J.card : ℝ) / (Fintype.card F : ℝ) ^ k + 1 / (Fintype.card F : ℝ))) :
    J.card * Fintype.card F ≤ 10 * S.card := by
  have hjs : J ⊆ S := fun _ hg => (hJ _ hg).1
  have hzs : Z ⊆ S := fun _ hg => (hZ _ hg).1
  have hn : 0 < S.card := (pow_pos Fintype.card_pos k).trans_le (power_le_family_card_of_cover hc)
  have hu := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mixed_excess (D := D) (k := k) (idx := idx) hjs hzs hdj x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at hu
  have hu' := mul_le_mul_of_nonneg_left hu (scale_pos (F := F) (D := D) (k := k)).le
  have hl := mixed_lower hk hN hs hc.1 hJ hZ hdj hz
  have hd := high_diag (k := k) hc.1 hi hjs
  have hex := scaled_excess_upper hc hN
  unfold totalExcess at hex
  have hres := label_gap_arith (q := (Fintype.card F : ℝ)) (Q := (Fintype.card F : ℝ) ^ k)
    (n := (S.card : ℝ)) (m := (J.card : ℝ)) (z := (Z.card : ℝ))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast Finset.card_le_card hzs) (by exact_mod_cast hj)
    (by exact_mod_cast hN.trans (threshold_le_twice Fintype.one_lt_card k))
    (by linarith only [hu', hl, hd, hex, hgate])
  exact_mod_cast hres


end
end FunctionFieldLRC.Quadratic.LinearRange
