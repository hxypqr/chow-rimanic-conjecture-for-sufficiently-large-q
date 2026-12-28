import FunctionFieldLRC.Quadratic.Simultaneous

/-!
# Uniform mean-square estimate for one fixed selection

The same first-hit rule controls every subfamily. This version has an
absolute mean-square error and does not assert a relative error for
arbitrarily sparse subfamilies.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k N : ℕ}
    {S I J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]}

private theorem budget {q t : ℕ} (hq : 2 ≤ q) (hN : N ≤ projectiveThreshold q k)
    (ht : t ≤ N) :
    delta q k N ≤ 1 / ((q : ℝ) - 1) ∧ beta q k t ≤ 2 := by
  have hq' : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have he : (N - q ^ k) * (q - 1) ≤ q ^ k :=
    (size_excess_mul_le (by omega) hN).trans (Nat.sub_le _ _)
  have hb : (N - q ^ k) ≤ q ^ k := by
    simpa using (Nat.mul_le_mul_left (N - q ^ k) (by omega : 1 ≤ q - 1)).trans he
  constructor
  · rw [delta, div_le_div_iff₀ (by positivity) (by linarith), one_mul,
      show (q : ℝ) - 1 = (↑(q - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
    exact_mod_cast he
  · rw [beta, div_le_iff₀ (by positivity)]
    exact_mod_cast (show t ≤ 2 * q ^ k by omega)

private theorem centered_sum (a : CoeffSpace F (D + k) → ℝ) (b : ℝ) :
    (∑ y, (a y - b) ^ 2) / (Fintype.card F : ℝ) ^ (D + k) =
      (∑ y, (a y) ^ 2) / (Fintype.card F : ℝ) ^ (D + k) -
      2 * b * ((∑ y, a y) / (Fintype.card F : ℝ) ^ (D + k)) + b ^ 2 := by
  have hs (y) : (a y - b) ^ 2 = (a y) ^ 2 - 2 * b * a y + b ^ 2 := by ring
  have hn : ((Fintype.card (CoeffSpace F (D + k))) : ℝ) = (Fintype.card F : ℝ) ^ (D + k) :=
    by simp
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  field_simp

/-- One rule on J controls the mean-square error on every subset A. -/
theorem uniform_mean_square {C : ℕ} (h : NearCover D k N C S) (hk : 0 < k)
    (hN : N ≤ projectiveThreshold (Fintype.card F) k) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g)
    {A : Finset F[X]} (ha : A ⊆ J) :
    let q := (Fintype.card F : ℝ)
    let β := beta (Fintype.card F) k A.card
    (∑ y, (selected D k W J idx A y - β) ^ 2) / q ^ (D + k) ≤ 8 / (q - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqr : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (show 1 < Fintype.card F by omega)
  have ht := (Finset.card_le_card (ha.trans hJ)).trans h.card
  obtain ⟨hd, hb⟩ := budget hq hN ht
  have hl := selected_mean h W hJ hi ha
  have hu := selected_second h hk hJ hi ho ha
  have hp : 0 ≤ beta (Fintype.card F) k A.card := by unfold beta; positivity
  have hd' : 0 ≤ delta (Fintype.card F) k N := by unfold delta; positivity
  have hf : beta (Fintype.card F) k A.card / (Fintype.card F : ℝ) ≤
      2 / ((Fintype.card F : ℝ) - 1) :=
    div_le_div₀ (by norm_num) hb (by linarith) (by linarith)
  dsimp only
  rw [centered_sum]
  rw [show (8 : ℝ) = 6 * 1 + 2 by norm_num, add_div, mul_div_assoc]
  nlinarith only [hu, mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_right hb hd', hd, hf]

end
end FunctionFieldLRC.Quadratic.LinearRange
