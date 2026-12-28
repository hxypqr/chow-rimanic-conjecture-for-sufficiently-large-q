import FunctionFieldLRC.Quadratic.PrimeWeight

/-!
# Summing over homogeneous degrees above one polynomial

For a fixed affine polynomial the admissible degrees are distinct.
After reserving thirty powers per affine degree, the remaining powers
give a geometric series starting at the common lower bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

private theorem degree_geometric {b : ℝ} (hb : 2 ≤ b) (s : Finset ℕ) :
    (∑ n ∈ s, (1 / b) ^ n) ≤ 2 := by
  have hb0 : 0 < b := by linarith
  have hhalf : 1 / b ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hb
  let m := s.sup id + 1
  have hs : s ⊆ Finset.range m := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  calc
    _ ≤ ∑ n ∈ Finset.range m, (1 / b) ^ n :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ ≤ 2 := by
      apply le_of_mul_le_mul_right _ (show 0 < 1 - 1 / b by linarith)
      rw [geom_sum_mul_neg]
      linarith [show 0 ≤ (1 / b) ^ m by positivity]

open Classical in
theorem degree_fibre_bound {F : Type*} [Field F] {b : ℝ} {T : Finset (ℕ × F[X])} {j : ℕ}
    (hb : 2 ≤ b) (ht : ∀ p ∈ T, j ≤ p.1 ∧ p.2.natDegree ≤ p.1) :
    (∑ p ∈ T, 1 / b ^ (31 * p.1)) ≤
      (2 / b ^ j) * ∑ g ∈ T.image Prod.snd, 1 / (b ^ 2) ^ (15 * g.natDegree) := by
  have hb0 : 0 < b := by linarith
  have hm : ∀ p ∈ T, p.2 ∈ T.image Prod.snd := fun _ hp => Finset.mem_image_of_mem _ hp
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun p => 1 / b ^ (31 * p.1)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro g _
  let U := T.filter fun p => p.2 = g
  let gap := fun p : ℕ × F[X] => p.1 - j
  have hinj : Set.InjOn gap (U : Set (ℕ × F[X])) := by
    intro p hp r hr he
    obtain ⟨hpT, hpg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hrT, hrg⟩ := Finset.mem_filter.mp hr
    have hpj := (ht p hpT).1
    have hrj := (ht r hrT).1
    dsimp [gap] at he
    exact Prod.ext (by omega) (hpg.trans hrg.symm)
  let c := 1 / b ^ j * (1 / (b ^ 2) ^ (15 * g.natDegree))
  calc
    _ ≤ ∑ p ∈ U, c * (1 / b) ^ gap p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpT, hpg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpj, hpd⟩ := ht p hpT
      rw [hpg] at hpd
      dsimp [c, gap]
      rw [one_div_pow, div_mul_div_comm, div_mul_div_comm, one_mul, one_mul,
        ← pow_mul, ← pow_add, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by linarith : 1 ≤ b) (by omega))
    _ = c * ∑ n ∈ U.image gap, (1 / b) ^ n := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ c * 2 := mul_le_mul_of_nonneg_left (degree_geometric hb _) (by unfold c; positivity)
    _ = _ := by unfold c; ring

end FunctionFieldLRC.Quadratic.LinearRange
