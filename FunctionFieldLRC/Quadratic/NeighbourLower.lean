import FunctionFieldLRC.Quadratic.Moments

/-!
# Lower bound for the mass of neighbours

Expand the square of the total first-hit probability. On neighbour
pairs enlarge the second factor to the raw hit probability. The edge
moment estimate bounds all other pairs simultaneously.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Cleaning Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S J : Finset F[X]}
    {W : Submodule F F[X]} {idx : F[X] → ℕ} {G : F[X] → Finset F[X]}

def neighbourMass (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X])
    (idx : F[X] → ℕ) (G : F[X] → Finset F[X]) (y : CoeffSpace F (D + k)) : ℝ :=
  ∑ g ∈ J, z D k W J idx g y * (∑ u ∈ G g, p D k W u y)

open Classical in
theorem square_le_neighbours [Finite F] (D k : ℕ) (W : Submodule F F[X]) (idx : F[X] → ℕ)
    (hG : ∀ g ∈ J, G g ⊆ J) (y : CoeffSpace F (D + k)) :
    Z D k W J idx y ^ 2 ≤ neighbourMass D k W J idx G y +
      ∑ r ∈ (J ×ˢ J).filter (fun r => r.2 ∉ G r.1),
        z D k W J idx r.1 y * z D k W J idx r.2 y := by
  classical
  let w := fun g => z D k W J idx g y
  rw [sq, Z, Finset.sum_mul, neighbourMass, Finset.sum_filter, Finset.sum_product,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g hg
  have hr : J.filter (fun u => u ∉ G g) = J \ G g := by
    ext u
    simp
  dsimp only
  rw [← Finset.sum_filter, hr, ← Finset.mul_sum, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (z_nonneg _ _ _ _ _ _ _)
  calc
    _ = (∑ u ∈ G g, w u) + ∑ u ∈ J \ G g, w u :=
      (add_comm _ _).trans (Finset.sum_sdiff (hG g hg)) |>.symm
    _ ≤ _ := add_le_add_left (Finset.sum_le_sum fun _ _ => z_le_p _ _ _ _ _ _ _) _

private theorem neighbour_budget {q N t e : ℕ} (hN : N ≤ projectiveThreshold q k)
    (hq : 100000 ≤ q) (hp : q ^ k ≤ N) (ht : t ≤ N) (hbig : N ≤ 2 * t)
    (hedge : 1000 * e ≤ N ^ 2) :
    1 / 2 ≤ beta q k t ∧ delta q k N ≤ 1 / 1000 ∧
      beta q k t / (q : ℝ) ≤ 1 / 1000 ∧
      (e : ℝ) / ((q : ℝ) ^ k) ^ 2 ≤ 4 / 1000 := by
  have hq' : (100000 : ℝ) ≤ q := by exact_mod_cast hq
  have hpow : 0 < (q : ℝ) ^ k := pow_pos (by linarith) _
  have h2 : N ≤ 2 * q ^ k := by
    have hx := size_excess_mul_le (by omega : 1 ≤ q) hN
    have hm := Nat.mul_le_mul_left (N - q ^ k) (by omega : 1 ≤ q - 1)
    omega
  have hb : 1000 * (N - q ^ k) ≤ q ^ k := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by omega : 1000 ≤ q - 1)).trans
      ((size_excess_mul_le (by omega) hN).trans (Nat.sub_le _ _))
  have he : 1000 * e ≤ 4 * (q ^ k) ^ 2 :=
    hedge.trans ((Nat.pow_le_pow_left h2 2).trans_eq (by ring))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [beta, le_div_iff₀ hpow]
    have h : (q : ℝ) ^ k ≤ 2 * t := by exact_mod_cast hp.trans hbig
    linarith
  · rw [delta, div_le_iff₀ hpow]
    have h : (1000 : ℝ) * (↑(N - q ^ k : ℕ) : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast hb
    linarith
  · have hb' : beta q k t ≤ 2 := by
      rw [beta, div_le_iff₀ hpow]
      exact_mod_cast ht.trans h2
    rw [div_le_iff₀ (by linarith : 0 < (q : ℝ))]
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < ((q : ℝ) ^ k) ^ 2)]
    have h : (1000 : ℝ) * e ≤ 4 * ((q : ℝ) ^ k) ^ 2 := by exact_mod_cast he
    linarith

open Classical in
/-- A large outside set with a sparse complement of neighbour pairs
has mean neighbour mass at least one eighth. -/
theorem neighbour_lower [Fintype F] (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hJ : J ⊆ S) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hi : Set.InjOn idx (J : Set F[X]))
    (ho : ∀ g ∈ J, Outside k W g) (hbig : S.card ≤ 2 * J.card)
    (hG : ∀ g ∈ J, G g ⊆ J)
    (hedge : 1000 * ((J ×ˢ J).filter (fun r => r.2 ∉ G r.1)).card ≤ S.card ^ 2) :
    (Fintype.card F : ℝ) ^ (D + k) / 8 ≤ ∑ y, neighbourMass D k W J idx G y := by
  classical
  let E := (J ×ˢ J).filter (fun r => r.2 ∉ G r.1)
  have he : E ⊆ J ×ˢ J := Finset.filter_subset _ _
  have hs := edge_upper hk hc.1 (totalExcess_eq hc).le hJ hi ho he
  have hm := Z_mean_lower W hc hJ hi
  obtain ⟨hb, hd, hbq, heq⟩ := neighbour_budget (e := E.card) hN hq
    (power_le_family_card_of_cover hc) (Finset.card_le_card hJ) hbig hedge
  have hpt (y : CoeffSpace F (D + k)) :
      Z D k W J idx y - 1 / 4 ≤ neighbourMass D k W J idx G y +
        ∑ r ∈ E, z D k W J idx r.1 y * z D k W J idx r.2 y := by
    apply le_trans _ (square_le_neighbours D k W idx hG y)
    nlinarith only [sq_nonneg (Z D k W J idx y - 1 / 2)]
  have hn : ((Fintype.card (CoeffSpace F (D + k))) : ℝ) = (Fintype.card F : ℝ) ^ (D + k) :=
    by simp
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpt y)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn,
    Finset.sum_add_distrib] at hsum
  have hp : 0 < (Fintype.card F : ℝ) ^ (D + k) := by positivity
  have hl : 1 / 2 - 1 / 1000 ≤
      (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) :=
    (sub_le_sub hb hd).trans hm
  have hu : (∑ y, ∑ r ∈ E, z D k W J idx r.1 y * z D k W J idx r.2 y) /
      (Fintype.card F : ℝ) ^ (D + k) ≤ 7 / 1000 := by
    linarith only [hs, heq, hd, hbq]
  rw [le_div_iff₀ hp] at hl
  rw [div_le_iff₀ hp] at hu
  linarith only [hl, hu, hsum, hp]

end
end FunctionFieldLRC.Quadratic.LinearRange
