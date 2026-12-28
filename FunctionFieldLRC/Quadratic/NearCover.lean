import FunctionFieldLRC.Quadratic.Moments
import FunctionFieldLRC.Quadratic.NearNormalize
import FunctionFieldLRC.Quadratic.NearMiss

/-!
# Conditional moments after deleting speeds

The excess is measured against a reference cover with N members. Only
this bound and the two sizes are required. In particular changing the
ambient degree by removing a common factor is allowed.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k N : ℕ}
    {S I J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]}

theorem p_le_inv_of_degree (hk : 0 < k) (hS : FamilyInDegree D S) (hJ : J ⊆ S)
    (ho : ∀ g ∈ J, Outside k W g) (hg : g ∈ J) (y : CoeffSpace F (D + k)) :
    p D k W g y ≤ 1 / (Fintype.card F : ℝ) := by
  obtain ⟨h0, hd⟩ := hS g (hJ hg)
  have he : InKernel D k g = kills (shiftBlock D k g) :=
    funext fun x => propext (inKernel_iff_kills x)
  rw [p, he]
  apply cond_kills_le_inv
  rw [block_rank h0 hd, finrank_shiftBlock h0 hd]
  exact (ho g hg).dim_lt h0 hk

theorem Z_mean_near (W : Submodule F F[X]) (hS : FamilyInDegree D S)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (hJ : J ⊆ S) (hi : Set.InjOn idx (J : Set F[X])) :
    beta (Fintype.card F) k J.card - delta (Fintype.card F) k N ≤
      (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) := by
  have h : J.card * Fintype.card F ^ D ≤ Nat.card {x // hitSome D k J x} +
      (N - Fintype.card F ^ k) * Fintype.card F ^ D := by
    rw [← hitSome_card_add_excess k (J := J) (D := D) (fun f hf => hS f (hJ hf))]
    exact Nat.add_le_add_left ((totalExcess_mono D k hJ).trans he) _
  have hq : (Fintype.card F : ℝ) ^ D ≠ 0 := by positivity
  rw [Z_mean D k W hi, beta, delta, ← sub_div, pow_add, mul_comm (_ ^ D),
    ← mul_div_mul_right _ _ hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_mul, sub_le_iff_le_add]
  exact_mod_cast h

theorem near_moments (hk : 0 < k) (hS : FamilyInDegree D S)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) :
    (∀ g ∈ J, ∀ y, 0 ≤ z D k W J idx g y ∧ z D k W J idx g y ≤ p D k W g y ∧
      p D k W g y ≤ 1 / (Fintype.card F : ℝ)) ∧
    (∀ y, Z D k W J idx y ≤ 1) ∧
    beta (Fintype.card F) k J.card - delta (Fintype.card F) k N ≤
      (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) ∧
    ∀ E ⊆ J ×ˢ J,
      (∑ y, ∑ r ∈ E, z D k W J idx r.1 y * z D k W J idx r.2 y) /
          (Fintype.card F : ℝ) ^ (D + k) ≤
        (E.card : ℝ) / ((Fintype.card F : ℝ) ^ k) ^ 2 + 2 * delta (Fintype.card F) k N +
          beta (Fintype.card F) k J.card / (Fintype.card F : ℝ) := by
  exact ⟨fun g hg y => ⟨z_nonneg _ _ _ _ _ _ _, z_le_p _ _ _ _ _ _ _,
      p_le_inv_of_degree hk hS hJ ho hg y⟩, Z_le_one D k W hi, Z_mean_near W hS he hJ hi,
    fun _ hE => edge_upper hk hS he hJ hi ho hE⟩

theorem near_square_upper (hk : 0 < k) (hS : FamilyInDegree D S)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) :
    joint (baseSpace D k W) (hitSome D k J) (hitSome D k J) * Fintype.card F ^ k ≤
      size (baseSpace D k W) * (J.card ^ 2 * Fintype.card F ^ D +
        2 * ((N - Fintype.card F ^ k) * Fintype.card F ^ D) * Fintype.card F ^ k +
        J.card * Fintype.card F ^ D * Fintype.card F ^ (k - 1)) := by
  have h := edge_count hk hS hJ hi ho (Finset.Subset.refl (J ×ˢ J))
  rw [joint_square D k W hi, Finset.card_product, ← sq] at h
  apply h.trans
  gcongr

open Classical in
theorem near_second_moment (hk : 0 < k) (hS : FamilyInDegree D S)
    (hN : Fintype.card F ^ k ≤ N) (hn : S.card ≤ N)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = S \ I)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) :
    let q := Fintype.card F
    let β := beta q k J.card
    let Δ := delta q k N
    let m := (∑ y, (Z D k W J idx y) ^ 2) / (q : ℝ) ^ (D + k)
    β - Δ - beta q k (N - S.card) ≤ m ∧ m ≤ β ^ 2 + 2 * Δ + β / (q : ℝ) := by
  have hsub : J ⊆ S := hJ ▸ Finset.sdiff_subset
  have hcard : S.card - J.card = I.card := by
    rw [hJ, Finset.card_sdiff_of_subset hI, Nat.sub_sub_self (Finset.card_le_card hI)]
  have hm := miss_card_le hS hN hn he
  have hl := joint_near_lower hS hI hinner hJ
  rw [← hcard] at hl
  have hu := near_square_upper hk hS he hsub hi ho
  have hup := normalize_upper Fintype.card_pos hk (size_pos _) hu
  rw [Nat.cast_pow, ← div_pow] at hup
  dsimp only
  rw [Z_second_moment D k W hi]
  exact ⟨normalize_near_lower Fintype.card_pos hk (size_pos _) hN hn
    (Finset.card_le_card hsub) hm hl, hup⟩

open Classical in
theorem near_outer_gap (hk : 0 < k) (hS : FamilyInDegree D S)
    (hN : Fintype.card F ^ k ≤ N) (hn : S.card ≤ N)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = S \ I)
    (ho : ∀ g ∈ J, Outside k W g) :
    NearGap (Fintype.card F) k N S.card J.card := by
  obtain ⟨idx, hi⟩ := exists_numbering J
  have hsub : J ⊆ S := hJ ▸ Finset.sdiff_subset
  have hm := miss_card_le hS hN hn he
  have hl := joint_near_lower hS hI hinner hJ
  have hcard : S.card - J.card = I.card := by
    rw [hJ, Finset.card_sdiff_of_subset hI, Nat.sub_sub_self (Finset.card_le_card hI)]
  rw [← hcard] at hl
  exact near_gap_of_bounds Fintype.card_pos hk (size_pos _) hN hn
    (Finset.card_le_card hsub) hm hl (near_square_upper hk hS he hsub hi ho)

end
end FunctionFieldLRC.Quadratic.LinearRange
