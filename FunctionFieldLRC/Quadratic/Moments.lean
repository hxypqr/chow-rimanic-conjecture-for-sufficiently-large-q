import FunctionFieldLRC.Quadratic.FirstHitEdges
import FunctionFieldLRC.Quadratic.FirstProbability
import FunctionFieldLRC.Quadratic.Normalize

/-!
# Conditional moments in the linear range

Expectations are uniform averages over coefficient functionals. Averaging
over all functionals counts each attainable restriction with the same
multiplicity. The first-hit rule uses the specified subfamily J throughout.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S I J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]}
    {E : Finset (F[X] × F[X])}

/-- The last estimate of (2), also valid for a family with bounded excess. -/
theorem edge_upper {N : ℕ} (hk : 0 < k) (hS : FamilyInDegree D S)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (hJ : J ⊆ S) (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g)
    (hE : E ⊆ J ×ˢ J) :
    (∑ y, ∑ r ∈ E, z D k W J idx r.1 y * z D k W J idx r.2 y) /
        (Fintype.card F : ℝ) ^ (D + k) ≤
      (E.card : ℝ) / ((Fintype.card F : ℝ) ^ k) ^ 2 + 2 * delta (Fintype.card F) k N +
        beta (Fintype.card F) k J.card / (Fintype.card F : ℝ) := by
  rw [z_edge_moment]
  unfold delta beta
  apply normalize_upper Fintype.card_pos hk (size_pos _)
  apply (edge_count hk hS hJ hi ho hE).trans
  gcongr

/-- All four assertions in (2), for any ordering without ties on J. -/
theorem conditional_moments (hk : 0 < k) (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) :
    (∀ g ∈ J, ∀ y, 0 ≤ z D k W J idx g y ∧ z D k W J idx g y ≤ p D k W g y ∧
      p D k W g y ≤ 1 / (Fintype.card F : ℝ)) ∧
    (∀ y, Z D k W J idx y ≤ 1) ∧
    beta (Fintype.card F) k J.card - delta (Fintype.card F) k S.card ≤
      (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) ∧
    ∀ E ⊆ J ×ˢ J,
      (∑ y, ∑ r ∈ E, z D k W J idx r.1 y * z D k W J idx r.2 y) /
          (Fintype.card F : ℝ) ^ (D + k) ≤
        (E.card : ℝ) / ((Fintype.card F : ℝ) ^ k) ^ 2 + 2 * delta (Fintype.card F) k S.card +
          beta (Fintype.card F) k J.card / (Fintype.card F : ℝ) := by
  exact ⟨fun g hg y => ⟨z_nonneg _ _ _ _ _ _ _, z_le_p _ _ _ _ _ _ _,
      p_le_inv hk hS hJ ho hg y⟩, Z_le_one D k W hi, Z_mean_lower W hS hJ hi,
    fun _ hE => edge_upper hk hS.1 (totalExcess_eq hS).le hJ hi ho hE⟩

open Classical in
/-- The two estimates on the second moment in (3). -/
theorem second_moment (hk : 0 < k) (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = S \ I)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) :
    let q := Fintype.card F
    let β := beta q k J.card
    let Δ := delta q k S.card
    let m := (∑ y, (Z D k W J idx y) ^ 2) / (q : ℝ) ^ (D + k)
    β - Δ ≤ m ∧ m ≤ β ^ 2 + 2 * Δ + β / (q : ℝ) := by
  have hsub : J ⊆ S := hJ ▸ Finset.sdiff_subset
  have hcard : S.card - J.card = I.card := by
    rw [hJ, Finset.card_sdiff_of_subset hI, Nat.sub_sub_self (Finset.card_le_card hI)]
  have hl := joint_lower hS hI hinner hJ
  rw [← hcard] at hl
  have hu := joint_square_upper hk hS hsub hi ho
  have hup := normalize_upper Fintype.card_pos hk (size_pos _) hu
  rw [Nat.cast_pow, ← div_pow] at hup
  dsimp only
  rw [Z_second_moment D k W hi]
  exact ⟨normalize_lower Fintype.card_pos hk (size_pos _) (power_le_family_card_of_cover hS)
    (Finset.card_le_card hsub) hl, hup⟩

open Classical in
/-- The final inequality of (3) with no ordering as an input. -/
theorem outer_gap (hk : 0 < k) (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = S \ I)
    (ho : ∀ g ∈ J, Outside k W g) :
    Gap (Fintype.card F) k S.card J.card := by
  obtain ⟨idx, hi⟩ := exists_numbering J
  have hsub : J ⊆ S := hJ ▸ Finset.sdiff_subset
  have hl := joint_lower hS hI hinner hJ
  have hcard : S.card - J.card = I.card := by
    rw [hJ, Finset.card_sdiff_of_subset hI, Nat.sub_sub_self (Finset.card_le_card hI)]
  rw [← hcard] at hl
  exact gap_of_bounds Fintype.card_pos hk (size_pos _) (power_le_family_card_of_cover hS)
    (Finset.card_le_card hsub) hl (joint_square_upper hk hS hsub hi ho)

open Classical in
theorem outer_gap_real (hk : 0 < k) (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = S \ I)
    (ho : ∀ g ∈ J, Outside k W g) :
    let q := Fintype.card F
    let β := (J.card : ℝ) / (q : ℝ) ^ k
    let Δ := (S.card : ℝ) / (q : ℝ) ^ k - 1
    β * (1 - β) ≤ 3 * Δ + β / (q : ℝ) :=
  (Gap.real_iff hk Fintype.card_pos (power_le_family_card_of_cover hS)).mp
    (outer_gap hk hS hI hinner hJ ho)

end
end FunctionFieldLRC.Quadratic.LinearRange
