import FunctionFieldLRC.Quadratic.Reduction

/-!
# Simultaneous estimates for all subfamilies

Choose the first hit once in J. Test those same weights on any A ⊆ J.
The error in the mean is additive. It need not be small relative to
the mass of a very small A.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k N : ℕ}
    {S I J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]}

variable {A : Finset F[X]} {C : ℕ}

def selected (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ)
    (A : Finset F[X]) (y : CoeffSpace F (D + k)) : ℝ := ∑ g ∈ A, z D k W J idx g y

omit [Fintype F] in
theorem z_restrict [Finite F] (D k : ℕ) (W : Submodule F F[X]) (idx : F[X] → ℕ)
    (ha : A ⊆ J) {g : F[X]} (hg : g ∈ A) (y : CoeffSpace F (D + k)) :
    z D k W J idx g y ≤ z D k W A idx g y := by
  apply cond_mono
  intro x hx
  exact mem_survivors.mpr ⟨mem_hits.mpr ⟨hg, first_hit hx⟩, fun h hh =>
    (mem_survivors.mp hx).2 h (hits_mono ha hh)⟩

omit [Fintype F] in
theorem selected_bounds [Finite F] (D k : ℕ) (W : Submodule F F[X]) (idx : F[X] → ℕ)
    (ha : A ⊆ J) (y : CoeffSpace F (D + k)) :
    0 ≤ selected D k W J idx A y ∧ selected D k W J idx A y ≤ Z D k W A idx y :=
  ⟨Finset.sum_nonneg (fun _ _ => z_nonneg _ _ _ _ _ _ _),
    Finset.sum_le_sum (fun _ hg => z_restrict D k W idx ha hg y)⟩

theorem selected_mean (h : NearCover D k N C S) (W : Submodule F F[X]) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ha : A ⊆ J) :
    beta (Fintype.card F) k A.card - delta (Fintype.card F) k N ≤
      (∑ y, selected D k W J idx A y) / (Fintype.card F : ℝ) ^ (D + k) := by
  classical
  let B := J \ A
  have hb : B ⊆ J := Finset.sdiff_subset
  have hib : Set.InjOn idx (B : Set F[X]) := hi.mono (show (B : Set F[X]) ⊆ J from hb)
  have hd : FamilyInDegree D B := fun g hg => h.degree g (hJ (hb hg))
  have hu := Z_mean_upper k W hd hib
  have hl := Z_mean_near W h.degree h.excess hJ hi
  have hsplit : ∀ y, Z D k W J idx y ≤ Z D k W B idx y + selected D k W J idx A y := by
    intro y
    have he : selected D k W J idx B y + selected D k W J idx A y = Z D k W J idx y :=
      Finset.sum_sdiff ha
    rw [← he]
    exact add_le_add_left (selected_bounds D k W idx hb y).2 _
  have hh := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    (fun y _ => hsplit y)) (show 0 ≤ (Fintype.card F : ℝ) ^ (D + k) by positivity)
  rw [Finset.sum_add_distrib, add_div] at hh
  have hcard : beta (Fintype.card F) k B.card + beta (Fintype.card F) k A.card =
      beta (Fintype.card F) k J.card := by
    rw [beta, beta, beta, ← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card ha]
  linarith

theorem selected_second (h : NearCover D k N C S) (hk : 0 < k) (hJ : J ⊆ S)
    (hi : Set.InjOn idx (J : Set F[X])) (ho : ∀ g ∈ J, Outside k W g) (ha : A ⊆ J) :
    (∑ y, (selected D k W J idx A y) ^ 2) / (Fintype.card F : ℝ) ^ (D + k) ≤
      (beta (Fintype.card F) k A.card) ^ 2 + 2 * delta (Fintype.card F) k N +
        beta (Fintype.card F) k A.card / (Fintype.card F : ℝ) := by
  have hia : Set.InjOn idx (A : Set F[X]) := hi.mono (show (A : Set F[X]) ⊆ J from ha)
  have hu := near_square_upper hk h.degree h.excess (ha.trans hJ) hia
    (fun g hg => ho g (ha hg))
  have hup := normalize_upper Fintype.card_pos hk (size_pos _) hu
  rw [Nat.cast_pow, ← div_pow] at hup
  apply le_trans _ hup
  rw [← Z_second_moment D k W hia]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro y _
  obtain ⟨h₀, h₁⟩ := selected_bounds D k W idx ha y
  exact pow_le_pow_left₀ h₀ h₁ _

/-- A single choice of weights works simultaneously on all A ⊆ J,
with an additive excess term in the first moment. -/
theorem simultaneous_moments (h : NearCover D k N C S) (hk : 0 < k)
    (hJ : J ⊆ S) (ho : ∀ g ∈ J, Outside k W g) :
    ∃ u : F[X] → CoeffSpace F (D + k) → ℝ,
      (∀ g ∈ J, ∀ y, 0 ≤ u g y ∧ u g y ≤ p D k W g y ∧ p D k W g y ≤ 1 / (Fintype.card F : ℝ)) ∧
      (∀ y, ∑ g ∈ J, u g y ≤ 1) ∧
      ∀ A ⊆ J,
        let q := Fintype.card F
        let β := beta q k A.card
        let Δ := delta q k N
        β - Δ ≤ (∑ y, ∑ g ∈ A, u g y) / (q : ℝ) ^ (D + k) ∧
        (∑ y, (∑ g ∈ A, u g y) ^ 2) / (q : ℝ) ^ (D + k) ≤
          β ^ 2 + 2 * Δ + β / (q : ℝ) := by
  obtain ⟨idx, hi⟩ := exists_numbering J
  obtain ⟨hpt, hz, _, _⟩ := near_moments hk h.degree h.excess hJ hi ho
  exact ⟨z D k W J idx, hpt, hz, fun _ ha =>
    ⟨selected_mean h W hJ hi ha, selected_second h hk hJ hi ho ha⟩⟩

end
end FunctionFieldLRC.Quadratic.LinearRange
