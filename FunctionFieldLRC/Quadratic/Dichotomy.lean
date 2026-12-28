import FunctionFieldLRC.Quadratic.NearCover
import FunctionFieldLRC.Quadratic.Frequent
import FunctionFieldLRC.Quadratic.DivisorWindow

/-!
# Divisibility dichotomy

The pair (P,r) has affine polynomial P and multiplicity r at infinity.
For a nonempty fibre its total assigned degree is automatically at most D.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Removal BlockIntersection
noncomputable section

variable {F : Type*} [Field F] {D k N : ℕ}
    {S I J : Finset F[X]} {idx : F[X] → ℕ} {W : Submodule F F[X]}

variable {P : F[X]} {r : ℕ}

open Classical in
theorem fibre_split (hk : 0 < k) (hD : FamilyInDegree D S) (hP : P ≠ 0)
    (ha : P.natDegree + r ≤ D) :
    (∀ g ∈ homogeneousFibre D S P r,
      polynomialBlock k g ≤ divisorWindow D k (P.natDegree + r) P) ∧
    (∀ g ∈ S \ homogeneousFibre D S P r,
      Outside k (divisorWindow D k (P.natDegree + r) P) g) := by
  have hd : P.natDegree ≤ P.natDegree + r := by omega
  constructor
  · intro g hg
    obtain ⟨hS, hdiv, hdeg⟩ := mem_homogeneousFibre.mp hg
    obtain ⟨h0, hgD⟩ := hD g hS
    exact (divisor_inner hP hd ha h0 hgD hk).mpr ⟨hdiv, by omega⟩
  · intro g hg
    obtain ⟨hS, hn⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨h0, hgD⟩ := hD g hS
    apply divisor_outer hP hd ha h0 hgD
    intro he
    obtain ⟨hdiv, hdeg⟩ := (divisor_inner hP hd ha h0 hgD hk).mp he
    exact hn (mem_homogeneousFibre.mpr ⟨hS, hdiv, by omega⟩)

theorem fibre_degree (hD : FamilyInDegree D S) (hi : (homogeneousFibre D S P r).Nonempty) :
    P.natDegree + r ≤ D := by
  obtain ⟨g, hg⟩ := hi
  obtain ⟨hS, hp, hr⟩ := mem_homogeneousFibre.mp hg
  have := natDegree_le_of_dvd hp (hD g hS).1
  omega

variable [Fintype F]

theorem divisor_dichotomy (hk : 0 < k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 9 ≤ Fintype.card F)
    (P : F[X]) (hP : P ≠ 0) (r : ℕ) :
    (homogeneousFibre D S P r).card * (Fintype.card F - 1) ≤ 16 * S.card ∨
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤ 16 * S.card := by
  classical
  rcases (homogeneousFibre D S P r).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨hi, ho⟩ := fibre_split hk hc.1 hP (fibre_degree hc.1 h)
  have hsub := homogeneousFibre_subset (D := D) (S := S) (P := P) (r := r)
  have hg := outer_gap hk hc hsub hi rfl ho
  rw [Finset.card_sdiff_of_subset hsub] at hg
  have hd := hg.either_half hk (power_le_family_card_of_cover hc) hN (Nat.sub_le _ _) hq
  rw [Nat.sub_sub_self (Finset.card_le_card hsub)] at hd
  exact hd.symm

/-- There is a single frequent factor that all frequent factors divide. -/
theorem frequent_common_multiple (hk : 0 < k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 65 ≤ Fintype.card F) :
    ∃ (P : F[X]) (r : ℕ), P ≠ 0 ∧
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤ 16 * S.card ∧
      ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ,
        S.card ≤ 2 * (homogeneousFibre D S Q s).card → Q ∣ P ∧ s ≤ r := by
  have hp := lt_of_lt_of_le (pow_pos Fintype.card_pos k) (power_le_family_card_of_cover hc)
  exact exists_frequent_lcm (R := 16) hc.1 hp (by decide) hq
    (divisor_dichotomy hk hc hN (by omega))

private theorem small_side {n m q R : ℕ} (h : n * m * (q - 1) ≤ R * N * N)
    (hp : 0 < N) (hm : N ≤ 2 * m) : n * (q - 1) ≤ 2 * R * N := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ n * (q - 1) * (2 * m) := Nat.mul_le_mul_left _ hm
    _ = 2 * (n * m * (q - 1)) := by ring
    _ ≤ 2 * (R * N * N) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

/-- For a near cover the error constant depends explicitly on the loss C. -/
theorem near_divisor_dichotomy {C : ℕ} (hk : 0 < k) (hD : FamilyInDegree D S)
    (hN : Fintype.card F ^ k ≤ N) (hN₂ : N ≤ projectiveThreshold (Fintype.card F) k)
    (hn : S.card ≤ N) (hC : (N - S.card) * (Fintype.card F - 1) ≤ C * N)
    (he : totalExcess D k S ≤ (N - Fintype.card F ^ k) * Fintype.card F ^ D)
    (P : F[X]) (hP : P ≠ 0) (r : ℕ) :
    (homogeneousFibre D S P r).card * (Fintype.card F - 1) ≤ 2 * (5 + C) * N ∨
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤
        2 * (5 + C) * N := by
  classical
  rcases (homogeneousFibre D S P r).eq_empty_or_nonempty with h | h
  · simp [h]
  have hp := lt_of_lt_of_le (pow_pos Fintype.card_pos k) hN
  obtain ⟨hi, ho⟩ := fibre_split hk hD hP (fibre_degree hD h)
  have hsub := homogeneousFibre_subset (D := D) (S := S) (P := P) (r := r)
  have hg := near_outer_gap hk hD hN hn he hsub hi rfl ho
  rw [Finset.card_sdiff_of_subset hsub] at hg
  let t := S.card - (homogeneousFibre D S P r).card
  have ht : t ≤ N := (Nat.sub_le _ _).trans hn
  have hb := hg.full_product hk hN hN₂ ht Fintype.card_pos hC
  by_cases hlarge : N ≤ 2 * t
  · rw [mul_comm t (N - t)] at hb
    have ha := Finset.card_le_card hsub
    have hu : (homogeneousFibre D S P r).card ≤ N - t := by unfold t; omega
    exact .inl ((Nat.mul_le_mul_right _ hu).trans (small_side hb hp hlarge))
  · exact .inr (small_side hb hp (by omega))

end
end FunctionFieldLRC.Quadratic.LinearRange
