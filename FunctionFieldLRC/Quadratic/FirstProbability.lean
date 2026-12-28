import FunctionFieldLRC.Quadratic.Probability
import FunctionFieldLRC.Quadratic.First
import FunctionFieldLRC.Quadratic.Miss

/-!
# Conditional first hits in a subfamily

The first hit in J is unique for an injective ordering on J. Its conditional
probabilities therefore add up to the conditional probability of a hit.
The first and second moments are normalized by the full coefficient space.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Module Cleaning BlockIntersection

noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {W : Submodule F F[X]}
    {S J : Finset F[X]} {idx : F[X] → ℕ} {g : F[X]}

def z (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ) (g : F[X]) :=
  cond (coeffSubspace (D + k) W) (first D k J idx g)

def p (D k : ℕ) (W : Submodule F F[X]) (g : F[X]) :=
  cond (coeffSubspace (D + k) W) (InKernel D k g)

def Z (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ)
    (y : CoeffSpace F (D + k)) : ℝ :=
  ∑ g ∈ J, z D k W J idx g y

def beta (q k t : ℕ) : ℝ := (t : ℝ) / (q : ℝ) ^ k

def delta (q k N : ℕ) : ℝ := ((N - q ^ k : ℕ) : ℝ) / (q : ℝ) ^ k

theorem z_nonneg (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ)
    (g : F[X]) (y : CoeffSpace F (D + k)) : 0 ≤ z D k W J idx g y :=
  cond_nonneg _ _ _

theorem p_nonneg (D k : ℕ) (W : Submodule F F[X]) (g : F[X])
    (y : CoeffSpace F (D + k)) : 0 ≤ p D k W g y :=
  cond_nonneg _ _ _

theorem Z_nonneg (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ)
    (y : CoeffSpace F (D + k)) : 0 ≤ Z D k W J idx y :=
  Finset.sum_nonneg (fun g _ => z_nonneg D k W J idx g y)

theorem z_le_p [Finite F] (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X])
    (idx : F[X] → ℕ) (g : F[X]) (y : CoeffSpace F (D + k)) :
    z D k W J idx g y ≤ p D k W g y :=
  cond_mono _ (fun _ h => first_hit h) _

theorem Z_eq_cond [Finite F] (D k : ℕ) (W : Submodule F F[X])
    (hi : Set.InjOn idx (J : Set F[X])) (y : CoeffSpace F (D + k)) :
    Z D k W J idx y = cond (coeffSubspace (D + k) W) (hitSome D k J) y := by
  have h : hitSome D k J = fun x => ∃ g ∈ J, first D k J idx g x :=
    funext fun _ => propext (hitSome_iff idx)
  rw [h]
  exact sum_cond_disjoint _ J (first D k J idx)
    (fun _ _ _ _ hne _ hg hh => first_disjoint hi hne hg hh) y

theorem Z_le_one [Finite F] (D k : ℕ) (W : Submodule F F[X])
    (hi : Set.InjOn idx (J : Set F[X])) (y : CoeffSpace F (D + k)) :
    Z D k W J idx y ≤ 1 := by
  rw [Z_eq_cond D k W hi]
  exact cond_le_one _ _ _

/-- If the inner family misses the restriction, every extension hits J. -/
theorem Z_eq_one_of_miss [Finite F] {I : Finset F[X]} (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hout : ∀ f ∈ S, f ∉ I → f ∈ J)
    (hi : Set.InjOn idx (J : Set F[X])) {y : CoeffSpace F (D + k)} (hy : ¬hitSome D k I y) :
    Z D k W J idx y = 1 := by
  rw [Z_eq_cond D k W hi]
  apply cond_one_of_forall
  intro x hx
  obtain ⟨f, hf, hk⟩ := hS.2 x
  have hd : FamilyInDegree D I := fun g hg => hS.1 g (hI hg)
  exact ⟨f, hout f hf (fun h => hy (inner_hit_of_agrees hd hinner hx ⟨f, h, hk⟩)), hk⟩

variable [Fintype F]

theorem p_le_inv (hk : 0 < k) (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (ho : ∀ g ∈ J, Outside k W g) (hg : g ∈ J) (y : CoeffSpace F (D + k)) :
    p D k W g y ≤ 1 / (Fintype.card F : ℝ) := by
  obtain ⟨h0, hd⟩ := hS.1 g (hJ hg)
  have he : InKernel D k g = kills (shiftBlock D k g) :=
    funext fun x => propext (inKernel_iff_kills x)
  rw [p, he]
  apply cond_kills_le_inv
  rw [block_rank h0 hd, finrank_shiftBlock h0 hd]
  exact (ho g hg).dim_lt h0 hk

theorem z_le_inv (idx : F[X] → ℕ) (hk : 0 < k) (hS : IsCoveringFamily D k S) (hJ : J ⊆ S)
    (ho : ∀ g ∈ J, Outside k W g) (hg : g ∈ J) (y : CoeffSpace F (D + k)) :
    z D k W J idx g y ≤ 1 / (Fintype.card F : ℝ) :=
  (z_le_p D k W J idx g y).trans (p_le_inv hk hS hJ ho hg y)

theorem p_mean (k : ℕ) (W : Submodule F F[X]) (h0 : g ≠ 0) (hd : g.natDegree ≤ D) :
    (∑ y, p D k W g y) / (Fintype.card F : ℝ) ^ (D + k) =
      1 / (Fintype.card F : ℝ) ^ k := by
  rw [p, cond_mean, Rank.inKernel_card h0 hd, Nat.cast_pow, pow_add]
  field_simp

theorem Z_mean (D k : ℕ) (W : Submodule F F[X]) (hi : Set.InjOn idx (J : Set F[X])) :
    (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) =
      (Nat.card {x // hitSome D k J x} : ℝ) / (Fintype.card F : ℝ) ^ (D + k) := by
  simp only [Z_eq_cond D k W hi, cond_mean]

/-- The excess of the full cover bounds the loss from taking only the first hit in J. -/
theorem Z_mean_lower (W : Submodule F F[X]) (hS : IsCoveringFamily D k S)
    (hJ : J ⊆ S) (hi : Set.InjOn idx (J : Set F[X])) :
    beta (Fintype.card F) k J.card - delta (Fintype.card F) k S.card ≤
      (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) := by
  have h := hitSome_lower hS hJ
  rw [totalExcess_eq hS] at h
  have hq : (Fintype.card F : ℝ) ^ D ≠ 0 := by positivity
  rw [Z_mean D k W hi, beta, delta, ← sub_div, pow_add, mul_comm (_ ^ D),
    ← mul_div_mul_right _ _ hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_mul, sub_le_iff_le_add]
  exact_mod_cast h

theorem Z_mean_upper (k : ℕ) (W : Submodule F F[X]) (hd : FamilyInDegree D J)
    (hi : Set.InjOn idx (J : Set F[X])) :
    (∑ y, Z D k W J idx y) / (Fintype.card F : ℝ) ^ (D + k) ≤
      beta (Fintype.card F) k J.card := by
  have hq : (Fintype.card F : ℝ) ^ D ≠ 0 := by positivity
  rw [Z_mean D k W hi, beta, pow_add, mul_comm (_ ^ D),
    ← mul_div_mul_right _ ((Fintype.card F : ℝ) ^ k) hq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hitSome_upper k hd

theorem Z_second_moment (D k : ℕ) (W : Submodule F F[X])
    (hi : Set.InjOn idx (J : Set F[X])) :
    (∑ y, (Z D k W J idx y) ^ 2) / (Fintype.card F : ℝ) ^ (D + k) =
      (joint (coeffSubspace (D + k) W) (hitSome D k J) (hitSome D k J) : ℝ) /
        ((size (coeffSubspace (D + k) W) : ℝ) * (Fintype.card F : ℝ) ^ (D + k)) := by
  simp only [Z_eq_cond D k W hi, sq, cond_product]

theorem z_edge_moment (D k : ℕ) (W : Submodule F F[X]) (J : Finset F[X]) (idx : F[X] → ℕ)
    (E : Finset (F[X] × F[X])) :
    (∑ y, ∑ r ∈ E, z D k W J idx r.1 y * z D k W J idx r.2 y) /
        (Fintype.card F : ℝ) ^ (D + k) =
      (↑(∑ r ∈ E, joint (coeffSubspace (D + k) W)
        (first D k J idx r.1) (first D k J idx r.2)) : ℝ) /
        ((size (coeffSubspace (D + k) W) : ℝ) * (Fintype.card F : ℝ) ^ (D + k)) := by
  rw [Finset.sum_comm, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => cond_product _ _ _

end

end FunctionFieldLRC.Quadratic.LinearRange
