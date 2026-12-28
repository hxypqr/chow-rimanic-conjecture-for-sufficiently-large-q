import FunctionFieldLRC.Quadratic.Moments

/-!
# The outside count for a direct polynomial window

The inner family is defined by membership at level s + 1. Its whole
k-shift block fits at level s + k. Conversely, a full block intersection
forces the assigned denominator degree of a reduced relation to vanish.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Module Rank BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {f : ι → F[X]} {w : ι → ℕ}
    {D k s L R : ℕ} {g : F[X]} {S : Finset F[X]}

/-- Multiplication by any polynomial of degree below k extends the window
from s + 1 to s + k. This implication does not require directness. -/
theorem inner_block_le (k : ℕ) (hg : g ∈ space f w (s + 1)) :
    polynomialBlock k g ≤ space f w (s + k) := by
  obtain ⟨A, hA, he⟩ := mem_space.mp hg
  have hr : Rep f w s g 0 1 A := by
    refine ⟨one_ne_zero, natDegree_one.le, ?_, by rwa [mul_one]⟩
    intro i
    have hd := hA i
    rw [← Nat.add_assoc, degreeLT_succ_eq_degreeLE, mem_degreeLE,
      ← natDegree_le_iff_degree_le] at hd
    exact hd
  simpa only [Nat.sub_zero, mul_one] using (hr.subset k).trans inf_le_left

/-- Detect full block containment by a single membership test. -/
theorem mem_space_iff_block_le (hk : 0 < k) (hL : s + 2 * k ≤ L + 2)
    (hi : Function.Injective (blocks f w (L + 1))) :
    g ∈ space f w (s + 1) ↔ polynomialBlock k g ≤ space f w (s + k) := by
  refine ⟨inner_block_le k, fun h => ?_⟩
  by_cases hg : g = 0
  · rw [hg]
    exact Submodule.zero_mem _
  have hd : finrank F ↥(space f w (s + k) ⊓ polynomialBlock k g) = k := by
    rw [inf_eq_right.mpr h, finrank_polynomialBlock hg]
  have hne : space f w (s + k) ⊓ polynomialBlock k g ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hd
    omega
  obtain ⟨b, hb, B, A, hr, _, hd'⟩ := decompose_intersection hg hL hi hne
  apply (hr.inner_iff (ShiftDecomposition.injective_mono (by omega) hi)).mpr
  omega

theorem outside_of_not_mem_space (hg : g ≠ 0) (hk : 0 < k) (hL : s + 2 * k ≤ L + 2)
    (hi : Function.Injective (blocks f w (L + 1))) (hout : g ∉ space f w (s + 1)) :
    Outside k (space f w (s + k)) g :=
  outside_space hg hL hi (fun h => hout ((mem_space_iff_block_le hk hL hi).mpr h))

variable [Fintype F]

open Classical in
/-- The outside count of the polynomial window satisfies the second moment gap. -/
theorem window_gap (hk : 0 < k) (hS : IsCoveringFamily D k S)
    (hL : s + 2 * k ≤ L + 2) (hi : Function.Injective (blocks f w (L + 1))) :
    Gap (Fintype.card F) k S.card
      (S.card - (S.filter fun g => g ∈ space f w (s + 1)).card) := by
  classical
  let I := S.filter fun g => g ∈ space f w (s + 1)
  have hI : I ⊆ S := Finset.filter_subset _ _
  have hinner : ∀ g ∈ I, polynomialBlock k g ≤ space f w (s + k) :=
    fun g hg => inner_block_le k (Finset.mem_filter.mp hg).2
  have ho : ∀ g ∈ S \ I, Outside k (space f w (s + k)) g := by
    intro g hg
    obtain ⟨hgS, hgI⟩ := Finset.mem_sdiff.mp hg
    exact outside_of_not_mem_space (hS.1 g hgS).1 hk hL hi
      (fun h => hgI (Finset.mem_filter.mpr ⟨hgS, h⟩))
  have h := outer_gap hk hS hI hinner rfl ho
  rw [Finset.card_sdiff_of_subset hI] at h
  exact h

open Classical in
/-- A window containing at least a fraction 1/R of a cover misses at most
8 R times the size of that cover divided by q - 1. -/
theorem window_small (hk : 0 < k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hR : 1 ≤ R)
    (hq : 4 * R + 1 ≤ Fintype.card F) (hL : s + 2 * k ≤ L + 2)
    (hi : Function.Injective (blocks f w (L + 1)))
    (hsize : S.card ≤ R * (S.filter fun g => g ∈ space f w (s + 1)).card) :
    (S.card - (S.filter fun g => g ∈ space f w (s + 1)).card) *
      (Fintype.card F - 1) ≤ 8 * R * S.card := by
  apply (window_gap hk hS hL hi).small hk (power_le_family_card_of_cover hS) hN
    (Nat.sub_le _ _) _ hR hq
  rw [Nat.sub_sub_self (Finset.card_filter_le _ _)]
  exact hsize

end FunctionFieldLRC.Quadratic.LinearRange
