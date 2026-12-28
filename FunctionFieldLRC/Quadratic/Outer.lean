import FunctionFieldLRC.Quadratic.BlockIntersection
import FunctionFieldLRC.Quadratic.Thin

/-!
# Outer mass forced by each unhit restriction

If a subfamily fits a small shift space, projection gives a restriction
missed by that subfamily. On its entire affine fiber the remaining speeds
must supply the missing mass. All weights below have been multiplied by q^k.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Module BlockIntersection
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S I J : Finset F[X]} {W : Submodule F F[X]} {y : CoeffSpace F (D + k)}

def slice (W : Submodule F F[X]) {n : ℕ} (y : CoeffSpace F n) : Finset (CoeffSpace F n) := by
  classical
  exact Finset.univ.filter (agrees (coeffSubspace n W) y)

def part (W : Submodule F F[X]) (y : CoeffSpace F (D + k)) (g : F[X]) :
    Finset (CoeffSpace F (D + k)) := by
  classical
  exact Finset.univ.filter (fun x => agrees (coeffSubspace (D + k) W) y x ∧ InKernel D k g x)

theorem mem_slice {n : ℕ} {x y : CoeffSpace F n} :
    x ∈ slice W y ↔ agrees (coeffSubspace n W) y x := by
  classical
  simp [slice]

theorem mem_part {g : F[X]} {x : CoeffSpace F (D + k)} :
    x ∈ part (D := D) (k := k) W y g ↔
      agrees (coeffSubspace (D + k) W) y x ∧ InKernel D k g x := by
  classical
  simp [part]

def outerWeight (D k : ℕ) (W : Submodule F F[X]) (y : CoeffSpace F (D + k))
    (g : F[X]) : ℕ := by
  classical
  exact if ∀ p ∈ W ⊓ polynomialBlock k g, coeffPairing y (coeffVector (D + k) p) = 0
    then Fintype.card F ^ finrank F ↥(W ⊓ polynomialBlock k g) else 0

theorem part_weight {g : F[X]} (hg : g ≠ 0) (hd : g.natDegree ≤ D) :
    (part (D := D) (k := k) W y g).card * Fintype.card F ^ k =
      (slice W y).card * outerWeight D k W y g := by
  classical
  have he := conditional_polynomial hg hd W y
  have hb : finrank F ↥(W ⊓ polynomialBlock k g) ≤ k :=
    (Submodule.finrank_mono inf_le_right).trans_eq (finrank_polynomialBlock hg k)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype] at he
  have ht := congrArg (fun c => c * Fintype.card F ^ finrank F ↥(W ⊓ polynomialBlock k g)) he
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hb] at ht
  unfold part slice outerWeight
  split at ht
  next h => rw [if_pos h]; exact ht
  next h => rw [if_neg h, mul_zero]; rwa [zero_mul] at ht

theorem outer_weight_lower (hS : IsCoveringFamily D k S)
    (hJ : J ⊆ S) (hW : W ≤ degreeLT F (D + k))
    (hinner : ∀ g ∈ S, g ∉ J → ∀ j : Fin k, X ^ j.val * g ∈ W)
    (hy : ∀ g ∈ S, g ∉ J → ¬InKernel D k g y) :
    Fintype.card F ^ k ≤ ∑ g ∈ J, outerWeight D k W y g := by
  classical
  have hsub : slice W y ⊆ J.biUnion (part (D := D) (k := k) W y) := by
    intro x hx
    obtain ⟨g, hg, he⟩ := hS.2 x
    have hag := mem_slice.mp hx
    refine Finset.mem_biUnion.mpr ⟨g, ?_, mem_part.mpr ⟨hag, he⟩⟩
    by_contra hn
    refine hy g hg hn fun j => ?_
    rw [← (agrees_polynomial_iff hW y x).mp hag _ (hinner g hg hn j)]
    exact he j
  have hpos : 0 < (slice W y).card := by
    refine Finset.card_pos.mpr ⟨y, mem_slice.mpr ?_⟩
    rw [agrees_iff]
    exact fun _ _ => rfl
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (∑ g ∈ J, (part (D := D) (k := k) W y g).card) * Fintype.card F ^ k :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
    _ = _ := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g hg => part_weight (hS.1 g (hJ hg)).1 (hS.1 g (hJ hg)).2

open Classical in
theorem outer_mass_of_short (hS : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hk : 2 ≤ k) (hq : k ≤ Fintype.card F + 1) (hI : I ⊆ S)
    (hshort : finrank F (shifts (k - 1) I) + 2 ≤ Fintype.card F + (k - 1)) :
    ∃ y : CoeffSpace F (D + k), (∀ g ∈ I, ¬ InKernel D k g y) ∧
      Fintype.card F ^ k ≤ ∑ g ∈ S \ I, outerWeight D k (shifts k I) y g := by
  have hd : FamilyInDegree D I := fun g hg => hS.1 g (hI hg)
  have hn : ¬ ∀ y : CoeffSpace F (D + k), ∃ g ∈ I, InKernel D k g y :=
    fun hc => hN.not_ge ((lower_of_shifts hk ⟨hd, hc⟩ hq hshort).trans (Finset.card_le_card hI))
  push Not at hn
  obtain ⟨y, hy⟩ := hn
  refine ⟨y, hy, outer_weight_lower hS Finset.sdiff_subset (shifts_bound hd k) ?_ ?_⟩
  · intro g hg ho j
    exact shift_mem (Classical.byContradiction fun hi => ho (Finset.mem_sdiff.mpr ⟨hg, hi⟩)) j
  · intro g hg ho
    exact hy g (Classical.byContradiction fun hi => ho (Finset.mem_sdiff.mpr ⟨hg, hi⟩))

open Classical in
/-- A large low-dimensional core suffices if every outer speed is free.
This allows unbounded individual degrees and no common representation
for any of the outer speeds. -/
theorem lower_of_free_outside (hS : IsCoveringFamily D k S)
    (hk : 2 ≤ k) (hq : k ≤ Fintype.card F + 1) (hI : I ⊆ S)
    (hshort : finrank F (shifts (k - 1) I) + 2 ≤ Fintype.card F + (k - 1))
    (hcount : (S \ I).card < Fintype.card F ^ k)
    (hfree : ∀ g ∈ S \ I, shifts k I ⊓ polynomialBlock k g = ⊥) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  by_contra! hn
  obtain ⟨y, _, hy⟩ := outer_mass_of_short hS hn hk hq hI hshort
  apply hcount.not_ge
  apply hy.trans
  calc
    _ ≤ ∑ _g ∈ S \ I, 1 := by
      refine Finset.sum_le_sum fun g hg => ?_
      unfold outerWeight
      split
      · rw [hfree g hg, finrank_bot, pow_zero]
      · exact Nat.zero_le _
    _ = _ := by simp

end
end FunctionFieldLRC.Quadratic
