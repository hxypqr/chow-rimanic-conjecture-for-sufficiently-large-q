import FunctionFieldLRC.Quadratic.First
import FunctionFieldLRC.Quadratic.Twin

/-!
# Misses of the inner family

A miss of the inner family persists under any extension of the same restriction.
Each such miss contributes a full fibre of pairs hitting the outer family.
Counting just the distinct hits costs at most the total excess of the cover.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank Cleaning BlockIntersection

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]}
    {W : Submodule F F[X]}

/-- The restriction to `W` detects every hit whose entire block lies in `W`. -/
theorem inner_hit_of_agrees (hd : FamilyInDegree D I)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W)
    {x y : CoeffSpace F (D + k)} (hxy : agrees (coeffSubspace (D + k) W) x y)
    (hy : hitSome D k I y) : hitSome D k I x := by
  obtain ⟨f, hf, hfy⟩ := hy
  have hle : shiftBlock D k f ≤ coeffSubspace (D + k) W := by
    apply Submodule.map_le_iff_le_comap.mp
    rw [map_shiftBlock (hd f hf).1 (hd f hf).2 k]
    exact hinner f hf
  have hx := compatible_iff.mpr ⟨y, hxy, (inKernel_iff_kills y).mp hfy⟩
  rw [inf_eq_right.mpr hle] at hx
  exact ⟨f, hf, (inKernel_iff_kills x).mpr hx⟩

/-- Every extension of an inner miss hits the outer family. -/
theorem joint_miss_le [Finite F] (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W)
    (hout : ∀ f ∈ S, f ∉ I → f ∈ J) :
    size (coeffSubspace (D + k) W) * Nat.card {x // ¬hitSome D k I x} ≤
      joint (coeffSubspace (D + k) W) (hitSome D k J) (hitSome D k J) := by
  have miss (x : CoeffSpace F (D + k)) (hx : ¬hitSome D k I x) : hitSome D k J x := by
    obtain ⟨f, hf, hk⟩ := hS.2 x
    exact ⟨f, hout f hf (fun hi => hx ⟨f, hi, hk⟩), hk⟩
  have hd : FamilyInDegree D I := fun f hf => hS.1 f (hI hf)
  rw [← joint_univ_right _ (fun x => ¬hitSome D k I x)]
  refine Nat.card_le_card_of_injective
    (fun p => ⟨p.val, p.property.1, miss _ p.property.2.1,
      miss _ (fun hy => p.property.2.1 (inner_hit_of_agrees hd hinner p.property.1 hy))⟩) ?_
  intro _ _ e
  have hv := congrArg Subtype.val e
  exact Subtype.ext hv

variable [Fintype F]

/-- The incidence count splits exactly into distinct hits and repetitions. -/
theorem hitSome_card_add_excess (k : ℕ) (hd : FamilyInDegree D J) :
    Nat.card {x // hitSome D k J x} + totalExcess D k J =
      J.card * Fintype.card F ^ D := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      totalExcess, ← Finset.sum_add_distrib, ← sum_coveringMultiplicity (k := k) hd]
  apply Finset.sum_congr rfl
  intro x _
  have he : hitSome D k J x ↔ 0 < coveringMultiplicity D k J x := by
    rw [← card_hits, Finset.card_pos]
    exact ⟨fun ⟨f, hf, hx⟩ => ⟨f, mem_hits.mpr ⟨hf, hx⟩⟩,
      fun ⟨f, hf⟩ => ⟨f, mem_hits.mp hf⟩⟩
  by_cases hx : hitSome D k J x
  · rw [if_pos hx, Nat.add_sub_of_le (he.mp hx)]
  · rw [if_neg hx, Nat.eq_zero_of_not_pos (mt he.mpr hx)]

theorem hitSome_lower (hS : IsCoveringFamily D k S) (hJ : J ⊆ S) :
    J.card * Fintype.card F ^ D ≤
      Nat.card {x // hitSome D k J x} + totalExcess D k S := by
  rw [← hitSome_card_add_excess k (J := J) (D := D) (fun f hf => hS.1 f (hJ hf))]
  exact Nat.add_le_add_left (totalExcess_mono D k hJ) _

theorem hitSome_upper (k : ℕ) (hd : FamilyInDegree D J) :
    Nat.card {x // hitSome D k J x} ≤ J.card * Fintype.card F ^ D := by
  rw [← hitSome_card_add_excess k hd]
  exact Nat.le_add_right _ _

open scoped Classical in
/-- The lower bound in (3), counted with ordered pairs of extensions. -/
theorem joint_lower (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hinner : ∀ f ∈ I, polynomialBlock k f ≤ W) (hJ : J = S \ I) :
    size (coeffSubspace (D + k) W) * Fintype.card F ^ (D + k) ≤
      size (coeffSubspace (D + k) W) * I.card * Fintype.card F ^ D +
        joint (coeffSubspace (D + k) W) (hitSome D k J) (hitSome D k J) := by
  classical
  have hsplit : Fintype.card F ^ (D + k) =
      Nat.card {x // hitSome D k I x} + Nat.card {x // ¬hitSome D k I x} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, Finset.card_filter_add_card_filter_not, Finset.card_univ]
    simp [CoeffSpace]
  rw [hsplit, Nat.mul_add, Nat.mul_assoc]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (hitSome_upper k (fun f hf => hS.1 f (hI hf)))
  · exact joint_miss_le hS hI hinner (fun f hf hn => hJ ▸ Finset.mem_sdiff.mpr ⟨hf, hn⟩)

end FunctionFieldLRC.Quadratic.LinearRange
