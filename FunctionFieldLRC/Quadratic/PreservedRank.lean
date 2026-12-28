import FunctionFieldLRC.Quadratic.PackedModel

/-!
# The rank of the shifts is determined by short relations

Index both families of shifted generators by the same finite list.
The two linear combinations have equal kernels, even if an image
generator occurs more than once. Rank-nullity gives the desired equality.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module

variable {F : Type*} [Field F] {I : Finset F[X]} {τ : F[X] → F[X]} {n k d : ℕ}

open Classical in
theorem Preserves.rank_eq (h : Preserves n I τ) (hk : k ≤ n) :
    finrank F (shifts k I) = finrank F (shifts k (I.image τ)) := by
  classical
  let m := Fintype.card (I × Fin k)
  let e : Fin m ≃ I × Fin k := (Fintype.equivFin _).symm
  let v : Fin m → F[X] := fun i => (e i).1.val
  let j : Fin m → Fin k := fun i => (e i).2
  let A (σ : F[X] → F[X]) := Fintype.linearCombination F
    (fun i : Fin m => σ (v i) * X ^ (j i).val)
  have hr (σ : F[X] → F[X]) : LinearMap.range (A σ) = shifts k (I.image σ) := by
    unfold A
    rw [Fintype.range_linearCombination]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change σ (v i) * X ^ (j i).val ∈ shifts k (I.image σ)
      rw [mul_comm]
      exact shift_mem (Finset.mem_image_of_mem σ (e i).1.property) (j i)
    · apply shifts_le
      intro f hf t
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨i, hi⟩ := e.surjective (⟨g, hg⟩, t)
      apply Submodule.subset_span
      exact ⟨i, by simp only [v, j, hi, mul_comm]⟩
  have he : LinearMap.ker (A id) = LinearMap.ker (A τ) := by
    ext c
    let z : Fin m → F[X] := fun i => c i • (X ^ (j i).val : F[X])
    have hz (i) : z i ∈ degreeLT F n := by
      apply Submodule.smul_mem
      rw [mem_degreeLT, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr ((j i).isLt.trans_le hk)
    have hrel := h m v z (fun i => (e i).1.property) hz
    simp only [LinearMap.mem_ker, A, Fintype.linearCombination_apply, id_eq]
    simpa only [z, mul_smul_comm] using hrel.symm
  have h₁ := (A id).finrank_range_add_finrank_ker
  have h₂ := (A τ).finrank_range_add_finrank_ker
  rw [hr, Finset.image_id, he] at h₁
  rw [hr] at h₂
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

open Classical in
theorem Preserves.rank (h : Preserves n I τ) (_hi : Set.InjOn τ (I : Set F[X])) (hk : k ≤ n) :
    finrank F (shifts k I) = finrank F (shifts k (I.image τ)) :=
  h.rank_eq hk

open Classical in
theorem Preserves.rank_le (h : Preserves n I τ) (hi : Set.InjOn τ (I : Set F[X]))
    (hk : k ≤ n) (hd : FamilyInDegree d (I.image τ)) :
    finrank F (shifts k I) ≤ d + k := by
  rw [h.rank hi hk]
  exact (Submodule.finrank_mono (shifts_bound hd k)).trans_eq (dim_degreeLT F _)

end FunctionFieldLRC.Quadratic.LinearRange
