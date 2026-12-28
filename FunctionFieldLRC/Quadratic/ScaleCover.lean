import FunctionFieldLRC.Quadratic.ScaleExcess
import FunctionFieldLRC.Quadratic.ShiftTransfer

/-!
# The original cover and its scaled subfamilies

The dual of multiplication by a polynomial restricts a test on the
longer coefficient window to a test on the original window. Pulling
back a subfamily of the scaled cover preserves its size and the same
multiplier gives block representations in the original family.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial BlockIntersection

variable {F : Type*} [Field F] {D k s : ℕ} {M : F[X]} {S : Finset F[X]}

open Classical in
theorem scale_cover [Finite F] (hc : IsCoveringFamily D k S)
    (hM : M ≠ 0) (hs : M.natDegree ≤ s) :
    IsCoveringFamily (D + s) k (S.image (fun g => M * g)) := by
  constructor
  · intro u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hg₀, hd⟩ := hc.1 g hg
    exact ⟨mul_ne_zero hM hg₀, natDegree_mul_le.trans (by omega)⟩
  · letI := Fintype.ofFinite F
    obtain ⟨L, hl, _⟩ := uniform_restriction
      (m := D + s + k) (n := D + k) (r := s) (by omega) hM hs
    intro x
    obtain ⟨g, hg, hx⟩ := hc.2 (L x)
    refine ⟨M * g, Finset.mem_image_of_mem _ hg, ?_⟩
    intro j
    have he := hl x _ (shift_mem_degreeLT (hc.1 g hg).2 j)
    rw [mul_left_comm M] at he
    exact he.symm.trans (hx j)

variable {ι : Type*} [Fintype ι] {f : ι → F[X]} {w : ι → ℕ}

open Classical in
theorem pullback_space (hM : M ≠ 0) (I : Finset F[X])
    (hI : I ⊆ S.image (fun g => M * g)) (hi : ∀ g ∈ I, g ∈ space f w (s + 1)) :
    ∃ J ⊆ S, J.card = I.card ∧ ∀ g ∈ J, M * g ∈ space f w (s + 1) := by
  classical
  let J := S.filter (fun g => M * g ∈ I)
  have he : J.image (fun g => M * g) = I := by
    ext u
    constructor
    · intro hu
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp hg).2
    · intro hu
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp (hI hu)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg, hu⟩ : g ∈ J)
  refine ⟨J, Finset.filter_subset _ _, ?_, fun g hg => hi _ (Finset.mem_filter.mp hg).2⟩
  rw [← he, Finset.card_image_of_injective _ (mul_right_injective₀ hM)]

open Classical in
theorem pullback_represented (hM : M ≠ 0) (I : Finset F[X])
    (hI : I ⊆ S.image (fun g => M * g)) (hi : ∀ g ∈ I, g ∈ space f w (s + 1)) :
    ∃ J ⊆ S, J.card = I.card ∧ Represented J f (fun i => w i + s) := by
  obtain ⟨J, hJ, hc, hr⟩ := pullback_space hM I hI hi
  refine ⟨J, hJ, hc, M, hM, ?_⟩
  intro g hg
  obtain ⟨A, ha, he⟩ := mem_space.mp (hr g hg)
  refine ⟨A, fun i => ?_, he.symm⟩
  have ht := ha i
  rwa [← Nat.add_assoc, degreeLT_succ_eq_degreeLE, mem_degreeLE,
    ← natDegree_le_iff_degree_le] at ht

end FunctionFieldLRC.Quadratic.LinearRange
