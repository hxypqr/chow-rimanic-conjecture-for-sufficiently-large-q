import FunctionFieldLRC.Quadratic.Budget
import FunctionFieldLRC.Quadratic.Conditional

/-!
# Enlarging a captured family with an arbitrary degree budget

Clearing two denominators from the inner family consumes at most
2L + k degrees. The conditional estimates require a lower bound
on the field size linear in k, independently of L.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {D k L M : ℕ} {S : Finset F[X]} {v : List F[X]}

theorem wide_outside_disjoint {f g h : F[X]} (hS : FamilyInDegree D S)
    (hf : f ∈ excluded L S v) (hg : g ∈ excluded L S v)
    (hh : h ∈ S) (hout : h ∉ excluded M S v) (hbound : 2 * L + k ≤ M) :
    (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k h = ⊥ := by
  obtain ⟨hfS, hv, hf⟩ := excluded_spec.mp hf
  obtain ⟨hgS, _, hg⟩ := excluded_spec.mp hg
  exact shiftBlock_disjoint_of_directions (hS f hfS).1 (hS f hfS).2
    (hS g hgS).1 (hS g hgS).2 (hS h hh).1 (hS h hh).2 hf hg
    (fun hdir => hout (excluded_spec.mpr ⟨hh, hv, hdir⟩)) hbound

variable [Fintype F]

open Classical in
theorem wide_enlarge_of_bound (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 48000 * k + 1 ≤ Fintype.card F)
    (hsize : S.card ≤ 1000 * (excluded L S v).card) (hbound : 2 * L + k ≤ M) :
    (S \ excluded M S v).card * (Fintype.card F - 1) ≤ 6000 * S.card := by
  classical
  have hI : excluded L S v ⊆ S := fun _ he => (excluded_spec.mp he).1
  have hsub : excluded L S v ⊆ excluded M S v := Conditional.excluded_mono (by omega)
  obtain ⟨idx, hi⟩ := Cleaning.exists_numbering (excluded L S v)
  have hd : FamilyInDegree D (excluded L S v) := fun f hf => hS.1 f (hI hf)
  refine Conditional.outside_card hS hI Finset.sdiff_subset ?_ hN hq hsize ?_ hi
    (Transition.pointwise_dedup hk hd idx)
  · exact Finset.disjoint_left.mpr fun _ hf hh => (Finset.mem_sdiff.mp hh).2 (hsub hf)
  · intro h hh
    obtain ⟨hhS, hout⟩ := Finset.mem_sdiff.mp hh
    exact Conditional.pairLaw_of_disjoint (hS.1 h hhS).1 (hS.1 h hhS).2
      (fun _ hf _ hg => wide_outside_disjoint hS.1 hf hg hhS hout hbound)

open Classical in
theorem wide_enlarge (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 48000 * k + 1 ≤ Fintype.card F)
    (hsize : S.card ≤ 1000 * (excluded (12 * k ^ 2) S v).card) :
    (S \ excluded (37 * k ^ 2) S v).card * (Fintype.card F - 1) ≤ 6000 * S.card :=
  wide_enlarge_of_bound hk hS hN hq hsize (by nlinarith)

end FunctionFieldLRC.Quadratic.LinearRange
