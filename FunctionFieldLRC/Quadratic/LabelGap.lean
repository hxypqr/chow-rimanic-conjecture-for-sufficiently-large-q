import FunctionFieldLRC.Quadratic.MixedBudget
import FunctionFieldLRC.Quadratic.MixedGate
import FunctionFieldLRC.Quadratic.LabelDivisor
import FunctionFieldLRC.Quadratic.CheapCore
import FunctionFieldLRC.Quadratic.SharpWindow

/-!
# A dichotomy for every prime-power layer

First discard labels of high removal cost once and for all. On the
retained set each pair of far endpoints has a uniform survival bound.
This avoids a relative estimate for an arbitrarily rare high class.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {V : Finset F[X]} {M P : F[X]}
    {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ}
    {a L R : ℕ} {E : F[X] → F[X]} {e : F[X] → ℕ} {A : F[X] → ι → F[X]}

open Classical in
theorem label_gap (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hs : smallSingletons k S)
    (hlarge : 20 * R ≤ Fintype.card F) (hi : Set.InjOn idx (S : Set F[X]))
    (hV : V ⊆ S) (hv : 95 * S.card ≤ 100 * V.card) (hM : M ≠ 0)
    (hgood : ∀ g ∈ V, Cheap k S idx g ∧ M ∣ g)
    (hblock : Function.Injective (blocks b w (L + 1))) (hL : 3 * a + k ≤ L)
    (hr : ∀ g ∈ V, e g ≤ a ∧ Reduced b w 0 g (e g) (E g) (A g))
    (hP : Irreducible P) (hp : 100 * (V.filter (fun g => M * P ∣ g)).card ≤ S.card)
    (j : ℕ) :
    let t := (denomIndices V E (P ^ (j + 1))).card
    R * t < V.card ∨ V.card ≤ 100 * t := by
  classical
  let H := denomIndices V E (P ^ (j + 1))
  let T := V.filter (fun g => M * P ∣ g)
  let Z := V \ (H ∪ T)
  change R * H.card < V.card ∨ V.card ≤ 100 * H.card
  by_cases hh : V.card ≤ 100 * H.card
  · exact .inr hh
  left
  have hHV : H ⊆ V := fun _ h => (mem_denomIndices.mp h).1
  have hZV : Z ⊆ V := Finset.sdiff_subset
  have hlow (u) (hu : u ∈ Z) : ¬ P ^ (j + 1) ∣ E u :=
    fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _
      (mem_denomIndices.mpr ⟨hZV hu, h⟩))
  have hdj : Disjoint H Z :=
    Finset.disjoint_left.mpr fun _ hg hz => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_union_left _ hg)
  have hz : 9 * S.card ≤ 10 * Z.card := by
    have h1 := Finset.card_union_le H T
    have h2 : H ∪ T ⊆ V := Finset.union_subset hHV (Finset.filter_subset _ _)
    have h3 : Z.card + (H ∪ T).card = V.card := Finset.card_sdiff_add_card_eq_card h2
    change 100 * T.card ≤ S.card at hp
    have h4 := Finset.card_le_card hV
    omega
  have hlabel : ∀ g ∈ H, ∀ u ∈ Z, ∀ v ∈ Z, ∀ d : Edge F, d.Valid k u v g → P ∣ d.C := by
    intro g hg u hu v hv d hd
    obtain ⟨hm, hg'⟩ := hr g (hHV hg)
    obtain ⟨hn, hu'⟩ := hr u (hZV hu)
    obtain ⟨ho, hv'⟩ := hr v (hZV hv)
    exact label_divisor hg' hu' hv' hm hn ho hblock hL
      (hd.A_le.trans_lt hd.lt) (hd.B_le.trans_lt hd.lt) (hd.C_le.trans_lt hd.lt)
      (by rw [mul_comm d.C, mul_comm d.A, mul_comm d.B]; exact hd.relation.symm)
      hP (mem_denomIndices.mp hg).2 (hlow _ hu) (hlow _ hv)
  have hg := mixed_gate hc.1 hi (hHV.trans hV) (hZV.trans hV) hdj hP hM
    (fun g h => (hgood g (hHV h)).2)
    (fun u hu => ⟨(hgood u (hZV hu)).2, fun h => (Finset.mem_sdiff.mp hu).2
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hZV hu, h⟩))⟩) hlabel
  have hsmall := mixed_budget hk hc hN hs hi
    (fun g h => ⟨hV (hHV h), (hgood g (hHV h)).1⟩)
    (fun u h => ⟨hV (hZV h), (hgood u (hZV h)).1⟩)
    hdj hz (by have := Finset.card_le_card hV; omega) hg
  have hm : 20 * (R * H.card) ≤ 10 * S.card := by
    rw [← mul_assoc, mul_comm _ H.card]
    exact (Nat.mul_le_mul_left _ hlarge).trans hsmall
  omega


end
end FunctionFieldLRC.Quadratic.LinearRange
