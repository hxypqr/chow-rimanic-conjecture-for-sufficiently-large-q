import FunctionFieldLRC.Quadratic.Reduction
import FunctionFieldLRC.Quadratic.ExtensionUnion
import FunctionFieldLRC.Quadratic.ShiftSpan

/-!
# Transfer of excess under preservation of subfamily ranks

The simultaneous hit probability of a subfamily depends only on the
dimension of the span of its shifts. Comparing the two tests on the
product of the coefficient spaces avoids any ordering of their sizes.
Finite inclusion-exclusion then gives the equality of union probabilities.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Module Rank Cleaning Compression BlockIntersection

variable {F : Type*} [Field F] [Fintype F] {D d k : ℕ} {S : Finset F[X]}
    {τ : F[X] → F[X]}

theorem all_hits_rank (k : ℕ) (hS : FamilyInDegree D S) :
    Nat.card {x : CoeffSpace F (D + k) // ∀ f ∈ S, InKernel D k f x} *
      Fintype.card F ^ finrank F (shifts k S) = Fintype.card F ^ (D + k) := by
  let n := D + k
  let U := (shifts k S).map (coeffVectorLinear n)
  have hr (p : F[X]) (hp : p ∈ shifts k S) :
      coefficientPolynomialLinear n (coeffVectorLinear n p) = p := by
    have h : (⟨coefficientPolynomialLinear n (coeffVector n p),
        coefficientPolynomialLinear_mem_degreeLT n _⟩ : degreeLT F n) =
        ⟨p, shifts_bound hS k hp⟩ := by
      apply (degreeLTEquiv F n).injective
      exact coeffVector_coefficientPolynomialLinear n _
    exact congrArg Subtype.val h
  have hm : U.map (coefficientPolynomialLinear n) = shifts k S := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact (hr z hz).symm ▸ hz
    · intro hp
      exact ⟨_, Submodule.mem_map_of_mem hp, hr p hp⟩
  have hdim : finrank F U = finrank F (shifts k S) := by
    rw [(Submodule.equivMapOfInjective _ (coefficientPolynomialLinear_injective n) U).finrank_eq,
      hm]
  rw [← hdim, ← kills_card_mul U]
  apply congrArg (· * Fintype.card F ^ finrank F U)
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro x
  rw [kills, Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    let L := (coefficientPairingDualEquiv n x).comp (coeffVectorLinear n)
    have hl : shifts k S ≤ LinearMap.ker L :=
      shifts_le fun f hf j => LinearMap.mem_ker.mpr (h f hf j)
    rintro _ ⟨p, hp, rfl⟩
    exact LinearMap.mem_ker.mp (hl hp)
  · intro h f hf j
    exact h _ (Submodule.mem_map_of_mem (shift_mem hf j))

private theorem card_fst {α β : Type*} (P : α → Prop) :
    Nat.card {x : α × β // P x.1} = Nat.card {x // P x} * Nat.card β := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun x => (⟨x.val.1, x.property⟩, x.val.2),
      fun x => ⟨(x.1.val, x.2), x.1.property⟩, fun _ => rfl, fun _ => rfl⟩

private theorem card_snd {α β : Type*} (P : β → Prop) :
    Nat.card {x : α × β // P x.2} = Nat.card {x // P x} * Nat.card α := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    ⟨fun x => (⟨x.val.2, x.property⟩, x.val.1),
      fun x => ⟨(x.2, x.1.val), x.1.property⟩, fun _ => rfl, fun _ => rfl⟩

open Classical in
theorem transfer_hitSome (hS : FamilyInDegree D S) (hT : FamilyInDegree d (S.image τ))
    (hrank : ∀ J ⊆ S, finrank F (shifts k J) = finrank F (shifts k (J.image τ))) :
    Nat.card {x // hitSome D k S x} * Fintype.card F ^ (d + k) =
      Nat.card {y // hitSome d k (S.image τ) y} * Fintype.card F ^ (D + k) := by
  classical
  let Ω := CoeffSpace F (D + k) × CoeffSpace F (d + k)
  let E (f : F[X]) (x : Ω) := InKernel D k f x.1
  let H (f : F[X]) (x : Ω) := InKernel d k (τ f) x.2
  have hD : Nat.card (CoeffSpace F (D + k)) = Fintype.card F ^ (D + k) := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hd : Nat.card (CoeffSpace F (d + k)) = Fintype.card F ^ (d + k) := by
    rw [Nat.card_eq_fintype_card]
    simp
  have hc : ∀ J ⊆ S, Nat.card {x : Ω // True ∧ ∀ f ∈ J, E f x} =
      1 * Nat.card {x : Ω // True ∧ ∀ f ∈ J, H f x} := by
    intro J hj
    have hv (y) : (∀ f ∈ J, InKernel d k (τ f) y) ↔
        ∀ g ∈ J.image τ, InKernel d k g y := by simp
    simp only [true_and, one_mul, E, H, hv]
    rw [card_fst (β := CoeffSpace F (d + k)) (fun x => ∀ f ∈ J, InKernel D k f x),
      card_snd (α := CoeffSpace F (D + k)) (fun y => ∀ g ∈ J.image τ, InKernel d k g y),
      hD, hd]
    have h₁ := all_hits_rank k (D := D) (S := J) (fun f hf => hS f (hj hf))
    have h₂ := all_hits_rank k (D := d) (S := J.image τ)
      (fun g hg => hT g (Finset.image_subset_image hj hg))
    rw [hrank J hj] at h₁
    rw [← h₁, ← h₂]
    ac_rfl
  have he := scale_union (X := fun _ : Ω => True) (Y := fun _ => True)
    (E := E) (H := H) (n := 1) hc
  have hv (y) : (∃ f ∈ S, InKernel d k (τ f) y) ↔ hitSome d k (S.image τ) y := by
    simp [hitSome]
  simp only [true_and, one_mul, E, H, hv] at he
  change Nat.card {x : Ω // hitSome D k S x.1} =
    Nat.card {x : Ω // hitSome d k (S.image τ) x.2} at he
  rw [card_fst (β := CoeffSpace F (d + k)) (hitSome D k S),
    card_snd (α := CoeffSpace F (D + k)) (hitSome d k (S.image τ)), hD, hd] at he
  exact he

open Classical in
theorem transfer_excess (hS : FamilyInDegree D S) (hi : Set.InjOn τ (S : Set F[X]))
    (hT : FamilyInDegree d (S.image τ))
    (hrank : ∀ J ⊆ S, finrank F (shifts k J) = finrank F (shifts k (J.image τ))) :
    totalExcess D k S * Fintype.card F ^ (d + k) =
      totalExcess d k (S.image τ) * Fintype.card F ^ (D + k) := by
  classical
  have hu := transfer_hitSome hS hT hrank
  have he : Nat.card {x // hitSome D k S x} * Fintype.card F ^ (d + k) +
      totalExcess D k S * Fintype.card F ^ (d + k) =
      Nat.card {x // hitSome d k (S.image τ) x} * Fintype.card F ^ (D + k) +
      totalExcess d k (S.image τ) * Fintype.card F ^ (D + k) := by
    rw [← add_mul, ← add_mul, hitSome_card_add_excess k hS, hitSome_card_add_excess k hT,
      Finset.card_image_of_injOn hi, pow_add, pow_add]
    ac_rfl
  rw [hu] at he
  exact Nat.add_left_cancel he

open Classical in
/-- A rank-preserving compression keeps both budgets of a near cover. -/
theorem NearCover.transfer_rank {N C : ℕ} (hS : NearCover D k N C S)
    (hi : Set.InjOn τ (S : Set F[X])) (hT : FamilyInDegree d (S.image τ))
    (hrank : ∀ J ⊆ S, finrank F (shifts k J) = finrank F (shifts k (J.image τ))) :
    NearCover d k N C (S.image τ) := by
  have hc : (S.image τ).card = S.card := Finset.card_image_of_injOn hi
  refine ⟨hT, hc.trans_le hS.card, by rw [hc]; exact hS.loss, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ (D + k) by positivity)
  rw [← transfer_excess hS.degree hi hT hrank]
  apply (Nat.mul_le_mul_right _ hS.excess).trans
  rw [pow_add, pow_add]
  exact le_of_eq (by ac_rfl)

end FunctionFieldLRC.Quadratic.LinearRange
