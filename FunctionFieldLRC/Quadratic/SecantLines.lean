import FunctionFieldLRC.LinearProjection

/-!
# Secants through an exterior point

Conditioned on hitting z, each line through z has only one hit test.
A transversal of the equivalence classes therefore saves at least
half the number of points on nontrivial secants.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

variable {F : Type*} [Field F] {z f g h : F[X]} {k n : ℕ}

def OnLine (z f g : F[X]) : Prop :=
  ∃ a b : F, b ≠ 0 ∧ g = a • z + b • f

open Classical in
noncomputable def secants (z : F[X]) (S : Finset F[X]) :=
  S.filter fun f => ∃ g ∈ S, f ≠ g ∧ OnLine z f g

namespace OnLine

theorem refl (z f : F[X]) : OnLine z f f :=
  ⟨0, 1, one_ne_zero, by simp⟩

theorem symm (hfg : OnLine z f g) : OnLine z g f := by
  obtain ⟨a,b,hb,rfl⟩ := hfg
  refine ⟨-(b⁻¹ * a), b⁻¹, inv_ne_zero hb, ?_⟩
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, neg_smul,
    neg_add_cancel_left]

theorem trans (hfg : OnLine z f g) (hgh : OnLine z g h) : OnLine z f h := by
  obtain ⟨a,b,hb,rfl⟩ := hfg
  obtain ⟨c,d,hd,rfl⟩ := hgh
  exact ⟨c + d * a, d * b, mul_ne_zero hd hb, by
    rw [smul_add, smul_smul, smul_smul, add_smul, add_assoc]⟩

theorem equivalence (z : F[X]) : Equivalence (OnLine z) :=
  ⟨refl z, fun h => h.symm, fun h h' => h.trans h'⟩

private theorem event_of_line (hfg : OnLine z f g) {y : CoeffSpace F n}
    (hz : event z k y) (hf : event f k y) : event g k y := by
  obtain ⟨a, b, _, rfl⟩ := hfg
  apply (Removal.event_iff ..).mpr
  intro p hp
  have he : coeffPairing y (coeffVector n ((a • z + b • f) * p)) =
      a * coeffPairing y (coeffVector n (z * p)) +
      b * coeffPairing y (coeffVector n (f * p)) := by
    simp only [coeffPairing, coeffVector, add_mul, smul_mul_assoc, coeff_add, coeff_smul,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, (Removal.event_iff ..).mp hz p hp, (Removal.event_iff ..).mp hf p hp,
    mul_zero, mul_zero, add_zero]

theorem event_iff (hfg : OnLine z f g) {y : CoeffSpace F n} (hz : event z k y) :
    event f k y ↔ event g k y :=
  ⟨event_of_line hfg hz, event_of_line hfg.symm hz⟩

end OnLine

theorem secant_transversal (z : F[X]) (S : Finset F[X]) :
    ∃ T ⊆ S, (∀ f ∈ S, ∃ g ∈ T, OnLine z f g) ∧
      ∀ f ∈ T, ∀ g ∈ T, OnLine z f g → f = g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert f S _ ih =>
    obtain ⟨T, hs, hc, hu⟩ := ih
    by_cases h : ∃ g ∈ T, OnLine z f g
    · refine ⟨T, hs.trans (Finset.subset_insert _ _), ?_, hu⟩
      rw [Finset.forall_mem_insert]
      exact ⟨h,hc⟩
    refine ⟨insert f T, Finset.insert_subset_insert f hs, ?_, ?_⟩
    · rw [Finset.forall_mem_insert]
      refine ⟨⟨f, Finset.mem_insert_self _ _, OnLine.refl _ _⟩, ?_⟩
      intro g hg
      obtain ⟨u, hu, hgu⟩ := hc _ hg
      exact ⟨u, Finset.mem_insert_of_mem hu, hgu⟩
    · intro g hg u hu' hgu
      by_cases he : g = f
      · subst g
        by_contra hn
        exact h ⟨u, (Finset.mem_insert.mp hu').resolve_left (Ne.symm hn), hgu⟩
      have hg' := (Finset.mem_insert.mp hg).resolve_left he
      have huT : u ∈ T := (Finset.mem_insert.mp hu').resolve_left fun he' =>
        h ⟨g, hg', he' ▸ hgu.symm⟩
      exact hu _ hg' _ huT hgu

theorem secant_representatives (z : F[X]) (S : Finset F[X]) :
    ∃ T ⊆ S, 2 * T.card + (secants z S).card ≤ 2 * S.card ∧
      ∀ f ∈ S, ∃ g ∈ T, OnLine z f g := by
  classical
  obtain ⟨T, hs, hc, hu⟩ := secant_transversal z S
  refine ⟨T, hs, ?_, hc⟩
  have ha : ∀ f ∈ secants z S ∩ T, ∃ g ∈ S \ T, OnLine z f g := by
    intro f hf
    obtain ⟨hf, ht⟩ := Finset.mem_inter.mp hf
    obtain ⟨_, g, hg, hne, hfg⟩ := Finset.mem_filter.mp hf
    exact ⟨g, Finset.mem_sdiff.mpr ⟨hg, fun h => hne (hu f ht g h hfg)⟩, hfg⟩
  choose! φ hφ using ha
  have hn : (secants z S ∩ T).card ≤ (S \ T).card := by
    refine Finset.card_le_card_of_injOn φ (fun f hf => (hφ f hf).1) ?_
    intro f hf g hg hfg
    have hl := (hφ f hf).2
    rw [show φ f = φ g from hfg] at hl
    exact hu _ (Finset.mem_inter.mp hf).2 _ (Finset.mem_inter.mp hg).2
      (hl.trans (hφ _ hg).2.symm)
  have hm := Finset.card_le_card (Finset.union_subset
    (show secants z S ⊆ S from Finset.filter_subset _ _) hs)
  have he := Finset.card_union_add_card_inter (secants z S) T
  rw [Finset.card_sdiff_of_subset hs] at hn
  have := Finset.card_le_card hs
  omega

end FunctionFieldLRC.Quadratic.LinearRange
