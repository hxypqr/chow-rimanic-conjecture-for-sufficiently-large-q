import FunctionFieldLRC.Quadratic.Thin
import FunctionFieldLRC.Quadratic.BlockIntersection

/-!
# Reduction without increasing prime frequencies

A reduction is chosen among representations whose homogeneous denominator
divides the starting one. This constraint keeps both the affine prime
frequencies and the frequency at infinity under control, even before
a block injectivity horizon has been specified.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {f A : ι → F[X]} {w : ι → ℕ}
  {s b a D R : ℕ} {g B : F[X]} {S : Finset F[X]}

theorem reduce_divisor (h : BlockIntersection.Rep f w s g b B A) :
    ∃ (c : ℕ) (C : F[X]) (V : ι → F[X]), c ≤ b ∧ C ∣ B ∧
      c + B.natDegree ≤ b + C.natDegree ∧ Reduced f w s g c C V := by
  classical
  let P (j : ℕ) := ∃ (C : F[X]) (V : ι → F[X]), j ≤ b ∧ C ∣ B ∧
    j + B.natDegree ≤ b + C.natDegree ∧ BlockIntersection.Rep f w s g j C V
  have hex : ∃ j, P j := ⟨b, B, A, le_rfl, dvd_refl _, le_rfl, h⟩
  let j := Nat.find hex
  have hmin : ∀ i < j, ¬ P i := fun _ hi => Nat.find_min hex hi
  obtain ⟨C, V, hj, hd, he, hr⟩ := (show P j from Nat.find_spec hex)
  refine ⟨j, C, V, hj, hd, he, hr, ?_, ?_⟩
  · intro d hdc hdv
    obtain ⟨T, rfl⟩ := hdc
    obtain ⟨hd0, ht0⟩ := mul_ne_zero_iff.mp hr.ne
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hd0]
    suffices d.natDegree = 0 by simp [this]
    by_contra hn
    have hdeg := hr.den
    rw [natDegree_mul hd0 ht0] at hdeg he
    choose V' hV' using hdv
    apply hmin (j - d.natDegree) (by omega)
    refine ⟨T, V', by omega, (dvd_mul_left T d).trans hd, by omega, ht0, by omega, ?_, ?_⟩
    · intro i
      by_cases hz : V' i = 0
      · simp [hz]
      have hu := hr.num i
      rw [hV' i, natDegree_mul hd0 hz] at hu
      omega
    · apply mul_left_cancel₀ hd0
      rw [mul_left_comm d g, ← hr.eqn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm d, hV' i]
  · by_cases hc : C.natDegree = j
    · exact Or.inl hc
    right
    by_contra! hn
    have hdeg := hr.den
    apply hmin (j - 1) (by omega)
    refine ⟨C, V, by omega, hd, by omega, hr.ne, by omega, ?_, hr.eqn⟩
    intro i
    by_cases hz : V i = 0
    · simp [hz]
    have hu := hr.num i
    have := hn i hz
    omega

theorem primitive_thin (h : ThinDenominators S f w a R) :
    ∃ (M : F[X]) (s : ℕ) (E : F[X] → F[X]) (e : F[X] → ℕ) (A : F[X] → ι → F[X]),
      M ≠ 0 ∧ M.natDegree ≤ s ∧ s ≤ R * a ∧
      (∀ g ∈ S, e g ≤ a ∧ Reduced f w s (M * g) (e g) (E g) (A g)) ∧
      (∀ P : F[X], Irreducible P → R * (denomIndices S E P).card < S.card) ∧
      R * (S.filter (fun g => (E g).natDegree < e g)).card < S.card := by
  classical
  obtain ⟨M, t, B, b, hM, ht, ht', hB, hf, hi⟩ := h
  have hred : ∀ g ∈ S, ∃ (c : ℕ) (C : F[X]) (V : ι → F[X]), c ≤ b g ∧ C ∣ B g ∧
      c + (B g).natDegree ≤ b g + C.natDegree ∧ Reduced f w t (M * g) c C V := by
    intro g hg
    obtain ⟨h0, hd, _, V, hV, he⟩ := hB g hg
    apply reduce_divisor (A := V)
    exact ⟨h0, hd, hV, he.symm.trans (mul_comm _ _)⟩
  choose! e E A he using hred
  refine ⟨M, t, E, e, A, hM, ht, ht', ?_, ?_, ?_⟩
  · exact fun g hg => ⟨(he g hg).1.trans (hB g hg).2.2.1, (he g hg).2.2.2⟩
  · intro P hp
    apply lt_of_le_of_lt _ (hf P hp)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hS, hdiv⟩ := mem_denomIndices.mp hg
    exact mem_denomIndices.mpr ⟨hS, hdiv.trans (he g hS).2.1⟩
  · apply lt_of_le_of_lt _ hi
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hS, hdeg⟩ := Finset.mem_filter.mp hg
    have := (he g hS).2.2.1
    exact Finset.mem_filter.mpr ⟨hS, by omega⟩

open Classical in
/-- Index the reduced data by the multiplied speeds themselves. -/
theorem primitive_thin_image (h : ThinDenominators S f w a R) (hd : FamilyInDegree D S) :
    ∃ (M : F[X]) (s : ℕ) (E : F[X] → F[X]) (e : F[X] → ℕ) (A : F[X] → ι → F[X]),
      let U := S.image (fun g => M * g)
      M ≠ 0 ∧ M.natDegree ≤ s ∧ s ≤ R * a ∧ FamilyInDegree (D + s) U ∧
      (∀ g ∈ U, e g ≤ a ∧ Reduced f w s g (e g) (E g) (A g)) ∧
      (∀ P : F[X], Irreducible P → R * (denomIndices U E P).card < U.card) ∧
      R * (U.filter (fun g => (E g).natDegree < e g)).card < U.card := by
  classical
  obtain ⟨M, s, B, b, V, hm, hs, hs', hred, hf, hi⟩ := primitive_thin h
  let j : F[X] → F[X] := fun g => M * g
  have hj : Function.Injective j := mul_right_injective₀ hm
  let r := Function.invFun j
  have hr (g : F[X]) : r (j g) = g := Function.leftInverse_invFun hj g
  have hcard := Finset.card_image_of_injective S hj
  refine ⟨M, s, B ∘ r, b ∘ r, V ∘ r, hm, hs, hs', ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg0, hdg⟩ := hd g hg
    exact ⟨mul_ne_zero hm hg0, natDegree_mul_le.trans (by omega)⟩
  · intro x hx
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
    simp only [Function.comp_apply, show r (M * g) = g from hr g]
    exact hred g hg
  · intro P hp
    change R * (denomIndices (S.image j) (B ∘ r) P).card < (S.image j).card
    have hsub : denomIndices (S.image j) (B ∘ r) P ⊆ (denomIndices S B P).image j := by
      intro x hx
      obtain ⟨hx, hpx⟩ := mem_denomIndices.mp hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      rw [Function.comp_apply, hr] at hpx
      exact Finset.mem_image_of_mem _ (mem_denomIndices.mpr ⟨hg, hpx⟩)
    rw [hcard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans
      Finset.card_image_le)) (hf P hp)
  · have hsub : ((S.image j).filter (fun g => (B (r g)).natDegree < b (r g))) ⊆
        (S.filter (fun g => (B g).natDegree < b g)).image j := by
      intro x hx
      obtain ⟨hx, hh⟩ := Finset.mem_filter.mp hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      rw [hr] at hh
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg, hh⟩)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans
      Finset.card_image_le)) (hi.trans_eq hcard.symm)

end FunctionFieldLRC.Quadratic.LinearRange

