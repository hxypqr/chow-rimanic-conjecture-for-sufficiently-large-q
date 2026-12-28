import FunctionFieldLRC.Quadratic.Capture
import FunctionFieldLRC.Quadratic.Pair

/-!
# Independence from a point outside the enlarged rational family

A nonzero intersection with the sum of two shift blocks would give a
rational representation after clearing the two denominators. Thus an
outside point is independent of every pair of original hit events.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Rank

variable {F : Type*} [Field F] {D k L M : ℕ} {S : Finset F[X]}
  {v : List F[X]} {f g h : F[X]}

/-- Clear both denominators in a relation with coefficients of degree at
most k. The two inner speeds may coincide. -/
theorem InDirections.of_short_relation
    (hf : InDirections L v f) (hg : InDirections L v g)
    {r s t : F[X]} (hr : r.natDegree ≤ k) (hs : s.natDegree ≤ k)
    (ht : t.natDegree ≤ k) (ht0 : t ≠ 0) (heq : f * r + g * s = h * t)
    (hsize : 2 * L + k ≤ M) : InDirections M v h := by
  obtain ⟨B, A, hB, hBd, hAd, hf⟩ := hf
  obtain ⟨E, C, hE, hEd, hCd, hg⟩ := hg
  refine ⟨t * (B * E), fun i => A i * (r * E) + C i * (s * B),
    mul_ne_zero ht0 (mul_ne_zero hB hE), ?_, ?_, ?_⟩
  · exact natDegree_mul_le.trans ((Nat.add_le_add ht
      (natDegree_mul_le.trans (Nat.add_le_add hBd hEd))).trans (by omega))
  · intro i
    apply (natDegree_add_le _ _).trans
    exact max_le
      (natDegree_mul_le.trans ((Nat.add_le_add (hAd i)
        (natDegree_mul_le.trans (Nat.add_le_add hr hEd))).trans (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add (hCd i)
        (natDegree_mul_le.trans (Nat.add_le_add hs hBd))).trans (by omega)))
  · simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul, hf, hg]
    rw [← heq]
    ring

private theorem direction_degree {p : F[X]} (hp : p ∈ degreeLT F k) :
    p.natDegree ≤ k := by
  by_cases hn : p = 0
  · simp [hn]
  exact ((natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp hp)).le

/-- The polynomial formulation does not need a common ambient degree. -/
theorem outside_polynomialBlock_disjoint
    (hf : InDirections L v f) (hg : InDirections L v g)
    (hh : ¬ InDirections M v h) (hsize : 2 * L + k ≤ M) :
    (polynomialBlock k f ⊔ polynomialBlock k g) ⊓ polynomialBlock k h = ⊥ := by
  apply le_bot_iff.mp
  intro p hp
  obtain ⟨⟨p₁, hp₁, p₂, hp₂, heq⟩, hp⟩ :=
    (show (∃ p₁ ∈ polynomialBlock k f, ∃ p₂ ∈ polynomialBlock k g, p₁ + p₂ = p) ∧
      p ∈ polynomialBlock k h from ⟨Submodule.mem_sup.mp hp.1, hp.2⟩)
  obtain ⟨r, hr, rfl⟩ := mem_polynomialBlock.mp hp₁
  obtain ⟨s, hs, rfl⟩ := mem_polynomialBlock.mp hp₂
  obtain ⟨t, ht, rfl⟩ := mem_polynomialBlock.mp hp
  by_cases ht0 : t = 0
  · simp [ht0]
  exact (hh (InDirections.of_short_relation hf hg (direction_degree hr)
    (direction_degree hs) (direction_degree ht) ht0 heq hsize)).elim

/-- Transport the disjointness to the coefficient space used for counting. -/
theorem shiftBlock_disjoint_of_directions
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hh : h ≠ 0) (hDh : h.natDegree ≤ D)
    (hfv : InDirections L v f) (hgv : InDirections L v g)
    (hhv : ¬ InDirections M v h) (hsize : 2 * L + k ≤ M) :
    (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k h = ⊥ := by
  apply Submodule.map_injective_of_injective (coefficientPolynomialLinear_injective (D + k))
  rw [Submodule.map_inf _ (coefficientPolynomialLinear_injective _), Submodule.map_sup,
    map_shiftBlock hf hDf, map_shiftBlock hg hDg, map_shiftBlock hh hDh, Submodule.map_bot]
  exact outside_polynomialBlock_disjoint hfv hgv hhv hsize

theorem outside_shiftBlock_disjoint
    (hf : f ≠ 0) (hDf : f.natDegree ≤ D) (hg : g ≠ 0) (hDg : g.natDegree ≤ D)
    (hh : h ≠ 0) (hDh : h.natDegree ≤ D)
    (hfv : InDirections (12 * k) v f) (hgv : InDirections (12 * k) v g)
    (hhv : ¬ InDirections (37 * k) v h) :
    (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k h = ⊥ :=
  shiftBlock_disjoint_of_directions hf hDf hg hDg hh hDh hfv hgv hhv (by omega)

/-- Once the first point belongs to the inner family, the generators
already lie in S. No separate hypothesis on v is needed. -/
theorem outside_excluded_disjoint (hS : FamilyInDegree D S)
    (hf : f ∈ excluded (12 * k) S v) (hg : g ∈ excluded (12 * k) S v)
    (hh : h ∈ S) (hout : h ∉ excluded (37 * k) S v) :
    (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k h = ⊥ := by
  obtain ⟨hfS, hv, hf⟩ := excluded_spec.mp hf
  obtain ⟨hgS, _, hg⟩ := excluded_spec.mp hg
  exact outside_shiftBlock_disjoint (hS f hfS).1 (hS f hfS).2
    (hS g hgS).1 (hS g hgS).2 (hS h hh).1 (hS h hh).2 hf hg
    (fun hdir => hout (excluded_spec.mpr ⟨hh, hv, hdir⟩))

variable [Fintype F]

/-- Exact independence of the outside hit and the simultaneous inner hits. -/
theorem outside_tripleHits (hS : FamilyInDegree D S)
    (hf : f ∈ excluded (12 * k) S v) (hg : g ∈ excluded (12 * k) S v)
    (hh : h ∈ S) (hout : h ∉ excluded (37 * k) S v) :
    tripleHits D k f g h * Fintype.card F ^ k = pairHits D k f g :=
  tripleHits_mul_of_disjoint (hS h hh).1 (hS h hh).2
    (outside_excluded_disjoint hS hf hg hh hout)

/-- Exact independence for one inner hit. -/
theorem outside_pairHits (hS : FamilyInDegree D S)
    (hf : f ∈ excluded (12 * k) S v)
    (hh : h ∈ S) (hout : h ∉ excluded (37 * k) S v) :
    pairHits D k f h * Fintype.card F ^ (2 * k) = Fintype.card F ^ (D + k) := by
  have hfS := hS f (excluded_spec.mp hf).1
  apply pairHits_mul_of_disjoint hfS.1 hfS.2 (hS h hh).1 (hS h hh).2
  simpa only [sup_idem] using outside_excluded_disjoint hS hf hf hh hout

end FunctionFieldLRC.Quadratic
