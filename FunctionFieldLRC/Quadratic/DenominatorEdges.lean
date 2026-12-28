import FunctionFieldLRC.Quadratic.Thin

/-!
# Pairs sharing a denominator factor

Each irreducible divisor of the denominator in one row contributes at most
one frequency allowance. Repeated factors can be charged repeatedly since
their multiplicity is included in the row's degree budget.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {U J : Finset F[X]} {E : F[X] → F[X]} {a R : ℕ}

open Classical in
theorem denominator_row (hJ : J ⊆ U)
    (hf : ∀ P : F[X], Irreducible P → R * (denomIndices U E P).card < U.card)
    (B : F[X]) (hB : B ≠ 0) :
    R * (J.filter fun v => ¬ IsCoprime B (E v)).card ≤ B.natDegree * U.card := by
  classical
  induction B using (measure (fun p : F[X] => p.natDegree)).wf.induction with
  | h B ih =>
    by_cases hu : IsUnit B
    · have hc (v : F[X]) : IsCoprime B (E v) := by
        obtain ⟨b, hb⟩ := isUnit_iff_exists_inv'.mp hu
        exact ⟨b, 0, by simpa using hb⟩
      simp [hc]
    obtain ⟨P, _, hp, Q, hq⟩ := exists_monic_irreducible_factor B hu
    have hQ : Q ≠ 0 := (mul_ne_zero_iff.mp (show P * Q ≠ 0 by rwa [← hq])).2
    have hd : B.natDegree = P.natDegree + Q.natDegree := by
      rw [hq, natDegree_mul hp.ne_zero hQ]
    have hq' : Q.natDegree < B.natDegree := by
      have := hp.natDegree_pos
      omega
    have hi := ih Q hq' hQ
    have hsub : (J.filter fun v => ¬ IsCoprime B (E v)) ⊆
        denomIndices U E P ∪ (J.filter fun v => ¬ IsCoprime Q (E v)) := by
      intro v hv
      obtain ⟨hvJ, hn⟩ := Finset.mem_filter.mp hv
      by_cases h : P ∣ E v
      · exact Finset.mem_union_left _ (mem_denomIndices.mpr ⟨hJ hvJ, h⟩)
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvJ, fun hc => hn ?_⟩)
      rw [hq]
      exact (hp.coprime_iff_not_dvd.mpr h).mul_left hc
    apply (Nat.mul_le_mul_left R ((Finset.card_le_card hsub).trans
        (Finset.card_union_le _ _))).trans
    rw [mul_add, hd, add_mul]
    exact Nat.add_le_add ((hf P hp).le.trans
      (Nat.le_mul_of_pos_left _ hp.natDegree_pos)) hi

open Classical in
theorem denominator_edges (hJ : J ⊆ U)
    (he : ∀ f ∈ U, E f ≠ 0 ∧ (E f).natDegree ≤ a)
    (hf : ∀ P : F[X], Irreducible P → R * (denomIndices U E P).card < U.card) :
    R * ((J ×ˢ J).filter fun p => ¬ IsCoprime (E p.1) (E p.2)).card ≤
      a * J.card * U.card := by
  classical
  rw [Finset.card_filter, Finset.sum_product, Finset.mul_sum]
  have hrow (g : F[X]) (hg : g ∈ J) :
      R * (J.filter fun v => ¬ IsCoprime (E g) (E v)).card ≤ a * U.card :=
    (denominator_row hJ hf (E g) (he g (hJ hg)).1).trans
      (Nat.mul_le_mul_right _ (he g (hJ hg)).2)
  have hb := Finset.sum_le_sum hrow
  simp only [Finset.card_filter, Finset.sum_const, smul_eq_mul] at hb
  exact hb.trans_eq (by ac_rfl)

open Classical in
theorem not_mem_coprime_self (he : ∀ f ∈ J, 0 < (E f).natDegree)
    {g : F[X]} (hg : g ∈ J) :
    g ∉ J.filter (fun u => IsCoprime (E g) (E u)) := by
  intro h
  exact not_isUnit_of_natDegree_pos (E g) (he g hg)
    (isCoprime_self.mp (Finset.mem_filter.mp h).2)

end FunctionFieldLRC.Quadratic.LinearRange
