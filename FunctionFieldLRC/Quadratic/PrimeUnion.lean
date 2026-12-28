import FunctionFieldLRC.Quadratic.PrimeWitness

/-!
# Union bound for a common prime label

The third speeds with no primitive short relation cost one over q^k
each. All remaining third speeds force the same additional equation
on top of the two prescribed hits, so together they cost at most 1/q.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank Module Transition
noncomputable section

variable {F : Type*} [Field F] {D k n : ℕ} {u v g P : F[X]} {J : Finset F[X]}

def CommonFactor (P u v : F[X]) (J : Finset F[X]) : Prop :=
  ∃ M a b : F[X], M ≠ 0 ∧ u = M * a ∧ v = M * b ∧ ¬ P ∣ a ∧ ∀ g ∈ J, M ∣ g

/-- A single vector outside the two blocks works for every labelled third speed. -/
theorem common_prime_equation (hj : FamilyInDegree D J)
    (hu : u ≠ 0) (hDu : u.natDegree ≤ D) (hv : v ≠ 0) (hDv : v.natDegree ≤ D)
    (hh : 2 * k ≤ pairHeight u v) (hP : Irreducible P) (hPu : CommonFactor P u v J)
    (hlabel : ∀ g ∈ J, ∀ e : Edge F, e.Valid k u v g → P ∣ e.C)
    (hex : ∃ g ∈ J, ∃ e : Edge F, e.Valid k u v g) :
    ∃ w : CoeffSpace F (D + k), w ∉ shiftBlock D k u ⊔ shiftBlock D k v ∧
      ∀ g ∈ J, ∀ e : Edge F, e.Valid k u v g →
        w ∈ (shiftBlock D k u ⊔ shiftBlock D k v) ⊔ shiftBlock D k g := by
  obtain ⟨g', hg', e', he'⟩ := hex
  have hc' := hlabel g' hg' e' he'
  have hw := primeWitness_mem_self hP he' hc'
  rw [← map_shiftBlock (hj _ hg').1 (hj _ hg').2] at hw
  obtain ⟨w, _, hw⟩ := hw
  let L := coefficientPolynomialLinear (F := F) (D + k)
  refine ⟨w, ?_, ?_⟩
  · intro h
    have hm : L w ∈ (shiftBlock D k u ⊔ shiftBlock D k v).map L :=
      Submodule.mem_map_of_mem h
    unfold L at hm
    rw [hw, Submodule.map_sup, map_shiftBlock hu hDu, map_shiftBlock hv hDv] at hm
    exact primeWitness_notMem hP hu hv hh he' hc' hm
  · intro g hg e he
    obtain ⟨M, a, b, hM, ha, hb, hPa, hdiv⟩ := hPu
    have hm := primeWitness_mem_mul hP hM ha hb hPa (hdiv _ hg) (hdiv _ hg') he he'
      (hlabel _ hg _ he) hc'
    rw [← map_shiftBlock hu hDu, ← map_shiftBlock hv hDv, ← map_shiftBlock (hj _ hg).1
      (hj _ hg).2, ← Submodule.map_sup, ← Submodule.map_sup] at hm
    obtain ⟨z, hz, heq⟩ := hm
    exact (coefficientPolynomialLinear_injective _ (heq.trans hw.symm)) ▸ hz

variable [Fintype F]

private theorem extra_card {A : Submodule F (CoeffSpace F n)} {w : CoeffSpace F n}
    (hw : w ∉ A) :
    Nat.card {x // kills (A ⊔ Submodule.span F {w}) x} * Fintype.card F ≤
      Nat.card {x // kills A x} := by
  have ht : A < A ⊔ Submodule.span F {w} :=
    lt_of_le_of_ne le_sup_left fun h => hw (h.symm ▸
      (show w ∈ A ⊔ Submodule.span F {w} from
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)))
  have hd := Submodule.finrank_lt_finrank_of_lt ht
  have hn := Submodule.finrank_le (A ⊔ Submodule.span F {w})
  rw [finrank_coeffSpace] at hn
  rw [kills_card, kills_card, ← pow_succ]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

private theorem dependent_card (hj : FamilyInDegree D J)
    (hu : u ≠ 0) (hDu : u.natDegree ≤ D) (hv : v ≠ 0) (hDv : v.natDegree ≤ D)
    (hh : 2 * k ≤ pairHeight u v) (hP : Irreducible P) (hPu : CommonFactor P u v J)
    (hlabel : ∀ g ∈ J, ∀ e : Edge F, e.Valid k u v g → P ∣ e.C)
    (B : Finset (CoeffSpace F (D + k)))
    (hB : ∀ x ∈ B, InKernel D k u x ∧ InKernel D k v x ∧
      ∃ g ∈ J, InKernel D k g x ∧ ∃ e : Edge F, e.Valid k u v g) :
    B.card * Fintype.card F ≤ pairHits D k u v := by
  classical
  rcases B.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  obtain ⟨_, _, g, hg, _, he⟩ := hB x hx
  obtain ⟨w, hw, hmem⟩ :=
    common_prime_equation hj hu hDu hv hDv hh hP hPu hlabel ⟨g, hg, he⟩
  rw [pairHits_eq]
  refine le_trans (Nat.mul_le_mul_right _ ?_) (extra_card hw)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_le_card
  intro y hy
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨hyu, hyv, z, hz, hyz, e, he⟩ := hB y hy
  have ha := (kills_sup _ _ y).mpr
    ⟨(inKernel_iff_kills y).mp hyu, (inKernel_iff_kills y).mp hyv⟩
  have ht := (kills_sup _ _ y).mpr ⟨ha, (inKernel_iff_kills y).mp hyz⟩
  have hw' : Submodule.span F {w} ≤
      (shiftBlock D k u ⊔ shiftBlock D k v) ⊔ shiftBlock D k z :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hmem _ hz e he))
  refine (kills_sup _ _ y).mpr ⟨ha, ?_⟩
  rw [kills, Submodule.mem_dualAnnihilator] at ht ⊢
  exact fun p hp => ht p (hw' hp)

open Classical in
theorem prime_union (hj : FamilyInDegree D J)
    (hu : u ≠ 0) (hDu : u.natDegree ≤ D) (hv : v ≠ 0) (hDv : v.natDegree ≤ D)
    (hh : 2 * k ≤ pairHeight u v) (hP : Irreducible P)
    (hPu : ∃ M a b : F[X], M ≠ 0 ∧ u = M * a ∧ v = M * b ∧ ¬ P ∣ a ∧ ∀ g ∈ J, M ∣ g)
    (hlabel : ∀ g ∈ J, ∀ e : Edge F, e.Valid k u v g → P ∣ e.C)
    (hfar : ∀ g ∈ J, k < pairHeight u g ∧ k < pairHeight v g) :
    scale F D k * (∑ x : CoeffSpace F (D + k),
      if InKernel D k u x ∧ InKernel D k v x ∧ (∃ g ∈ J, InKernel D k g x)
        then (1 : ℝ) else 0) ≤
      (J.card : ℝ) / (Fintype.card F : ℝ) ^ k + 1 / (Fintype.card F : ℝ) := by
  classical
  let I := J.filter fun g => (shiftBlock D k u ⊔ shiftBlock D k v) ⊓ shiftBlock D k g = ⊥
  let T (g : F[X]) := Finset.univ.filter fun x : CoeffSpace F (D + k) =>
    (InKernel D k u x ∧ InKernel D k v x) ∧ InKernel D k g x
  let B := Finset.univ.filter fun x : CoeffSpace F (D + k) =>
    InKernel D k u x ∧ InKernel D k v x ∧
      ∃ g ∈ J, InKernel D k g x ∧ ∃ e : Edge F, e.Valid k u v g
  let A := Finset.univ.filter fun x : CoeffSpace F (D + k) =>
    InKernel D k u x ∧ InKernel D k v x ∧ (∃ g ∈ J, InKernel D k g x)
  have hsub : A ⊆ I.biUnion T ∪ B := by
    intro x hx
    obtain ⟨hxu, hxv, g, hg, hxg⟩ := (Finset.mem_filter.mp hx).2
    by_cases h : (shiftBlock D k u ⊔ shiftBlock D k v) ⊓ shiftBlock D k g = ⊥
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxu, hxv⟩, hxg⟩⟩)
    · have hr := related_of_intersection hu hDu hv hDv (hj g hg).1 (hj g hg).2
        (hfar g hg).1 (hfar g hg).2 h
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hxu, hxv, g, hg, hxg, exists_valid_edge hr⟩)
  have hc : A.card ≤ (∑ g ∈ I, (T g).card) + B.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_biUnion_le le_rfl))
  have hs := (scale_pos (F := F) (D := D) (k := k)).le
  have hp : scale F D k * (pairHits D k u v : ℝ) = 1 := by
    have h := scaled_pair hu hDu hv hDv (show k ≤ pairHeight u v by omega)
    rw [Finset.sum_boole] at h
    rw [pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact h
  have hdep := dependent_card hj hu hDu hv hDv hh hP hPu hlabel B
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hsep (g) (hg : g ∈ I) : scale F D k * ((T g).card : ℝ) = 1 / (Fintype.card F : ℝ)^k := by
    obtain ⟨hg', hd⟩ := Finset.mem_filter.mp hg
    have h := tripleHits_mul_of_disjoint (hj g hg').1 (hj g hg').2 hd
    rw [tripleHits, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    rw [eq_div_iff (by positivity), mul_assoc, ← hp]
    congr 1
    exact_mod_cast h
  rw [Finset.sum_boole]
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc) hs).trans ?_
  rw [Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum]
  apply add_le_add
  · rw [Finset.sum_congr rfl hsep, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (show I.card ≤ J.card from Finset.card_filter_le _ _)) (by positivity)
  · rw [le_div_iff₀ (by positivity), mul_assoc, ← hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdep) hs

end
end FunctionFieldLRC.Quadratic.LinearRange
