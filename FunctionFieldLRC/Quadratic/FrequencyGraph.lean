import FunctionFieldLRC.LinearQuadratic

/-!
# A dense relation has a nonempty subset of large minimum degree

Edges are counted as ordered pairs, including any loops. Among all
subsets maximize ten times the number of edges plus twice the ambient
cardinality for each omitted vertex. A vertex of degree below one tenth
of the ambient cardinality could then be deleted for a strict gain.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {α : Type*} {S : Finset α}

private theorem three_cover {β : Type*} (U P Q R : Finset β)
    (h : ∀ z ∈ U, z ∈ P ∨ z ∈ Q ∨ z ∈ R) :
    U.card ≤ P.card + (Q.card + R.card) := by
  classical
  have hsub : U ⊆ P ∪ (Q ∪ R) := by
    intro z hz
    simpa only [Finset.mem_union] using h z hz
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))

/-- Discarding two controlled classes of ordered pairs leaves density
at least two fifths. -/
theorem frequency_edges {A B : α → α → Prop} [DecidableRel A] [DecidableRel B]
    {H : ℕ} (hN : 99 * H ≤ 100 * S.card)
    (ha : 100 * ((S ×ˢ S).filter (fun z => A z.1 z.2)).card ≤ 52 * H ^ 2)
    (hb : 100 * ((S ×ˢ S).filter (fun z => B z.1 z.2)).card ≤ S.card ^ 2) :
    2 * S.card ^ 2 ≤ 5 * ((S ×ˢ S).filter (fun z => ¬ A z.1 z.2 ∧ ¬ B z.1 z.2)).card := by
  have hc := three_cover (S ×ˢ S) ((S ×ˢ S).filter (fun z => ¬ A z.1 z.2 ∧ ¬ B z.1 z.2))
    ((S ×ˢ S).filter (fun z => A z.1 z.2)) ((S ×ˢ S).filter (fun z => B z.1 z.2))
    (fun z hz => by simp only [Finset.mem_filter, hz, true_and]; tauto)
  rw [Finset.card_product, ← sq] at hc
  have hs := Nat.pow_le_pow_left hN 2
  rw [mul_pow, mul_pow] at hs
  omega

/-- Removing one vertex costs at most twice its degree, by symmetry. -/
private theorem delete_vertex [DecidableEq α] {L : α → α → Prop} [DecidableRel L]
    (hSymm : ∀ x ∈ S, ∀ y ∈ S, L x y → L y x) {C : Finset α} (hC : C ⊆ S)
    {x : α} (hx : x ∈ C) :
    ((C ×ˢ C).filter (fun z => L z.1 z.2)).card ≤
      (((C.erase x) ×ˢ (C.erase x)).filter (fun z => L z.1 z.2)).card +
      2 * (C.filter (L x)).card := by
  let N := C.filter (L x)
  have hb := three_cover ((C ×ˢ C).filter (fun z => L z.1 z.2))
    (((C.erase x) ×ˢ (C.erase x)).filter (fun z => L z.1 z.2))
    ({x} ×ˢ N) (N ×ˢ {x})
  have h : ({x} ×ˢ N).card + (N ×ˢ {x}).card = 2 * (C.filter (L x)).card := by
    simp [N, two_mul]
  rw [← h]
  apply hb
  rintro ⟨u, v⟩ huv
  simp only [Finset.mem_filter, Finset.mem_product] at huv
  obtain ⟨⟨hu, hv⟩, he⟩ := huv
  by_cases hux : u = x
  · subst u
    exact Or.inr (Or.inl (Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self x, Finset.mem_filter.mpr ⟨hv, he⟩⟩))
  by_cases hvx : v = x
  · subst v
    have hxu := hSymm u (hC hu) x (hC hx) he
    exact Or.inr (Or.inr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hu, hxu⟩, Finset.mem_singleton_self x⟩))
  exact Or.inl (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hux, hu⟩,
      Finset.mem_erase.mpr ⟨hvx, hv⟩⟩, he⟩)

theorem frequency_core {L : α → α → Prop} [DecidableRel L]
    (hSymm : ∀ x ∈ S, ∀ y ∈ S, L x y → L y x) (hp : 0 < S.card)
    (hden : 2 * S.card ^ 2 ≤ 5 * ((S ×ˢ S).filter (fun z => L z.1 z.2)).card) :
    ∃ C ⊆ S, C.Nonempty ∧ ∀ x ∈ C, S.card ≤ 10 * (C.filter (L x)).card := by
  classical
  let edges (C : Finset α) := ((C ×ˢ C).filter (fun z => L z.1 z.2)).card
  let score (C : Finset α) := 10 * edges C + 2 * S.card * (S.card - C.card)
  have hS : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨C, hC, hmax⟩ := S.powerset.exists_max_image score ⟨S, hS⟩
  have hCS := Finset.mem_powerset.mp hC
  refine ⟨C, hCS, ?_, ?_⟩
  · by_contra hn
    have h := hmax S hS
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    simp only [score, edges, Finset.empty_product, Finset.filter_empty,
      Finset.card_empty, Nat.sub_zero, Nat.sub_self, mul_zero, add_zero, zero_add] at h
    nlinarith only [hden, h, Nat.pow_pos hp (n := 2)]
  · intro x hx
    have hdel := delete_vertex hSymm hCS hx
    change edges C ≤ edges (C.erase x) + 2 * (C.filter (L x)).card at hdel
    have h := hmax (C.erase x)
      (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hCS))
    have heq : S.card - (C.erase x).card = S.card - C.card + 1 := by
      rw [Finset.card_erase_of_mem hx]
      have := Finset.card_le_card hCS
      have := Finset.card_pos.mpr (show C.Nonempty from ⟨x, hx⟩)
      omega
    unfold score at h
    rw [heq, Nat.mul_add, Nat.mul_one] at h
    omega

end FunctionFieldLRC.Quadratic.LinearRange
