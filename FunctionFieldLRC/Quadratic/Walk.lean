import FunctionFieldLRC.Basic

/-!
# Survival in the generator iteration

The transition has two bounded marginals. Generators may be excluded
adaptively as a function of the preceding generators. All masses are
unnormalized, so that no probability space needs to be postulated.
-/

namespace FunctionFieldLRC.Quadratic.Walk

variable {V : Type*} [DecidableEq V] (S : Finset V) (P : V → V → V → ℝ)

noncomputable def row (x : V) : ℝ := ∑ g ∈ S, ∑ u ∈ S, P x g u

/-- This includes the average loss 1/25 in §2 and 1/20 in §5. -/
structure Bounds : Prop where
  nonneg : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, 0 ≤ P x g u
  first : ∀ x ∈ S, ∀ g ∈ S, ∑ u ∈ S, P x g u ≤ 1
  second : ∀ x ∈ S, ∀ u ∈ S, ∑ g ∈ S, P x g u ≤ 1
  loss : 20 * (∑ x ∈ S, ((S.card : ℝ) - row S P x)) ≤ (S.card : ℝ) ^ 2

noncomputable def bad : Finset V := S.filter fun x => 4 * row S P x < 3 * S.card
noncomputable def good : Finset V := S \ bad S P

variable {S P}

omit [DecidableEq V] in
theorem bad_sub : bad S P ⊆ S := Finset.filter_subset _ _
theorem good_sub : good S P ⊆ S := Finset.sdiff_subset

omit [DecidableEq V] in
theorem Bounds.row_le (h : Bounds S P) {x : V} (hx : x ∈ S) :
    row S P x ≤ S.card := by
  simpa [row] using (Finset.sum_le_card_nsmul S (fun g => ∑ u ∈ S, P x g u) 1 (h.first x hx))

omit [DecidableEq V] in
theorem Bounds.bad_card (h : Bounds S P) :
    5 * ((bad S P).card : ℝ) ≤ S.card := by
  have h1 : ∑ _ ∈ bad S P, (S.card : ℝ) ≤
      ∑ x ∈ bad S P, 4 * ((S.card : ℝ) - row S P x) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hlt : 4 * row S P x < 3 * S.card := (Finset.mem_filter.mp hx).2
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
  have h2 : ∑ x ∈ bad S P, ((S.card : ℝ) - row S P x) ≤
      ∑ x ∈ S, ((S.card : ℝ) - row S P x) :=
    Finset.sum_le_sum_of_subset_of_nonneg bad_sub (fun _ hx _ => sub_nonneg.mpr (h.row_le hx))
  by_cases hs : S.card = 0
  · have hz := Finset.card_le_card (bad_sub (S := S) (P := P))
    simp [hs, show (bad S P).card = 0 by omega]
  have hp : 0 < (S.card : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  linarith [h.loss]

theorem Bounds.good_card (h : Bounds S P) :
    (S.card : ℝ) / 2 ≤ (good S P).card := by
  have he : ((good S P).card : ℝ) + (bad S P).card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (bad_sub (S := S) (P := P))
  linarith [h.bad_card, Nat.cast_nonneg (α := ℝ) (bad S P).card]

theorem Bounds.step (h : Bounds S P) {x : V} (hx : x ∈ good S P)
    {A : Finset V} (hs : A ⊆ S) (ha : 20 * (A.card : ℝ) ≤ S.card) :
    (S.card : ℝ) / 2 ≤ ∑ g ∈ S \ A, ∑ u ∈ good S P, P x g u := by
  have hxs := good_sub hx
  have hxg : 3 * (S.card : ℝ) ≤ 4 * row S P x := by
    exact le_of_not_gt fun hh => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxs, hh⟩)
  have hb : ∑ g ∈ S, ∑ u ∈ bad S P, P x g u ≤ ((bad S P).card : ℝ) := by
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_card_nsmul (bad S P) (fun u => ∑ g ∈ S, P x g u) 1
      (fun u hu => h.second x hxs u (bad_sub hu)))
  have hbad : ∑ g ∈ A, ∑ u ∈ good S P, P x g u ≤ (A.card : ℝ) := by
    have h₁ (g : V) (hg : g ∈ A) : ∑ u ∈ good S P, P x g u ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg good_sub
        (fun u hu _ => h.nonneg x hxs g (hs hg) u hu)).trans (h.first x hxs g (hs hg))
    simpa using Finset.sum_le_card_nsmul A _ 1 h₁
  have he : (∑ g ∈ S, ∑ u ∈ good S P, P x g u) +
      (∑ g ∈ S, ∑ u ∈ bad S P, P x g u) = row S P x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_sdiff bad_sub
  rw [Finset.sum_sdiff_eq_sub hs]
  linarith [h.bad_card]

variable (S P)

/-- History is stored in reverse order. No fresh generator is allowed
to lie in the exclusion set computed from this history. -/
noncomputable def mass (ban : List V → Finset V) : ℕ → List V → V → ℝ
  | 0, _, _ => 1
  | n + 1, l, x => ∑ g ∈ S \ ban l, ∑ u ∈ good S P,
      P x g u * mass ban n (g :: l) u

variable {S P} {ban : List V → Finset V} {m : ℕ}

theorem Bounds.mass_leading (h : Bounds S P)
    (hc : ∀ l : List V, l.length ≤ m → ban l ⊆ S ∧ 20 * ((ban l).card : ℝ) ≤ S.card)
    (n : ℕ) (l : List V) (x : V) (hx : x ∈ good S P) (hl : l.length + n ≤ m + 1) :
    ((S.card : ℝ) / 2) ^ n ≤ mass S P ban n l x := by
  induction n generalizing l x with
  | zero => simp [mass]
  | succ n ih =>
    obtain ⟨hs, ha⟩ := hc l (by omega)
    rw [mass, pow_succ']
    refine (mul_le_mul_of_nonneg_right (h.step hx hs ha) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    exact mul_le_mul_of_nonneg_left (ih (g :: l) u hu (by simp only [List.length_cons]; omega))
      (h.nonneg x (good_sub hx) g (Finset.mem_sdiff.mp hg).1 u (good_sub hu))

theorem Bounds.survival (h : Bounds S P)
    (hc : ∀ l : List V, l.length ≤ m → ban l ⊆ S ∧ 20 * ((ban l).card : ℝ) ≤ S.card) :
    ((S.card : ℝ) / 2) ^ (m + 1) ≤ ∑ x ∈ good S P, mass S P ban m [x] x := by
  rw [pow_succ']
  refine (mul_le_mul_of_nonneg_right h.good_card (by positivity)).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => h.mass_leading hc m [x] x hx (by simp [add_comm])

end FunctionFieldLRC.Quadratic.Walk
