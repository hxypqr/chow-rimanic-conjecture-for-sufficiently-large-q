import FunctionFieldLRC.Quadratic.DescentFlow

/-!
# Dense core and survival for symmetric weighted transitions

For each pair of endpoints add the weights over all generators.
Deleting a vertex then loses at most twice its degree. Maximizing the
total weight minus a linear penalty produces a core of uniformly
positive internal weighted degree, even for very small initial density.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange.DescentFlow

variable {V : Type*} {S C : Finset V} {γ : ℝ}
  {P : V → V → V → ℝ} {Q : V → V → ℝ}

private theorem erase_weight [DecidableEq V] (hn : ∀ x ∈ S, ∀ u ∈ S, 0 ≤ Q x u)
    (hs : ∀ x ∈ S, ∀ u ∈ S, Q x u = Q u x)
    (hC : C ⊆ S) {x : V} (hx : x ∈ C) :
    (∑ y ∈ C, ∑ u ∈ C, Q y u) ≤
      (∑ y ∈ C.erase x, ∑ u ∈ C.erase x, Q y u) + 2 * ∑ u ∈ C, Q x u := by
  have hcol : (∑ y ∈ C.erase x, ∑ u ∈ C, Q y u) =
      (∑ y ∈ C.erase x, Q x y) + ∑ y ∈ C.erase x, ∑ u ∈ C.erase x, Q y u := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hs x (hC hx) y (hC (Finset.mem_of_mem_erase hy))]
    exact (Finset.add_sum_erase C (Q y) hx).symm
  have hsub : (∑ y ∈ C.erase x, Q x y) ≤ ∑ y ∈ C, Q x y :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun y hy _ => hn x (hC hx) y (hC hy))
  have hrow := Finset.add_sum_erase C (fun y => ∑ u ∈ C, Q y u) hx
  linarith only [hrow, hcol, hsub]

private theorem dense_core (hS : 0 < S.card) (hγ : 0 < γ)
    (hn : ∀ x ∈ S, ∀ u ∈ S, 0 ≤ Q x u)
    (hs : ∀ x ∈ S, ∀ u ∈ S, Q x u = Q u x)
    (hm : γ * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ u ∈ S, Q x u) :
    ∃ C ⊆ S, C.Nonempty ∧ ∀ x ∈ C, γ / 4 * S.card ≤ ∑ u ∈ C, Q x u := by
  classical
  let score (A : Finset V) :=
    (∑ x ∈ A, ∑ u ∈ A, Q x u) - γ / 2 * S.card * A.card
  have hSS : S ∈ S.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
  obtain ⟨C, hc, hmax⟩ := S.powerset.exists_max_image score ⟨S, hSS⟩
  have hC := Finset.mem_powerset.mp hc
  refine ⟨C, hC, ?_, ?_⟩
  · by_contra hempty
    have h := hmax S hSS
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at h
    simp only [score, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero] at h
    have hp : 0 < γ * (S.card : ℝ) ^ 2 := by positivity
    linarith only [h, hm, hp]
  · intro x hx
    have herase := erase_weight hn hs hC hx
    have hd := hmax (C.erase x)
      (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hC))
    have heq : ((C.erase x).card : ℝ) + 1 = C.card := by
      exact_mod_cast Finset.card_erase_add_one hx
    unfold score at hd
    rw [← heq] at hd
    linarith only [herase, hd]

theorem Bounds.core (h : Bounds S P) (hS : 0 < S.card) (hγ : 0 < γ)
    (hs : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, P x g u = P u g x)
    (hm : γ * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ g ∈ S, ∑ u ∈ S, P x g u) :
    ∃ C ⊆ S, C.Nonempty ∧ ∀ x ∈ C, γ / 4 * S.card ≤ ∑ g ∈ S, ∑ u ∈ C, P x g u := by
  let Q (x u : V) := ∑ g ∈ S, P x g u
  have hn (x) (hx : x ∈ S) (u) (hu : u ∈ S) : 0 ≤ Q x u :=
    Finset.sum_nonneg fun g hg => h.nonneg x hx g hg u hu
  have hsym (x) (hx : x ∈ S) (u) (hu : u ∈ S) : Q x u = Q u x :=
    Finset.sum_congr rfl fun g hg => hs x hx g hg u hu
  have hm' : γ * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ u ∈ S, Q x u :=
    hm.trans_eq (Finset.sum_congr rfl fun x _ => Finset.sum_comm)
  obtain ⟨C, hc, hp, hd⟩ := dense_core hS hγ hn hsym hm'
  exact ⟨C, hc, hp, fun x hx => (hd x hx).trans_eq Finset.sum_comm⟩

variable [DecidableEq V] {ban : List V → Finset V}

theorem Bounds.step (h : Bounds S P) (hC : C ⊆ S) {x : V} (hx : x ∈ C)
    (hd : γ / 4 * S.card ≤ ∑ g ∈ S, ∑ u ∈ C, P x g u)
    {A : Finset V} (hs : A ⊆ S) (ha : 8 * (A.card : ℝ) ≤ γ * S.card) :
    γ / 8 * S.card ≤ ∑ g ∈ S \ A, ∑ u ∈ C, P x g u := by
  have hbad : ∑ g ∈ A, ∑ u ∈ C, P x g u ≤ (A.card : ℝ) := by
    have h₁ (g : V) (hg : g ∈ A) : ∑ u ∈ C, P x g u ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hC
        (fun u hu _ => h.nonneg x (hC hx) g (hs hg) u hu)).trans (h.first x (hC hx) g (hs hg))
    simpa using Finset.sum_le_card_nsmul A _ 1 h₁
  rw [Finset.sum_sdiff_eq_sub hs]
  linarith only [hd, hbad, ha]

theorem Bounds.mass_nonneg (h : Bounds S P) (n : ℕ) (l : List V) {x : V} (hx : x ∈ S) :
    0 ≤ mass S P ban n l x := by
  induction n generalizing l x with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    exact Finset.sum_nonneg fun g hg => Finset.sum_nonneg fun u hu =>
      mul_nonneg (h.nonneg _ hx _ (Finset.mem_sdiff.mp hg).1 _ hu) (ih _ hu)

/-- Restricting to the core at every step gives a lower bound for the full mass. -/
theorem Bounds.mass_lower (h : Bounds S P) (hC : C ⊆ S) (hγ : 0 < γ)
    (hd : ∀ x ∈ C, γ / 4 * S.card ≤ ∑ g ∈ S, ∑ u ∈ C, P x g u)
    {m : ℕ} (hc : ∀ l : List V, l.length ≤ m →
      ban l ⊆ S ∧ 8 * ((ban l).card : ℝ) ≤ γ * S.card)
    (n : ℕ) (l : List V) (x : V) (hx : x ∈ C) (hl : l.length + n ≤ m + 1) :
    (γ / 8 * S.card) ^ n ≤ mass S P ban n l x := by
  induction n generalizing l x with
  | zero => simp [mass]
  | succ n ih =>
    obtain ⟨hs, ha⟩ := hc l (by omega)
    rw [mass, pow_succ']
    refine (mul_le_mul_of_nonneg_right (h.step hC hx (hd x hx) hs ha) (by positivity)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [Finset.sum_mul]
    have hp := h.nonneg _ (hC hx) _ (Finset.mem_sdiff.mp hg).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hC
      (fun u hu _ => mul_nonneg (hp u hu) (h.mass_nonneg _ _ hu)))
    refine Finset.sum_le_sum fun u hu => ?_
    exact mul_le_mul_of_nonneg_left (ih (g :: l) u hu (by simp only [List.length_cons]; omega))
      (hp u (hC hu))

end FunctionFieldLRC.Quadratic.LinearRange.DescentFlow
