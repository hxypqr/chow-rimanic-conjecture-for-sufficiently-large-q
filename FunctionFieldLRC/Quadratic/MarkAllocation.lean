import FunctionFieldLRC.LinearProjection

/-!
# Repeated choice of distinct auxiliary labels

A partial choice U retains only vertices accepting every label of U.
At each step the remaining labels have enough mass at every retained
vertex. Interchanging the order of summation charges at most the total
label mass for this step. Only full choices need a fibre bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {K : ℝ}

private theorem mark_allocation_step (Y : Finset α) (R : Finset β)
    (V : α → Finset β) (p : β → ℝ) (m w : α → ℝ) (h : ℕ)
    (hv : ∀ y ∈ Y, V y ⊆ R) (hp : ∀ r ∈ R, 0 ≤ p r)
    (hm : ∀ y ∈ Y, 0 ≤ m y) (hw : ∀ y ∈ Y, 0 ≤ w y) (hk : 0 ≤ K)
    (hl : ∀ y ∈ Y, ∀ U : Finset β, U.card < h → m y ≤ ∑ r ∈ V y \ U, p r)
    (hf : ∀ U ⊆ R, U.card = h → (∑ y ∈ Y.filter (fun y => U ⊆ V y), w y) ≤ K)
    (U : Finset β) (n : ℕ) (hu : U ⊆ R) (hn : U.card + n = h) :
    (∑ y ∈ Y.filter (fun y => U ⊆ V y), w y * m y ^ n) ≤
      K * (∑ r ∈ R, p r) ^ n := by
  induction n generalizing U with
  | zero =>
    simpa using hf U hu (by omega)
  | succ n ih =>
    let A := Y.filter (fun y => U ⊆ V y)
    have ht : 0 ≤ ∑ r ∈ R, p r := Finset.sum_nonneg hp
    have he (r : β) : A.filter (fun y => r ∈ V y) =
        Y.filter (fun y => insert r U ⊆ V y) := by
      ext y
      simp only [A, Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    have hs (y) (hy : y ∈ A) : w y * m y ^ (n + 1) ≤
        ∑ r ∈ R \ U, if r ∈ V y then w y * m y ^ n * p r else 0 := by
      have hy' := (Finset.mem_filter.mp hy).1
      have he' : (R \ U).filter (fun r => r ∈ V y) = V y \ U := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hv y hy' h.1, h.2⟩, h.1⟩⟩
      rw [← Finset.sum_filter, he', ← Finset.mul_sum, pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hl y hy' U (by omega))
        (mul_nonneg (hw y hy') (pow_nonneg (hm y hy') n))
    refine (Finset.sum_le_sum hs).trans ?_
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ r ∈ R \ U, K * (∑ t ∈ R, p t) ^ n * p r := by
        refine Finset.sum_le_sum fun r hr => ?_
        obtain ⟨hr, hr'⟩ := Finset.mem_sdiff.mp hr
        rw [← Finset.sum_filter, he, ← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (ih (insert r U)
          (Finset.insert_subset_iff.mpr ⟨hr, hu⟩) ?_) (hp r hr)
        rw [Finset.card_insert_of_notMem hr']
        omega
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          Finset.sdiff_subset (fun r hr _ => hp r hr)) (by positivity)

/-- Repeated choice within a single group, with no repeated labels. -/
theorem mark_allocation (Y : Finset α) (R : Finset β)
    (V : α → Finset β) (p : β → ℝ) (m w : α → ℝ) (h : ℕ)
    (hv : ∀ y ∈ Y, V y ⊆ R) (hp : ∀ r ∈ R, 0 ≤ p r)
    (hm : ∀ y ∈ Y, 0 ≤ m y) (hw : ∀ y ∈ Y, 0 ≤ w y) (hk : 0 ≤ K)
    (hl : ∀ y ∈ Y, ∀ U : Finset β, U.card < h → m y ≤ ∑ r ∈ V y \ U, p r)
    (hf : ∀ U ⊆ R, U.card = h → (∑ y ∈ Y.filter (fun y => U ⊆ V y), w y) ≤ K) :
    (∑ y ∈ Y, w y * m y ^ h) ≤ K * (∑ r ∈ R, p r) ^ h := by
  simpa using mark_allocation_step Y R V p m w h hv hp hm hw hk hl hf ∅ h
    (Finset.empty_subset _) (by simp)

/-- Two groups may have different label types, lengths and weights.
Distinctness of choices is imposed separately within each group. -/
theorem mark_allocation_two (Y : Finset α) (R₃ : Finset β) (R₄ : Finset γ)
    (V₃ : α → Finset β) (V₄ : α → Finset γ) (p₃ : β → ℝ) (p₄ : γ → ℝ)
    (m₃ m₄ w : α → ℝ) (h₃ h₄ : ℕ)
    (hv₃ : ∀ y ∈ Y, V₃ y ⊆ R₃) (hv₄ : ∀ y ∈ Y, V₄ y ⊆ R₄)
    (hp₃ : ∀ r ∈ R₃, 0 ≤ p₃ r) (hp₄ : ∀ r ∈ R₄, 0 ≤ p₄ r)
    (hm₃ : ∀ y ∈ Y, 0 ≤ m₃ y) (hm₄ : ∀ y ∈ Y, 0 ≤ m₄ y)
    (hw : ∀ y ∈ Y, 0 ≤ w y) (hk : 0 ≤ K)
    (hl₃ : ∀ y ∈ Y, ∀ U : Finset β, U.card < h₃ → m₃ y ≤ ∑ r ∈ V₃ y \ U, p₃ r)
    (hl₄ : ∀ y ∈ Y, ∀ U : Finset γ, U.card < h₄ → m₄ y ≤ ∑ r ∈ V₄ y \ U, p₄ r)
    (hf : ∀ U ⊆ R₃, U.card = h₃ → ∀ T ⊆ R₄, T.card = h₄ →
      (∑ y ∈ Y.filter (fun y => U ⊆ V₃ y ∧ T ⊆ V₄ y), w y) ≤ K) :
    (∑ y ∈ Y, w y * m₃ y ^ h₃ * m₄ y ^ h₄) ≤
      K * (∑ r ∈ R₃, p₃ r) ^ h₃ * (∑ r ∈ R₄, p₄ r) ^ h₄ := by
  refine mark_allocation Y R₄ V₄ p₄ m₄ (fun y => w y * m₃ y ^ h₃) h₄ hv₄ hp₄ hm₄
    (fun y hy => mul_nonneg (hw y hy) (pow_nonneg (hm₃ y hy) _))
    (mul_nonneg hk (pow_nonneg (Finset.sum_nonneg hp₃) _)) hl₄ ?_
  intro T ht htc
  let A := Y.filter (fun y => T ⊆ V₄ y)
  have ha : A ⊆ Y := Finset.filter_subset _ _
  refine mark_allocation A R₃ V₃ p₃ m₃ w h₃ (fun y hy => hv₃ y (ha hy)) hp₃
    (fun y hy => hm₃ y (ha hy)) (fun y hy => hw y (ha hy)) hk
    (fun y hy => hl₃ y (ha hy)) ?_
  intro U hu huc
  have he : A.filter (fun y => U ⊆ V₃ y) =
      Y.filter (fun y => U ⊆ V₃ y ∧ T ⊆ V₄ y) := by
    ext y
    simp only [A, Finset.mem_filter]
    tauto
  rw [he]
  exact hf U hu huc T ht htc

end FunctionFieldLRC.Quadratic.LinearRange
