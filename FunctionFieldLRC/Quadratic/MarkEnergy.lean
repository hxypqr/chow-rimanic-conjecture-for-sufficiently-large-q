import FunctionFieldLRC.LinearProjection

/-!
# A capped distribution minimizing the quadratic incidence energy

A perturbation towards a single vertex decreases the energy whenever
the incidence mean there lies below the minimum energy. Every such
vertex must therefore be saturated. The argument only uses compactness
of a product of closed intervals and a quadratic expansion.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {α β : Type*}

noncomputable def markProb (C : Finset α) (E : α → β → Prop) [∀ x r, Decidable (E x r)]
    (ν : α → ℝ) (r : β) : ℝ :=
  ∑ x ∈ C, if E x r then ν x else 0

noncomputable def markMean (R : Finset β) (E : α → β → Prop) [∀ x r, Decidable (E x r)]
    (p : β → ℝ) (x : α) : ℝ :=
  ∑ r ∈ R, if E x r then p r else 0

private theorem mark_continuous (C : Finset α) (R : Finset β)
    (E : α → β → Prop) [∀ x r, Decidable (E x r)] :
    Continuous (fun ν : α → ℝ => ∑ r ∈ R, (markProb C E ν r) ^ 2) := by
  refine continuous_finsetSum _ fun r _ => Continuous.pow ?_ _
  unfold markProb
  refine continuous_finsetSum _ fun x _ => ?_
  by_cases h : E x r
  · simp only [if_pos h]
    exact continuous_apply x
  · simp only [if_neg h]
    exact continuous_const

private theorem mark_minimum (C : Finset α) (R : Finset β)
    (E : α → β → Prop) [∀ x r, Decidable (E x r)] {n : ℕ}
    (hn : 0 < n) (hc : n ≤ 10 * C.card) :
    ∃ ν : α → ℝ, (∀ x, 0 ≤ ν x ∧ ν x ≤ 10000 / (n : ℝ)) ∧ (∑ x ∈ C, ν x) = 1 ∧
      ∀ μ : α → ℝ, (∀ x, 0 ≤ μ x ∧ μ x ≤ 10000 / (n : ℝ)) → (∑ x ∈ C, μ x) = 1 →
        (∑ r ∈ R, (markProb C E ν r) ^ 2) ≤ ∑ r ∈ R, (markProb C E μ r) ^ 2 := by
  let box : Set (α → ℝ) := Set.univ.pi (fun _ => Set.Icc 0 (10000 / (n : ℝ)))
  let H := {ν : α → ℝ | (∑ x ∈ C, ν x) = 1}
  have hb : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hh : IsClosed H := isClosed_eq
    (continuous_finsetSum C fun x _ => continuous_apply x) continuous_const
  have he : (box ∩ H).Nonempty := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
    refine ⟨fun _ => 1 / (C.card : ℝ), ?_, ?_⟩
    · intro x _
      refine ⟨by positivity, (div_le_div_iff₀ hp hn').mpr ?_⟩
      rw [one_mul]
      exact_mod_cast (by omega : n ≤ 10000 * C.card)
    · change (∑ _ ∈ C, 1 / (C.card : ℝ)) = 1
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp
  obtain ⟨ν, hm, hmin⟩ := (hb.inter_right hh).exists_isMinOn he
    (mark_continuous C R E).continuousOn
  exact ⟨ν, fun x => hm.1 x (Set.mem_univ x), hm.2, fun μ hμ ha => hmin
    (show μ ∈ box ∩ H from ⟨fun x _ => hμ x, ha⟩)⟩

private theorem mark_step {v M S m Q : ℝ} (hv : v < M) (hm : m < S) (hQ : 0 ≤ Q) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ M - v ∧ S + 2 * t * (m - S) + t^2 * Q < S := by
  let t := min (min 1 (M - v)) ((S - m) / (Q + 1))
  have ht : 0 < t := lt_min (lt_min zero_lt_one (sub_pos.mpr hv))
    (div_pos (sub_pos.mpr hm) (by linarith))
  refine ⟨t, ht, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  have he : t * (Q + 1) ≤ S - m :=
    (le_div_iff₀ (by linarith : 0 < Q + 1)).mp (min_le_right _ _)
  have hh : 2 * (m - S) + t * Q < 0 := by linarith
  linarith [mul_neg_of_pos_of_neg ht hh]

private theorem mark_perturb {C : Finset α} (E : α → β → Prop)
    [∀ x r, Decidable (E x r)] {ν : α → ℝ} {M t : ℝ}
    (hb : ∀ y, 0 ≤ ν y ∧ ν y ≤ M) (hs : (∑ y ∈ C, ν y) = 1)
    {x : α} (hx : x ∈ C) (ht : 0 < t) (ht1 : t ≤ 1) (hv : t ≤ M - ν x) :
    ∃ μ : α → ℝ, (∀ y, 0 ≤ μ y ∧ μ y ≤ M) ∧ (∑ y ∈ C, μ y) = 1 ∧
      ∀ r, markProb C E μ r =
        (1 - t) * markProb C E ν r + if E x r then t else 0 := by
  classical
  let μ := fun y => (1 - t) * ν y + if y = x then t else 0
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro y
    have hn := mul_nonneg (sub_nonneg.mpr ht1) (hb y).1
    have hu := mul_le_of_le_one_left (hb y).1 (show 1 - t ≤ 1 by linarith)
    unfold μ
    by_cases he : y = x
    · subst y
      rw [if_pos rfl]
      exact ⟨add_nonneg hn ht.le, by linarith⟩
    · rw [if_neg he, add_zero]
      exact ⟨hn, hu.trans (hb _).2⟩
  · unfold μ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs,
      Finset.sum_ite_eq_of_mem' _ _ (fun _ => t) hx]
    ring
  · intro r
    have he (y : α) : (if E y r then μ y else 0) =
        (1 - t) * (if E y r then ν y else 0) +
          (if y = x then (if E y r then t else 0) else 0) := by
      by_cases h : E y r <;> simp [μ, h]
    unfold markProb
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq_of_mem' _ _
      (fun y => if E y r then t else 0) hx]

private theorem mark_expand (R : Finset β) (E : α → β → Prop)
    [∀ x r, Decidable (E x r)] (x : α) (p : β → ℝ) (t : ℝ) :
    (∑ r ∈ R, ((1 - t) * p r + if E x r then t else 0) ^ 2) =
      (∑ r ∈ R, (p r) ^ 2) + 2 * t * (markMean R E p x - ∑ r ∈ R, (p r) ^ 2) +
        t ^ 2 * ∑ r ∈ R, ((if E x r then 1 else 0) - p r) ^ 2 := by
  unfold markMean
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : E x r <;> simp only [h, if_true, if_false] <;> ring

theorem mark_energy (C : Finset α) (R : Finset β) (E : α → β → Prop)
    [∀ x r, Decidable (E x r)] {n : ℕ} (hn : 0 < n) (hc : n ≤ 10 * C.card) :
    ∃ ν : α → ℝ, (∀ x, 0 ≤ ν x) ∧ (∑ x ∈ C, ν x) = 1 ∧
      (∀ x ∈ C, ν x * n ≤ 10000) ∧
      (let p := markProb C E ν
       let S := ∑ r ∈ R, (p r) ^ 2
       let m := markMean R E p
       10000 * (C.filter fun x => m x < S).card ≤ n ∧
         (∑ r ∈ R, p r) ^ 2 ≤ (R.card : ℝ) * S) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ν, hν, hs, hmin⟩ := mark_minimum C R E hn hc
  let p := markProb C E ν
  let S := ∑ r ∈ R, (p r) ^ 2
  let m := markMean R E p
  let U := C.filter fun x => m x < S
  have hu : ∀ x ∈ U, ν x = 10000 / (n : ℝ) := by
    intro x hx
    by_contra hne
    have hlt := lt_of_le_of_ne (hν x).2 hne
    obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hx
    let Q := ∑ r ∈ R, ((if E x r then 1 else 0) - p r) ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    obtain ⟨t, ht, ht1, hv, hdec⟩ := mark_step hlt hm hQ
    obtain ⟨μ, hb, hsum, hp⟩ := mark_perturb E hν hs hx ht ht1 hv
    have hh := hmin μ hb hsum
    simp_rw [hp] at hh
    rw [mark_expand R E x (markProb C E ν)] at hh
    exact hdec.not_ge hh
  refine ⟨ν, fun x => (hν x).1, hs, fun x _ => (le_div_iff₀ hn').mp (hν x).2, ?_, ?_⟩
  · have hmass : (∑ x ∈ U, ν x) ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => (hν x).1)).trans_eq hs
    rw [Finset.sum_congr rfl hu, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ hn', one_mul, mul_comm] at hmass
    change 10000 * U.card ≤ n
    exact_mod_cast hmass
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) p

end FunctionFieldLRC.Quadratic.LinearRange
