import FunctionFieldLRC.Quadratic.Flow

/-!
# Stopping a weighted walk at its first crossing

A path still below the threshold contributes to the terminal flow.
If a prefix first reaches the threshold, its weight is at least a ^ B.
Its remaining unweighted mass is at most one. Summing over all possible
nonempty prefixes gives the stopping estimate, without any monotonicity
assumption on the state update.
-/

namespace FunctionFieldLRC.Quadratic.Walk

variable {V σ : Type*} [DecidableEq V] {S : Finset V} {P : V → V → V → ℝ}
  {ban : List V → Finset V} {step : V → V → V → σ → σ} {d : σ → ℕ}
  {B : ℕ} {a : ℝ} {x : V} {s : σ}

theorem Bounds.flow_nonneg (h : Bounds S P) (hx : x ∈ S) (ha : 0 ≤ a)
    (t l : List V) (s : σ) (z : V) :
    0 ≤ flow S P ban step d B a t l x s z := by
  induction t generalizing l x s with
  | nil =>
    rw [flow]
    split <;> positivity
  | cons g t ih =>
    rw [flow]
    split
    · rename_i hg
      apply Finset.sum_nonneg
      intro u hu
      exact mul_nonneg (h.nonneg x hx g (Finset.mem_sdiff.mp hg.2).1 u (good_sub hu))
        (ih (good_sub hu) _ _)
    · exact le_rfl

private theorem flow_sum_cons {g : V} {l : List V} (hs : d s < B) (hg : g ∈ S \ ban l)
    (t : List V) :
    (∑ z ∈ S, flow S P ban step d B a (g :: t) l x s z) =
      ∑ u ∈ good S P, P x g u *
        (∑ z ∈ S, flow S P ban step d B a t (g :: l) u (step x g u s) z) := by
  simp only [flow, if_pos (And.intro hs hg), Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem prefix_sum_cons {g : V} {l : List V} (hs : d s < B) (hg : g ∈ S \ ban l)
    (t : List V) :
    (∑ i ∈ Finset.range (g :: t).length, ∑ z ∈ S,
      flow S P ban step d B a ((g :: t).take (i + 1)) l x s z) =
      ∑ u ∈ good S P, P x g u *
        ((∑ z ∈ S, flow S P ban step d B a [] (g :: l) u (step x g u s) z) +
         ∑ i ∈ Finset.range t.length, ∑ z ∈ S,
           flow S P ban step d B a (t.take (i + 1)) (g :: l) u (step x g u s) z) := by
  simp only [List.length_cons, List.take_succ_cons, flow_sum_cons hs hg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_range_succ', List.take_zero, add_comm]

private theorem Bounds.crossing_step (h : Bounds S P) (hx : x ∈ S) (ha : 1 ≤ a)
    (t l : List V)
    (ih : d s < B → fixed S P ban t l x ≤
      (∑ z ∈ S, flow S P ban step d B a t l x s z) +
        (a⁻¹) ^ B * ∑ i ∈ Finset.range t.length, ∑ z ∈ S,
          flow S P ban step d B a (t.take (i + 1)) l x s z) :
    fixed S P ban t l x ≤ (∑ z ∈ S, flow S P ban step d B a t l x s z) +
      (a⁻¹) ^ B * ((∑ z ∈ S, flow S P ban step d B a [] l x s z) +
        ∑ i ∈ Finset.range t.length, ∑ z ∈ S,
          flow S P ban step d B a (t.take (i + 1)) l x s z) := by
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hn (t : List V) : 0 ≤ ∑ z ∈ S, flow S P ban step d B a t l x s z :=
    Finset.sum_nonneg fun z _ ↦ h.flow_nonneg hx hap.le t l s z
  by_cases hs : d s < B
  · exact (ih hs).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn [])) (by positivity)))
  · apply (h.fixed_le_one t l hx).trans
    have hp : 0 ≤ ∑ i ∈ Finset.range t.length, ∑ z ∈ S,
        flow S P ban step d B a (t.take (i + 1)) l x s z :=
      Finset.sum_nonneg fun i _ ↦ hn (t.take (i + 1))
    have he : (∑ z ∈ S, flow S P ban step d B a [] l x s z) = a ^ d s := by
      simp [flow, hx]
    rw [he]
    calc
      (1 : ℝ) = (a⁻¹) ^ B * a^B := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hap.ne')]
      _ ≤ _ := le_add_of_nonneg_of_le (hn t)
        (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ha (le_of_not_gt hs)).trans
          (le_add_of_nonneg_right hp)) (by positivity))

/-- The first crossing may occur at the last step. Prefixes of length
1 through t.length are all included. -/
theorem Bounds.fixed_le_crossing (h : Bounds S P) (hx : x ∈ S) (ha : 1 ≤ a)
    (hs : d s < B) (t l : List V) :
    fixed S P ban t l x ≤ (∑ z ∈ S, flow S P ban step d B a t l x s z) +
      (a⁻¹) ^ B * ∑ i ∈ Finset.range t.length, ∑ z ∈ S,
        flow S P ban step d B a (t.take (i + 1)) l x s z := by
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  induction t generalizing l x s with
  | nil =>
    simpa [fixed, flow, hx] using one_le_pow₀ ha (n := d s)
  | cons g t ih =>
    rw [fixed]
    by_cases hg : g ∈ S \ ban l
    · rw [if_pos hg, flow_sum_cons hs hg, prefix_sum_cons hs hg, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [mul_left_comm ((a⁻¹) ^ B), ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (h.crossing_step (good_sub hu) ha t (g :: l) (ih (good_sub hu) · (g :: l)))
        (h.nonneg x hx g (Finset.mem_sdiff.mp hg).1 u (good_sub hu))
    · rw [if_neg hg]
      have hn (t : List V) : 0 ≤ ∑ z ∈ S, flow S P ban step d B a t l x s z :=
        Finset.sum_nonneg fun z _ ↦ h.flow_nonneg hx hap.le t l s z
      exact add_nonneg (hn _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hn _))

/-- A bound on each endpoint for all prefixes up to n edges yields a
bound on the unweighted mass of all length-n generator lists. -/
theorem Bounds.mass_upper_of_prefix_flows (h : Bounds S P) (hx : x ∈ S)
    (ha : 1 ≤ a) (hs : d s < B) (n : ℕ) (l : List V) {ρ : ℝ}
    (hf : ∀ t : List V, t.length ≤ n → ∀ z ∈ S,
      flow S P ban step d B a t l x s z ≤ ρ ^ t.length) :
    mass S P ban n l x ≤ (S.card : ℝ) ^ n *
      ((S.card : ℝ) * ρ ^ n + (S.card : ℝ) * (a⁻¹) ^ B *
        ∑ i ∈ Finset.range n, ρ ^ (i + 1)) := by
  have hap : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have ht (t : List V) (hn : t.length ≤ n) :
      (∑ z ∈ S, flow S P ban step d B a t l x s z) ≤ (S.card : ℝ) * ρ ^ t.length := by
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S
      (flow S P ban step d B a t l x s) (ρ ^ t.length) (hf t hn)
  apply mass_upper
  intro t hn
  refine (h.fixed_le_crossing (ban := ban) (step := step) hx ha hs t l).trans ?_
  refine add_le_add (by simpa only [hn] using ht t hn.le) ?_
  rw [hn, mul_comm (S.card : ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hlen : (t.take (i + 1)).length = i + 1 := by
    rw [List.length_take, hn, min_eq_left (Finset.mem_range.mp hi)]
  simpa only [hlen] using ht (t.take (i + 1)) (hlen.trans_le (Finset.mem_range.mp hi))

theorem Bounds.mass_upper_of_flow (h : Bounds S P) (hx : x ∈ S)
    (ha : 1 ≤ a) (hs : d s < B) (n : ℕ) (l : List V) {ρ : ℝ}
    (hf : ∀ (t : List V) (z : V), z ∈ S →
      flow S P ban step d B a t l x s z ≤ ρ ^ t.length) :
    mass S P ban n l x ≤ (S.card : ℝ) ^ n *
      ((S.card : ℝ) * ρ ^ n + (S.card : ℝ) * (a⁻¹) ^ B *
        ∑ i ∈ Finset.range n, ρ ^ (i + 1)) :=
  h.mass_upper_of_prefix_flows hx ha hs n l (fun t _ ↦ hf t)

end FunctionFieldLRC.Quadratic.Walk

