import FunctionFieldLRC.LinearProjection
import FunctionFieldLRC.Quadratic.WeightedPath

/-!
# Stopped walks with arbitrary initial density

We allow all of S as intermediate vertices. A dense core will only be
needed for a lower bound. The stopping estimate of Walk.Crossing then
requires just nonnegative entries and a bound on each generator row.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange.DescentFlow

section

variable {V : Type*} [DecidableEq V] (S : Finset V) (P : V → V → V → ℝ)

structure Bounds : Prop where
  nonneg : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, 0 ≤ P x g u
  first : ∀ x ∈ S, ∀ g ∈ S, ∑ u ∈ S, P x g u ≤ 1

/-- History is stored in reverse order. No fresh generator is allowed
to lie in the exclusion set computed from this history. -/
noncomputable def mass (ban : List V → Finset V) : ℕ → List V → V → ℝ
  | 0, _, _ => 1
  | n + 1, l, x => ∑ g ∈ S \ ban l, ∑ u ∈ S,
      P x g u * mass ban n (g :: l) u

variable (ban : List V → Finset V)

noncomputable def fixed : List V → List V → V → ℝ
  | [], _, _ => 1
  | g :: t, l, x =>
    if g ∈ S \ ban l then ∑ u ∈ S, P x g u * fixed t (g :: l) u else 0

theorem mass_eq_sum_fixed (n : ℕ) (l : List V) (x : V) :
    mass S P ban n l x = ∑ t ∈ Walk.tuples S n, fixed S P ban t l x := by
  induction n generalizing l x with
  | zero => simp [mass, Walk.tuples, fixed]
  | succ n ih =>
    rw [mass, Walk.sum_tuples]
    have he : S \ ban l = S.filter (fun g => g ∈ S \ ban l) := by
      ext g
      simp
    rw [he, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : g ∈ S \ ban l
    · simp only [fixed, if_pos hg, ih, Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp [fixed, hg]

variable {S P ban}

theorem Bounds.fixed_le_one (h : Bounds S P) (t l : List V) {x : V} (hx : x ∈ S) :
    fixed S P ban t l x ≤ 1 := by
  induction t generalizing l x with
  | nil => simp [fixed]
  | cons g t ih =>
    rw [fixed]
    split
    next hg =>
      have hgs := (Finset.mem_sdiff.mp hg).1
      calc
        _ ≤ ∑ u ∈ S, P x g u := by
          exact Finset.sum_le_sum fun u hu => mul_le_of_le_one_right
            (h.nonneg x hx g hgs u hu) (ih _ hu)
        _ ≤ _ := h.first x hx g hgs
    next => exact zero_le_one

theorem mass_upper {n : ℕ} {B : ℝ} {l : List V} {x : V}
    (h : ∀ t : List V, t.length = n → fixed S P ban t l x ≤ B) :
    mass S P ban n l x ≤ (S.card : ℝ) ^ n * B := by
  rw [mass_eq_sum_fixed]
  simpa using Finset.sum_le_card_nsmul (Walk.tuples S n) (fun t => fixed S P ban t l x) B
    (fun t ht => h t (Walk.tuples_length S ht))

end

section

variable {V σ : Type*} [DecidableEq V] (S : Finset V) (P : V → V → V → ℝ)
    (ban : List V → Finset V) (step : V → V → V → σ → σ) (d : σ → ℕ) (B : ℕ) (a : ℝ)

noncomputable def flow : List V → List V → V → σ → V → ℝ
  | [], _, x, s, z => if x = z then a ^ d s else 0
  | g :: t, l, x, s, z =>
    if d s < B ∧ g ∈ S \ ban l then
      ∑ u ∈ S, P x g u * flow t (g :: l) u (step x g u s) z
    else 0

end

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
      exact mul_nonneg (h.nonneg x hx g (Finset.mem_sdiff.mp hg.2).1 u hu)
        (ih hu _ _)
    · exact le_rfl

private theorem flow_sum_cons {g : V} {l : List V} (hs : d s < B) (hg : g ∈ S \ ban l)
    (t : List V) :
    (∑ z ∈ S, flow S P ban step d B a (g :: t) l x s z) =
      ∑ u ∈ S, P x g u *
        (∑ z ∈ S, flow S P ban step d B a t (g :: l) u (step x g u s) z) := by
  simp only [flow, if_pos (And.intro hs hg), Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem prefix_sum_cons {g : V} {l : List V} (hs : d s < B) (hg : g ∈ S \ ban l)
    (t : List V) :
    (∑ i ∈ Finset.range (g :: t).length, ∑ z ∈ S,
      flow S P ban step d B a ((g :: t).take (i + 1)) l x s z) =
      ∑ u ∈ S, P x g u *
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
        (h.crossing_step hu ha t (g :: l) (ih hu · (g :: l)))
        (h.nonneg x hx g (Finset.mem_sdiff.mp hg).1 u hu)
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

end FunctionFieldLRC.Quadratic.LinearRange.DescentFlow
