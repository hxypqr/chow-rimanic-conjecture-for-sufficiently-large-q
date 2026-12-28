import FunctionFieldLRC.LinearProjection

/-!
# Selecting many typical centers with many good neighbors

The center distribution has a density cap relative to the original
family. We bound the mass of exceptional centers by interchanging the
weighted center sum and the unweighted neighbor sum.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {α : Type*} {n : ℕ}

open Classical in
noncomputable def markLoss (C : Finset α) (ν : α → ℝ) (P : α → Prop) : ℝ :=
  ∑ f ∈ C, if P f then 0 else ν f

theorem markLoss_and (C : Finset α) (ν : α → ℝ) (P Q : α → Prop)
    (hn : ∀ f, 0 ≤ ν f) :
    markLoss C ν (fun f => P f ∧ Q f) ≤ markLoss C ν P + markLoss C ν Q := by
  classical
  unfold markLoss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases hp : P f <;> by_cases hq : Q f <;> simp [hp, hq, hn f]

theorem markLoss_mean (C : Finset α) (ν w : α → ℝ) (t : ℝ)
    (hn : ∀ f, 0 ≤ ν f) (hw : ∀ f ∈ C, 0 ≤ w f)
    (he : (∑ f ∈ C, ν f * w f) = t) :
    markLoss C ν (fun f => w f ≤ 10 ^ 14 * t) ≤ 1 / 10 ^ 14 := by
  classical
  by_cases ht : 0 < t
  · have h : markLoss C ν (fun f => w f ≤ 10 ^ 14 * t) * (10 ^ 14 * t) ≤ t := by
      refine le_trans ?_ he.le
      unfold markLoss
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun f hf => ?_
      split
      · rw [zero_mul]
        exact mul_nonneg (hn f) (hw f hf)
      · rename_i h
        exact mul_le_mul_of_nonneg_left (not_le.mp h).le (hn f)
    exact (le_of_mul_le_mul_right (h.trans_eq (by field_simp)) (by positivity))
  have ht' := (Finset.sum_nonneg fun f hf => mul_nonneg (hn f) (hw f hf)).trans_eq he
  have hz := le_antisymm (not_lt.mp ht) ht'
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun f hf => mul_nonneg (hn f) (hw f hf))).mp (he.trans hz)
  unfold markLoss
  refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) (by norm_num)
  intro f hf
  rcases mul_eq_zero.mp (hzero f hf) with h | h
  · simp [h]
  · simp [h, hz]

open Classical in
private theorem markLoss_sparse (C : Finset α) (ν : α → ℝ) (V : α → Prop)
    (hn : 0 < n) (hc : ∀ f ∈ C, ν f * n ≤ 10000)
    (hv : 10 ^ 6 * (C.filter fun f => ¬ V f).card ≤ n) :
    markLoss C ν V ≤ 1 / 100 := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv' : (10 : ℝ) ^ 6 * ((C.filter fun f => ¬ V f).card : ℝ) ≤ (n : ℝ) :=
    by exact_mod_cast hv
  have he : markLoss C ν V = ∑ f ∈ C.filter (fun f => ¬ V f), ν f := by
    rw [markLoss, Finset.sum_filter]
    simp
  rw [he]
  apply le_of_mul_le_mul_right _ hn'
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun f hf => hc f (Finset.mem_filter.mp hf).1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith only [hv']

open Classical in
private theorem markLoss_pairs (C : Finset α) (ν : α → ℝ) (Q : α → α → Prop)
    (hn : 0 < n) (hc : C.card ≤ n) (hν : ∀ f, 0 ≤ ν f)
    (hq : ∀ x ∈ C, markLoss C ν (fun f => Q f x) ≤ 1 / 10000) :
    markLoss C ν (fun f => 100 * (C.filter fun x => ¬ Q f x).card ≤ n) ≤ 1 / 100 := by
  classical
  let A := fun f => C.filter fun x => ¬ Q f x
  have hs : (∑ f ∈ C, ν f * (A f).card) ≤ (n : ℝ) / 10000 := by
    have he : (∑ f ∈ C, ν f * (A f).card) = ∑ x ∈ C, markLoss C ν (fun f => Q f x) := by
      unfold markLoss
      rw [Finset.sum_comm (s := C) (f := fun x f => if Q f x then (0 : ℝ) else ν f)]
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold A
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      simp
    rw [he]
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [show (C.card : ℝ) ≤ n by exact_mod_cast hc]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_right _ hn'
  calc
    _ ≤ 100 * (∑ f ∈ C, ν f * (A f).card) := by
      unfold markLoss
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      split
      · rw [zero_mul]
        exact mul_nonneg (by norm_num) (mul_nonneg (hν f) (by positivity))
      · rename_i h
        have ht : (n : ℝ) ≤ 100 * ((A f).card : ℝ) := by exact_mod_cast (not_le.mp h).le
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ht (hν f)
    _ ≤ _ := by linarith only [hs]

open Classical in
private theorem markLoss_select (C : Finset α) (ν : α → ℝ) (P : α → Prop) [DecidablePred P]
    (hs : ∑ f ∈ C, ν f = 1) (hc : ∀ f ∈ C, ν f * n ≤ 10000)
    (hp : markLoss C ν P ≤ 1 / 2) :
    n ≤ 100000 * (C.filter P).card := by
  classical
  have he : (∑ f ∈ C.filter P, ν f) + markLoss C ν P = 1 := by
    rw [markLoss, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun f _ => ?_).trans hs
    by_cases h : P f <;> simp [h]
  have hhalf : (1 : ℝ) / 2 ≤ ∑ f ∈ C.filter P, ν f := by linarith
  have hb : 1 / 2 * (n : ℝ) ≤ ∑ _ ∈ C.filter P, (10000 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun f hf => hc f (Finset.mem_filter.mp hf).1
  rw [Finset.sum_const, nsmul_eq_mul] at hb
  have h : (n : ℝ) ≤ 100000 * ((C.filter P).card : ℝ) := by
    linarith only [hb, Nat.cast_nonneg (α := ℝ) (C.filter P).card]
  exact_mod_cast h

open Classical in
theorem mark_selector (C : Finset α) (ν : α → ℝ)
    (A : α → α → Prop) (V L P : α → Prop) (Q : α → α → Prop)
    (hn : 0 < n) (hc : C.card ≤ n)
    (hν : ∀ f, 0 ≤ ν f) (hs : ∑ f ∈ C, ν f = 1)
    (hb : ∀ f ∈ C, ν f * n ≤ 10000)
    (ha : ∀ f ∈ C, n ≤ 10 * (C.filter (A f)).card)
    (hv : 10 ^ 6 * (C.filter fun f => ¬ V f).card ≤ n)
    (hl : 10000 * (C.filter fun f => ¬ L f).card ≤ n)
    (hp : markLoss C ν P ≤ 1 / 100)
    (hq : ∀ x ∈ C, markLoss C ν (fun f => Q f x) ≤ 1 / 10000) :
    ∃ G ⊆ C, n ≤ 100000 * G.card ∧ ∀ f ∈ G, V f ∧ P f ∧
      n ≤ 20 * (C.filter fun x => A f x ∧ V x ∧ L x ∧ Q f x).card := by
  classical
  let U := fun f => C.filter fun x => ¬ Q f x
  let R := fun f => 100 * (U f).card ≤ n
  let G := C.filter fun f => V f ∧ P f ∧ R f
  have hr : markLoss C ν R ≤ 1 / 100 := markLoss_pairs C ν Q hn hc hν hq
  have hg : n ≤ 100000 * G.card := by
    refine markLoss_select C ν (fun f => V f ∧ P f ∧ R f) hs hb ?_
    refine (markLoss_and C ν V (fun f => P f ∧ R f) hν).trans ?_
    have hm := markLoss_sparse C ν V hn hb hv
    linarith only [hm, hp, hr, markLoss_and C ν P R hν]
  refine ⟨G, Finset.filter_subset _ _, hg, ?_⟩
  intro f hf
  obtain ⟨hf, hV, hP, hR⟩ := Finset.mem_filter.mp hf
  refine ⟨hV, hP, ?_⟩
  let T := C.filter fun x => A f x ∧ V x ∧ L x ∧ Q f x
  let B := C.filter fun x => ¬ V x
  let E := C.filter fun x => ¬ L x
  have hsub : C.filter (A f) ⊆ T ∪ B ∪ E ∪ U f := by
    intro x hx
    obtain ⟨hx, hax⟩ := Finset.mem_filter.mp hx
    simp only [T, B, E, U, Finset.mem_union, Finset.mem_filter, hx, hax, true_and]
    tauto
  have hh := Finset.card_le_card hsub
  have h1 := Finset.card_union_le T B
  have h2 := Finset.card_union_le (T ∪ B) E
  have h3 := Finset.card_union_le (T ∪ B ∪ E) (U f)
  have h4 := ha f hf
  change 100 * (U f).card ≤ n at hR
  change 10 ^ 6 * B.card ≤ n at hv
  change 10000 * E.card ≤ n at hl
  change n ≤ 20 * T.card
  omega

end FunctionFieldLRC.Quadratic.LinearRange
