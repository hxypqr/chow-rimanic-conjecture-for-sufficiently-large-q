import FunctionFieldLRC.LinearProjection

/-!
# A weighted incidence estimate from the rich-line count

Above an integer threshold t we telescope the excess of the squared
line counts over t². Cauchy's inequality then uses the second moment of
the weights only on the upper tail. The threshold sits just above half
the required weighted incidence count divided by the total weight.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {α β : Type*} {d : ℕ} {A : ℝ}

private theorem mark_tail_cost {x B : ℝ} (hd : d = 3 ∨ d = 4) (hx : 0 < x)
    (hb : 0 ≤ B) (hA : 0 ≤ A) (h : (x + 1) ^ (d + 1) * B ≤ A) :
    2 * A / (x + 1) ^ (d - 1) + ((x + 1) ^ 2 - x ^ 2) * B ≤ 2 * A / x ^ (d - 1) := by
  have h1 : ((x + 1) ^ 2 - x ^ 2) * B ≤ 2 * A / (x + 1) ^ d := by
    refine (mul_le_mul_of_nonneg_right (by linarith : (x + 1) ^ 2 - x ^ 2 ≤
      2 * (x + 1)) hb).trans ?_
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at h
    linarith
  refine (add_le_add_right h1 _).trans ?_
  rcases hd with rfl | rfl
  · norm_num
    field_simp
    linarith only [hA, mul_nonneg hA hx.le, mul_nonneg hA (sq_nonneg x)]
  · norm_num
    field_simp
    linarith only [hA, mul_nonneg hA hx.le, mul_nonneg hA (sq_nonneg x),
      mul_nonneg hA (show 0 ≤ x ^ 3 by positivity)]

private noncomputable def markExcess (L : Finset β) (c : β → ℕ) (t : ℕ) : ℝ :=
  ∑ i ∈ L, if t < c i then (c i : ℝ) ^ 2 - (t : ℝ) ^ 2 else 0

private theorem mark_excess_step (L : Finset β) (c : β → ℕ) (t : ℕ) :
    markExcess L c t = markExcess L c (t + 1) +
      (((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2) * ((L.filter fun i => t + 1 ≤ c i).card : ℝ) := by
  let u := ((t : ℝ) + 1) ^ 2 - (t : ℝ) ^ 2
  have hb : u * ((L.filter fun i => t + 1 ≤ c i).card : ℝ) =
      ∑ i ∈ L, if t + 1 ≤ c i then u else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  unfold markExcess
  rw [hb, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [u]
  rcases lt_trichotomy (c i) (t + 1) with hl | he | hg
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero]
  · rw [he, if_pos (by omega), if_neg (by omega), if_pos le_rfl, zero_add]
    simp
  · rw [if_pos (by omega), if_pos hg, if_pos hg.le, Nat.cast_add, Nat.cast_one]
    ring

private theorem mark_excess_le (L : Finset β) (c : β → ℕ)
    (hd : d = 3 ∨ d = 4) (hA : 0 ≤ A)
    (ht : ∀ u : ℕ, (u : ℝ) ^ (d + 1) * ((L.filter fun i => u ≤ c i).card : ℝ) ≤ A)
    (s t : ℕ) (hc : ∀ i ∈ L, c i ≤ t + s) (hp : 0 < t) :
    markExcess L c t ≤ 2 * A / (t : ℝ) ^ (d - 1) := by
  induction s generalizing t with
  | zero =>
    have he : markExcess L c t = 0 := by
      exact Finset.sum_eq_zero fun i hi => if_neg (by have := hc i hi; omega)
    rw [he]
    positivity
  | succ s ih =>
    rw [mark_excess_step]
    have hu := ih (t + 1) (fun i hi => by have := hc i hi; omega) (by omega)
    have h := ht (t + 1)
    rw [Nat.cast_add, Nat.cast_one] at hu h
    exact (add_le_add_left hu _).trans (mark_tail_cost hd (by positivity)
      (by positivity) hA h)

private theorem mark_square_tail (L : Finset β) (c : β → ℕ) (N t : ℕ)
    (hd : d = 3 ∨ d = 4) (hA : 0 ≤ A)
    (ht : ∀ u : ℕ, (u : ℝ) ^ (d + 1) * ((L.filter fun i => u ≤ c i).card : ℝ) ≤ A)
    (hc : ∀ i ∈ L, c i ≤ N) (hp : 0 < t) :
    (∑ i ∈ L.filter (fun i => t ≤ c i), (c i : ℝ) ^ 2) ≤ 3 * A / (t : ℝ) ^ (d - 1) := by
  have he := mark_excess_le L c hd hA ht N t
    (fun i hi => (hc i hi).trans (Nat.le_add_left _ _)) hp
  have hu : (t : ℝ) ^ 2 * ((L.filter fun i => t ≤ c i).card : ℝ) ≤
      A / (t : ℝ) ^ (d - 1) := by
    rw [le_div_iff₀ (by positivity), mul_right_comm, ← pow_add,
      show 2 + (d - 1) = d + 1 by omega]
    exact ht t
  have hw : (∑ i ∈ L.filter (fun i => t ≤ c i), (c i : ℝ) ^ 2) =
      markExcess L c t + (t : ℝ) ^ 2 * ((L.filter fun i => t ≤ c i).card : ℝ) := by
    unfold markExcess
    rw [mul_comm ((t : ℝ) ^ 2), ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (c i) t with h | h | h
    · simp [h.not_ge, h.not_gt]
    · simp [h]
    · simp [h, h.le]
  rw [hw]
  refine (add_le_add he hu).trans_eq ?_
  rw [← add_div]
  ring

private theorem mark_upper_tail (L : Finset β) (c : β → ℕ) (p : β → ℝ) {M : ℝ}
    (hp : ∀ i ∈ L, 0 ≤ p i) (hM : M ≤ ∑ i ∈ L, p i * (c i : ℝ)) (u : ℕ)
    (hu : 2 * (∑ i ∈ L, p i) * (u : ℝ) ≤ M) :
    M ≤ 2 * ∑ i ∈ L.filter (fun i => u + 1 ≤ c i), p i * (c i : ℝ) := by
  have h : M ≤ (u : ℝ) * (∑ i ∈ L, p i) +
      ∑ i ∈ L.filter (fun i => u + 1 ≤ c i), p i * (c i : ℝ) := by
    refine hM.trans ?_
    rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hs : u + 1 ≤ c i
    · rw [if_pos hs]
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hp i hi))
    · rw [if_neg hs, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show c i ≤ u by omega)) (hp i hi)
  linarith only [h, hu]

private theorem mark_cauchy (L : Finset β) (c : β → ℕ) (p : β → ℝ) (N t : ℕ)
    (hd : d = 3 ∨ d = 4) (hA : 0 ≤ A)
    (ht : ∀ u : ℕ, (u : ℝ) ^ (d + 1) * ((L.filter fun i => u ≤ c i).card : ℝ) ≤ A)
    (hc : ∀ i ∈ L, c i ≤ N) (hp : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (hu : M ≤ 2 * ∑ i ∈ L.filter (fun i => t ≤ c i), p i * (c i : ℝ)) :
    M ^ 2 * (t : ℝ) ^ (d - 1) ≤ 12 * (∑ i ∈ L, (p i) ^ 2) * A := by
  let U := L.filter (fun i => t ≤ c i)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq U p (fun i => (c i : ℝ))
  have h2 : (∑ i ∈ U, (p i) ^ 2) ≤ ∑ i ∈ L, (p i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h3 := mark_square_tail L c N t hd hA ht hc hp
  have h4 := h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
  have h5 := pow_le_pow_left₀ hM hu 2
  rw [mul_pow] at h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
  refine (mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ (t : ℝ) ^ (d - 1))).trans_eq ?_
  field_simp
  ring

private theorem mark_kakeya_finish {m N T S C q t : ℝ}
    (hd : d = 3 ∨ d = 4) (hC : 1 ≤ C) (hq : 1 ≤ q)
    (hm : 0 < m) (hN : 0 < N) (hT : 0 < T) (hS : 0 ≤ S)
    (hchoice : m * N ≤ 2 * T * t) (hsq : (m * N) ^ 2 * t ^ (d - 1) ≤ 12 * S * (C * q ^ d * N)) :
    (m * N) ^ d * m ≤ 10 ^ 10 * C * q ^ d * T ^ (d - 1) * S := by
  apply le_of_mul_le_mul_right _ hN
  calc
    (m * N) ^ d * m * N = (m * N) ^ 2 * (m * N) ^ (d - 1) := by
      rw [← pow_add, show 2 + (d - 1) = d + 1 by omega, pow_succ, mul_assoc]
    _ ≤ (m * N) ^ 2 * (2 * T * t) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hchoice _) (sq_nonneg _)
    _ = ((m * N) ^ 2 * t ^ (d - 1)) * (2 * T) ^ (d - 1) := by
      rw [mul_pow (2 * T) t]
      ring
    _ ≤ (12 * S * (C * q ^ d * N)) * (2 * T) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (12 * (2 : ℝ) ^ (d - 1)) * (C * q ^ d * T ^ (d - 1) * S * N) := by
      rw [mul_pow 2 T]
      ring
    _ ≤ 10 ^ 10 * (C * q ^ d * T ^ (d - 1) * S * N) :=
      mul_le_mul_of_nonneg_right (by rcases hd with rfl | rfl <;> norm_num) (by positivity)
    _ = _ := by ring

/-- The weak unweighted rich-line bound implies the required weighted estimate. -/
theorem mark_kakeya (Y : Finset α) (L : Finset β) (Inc : β → α → Prop)
    [∀ i x, Decidable (Inc i x)] (p : β → ℝ) {d : ℕ} {m q C : ℝ}
    (hd : d = 3 ∨ d = 4) (hq : 1 ≤ q) (hC : 1 ≤ C) (hp : ∀ i ∈ L, 0 ≤ p i)
    (hm : 0 < m) (hy : ∀ x ∈ Y, m ≤ ∑ i ∈ L, if Inc i x then p i else 0)
    (ht : ∀ t : ℕ, (t : ℝ) ^ (d + 1) *
      ((L.filter fun i => t ≤ (Y.filter (Inc i)).card).card : ℝ) ≤ C * q ^ d * Y.card) :
    (m * Y.card) ^ d * m ≤ 10 ^ 10 * C * q ^ d * (∑ i ∈ L, p i) ^ (d - 1) *
      (∑ i ∈ L, (p i) ^ 2) := by
  let c := fun i => (Y.filter (Inc i)).card
  let T := ∑ i ∈ L, p i
  let M := m * Y.card
  have hT : 0 ≤ T := Finset.sum_nonneg hp
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · have hd0 : d ≠ 0 := by omega
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, zero_pow hd0, zero_mul]
    positivity
  have hN : 0 < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  obtain ⟨x, hx⟩ := hY
  have hT' : 0 < T := by
    refine hm.trans_le ((hy x hx).trans (Finset.sum_le_sum fun i hi => ?_))
    split
    · exact le_rfl
    · exact hp i hi
  have hM : 0 ≤ M := mul_nonneg hm.le hN.le
  have hInc : M ≤ ∑ i ∈ L, p i * (c i : ℝ) := by
    have h := Finset.sum_le_sum hy
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.sum_comm] at h
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  let u := ⌊M / (2 * T)⌋₊
  have hu : 2 * T * (u : ℝ) ≤ M := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hv : M ≤ 2 * T * ((u + 1 : ℕ) : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hmass := mark_upper_tail L c p hp hInc u hu
  have hc : ∀ i ∈ L, c i ≤ Y.card := fun _ _ => Finset.card_filter_le _ _
  have hs := mark_cauchy L c p Y.card (u + 1) hd
    (show 0 ≤ C * q ^ d * Y.card by positivity) ht hc (by omega) hM hmass
  exact mark_kakeya_finish hd hC hq hm hN hT' (by positivity) hv hs

end FunctionFieldLRC.Quadratic.LinearRange
