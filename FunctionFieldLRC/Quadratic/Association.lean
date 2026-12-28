import Mathlib

/-!
# Positive association for the denominator events in §3

Finite products of linearly ordered coordinate spaces carry the product
mass. It satisfies the lattice identity used by the four functions
theorem. In particular, complements of increasing events are positively
associated. Inclusion-exclusion transports this bound to any finite
model with the same joint hit probabilities.
-/

namespace FunctionFieldLRC.Quadratic.Association

noncomputable section

/-- A probability distribution on a finite sample space. -/
structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Law

variable {Ω Γ κ : Type*} [Fintype Ω] [Fintype Γ] (μ : Law Ω)

def expect (f : Ω → ℝ) : ℝ := ∑ x, μ.mass x * f x

theorem expect_nonneg {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ μ.expect f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (μ.nonneg x) (hf x)

@[simp] theorem expect_one : μ.expect (fun _ ↦ 1) = 1 := by
  simp [expect, μ.total]

open Classical in
def flag (P : Prop) : ℝ := if P then 1 else 0

theorem flag_eq (P : Prop) [Decidable P] : flag P = if P then 1 else 0 := by
  by_cases h : P <;> simp [flag, h]

theorem prod_flag (s : Finset κ) (P : κ → Prop) :
    (∏ i ∈ s, flag (P i)) = flag (∀ i ∈ s, P i) := by
  classical
  simp_rw [flag_eq]
  exact Finset.prod_boole

def prob (E : Ω → Prop) : ℝ := μ.expect fun x ↦ flag (E x)

theorem prob_not (E : Ω → Prop) : μ.prob (fun x ↦ ¬E x) = 1 - μ.prob E := by
  classical
  rw [eq_sub_iff_add_eq]
  unfold prob expect
  rw [← Finset.sum_add_distrib]
  refine Eq.trans ?_ μ.total
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : E x <;> simp [flag, hx]

theorem prob_miss (s : Finset κ) (E : κ → Ω → Prop) :
    μ.prob (fun x ↦ ∀ j ∈ s, ¬ E j x) =
      ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * μ.prob (fun x ↦ ∀ j ∈ t, E j x) := by
  classical
  unfold prob expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := s.powerset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he : flag (∀ j ∈ s, ¬ E j x) =
      ∏ j ∈ s, (1 - flag (E j x)) := by
    rw [← prod_flag]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : E j x <;> simp [flag, hj]
  rw [he, Finset.prod_sub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [prod_flag]
  simp only [Finset.prod_const_one, mul_one]
  ring

/-- The joint hit probabilities determine the probability of no hits. -/
theorem miss_eq (ν : Law Γ) (s : Finset κ) (E : κ → Ω → Prop) (A : κ → Γ → Prop)
    (h : ∀ t ⊆ s, μ.prob (fun x ↦ ∀ j ∈ t, E j x) =
      ν.prob (fun x ↦ ∀ j ∈ t, A j x)) :
    μ.prob (fun x ↦ ∀ j ∈ s, ¬ E j x) = ν.prob (fun x ↦ ∀ j ∈ s, ¬ A j x) := by
  rw [prob_miss, prob_miss]
  exact Finset.sum_congr rfl fun t ht ↦ congrArg (_ * ·) (h t (Finset.mem_powerset.mp ht))

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  (p : (i : ι) → Law (α i))

def product : Law ((i : ι) → α i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ ↦ (p i).nonneg (x i)
  total := by rw [← Fintype.prod_sum (fun i ↦ (p i).mass)]; simp [total]

theorem prob_box (E : (i : ι) → α i → Prop) :
    (product p).prob (fun x ↦ ∀ i, E i (x i)) = ∏ i, (p i).prob (E i) := by
  classical
  unfold prob expect
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_flag]
  simp [product]

variable [∀ i, LinearOrder (α i)]

theorem mass_inf_sup (x y : (i : ι) → α i) :
    (product p).mass x * (product p).mass y =
      (product p).mass (x ⊓ y) * (product p).mass (x ⊔ y) := by
  simp only [product, ← Finset.prod_mul_distrib, Pi.inf_apply, Pi.sup_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases le_total (x i) (y i) with h | h
  · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
  · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, mul_comm]

/-- Two nonnegative decreasing functions of independent coordinates
are positively correlated. -/
theorem association {f g : ((i : ι) → α i) → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hg₀ : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    (product p).expect f * (product p).expect g ≤
      (product p).expect (fun x ↦ f x * g x) := by
  let w := (product p).mass
  have hw : ∀ x, 0 ≤ w x := (product p).nonneg
  unfold expect
  refine le_trans (four_functions_theorem_univ (fun x ↦ w x * f x)
    (fun x ↦ w x * g x) (fun x ↦ w x * (f x * g x)) w
    (fun x ↦ mul_nonneg (hw x) (hf₀ x)) (fun x ↦ mul_nonneg (hw x) (hg₀ x))
    (fun x ↦ mul_nonneg (hw x) (mul_nonneg (hf₀ x) (hg₀ x))) hw ?_) ?_
  · intro x y
    rw [mul_mul_mul_comm, show w x * w y = w (x ⊓ y) * w (x ⊔ y) from mass_inf_sup p x y,
      mul_right_comm (w (x ⊓ y)) (f _ * g _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf inf_le_left) (hg inf_le_right)
      (hg₀ _) (hf₀ _)) (mul_nonneg (hw _) (hw _))
  · simp [w, (product p).total]

/-- The correlation inequality for any finite number of factors. -/
theorem association_prod (s : Finset κ) (f : κ → ((i : ι) → α i) → ℝ)
    (hf₀ : ∀ j ∈ s, ∀ x, 0 ≤ f j x) (hf : ∀ j ∈ s, Antitone (f j)) :
    (∏ j ∈ s, (product p).expect (f j)) ≤
      (product p).expect (fun x ↦ ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hsub := Finset.subset_insert j s
    have h₀ := hf₀ j (Finset.mem_insert_self _ _)
    have h := hf j (Finset.mem_insert_self _ _)
    have hn (x : (i : ι) → α i) : 0 ≤ ∏ l ∈ s, f l x :=
      Finset.prod_nonneg fun l hl ↦ hf₀ l (hsub hl) x
    have hm : Antitone (fun x ↦ ∏ l ∈ s, f l x) :=
      fun _ _ hxy ↦ Finset.prod_le_prod (fun l hl ↦ hf₀ l (hsub hl) _)
        (fun l hl ↦ hf l (hsub hl) hxy)
    simp only [Finset.prod_insert hj]
    exact (mul_le_mul_of_nonneg_left (ih (fun l hl ↦ hf₀ l (hsub hl))
      (fun l hl ↦ hf l (hsub hl))) ((product p).expect_nonneg h₀)).trans
        (association p h₀ hn h hm)

/-- Missing every increasing event is at least as likely as it would
be if the events themselves were independent. -/
theorem miss_all (s : Finset κ) (E : κ → ((i : ι) → α i) → Prop)
    (h : ∀ j ∈ s, Monotone (E j)) :
    (∏ j ∈ s, (1 - (product p).prob (E j))) ≤
      (product p).prob (fun x ↦ ∀ j ∈ s, ¬ E j x) := by
  classical
  simp_rw [← prob_not]
  unfold prob
  let f := fun j x ↦ flag (¬ E j x)
  have hn (j) (_ : j ∈ s) (x) : 0 ≤ f j x := by unfold f flag; split <;> simp
  have hm (j) (hj : j ∈ s) : Antitone (f j) := by
    intro x y hxy
    by_cases hx : E j x
    · have hy : E j y := h j hj hxy hx
      simp [f, flag, hx, hy]
    · simp [f, flag, hx]
      split <;> simp
  simpa only [f, prod_flag] using association_prod p s f hn hm

end Product

section Geometric

/-- A geometric law capped at n. The last point retains the full
probability of the untruncated tail. -/
private def geometricWeight (r : ℝ) (n i : ℕ) : ℝ :=
  r ^ i - if i + 1 ≤ n then r ^ (i + 1) else 0

private theorem geometricWeight_tail (r : ℝ) {n j : ℕ} (hj : j ≤ n) :
    (∑ i : Fin (n + 1), geometricWeight r n i.val * flag (j ≤ i.val)) = r ^ j := by
  let T (i : ℕ) := if i ≤ n then r ^ max j i else 0
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ geometricWeight r n i * flag (j ≤ i))]
  calc
    _ = ∑ i ∈ Finset.range (n + 1), (T i - T (i + 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      by_cases h : j ≤ i
      · simp [T, geometricWeight, hin, flag, h,
          max_eq_right (h.trans (Nat.le_succ _))]
      · have h' : i + 1 ≤ j := by omega
        simp [T, flag, h, hin, h'.trans hj, max_eq_left h', max_eq_left (by omega : i ≤ j)]
    _ = _ := by rw [Finset.sum_range_sub']; simp [T]

def geometric (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Law (Fin (n + 1)) where
  mass i := geometricWeight r n i.val
  nonneg i := by
    unfold geometricWeight
    apply sub_nonneg.mpr
    split
    · exact pow_le_pow_of_le_one hr hr' (Nat.le_succ _)
    · exact pow_nonneg hr _
  total := by simpa [flag] using geometricWeight_tail r (Nat.zero_le n)

theorem prob_geometric {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {n j : ℕ} (hj : j ≤ n) :
    (geometric n hr hr').prob (fun i ↦ j ≤ i.val) = r ^ j :=
  geometricWeight_tail r hj

end Geometric

section Exponents

variable {ι : Type*} [Fintype ι]

/-- If joint hit probabilities are given by weighted coordinatewise
maxima, the probability of no hits is bounded below by the product
of the individual miss probabilities. For denominators the coordinates
are prime valuations and the weights are prime degrees. -/
theorem miss_of_maxima {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (d : ι → ℕ) (e : κ → ι → ℕ) (s : Finset κ) (E : κ → Ω → Prop)
    (h : ∀ t ⊆ s, μ.prob (fun x ↦ ∀ j ∈ t, E j x) =
      r ^ ∑ i, d i * t.sup (fun j ↦ e j i)) :
    (∏ j ∈ s, (1 - μ.prob (E j))) ≤ μ.prob (fun x ↦ ∀ j ∈ s, ¬ E j x) := by
  classical
  let n (i : ι) := s.sup (fun j ↦ e j i)
  let α (i : ι) := Fin (n i + 1)
  let p : (i : ι) → Law (α i) := fun i ↦
    geometric (n i) (pow_nonneg hr (d i)) (pow_le_one₀ hr hr')
  let A (j : κ) (z : (i : ι) → α i) := ∀ i, e j i ≤ (z i).val
  have hm (j : κ) (_ : j ∈ s) : Monotone (A j) := by
    intro x y hxy hA i
    exact (hA i).trans (hxy i)
  have he (t : Finset κ) (ht : t ⊆ s) :
      μ.prob (fun x ↦ ∀ j ∈ t, E j x) = (product p).prob (fun z ↦ ∀ j ∈ t, A j z) := by
    let m (i : ι) := t.sup (fun j ↦ e j i)
    have hm' (i) : m i ≤ n i := Finset.sup_mono ht
    have ha : (fun z ↦ ∀ j ∈ t, A j z) =
        (fun z : (i : ι) → α i ↦ ∀ i, m i ≤ (z i).val) := by
      funext z
      exact propext ⟨fun h₁ i ↦ Finset.sup_le_iff.mpr fun j hj ↦ h₁ j hj i,
        fun h₂ j hj i ↦ Finset.sup_le_iff.mp (h₂ i) j hj⟩
    rw [ha, prob_box p (fun i z ↦ m i ≤ z.val), h t ht, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_mul]
    exact (prob_geometric (pow_nonneg hr (d i)) (pow_le_one₀ hr hr') (hm' i)).symm
  rw [μ.miss_eq (product p) s E A he]
  refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) (miss_all p s A hm)
  intro j hj
  have hs := he {j} (Finset.singleton_subset_iff.mpr hj)
  simpa using congrArg (fun x : ℝ ↦ 1 - x) hs

/-- Equal assigned degrees b give the bound preceding (17). -/
theorem miss_of_maxima_const {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (d : ι → ℕ) (e : κ → ι → ℕ) (s : Finset κ) (E : κ → Ω → Prop)
    (h : ∀ t ⊆ s, μ.prob (fun x ↦ ∀ j ∈ t, E j x) =
      r ^ ∑ i, d i * t.sup (fun j ↦ e j i))
    {b : ℕ} (hb : ∀ j ∈ s, (∑ i, d i * e j i) = b) :
    (1 - r ^ b) ^ s.card ≤ μ.prob (fun x ↦ ∀ j ∈ s, ¬ E j x) := by
  classical
  refine le_trans (le_of_eq ?_) (μ.miss_of_maxima hr hr' d e s E h)
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hs := h {j} (Finset.singleton_subset_iff.mpr hj)
  simpa [hb j hj] using congrArg (fun x : ℝ ↦ 1 - x) hs.symm

end Exponents

section Excess

open Classical in
/-- Uniform conditional laws can be given directly by their finite supports. -/
def uniformOn (T : Finset Ω) (ht : T.Nonempty) : Law Ω where
  mass x := if x ∈ T then (T.card : ℝ)⁻¹ else 0
  nonneg x := by split <;> positivity
  total := by
    rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast ht.card_pos.ne')

theorem expect_uniformOn (T : Finset Ω) (ht : T.Nonempty) (f : Ω → ℝ) :
    (uniformOn T ht).expect f = (∑ x ∈ T, f x) / T.card := by
  classical
  simp only [uniformOn, expect, ite_mul, zero_mul, Fintype.sum_ite_mem, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

theorem prob_uniformOn (T : Finset Ω) (ht : T.Nonempty) (E : Ω → Prop) [DecidablePred E] :
    (uniformOn T ht).prob E = (T.filter E).card / (T.card : ℝ) := by
  rw [prob, expect_uniformOn]
  simp_rw [flag_eq]
  rw [Finset.sum_boole]

/-- The excess above the first success is truncated at zero. -/
theorem expect_excess (s : Finset κ) (E : κ → Ω → Prop) [∀ j x, Decidable (E j x)] :
    μ.expect (fun x ↦ (((s.filter fun j ↦ E j x).card - 1 : ℕ) : ℝ)) =
      (∑ j ∈ s, μ.prob (E j)) - 1 + μ.prob (fun x ↦ ∀ j ∈ s, ¬ E j x) := by
  unfold prob expect
  rw [Finset.sum_comm (s := s), ← μ.total, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum]
  have he : (∑ j ∈ s, flag (E j x)) = ((s.filter fun j ↦ E j x).card : ℝ) := by
    simp_rw [flag_eq]
    exact Finset.sum_boole _ _
  rw [he]
  dsimp only
  by_cases h : ∀ j ∈ s, ¬ E j x
  · have hz : (s.filter fun j ↦ E j x) = ∅ := Finset.filter_eq_empty_iff.mpr (fun j ↦ h j)
    have hh : flag (∀ j ∈ s, ¬ E j x) = 1 := if_pos h
    simp [hz, hh]
  · have hp : 1 ≤ (s.filter fun j ↦ E j x).card := by
      apply Finset.card_pos.mpr
      push Not at h
      obtain ⟨j, hj, he⟩ := h
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩
    rw [Nat.cast_sub hp]
    have hh : flag (∀ j ∈ s, ¬ E j x) = 0 := if_neg h
    simp [hh, mul_sub]

private theorem binomial_aux {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    n * p * (1 - p) ^ n ≤ 1 - (1 - p) ^ n ∧
    n * ((n : ℝ) - 1) * p ^ 2 * (1 - p) ^ n ≤ 2 * (n * p - 1 + (1 - p) ^ n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have ht : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) _
    have hn : (0 : ℝ) ≤ n := by positivity
    have hle := mul_le_of_le_one_right ht (show 1 - p ≤ 1 by linarith)
    rw [Nat.cast_succ, pow_succ]
    constructor
    · linarith only [ih.1, mul_le_mul_of_nonneg_left hle
        (show 0 ≤ ((n : ℝ) + 1) * p by positivity)]
    · linarith only [ih.2, mul_le_mul_of_nonneg_left ih.1 hp,
        mul_le_mul_of_nonneg_left hle (show 0 ≤ ((n : ℝ) + 1) * n * p ^ 2 by positivity)]

private theorem miss_factor {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (h : n * p ≤ 2) : (1 / 128 : ℝ) ≤ (1 - p) ^ n := by
  have hc : 4 * ((n / 4 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (show 4 * (n / 4) ≤ n by omega)
  have hq : (1 / 2 : ℝ) ≤ (1 - p) ^ (n / 4) := by
    have hm := mul_le_mul_of_nonneg_right hc hp
    have he := one_add_mul_le_pow (a := -p) (by linarith) (n / 4)
    rw [← sub_eq_add_neg] at he
    linarith
  have ha : (1 / 2 : ℝ) ≤ 1 - p := by linarith
  refine le_trans ?_ (pow_le_pow_of_le_one (by linarith : 0 ≤ 1 - p)
    (by linarith) (show n ≤ n / 4 * 4 + 3 by omega))
  rw [pow_add, pow_mul]
  exact (show (1 / 128 : ℝ) = (1 / 2) ^ 4 * (1 / 2) ^ 3 by norm_num).trans_le
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) hq 4) (pow_le_pow_left₀ (by norm_num) ha 3)
      (by norm_num) (by positivity))

theorem binomial_excess {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (h : n * p ≤ 2) :
    (n : ℝ) ^ 2 * p ^ 2 ≤ 512 * (n * p - 1 + (1 - p) ^ n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (n : ℝ) ^ 2 / 2 ≤ n * ((n : ℝ) - 1) := by nlinarith
  have hm : 0 ≤ (n : ℝ) - 1 := by linarith
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg p)) (miss_factor hp hp' h)
    (by norm_num) (by positivity)
  linarith only [hprod, (binomial_aux hp (by linarith) n).2]

/-- One equal-numerator group in (17), with an explicit constant. -/
theorem excess_of_maxima_const {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (d : ι → ℕ) (e : κ → ι → ℕ) (s : Finset κ) (E : κ → Ω → Prop)
    [∀ j x, Decidable (E j x)]
    (h : ∀ t ⊆ s, μ.prob (fun x ↦ ∀ j ∈ t, E j x) =
      r ^ ∑ i, d i * t.sup (fun j ↦ e j i))
    {b : ℕ} (hb : ∀ j ∈ s, (∑ i, d i * e j i) = b)
    (hn : 2 ≤ s.card) (hp : r ^ b ≤ 1 / 2) (hsize : s.card * r ^ b ≤ 2) :
    (s.card : ℝ) ^ 2 * (r ^ b) ^ 2 ≤
      512 * μ.expect (fun x ↦ (((s.filter fun j ↦ E j x).card - 1 : ℕ) : ℝ)) := by
  classical
  have hs : (∑ j ∈ s, μ.prob (E j)) = s.card * r ^ b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simpa [hb j hj] using h {j} (Finset.singleton_subset_iff.mpr hj)
  rw [expect_excess, hs]
  exact (binomial_excess hn (pow_nonneg hr _) hp hsize).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (μ.miss_of_maxima_const hr hr' d e s E h hb) _)
      (by norm_num))

end Excess

end Law

end

end FunctionFieldLRC.Quadratic.Association
