import FunctionFieldLRC.Quadratic.Walk

/-! # Averaging fixed generator lists with adaptive exclusions -/

namespace FunctionFieldLRC.Quadratic.Walk

variable {V : Type*} [DecidableEq V] (S : Finset V) (P : V → V → V → ℝ)
  (ban : List V → Finset V)

def tuples : ℕ → Finset (List V)
  | 0 => {[]}
  | n+1 => S.biUnion (fun g => (tuples n).image (List.cons g))

theorem sum_tuples (n : ℕ) (f : List V → ℝ) :
    ∑ t ∈ tuples S (n+1), f t = ∑ g ∈ S, ∑ t ∈ tuples S n, f (g :: t) := by
  rw [tuples, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun g _ =>
      Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro g _ h _ hne
    refine Finset.disjoint_left.mpr fun l hl hl' => hne ?_
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨v, _, he⟩ := Finset.mem_image.mp hl'
    exact (List.cons.inj he).1.symm

@[simp] theorem tuples_card (n : ℕ) : (tuples S n).card = S.card ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    have h := sum_tuples S n (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ih] at h
    rw [pow_succ']
    exact_mod_cast h

theorem tuples_length {n : ℕ} {t : List V} (ht : t ∈ tuples S n) :
    t.length = n := by
  induction n generalizing t with
  | zero => simp_all [tuples]
  | succ n ih =>
    rw [tuples] at ht
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    simp [ih hu]

noncomputable def fixed : List V → List V → V → ℝ
  | [], _, _ => 1
  | g :: t, l, x =>
    if g ∈ S \ ban l then ∑ u ∈ good S P, P x g u * fixed t (g :: l) u else 0

theorem mass_eq_sum_fixed (n : ℕ) (l : List V) (x : V) :
    mass S P ban n l x = ∑ t ∈ tuples S n, fixed S P ban t l x := by
  induction n generalizing l x with
  | zero => simp [mass, tuples, fixed]
  | succ n ih =>
    rw [mass, sum_tuples]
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
        _ ≤ ∑ u ∈ good S P, P x g u := by
          exact Finset.sum_le_sum fun u hu => mul_le_of_le_one_right
            (h.nonneg x hx g hgs u (good_sub hu)) (ih _ (good_sub hu))
        _ ≤ ∑ u ∈ S, P x g u :=
          Finset.sum_le_sum_of_subset_of_nonneg good_sub
            (fun u hu _ => h.nonneg x hx g hgs u hu)
        _ ≤ _ := h.first x hx g hgs
    next => exact zero_le_one

theorem mass_upper {n : ℕ} {B : ℝ} {l : List V} {x : V}
    (h : ∀ t : List V, t.length = n → fixed S P ban t l x ≤ B) :
    mass S P ban n l x ≤ (S.card : ℝ) ^ n * B := by
  rw [mass_eq_sum_fixed]
  simpa using Finset.sum_le_card_nsmul (tuples S n) (fun t => fixed S P ban t l x) B
    (fun t ht => h t (tuples_length S ht))

end FunctionFieldLRC.Quadratic.Walk
