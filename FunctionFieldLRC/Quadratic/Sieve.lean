import FunctionFieldLRC.Quadratic.PrimeProduct

/-!
# An exact finite sieve for the removal lists

The input consists of intersection counts for the prime extensions of
one event. The induction eliminates one forbidden prime at a time.
Different labels may have different lists of available primes.
-/

namespace FunctionFieldLRC.Quadratic

variable {Ω ι : Type*}

noncomputable def restrictAll (E : Finset Ω) (B : ι → Ω → Prop) (T : Finset ι) : Finset Ω := by
  classical
  exact E.filter (fun x => ∀ i ∈ T, B i x)

noncomputable def avoidAll (E : Finset Ω) (B : ι → Ω → Prop) (T : Finset ι) : Finset Ω := by
  classical
  exact E.filter (fun x => ∀ i ∈ T, ¬B i x)

theorem restrictAll_spec {E : Finset Ω} {B : ι → Ω → Prop} {T : Finset ι} {x : Ω} :
    x ∈ restrictAll E B T ↔ x ∈ E ∧ ∀ i ∈ T, B i x := by
  classical
  exact Finset.mem_filter

theorem avoidAll_spec {E : Finset Ω} {B : ι → Ω → Prop} {T : Finset ι} {x : Ω} :
    x ∈ avoidAll E B T ↔ x ∈ E ∧ ∀ i ∈ T, ¬B i x := by
  classical
  exact Finset.mem_filter

theorem avoidance_formula {T : Finset ι} (E : Finset Ω) (B : ι → Ω → Prop) (p : ι → ℝ)
    (h : ∀ U ⊆ T, ((restrictAll E B U).card : ℝ) = E.card * ∏ i ∈ U, p i) :
    ((avoidAll E B T).card : ℝ) = E.card * ∏ i ∈ T, (1 - p i) := by
  classical
  induction T using Finset.induction_on generalizing E with
  | empty =>
    have he : avoidAll E B ∅ = E := by ext; simp [avoidAll_spec]
    simp [he]
  | @insert a T ha ih =>
    let A := E.filter (B a)
    have hA (U : Finset ι) (hu : U ⊆ T) :
        ((restrictAll A B U).card : ℝ) = E.card * p a * ∏ i ∈ U, p i := by
      have he : restrictAll A B U = restrictAll E B (insert a U) := by
        ext x
        simp [restrictAll_spec, A, and_assoc]
      rw [he, h _ (Finset.insert_subset_insert a hu),
          Finset.prod_insert (fun he' => ha (hu he')), mul_assoc]
    have hA₀ : (A.card : ℝ) = E.card * p a := by
      have he : restrictAll A B ∅ = A := by ext; simp [restrictAll_spec]
      simpa only [he, Finset.prod_empty, mul_one] using hA ∅ (Finset.empty_subset _)
    have hsub : avoidAll A B T ⊆ avoidAll E B T := by
      intro x hx
      simp only [avoidAll_spec, A, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    have he : avoidAll E B (insert a T) = avoidAll E B T \ avoidAll A B T := by
      ext x
      simp only [Finset.mem_sdiff, avoidAll_spec, A, Finset.mem_filter, Finset.forall_mem_insert]
      tauto
    have hT := ih E (fun U hu => h U (hu.trans (Finset.subset_insert _ _)))
    have hT' := ih A (fun U hu => by rw [hA₀]; exact hA U hu)
    rw [he, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
        hT, hT', hA₀, Finset.prod_insert ha]
    ring

theorem prime_product {T : Finset ι} {q k : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (w : ι → ℕ)
    (hw : ∀ i ∈ T, 1 ≤ w i ∧ w i ≤ k)
    (hone : (T.filter (fun i => w i = 1)).card ≤ q + 1)
    (hd : ∀ j, 2 ≤ j → j ≤ k → j * (T.filter (fun i => w i = j)).card ≤ q ^ j) :
    1 / (12 * (k : ℝ)) ≤ ∏ i ∈ T, (1 - 1 / (q : ℝ) ^ (w i)) := by
  let a := fun j => (T.filter (fun i => w i = j)).card
  have hmap : ∀ i ∈ T, w i - 1 ∈ Finset.range k := by
    intro i hi
    obtain ⟨hu, hv⟩ := hw i hi
    rw [Finset.mem_range]
    omega
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i => w i - 1) hmap]
  apply (prime_product_layers hq a hone hk hd).trans
  apply le_of_eq
  refine Finset.prod_congr rfl (fun j _ => ?_)
  have he : T.filter (fun i => w i - 1 = j) = T.filter (fun i => w i = j + 1) := by
    apply Finset.filter_congr
    intro i hi
    have := (hw i hi).1
    omega
  rw [he]
  change _ ^ (T.filter (fun i => w i = j + 1)).card = _
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])

theorem prime_sieve {T : Finset ι} {q k : ℕ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (w : ι → ℕ)
    (hw : ∀ i ∈ T, 1 ≤ w i ∧ w i ≤ k)
    (hone : (T.filter (fun i => w i = 1)).card ≤ q + 1)
    (hd : ∀ j, 2 ≤ j → j ≤ k → j * (T.filter (fun i => w i = j)).card ≤ q ^ j)
    (E : Finset Ω) (B : ι → Ω → Prop)
    (h : ∀ U ⊆ T, (restrictAll E B U).card * q ^ (∑ i ∈ U, w i) = E.card) :
    E.card ≤ 12 * k * (avoidAll E B T).card := by
  have hl : ∀ U ⊆ T, ((restrictAll E B U).card : ℝ) =
      E.card * ∏ i ∈ U, (1 / (q : ℝ) ^ (w i)) := by
    intro U hu
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum, mul_one_div]
    exact (eq_div_iff (by positivity)).mpr (by exact_mod_cast h U hu)
  have hprod := mul_le_mul_of_nonneg_left (prime_product hq hk w hw hone hd)
    (Nat.cast_nonneg (α := ℝ) E.card)
  rw [← avoidance_formula E B _ hl, mul_one_div, div_le_iff₀ (by positivity), mul_comm] at hprod
  exact_mod_cast hprod

end FunctionFieldLRC.Quadratic
