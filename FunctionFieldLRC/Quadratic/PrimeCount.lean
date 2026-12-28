import FunctionFieldLRC.Quadratic.Upper

/-!
# Prime counts for the denominator model

Each monic irreducible of degree j divides X^(q^j) - X. Comparing degrees
of the product gives the count without assuming a formula for the number
of irreducibles. In the homogeneous chart the point at infinity contributes
one extra prime of assigned degree one, represented by the constant 1.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial

variable {F : Type*} [Field F] [Fintype F] {p : F[X]} {j : ℕ} {S : Finset F[X]}

/-- The residue field at a degree-j prime has q^j elements. -/
theorem irreducible_dvd_frobenius (hp : Irreducible p) (hd : p.natDegree = j) :
    p ∣ (X ^ (Fintype.card F) ^ j - X : F[X]) := by
  letI : Fact (Irreducible p) := ⟨hp⟩
  letI : Module.Finite F (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  letI : Finite (AdjoinRoot p) := Module.finite_of_finite F
  letI : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot p) = Fintype.card F ^ j := by
    rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hp.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, hd]
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_pow, ← hcard, FiniteField.pow_card, sub_self]

/-- The count applies to any finite subset of the degree-j monic irreducibles. -/
theorem card_monic_irreducibles_mul_le (hj : 1 ≤ j)
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ p.natDegree = j) :
    S.card * j ≤ Fintype.card F ^ j := by
  classical
  have hd : (∏ p ∈ S, p) ∣ (X ^ (Fintype.card F) ^ j - X : F[X]) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hne
      obtain ⟨hpm, hpi, _⟩ := hS p hp
      obtain ⟨hqm, hqi, _⟩ := hS q hq
      exact hpi.coprime_iff_not_dvd.mpr (fun h =>
        hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h)))
    · intro p hp
      exact irreducible_dvd_frobenius (hS p hp).2.1 (hS p hp).2.2
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hj' : j ≠ 0 := by omega
  have hdeg := natDegree_le_of_dvd hd (FiniteField.X_pow_card_pow_sub_X_ne_zero F hj' hq)
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hj' hq,
    natDegree_prod_of_monic S (fun p => p) (fun p hp => (hS p hp).1)] at hdeg
  calc
    S.card * j = ∑ _p ∈ S, j := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ p ∈ S, p.natDegree := Finset.sum_congr rfl fun p hp => (hS p hp).2.2.symm
    _ ≤ _ := hdeg

/-- At assigned degree one there is one further homogeneous prime, Y. -/
def IsHomogeneousPrime (j : ℕ) (p : F[X]) : Prop :=
  (p.Monic ∧ Irreducible p ∧ p.natDegree = j) ∨ (j = 1 ∧ p = 1)

theorem card_homogeneous_primes_mul_le (hj : 1 ≤ j)
    (hS : ∀ p ∈ S, IsHomogeneousPrime j p) :
    S.card * j ≤ Fintype.card F ^ j + if j = 1 then 1 else 0 := by
  classical
  by_cases h1 : (1 : F[X]) ∈ S
  · have he : j = 1 := by
      rcases hS 1 h1 with ⟨_, hi, _⟩ | ⟨he, _⟩
      · exact (hi.not_isUnit isUnit_one).elim
      · exact he
    have h : (S.erase 1).card * j ≤ Fintype.card F ^ j := by
      apply card_monic_irreducibles_mul_le hj
      intro p hp
      obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
      exact (hS p hp).resolve_right (fun e => hne e.2)
    rw [Finset.card_erase_of_mem h1, he, mul_one] at h
    rw [he, mul_one, if_pos rfl]
    omega
  · have h : S.card * j ≤ Fintype.card F ^ j := by
      apply card_monic_irreducibles_mul_le hj
      intro p hp
      exact (hS p hp).resolve_right (fun e => h1 (e.2 ▸ hp))
    exact h.trans (Nat.le_add_right _ _)

/-- Canonical finite set of projective primes of assigned degree j. -/
noncomputable def homogeneousPrimes (F : Type*) [Field F] [Fintype F] (j : ℕ) : Finset F[X] := by
  classical
  exact (standardCover F j).filter (IsHomogeneousPrime j)

@[simp] theorem mem_homogeneousPrimes : p ∈ homogeneousPrimes F j ↔ IsHomogeneousPrime j p := by
  classical
  rw [homogeneousPrimes, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rw [mem_standardCover]
  rcases h with ⟨hm, _, hd⟩ | ⟨rfl, rfl⟩
  · exact ⟨hm, hd.le⟩
  · simp

/-- At degree j the sum of single-prime probabilities is bounded by
1/j plus the possible contribution of infinity. -/
theorem homogeneous_prime_mass_le (hj : 1 ≤ j)
    (hS : ∀ p ∈ S, IsHomogeneousPrime j p) :
    (S.card : ℝ) / (Fintype.card F : ℝ) ^ j ≤
      (j : ℝ)⁻¹ + if j = 1 then 1 else 0 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hq' : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq
  have h := card_homogeneous_primes_mul_le hj hS
  by_cases h1 : j = 1
  · subst j
    simp only [mul_one, pow_one, if_true] at h
    norm_num
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card F)).mpr
    have : (S.card : ℝ) ≤ Fintype.card F + 1 := by exact_mod_cast h
    linarith
  · rw [if_neg h1, Nat.add_zero] at h
    rw [if_neg h1, add_zero, ← one_div]
    have hj' : (0 : ℝ) < j := by positivity
    rw [div_le_div_iff₀ (by positivity) hj', one_mul]
    exact_mod_cast h

/-- A sum over any finite set of positive degrees, with the contribution
of the point at infinity charged only once. -/
theorem sum_prime_mass_le (T : ℕ → Finset F[X]) (I : Finset ℕ)
    (hI : ∀ j ∈ I, 1 ≤ j) (hT : ∀ j ∈ I, ∀ p ∈ T j, IsHomogeneousPrime j p) :
    (∑ j ∈ I, ((T j).card : ℝ) / (Fintype.card F : ℝ) ^ j) ≤
      (∑ j ∈ I, (j : ℝ)⁻¹) + 1 := by
  apply (Finset.sum_le_sum (s := I)
    (fun j hj => homogeneous_prime_mass_le (hI j hj) (hT j hj))).trans
  rw [Finset.sum_add_distrib]
  apply add_le_add le_rfl
  simp only [Finset.sum_ite_eq']
  split <;> norm_num

/-- The first reciprocal-prime estimate in Section 2. -/
theorem sum_prime_mass_le_log (T : ℕ → Finset F[X]) (n : ℕ)
    (hT : ∀ j ∈ Finset.Icc 1 n, ∀ p ∈ T j, IsHomogeneousPrime j p) :
    (∑ j ∈ Finset.Icc 1 n, ((T j).card : ℝ) / (Fintype.card F : ℝ) ^ j) ≤
      2 + Real.log n := by
  apply (sum_prime_mass_le T _ (fun _ hj => (Finset.mem_Icc.mp hj).1) hT).trans
  have hh := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  linarith

/-- A degree band (n/2,n] has total prime mass at most two. -/
theorem sum_prime_mass_dyadic (T : ℕ → Finset F[X]) (n : ℕ)
    (hT : ∀ j ∈ Finset.Ioc (n / 2) n, ∀ p ∈ T j, IsHomogeneousPrime j p) :
    (∑ j ∈ Finset.Ioc (n / 2) n, ((T j).card : ℝ) / (Fintype.card F : ℝ) ^ j) ≤ 2 := by
  have hmin (j : ℕ) (hj : j ∈ Finset.Ioc (n / 2) n) : n / 2 + 1 ≤ j :=
    (Finset.mem_Ioc.mp hj).1
  apply (sum_prime_mass_le T _ (fun j hj => by have := hmin j hj; omega) hT).trans
  have h : (∑ j ∈ Finset.Ioc (n / 2) n, (j : ℝ)⁻¹) ≤ 1 := by
    calc
      _ ≤ ∑ _j ∈ Finset.Ioc (n / 2) n, ((n / 2 + 1 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hmin j hj)
      _ ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, ← div_eq_mul_inv]
        apply (div_le_one (by positivity)).mpr
        exact_mod_cast (show n - n / 2 ≤ n / 2 + 1 by omega)
  linarith

private theorem geometric_half_sum (n : ℕ) :
    (∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

/-- The second reciprocal-prime sum is uniformly bounded, including infinity. -/
theorem sum_prime_mass_sq_le (T : ℕ → Finset F[X]) (n : ℕ)
    (hT : ∀ j ∈ Finset.Icc 1 n, ∀ p ∈ T j, IsHomogeneousPrime j p) :
    (∑ j ∈ Finset.Icc 1 n, ((T j).card : ℝ) / ((Fintype.card F : ℝ) ^ j) ^ 2) ≤ 2 := by
  have hq : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 n, 2 * (1 / 2 : ℝ) ^ j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hx : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hmass : ((T j).card : ℝ) / (Fintype.card F : ℝ) ^ j ≤ 2 := by
        apply (homogeneous_prime_mass_le hj1 (hT j hj)).trans
        have hi : (j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
        split <;> linarith
      rw [sq, ← div_div, div_eq_mul_one_div]
      apply mul_le_mul hmass _ (by positivity) (by norm_num)
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hq _)
    _ ≤ 2 := by
      rw [← Finset.mul_sum, geometric_half_sum]
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]

private theorem log_avoidance_lower {x : ℝ} (hx : x ≤ 1 / 2) :
    -(x + 2 * x ^ 2) ≤ Real.log (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have hbound : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
  linarith

/-- An explicit version of the product estimate in Section 2. -/
theorem prime_avoidance_product_lower (T : ℕ → Finset F[X]) {n : ℕ} (hn : 1 ≤ n)
    (hT : ∀ j ∈ Finset.Icc 1 n, ∀ p ∈ T j, IsHomogeneousPrime j p) :
    Real.exp (-6) / n ≤ ∏ j ∈ Finset.Icc 1 n,
      (1 - 1 / (Fintype.card F : ℝ) ^ j) ^ (T j).card := by
  let q : ℝ := Fintype.card F
  have hq : 2 ≤ q := by
    unfold q
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hx (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : 1 / q ^ j ≤ 1 / 2 := by
    have hp : q ^ 1 ≤ q ^ j :=
      pow_le_pow_right₀ (by linarith) (Finset.mem_Icc.mp hj).1
    rw [pow_one] at hp
    exact one_div_le_one_div_of_le (by norm_num) (hq.trans hp)
  calc
    _ = Real.exp (-6 - Real.log n) := by
      rw [Real.exp_sub, Real.exp_log (by positivity : (0 : ℝ) < n)]
    _ ≤ Real.exp (∑ j ∈ Finset.Icc 1 n,
        ((T j).card : ℝ) * Real.log (1 - 1 / q ^ j)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ j ∈ Finset.Icc 1 n,
            -(((T j).card : ℝ) / q ^ j + 2 * (((T j).card : ℝ) / (q ^ j) ^ 2)) := by
          rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          unfold q
          linarith [sum_prime_mass_le_log T n hT, sum_prime_mass_sq_le T n hT]
        _ ≤ _ := by
          refine Finset.sum_le_sum fun j hj => ?_
          apply le_trans _ (mul_le_mul_of_nonneg_left (log_avoidance_lower (hx j hj))
            (Nat.cast_nonneg (T j).card))
          apply le_of_eq
          ring
    _ = _ := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hp : 0 < 1 - 1 / q ^ j := by linarith [hx j hj]
      rw [Real.exp_nat_mul, Real.exp_log hp]

end FunctionFieldLRC.Quadratic
