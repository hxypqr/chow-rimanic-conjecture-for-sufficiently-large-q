import FunctionFieldLRC.Quadratic.PrimeSupport

/-!
# A finite Euler product bound for monic divisors

Removing one prime from every divisible term reduces the degree bound.
The terms not divisible by that prime use a smaller support. The two
finite inductions give the geometric factor without any infinite sums.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {S T : Finset F[X]} {f P : F[X]} {a : ℝ}

private theorem divisor_weight_lt_one (ha : 1 < a) (hp : Irreducible P) :
    1 / a ^ (15 * P.natDegree) < 1 := by
  have h : 1 < a ^ (15 * P.natDegree) :=
    one_lt_pow₀ ha (Nat.mul_pos (by decide) hp.natDegree_pos).ne'
  exact (div_lt_one (by linarith : 0 < a ^ (15 * P.natDegree))).mpr h

private theorem geometric_step {x : ℝ} (hx : x < 1) (C : ℝ) :
    x * ((1 - x)⁻¹ * C) + C = (1 - x)⁻¹ * C := by
  have h := mul_inv_cancel₀ (sub_pos.mpr hx).ne'
  linear_combination -C * h

/-- The support may be enlarged, and the divisors may have arbitrary multiplicities. -/
theorem sum_le_euler_of_support (ha : 1 < a)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hT : ∀ g ∈ T, g.Monic ∧ primeSupport g ⊆ S) :
    (∑ g ∈ T, 1 / a ^ (15 * g.natDegree)) ≤
      ∏ P ∈ S, (1 - 1 / a ^ (15 * P.natDegree))⁻¹ := by
  classical
  have ha₀ : 0 < a := by linarith
  let W (g : F[X]) : ℝ := 1 / a ^ (15 * g.natDegree)
  have hW (g : F[X]) : 0 ≤ W g := by unfold W; positivity
  change (∑ g ∈ T, W g) ≤ ∏ P ∈ S, (1 - W P)⁻¹
  induction S using Finset.induction_on generalizing T with
  | empty =>
    have ht : T ⊆ {1} := by
      intro g hg
      obtain ⟨hm, hs⟩ := hT g hg
      apply Finset.mem_singleton.mpr
      apply hm.eq_one_of_isUnit
      by_contra h
      obtain ⟨p, hp, hi, hd⟩ := exists_monic_irreducible_factor g h
      exact Finset.notMem_empty p (hs ((mem_primeSupport hm.ne_zero).mpr ⟨hp, hi, hd⟩))
    calc
      _ ≤ ∑ g ∈ ({1} : Finset F[X]), W g :=
        Finset.sum_le_sum_of_subset_of_nonneg ht (fun g _ _ => hW g)
      _ = _ := by simp [W]
  | @insert P S hP ih =>
    obtain ⟨hm, hi⟩ := hS P (Finset.mem_insert_self P S)
    have hs : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q :=
      fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    have hw : W P < 1 := divisor_weight_lt_one ha hi
    let C := ∏ Q ∈ S, (1 - W Q)⁻¹
    have hc : 0 ≤ C := Finset.prod_nonneg fun Q hQ =>
      inv_nonneg.mpr (sub_nonneg.mpr (divisor_weight_lt_one ha (hs Q hQ).2).le)
    rw [Finset.prod_insert hP]
    change (∑ g ∈ T, W g) ≤ (1 - W P)⁻¹ * C
    suffices aux : ∀ (N : ℕ) (U : Finset F[X]),
        (∀ g ∈ U, g.Monic ∧ primeSupport g ⊆ insert P S) →
        (∀ g ∈ U, g.natDegree < N) →
        (∑ g ∈ U, W g) ≤ (1 - W P)⁻¹ * C from
      aux (T.sup natDegree + 1) T hT fun _ hg =>
        Nat.lt_succ_of_le (Finset.le_sup (f := natDegree) hg)
    intro N
    induction N with
    | zero =>
      intro U _ hd
      have hu : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun g hg =>
        (Nat.not_lt_zero _ (hd g hg))
      rw [hu, Finset.sum_empty]
      exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hw.le)) hc
    | succ N rec =>
      intro U hu hd
      let V := U.filter (fun g => P ∣ g)
      let R := V.image (fun g => g / P)
      have hv (g : F[X]) (hg : g ∈ V) : P * (g / P) = g :=
        EuclideanDomain.mul_div_cancel' hi.ne_zero (Finset.mem_filter.mp hg).2
      have hr (r : F[X]) (hr : r ∈ R) :
          (r.Monic ∧ primeSupport r ⊆ insert P S) ∧ r.natDegree < N := by
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
        have hg' := (Finset.mem_filter.mp hg).1
        obtain ⟨hgm, hgs⟩ := hu g hg'
        have hrm : (g / P).Monic := hm.of_mul_monic_left (by rwa [hv g hg])
        refine ⟨⟨hrm, ?_⟩, ?_⟩
        · intro Q hQ
          obtain ⟨hqm, hqi, hqd⟩ := (mem_primeSupport hrm.ne_zero).mp hQ
          apply hgs
          refine (mem_primeSupport hgm.ne_zero).mpr ⟨hqm, hqi, hqd.trans ?_⟩
          exact (dvd_mul_left (g / P) P).trans (dvd_of_eq (hv g hg))
        · have he := congrArg natDegree (hv g hg)
          rw [natDegree_mul hi.ne_zero hrm.ne_zero] at he
          have := hi.natDegree_pos
          have := hd g hg'
          omega
      have hR := rec R (fun r hr' => (hr r hr').1) (fun r hr' => (hr r hr').2)
      have hj : Set.InjOn (fun g => g / P) (V : Set F[X]) := by
        intro g hg r hr' he
        exact (hv g hg).symm.trans ((congrArg (P * ·) he).trans (hv r hr'))
      have hV : (∑ g ∈ V, W g) = W P * (∑ r ∈ R, W r) := by
        unfold R
        rw [Finset.sum_image hj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        have hgm := (hu g (Finset.mem_filter.mp hg).1).1
        have hrm : (g / P).Monic := hm.of_mul_monic_left (by rwa [hv g hg])
        have he := congrArg natDegree (hv g hg)
        rw [natDegree_mul hi.ne_zero hrm.ne_zero] at he
        unfold W
        rw [← he, Nat.mul_add, pow_add, div_mul_div_comm, one_mul]
      have hrest : (∑ g ∈ U with ¬ P ∣ g, W g) ≤ C := by
        apply ih hs
        intro g hg
        obtain ⟨hg, hn⟩ := Finset.mem_filter.mp hg
        obtain ⟨hgm, hgs⟩ := hu g hg
        refine ⟨hgm, ?_⟩
        intro Q hQ
        rcases Finset.mem_insert.mp (hgs hQ) with rfl | h
        · exact (hn ((mem_primeSupport hgm.ne_zero).mp hQ).2.2).elim
        · exact h
      rw [← Finset.sum_filter_add_sum_filter_not U (fun g => P ∣ g), hV]
      exact (add_le_add (mul_le_mul_of_nonneg_left hR (hW P)) hrest).trans_eq
        (geometric_step hw C)

/-- Finite Euler majorant for any collection of distinct monic divisors of `f`. -/
theorem sum_divisors_le_euler (ha : 1 < a) (hf : f ≠ 0)
    (hT : ∀ g ∈ T, g.Monic ∧ g ∣ f) :
    (∑ g ∈ T, 1 / a ^ (15 * g.natDegree)) ≤
      ∏ P ∈ primeSupport f, (1 - 1 / a ^ (15 * P.natDegree))⁻¹ := by
  apply sum_le_euler_of_support ha
  · intro P hp
    obtain ⟨hm, hi, _⟩ := (mem_primeSupport hf).mp hp
    exact ⟨hm, hi⟩
  · intro g hg
    obtain ⟨hm, hd⟩ := hT g hg
    refine ⟨hm, ?_⟩
    intro P hp
    obtain ⟨hpm, hpi, hpd⟩ := (mem_primeSupport hm.ne_zero).mp hp
    exact (mem_primeSupport hf).mpr ⟨hpm, hpi, hpd.trans hd⟩

end FunctionFieldLRC.Quadratic.LinearRange
