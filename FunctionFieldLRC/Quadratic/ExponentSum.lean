import FunctionFieldLRC.Quadratic.Pair

/-!
# Degree of a homogeneous least common multiple

All subfamilies can be measured in the same finite set of coordinates.
The finite coordinates count normalized irreducibles with multiplicity.
One extra coordinate records the exponent at infinity.
-/

namespace FunctionFieldLRC.Quadratic.Numerator
open Polynomial UniqueFactorizationMonoid
attribute [local instance] coeffPolyGCD

universe u
variable {F : Type u} {ι : Type*} [Field F] [DecidableEq F]

/-- Divisibility of nonzero polynomials is equivalent to the multiset order.
Taking a least common multiple therefore takes a multiset supremum. -/
private theorem factors_lcm {A : ι → F[X]} {T : Finset ι} (h : ∀ i ∈ T, A i ≠ 0) :
    normalizedFactors (T.lcm A) = T.sup fun i => normalizedFactors (A i) := by
  let M := T.sup fun i => normalizedFactors (A i)
  have hn : T.lcm A ≠ 0 := Finset.lcm_ne_zero_iff.mpr h
  have hm : M ≤ normalizedFactors (T.lcm A) := by
    exact Finset.sup_le fun i hi =>
      (dvd_iff_normalizedFactors_le_normalizedFactors (h i hi) hn).mp (Finset.dvd_lcm hi)
  have hm0 : (0 : F[X]) ∉ M :=
    fun hz => zero_notMem_normalizedFactors _ (Multiset.subset_of_le hm hz)
  have hp : M.prod ≠ 0 := Multiset.prod_ne_zero hm0
  have hmem : ∀ p ∈ M, Irreducible p ∧ normalize p = p ∧ p ∣ T.lcm A :=
    fun p hpm => (mem_normalizedFactors_iff' hn).mp (Multiset.subset_of_le hm hpm)
  have he : normalizedFactors M.prod = M := by
    rw [normalizedFactors_prod_eq M (fun p hpm => (hmem p hpm).1)]
    exact (Multiset.map_congr (f := normalize) (g := id) (s := M) rfl
      (fun p hpm => (hmem p hpm).2.1)).trans (Multiset.map_id M)
  apply le_antisymm _ hm
  rw [← he, ← dvd_iff_normalizedFactors_le_normalizedFactors hn hp]
  apply Finset.lcm_dvd
  intro i hi
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (h i hi) hp, he]
  exact Finset.le_sup (f := fun i => normalizedFactors (A i)) hi

private theorem count_sup (T : Finset ι) (B : ι → Multiset F[X]) (p : F[X]) :
    (T.sup B).count p = T.sup fun i => (B i).count p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Multiset.bot_eq_zero]
  | @insert i T _ ih =>
    rw [Finset.sup_insert, Multiset.sup_eq_union, Multiset.count_union, ih, Finset.sup_insert]

/-- This formula allows any finite list of primes containing the support. -/
private theorem degree_by_factors {f : F[X]} (hf : f ≠ 0) {P : Finset F[X]}
    (hP : (normalizedFactors f).toFinset ⊆ P) :
    f.natDegree = ∑ p ∈ P, p.natDegree * (normalizedFactors f).count p := by
  have hz := zero_notMem_normalizedFactors f
  have he := prod_normalizedFactors hf
  have hd : f.natDegree = (normalizedFactors f).prod.natDegree :=
    le_antisymm (natDegree_le_of_dvd he.symm.dvd (Multiset.prod_ne_zero hz))
      (natDegree_le_of_dvd he.dvd hf)
  rw [hd, natDegree_multiset_prod _ hz, Finset.sum_multiset_map_count]
  refine Eq.trans ?_ (Finset.sum_subset hP ?_)
  · exact Finset.sum_congr rfl fun p _ => by rw [smul_eq_mul, Nat.mul_comm]
  · intro p _ hn
    rw [Multiset.count_eq_zero_of_notMem (fun hp => hn (Multiset.mem_toFinset.mpr hp)),
      Nat.mul_zero]

/-- Simultaneous degree decomposition for every subfamily, including
the empty one. The extra index `none` represents the prime at infinity. -/
theorem exponent_sum (A : ι → F[X]) (b : ι → ℕ) (S : Finset ι)
    (h : ∀ i ∈ S, A i ≠ 0 ∧ (A i).natDegree ≤ b i) :
    ∃ (τ : Type u) (_ : Fintype τ) (d : τ → ℕ) (e : ι → τ → ℕ), ∀ T ⊆ S,
      (T.lcm A).natDegree + T.sup (fun i => b i - (A i).natDegree) =
        ∑ j, d j * T.sup (fun i => e i j) := by
  let P := (normalizedFactors (S.lcm A)).toFinset
  let d : Option ↥P → ℕ := fun j => j.elim 1 (fun p => p.val.natDegree)
  let e (i : ι) : Option ↥P → ℕ :=
    fun j => j.elim (b i - (A i).natDegree) (fun p => (normalizedFactors (A i)).count p.val)
  refine ⟨Option ↥P, inferInstance, d, e, ?_⟩
  intro T hT
  have h₁ : ∀ i ∈ T, A i ≠ 0 := fun i hi => (h i (hT hi)).1
  have ht : T.lcm A ≠ 0 := Finset.lcm_ne_zero_iff.mpr h₁
  have hs : S.lcm A ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i hi => (h i hi).1
  have hP : (normalizedFactors (T.lcm A)).toFinset ⊆ P := by
    have hm := (dvd_iff_normalizedFactors_le_normalizedFactors ht hs).mp (Finset.lcm_mono hT)
    exact fun _ hp => Multiset.mem_toFinset.mpr
      (Multiset.subset_of_le hm (Multiset.mem_toFinset.mp hp))
  rw [Fintype.sum_option, Nat.add_comm, degree_by_factors ht hP]
  change _ + _ = 1 * T.sup (fun i => b i - (A i).natDegree) + _
  rw [one_mul]
  congr 1
  rw [Finset.sum_subtype P (p := fun p => p ∈ P) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [factors_lcm h₁, count_sup]
  rfl

end FunctionFieldLRC.Quadratic.Numerator
