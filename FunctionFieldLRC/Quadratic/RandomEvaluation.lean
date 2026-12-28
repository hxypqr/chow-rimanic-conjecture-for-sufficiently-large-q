import FunctionFieldLRC.Quadratic.Avoidance

/-!
# Random evaluation of a vector of polynomials

For a nonzero vector of degree at most w, at most (w+1)/|K| of the
pairs (t, γ) give a zero scalar product after evaluation at t. This
version of (20) uses a uniform point of K in place of a random modulus.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial
noncomputable section

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K] [Fintype ι]

/-- Evaluate a vector and take a scalar product with γ. -/
def vectorEval (t : K) (γ : ι → K) (A : ι → F[X]) : K :=
  ∑ i, γ i * aeval t (A i)

private theorem vectorEval_unique {A : ι → F[X]} {t : K} {γ γ' : ι → K}
    {i : ι} (hi : aeval t (A i) ≠ 0) (h : vectorEval t γ A = 0)
    (h' : vectorEval t γ' A = 0) (he : ∀ j, j ≠ i → γ j = γ' j) :
    γ = γ' := by
  have hsum : ∑ j, (γ j - γ' j) * aeval t (A j) = 0 := by
    unfold vectorEval at h h'
    simp only [sub_mul, Finset.sum_sub_distrib, h, h', sub_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji => by
    rw [he j hji, sub_self, zero_mul])] at hsum
  funext j
  by_cases hji : j = i
  · subst j
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hi)
  exact he j hji

variable [Fintype K] [DecidableEq ι]

open Classical in
def badVectorEval (K : Type*) [Field K] [Fintype K] [Algebra F K] (A : ι → F[X]) :
    Finset (K × (ι → K)) :=
  Finset.univ.filter fun p => vectorEval p.1 p.2 A = 0

@[simp] theorem mem_badVectorEval {A : ι → F[X]} {p : K × (ι → K)} :
    p ∈ badVectorEval K A ↔ vectorEval p.1 p.2 A = 0 := by
  classical
  simp [badVectorEval]

/-- Away from the roots of a selected coordinate, encoding t in place of
γ i gives an injection into the set of vectors. The exceptional points
contribute at most w copies of the whole set of vectors. -/
theorem card_badVectorEval (K : Type*) [Field K] [Fintype K] [Algebra F K]
    {A : ι → F[X]} {w : ℕ} (hne : A ≠ 0) (hd : ∀ i, (A i).natDegree ≤ w) :
    (badVectorEval K A).card ≤ (w + 1) * Fintype.card (ι → K) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
    by_contra! hz
    exact hne (funext hz)
  let R := badRoots K {A i}
  let B := badVectorEval K A
  let G := B.filter fun p => p.1 ∉ R
  have hR : R.card ≤ w := (card_badRoots K {A i}).trans (by simpa using hd i)
  have hG : G.card ≤ (Finset.univ : Finset (ι → K)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : K × (ι → K) => Function.update p.2 i p.1)
      (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨t, γ⟩ h ⟨t', γ'⟩ h' he
    change Function.update γ i t = Function.update γ' i t' at he
    have ht : t = t' := by simpa using congrFun he i
    subst t'
    have hγ := Finset.mem_filter.mp h
    have hγ' := Finset.mem_filter.mp h'
    have ha : aeval t (A i) ≠ 0 :=
      eval_ne_of_avoids (S := {A i}) hγ.2 (Finset.mem_singleton_self _) hi
    refine Prod.ext rfl (vectorEval_unique ha (mem_badVectorEval.mp hγ.1)
      (mem_badVectorEval.mp hγ'.1) ?_)
    intro j hj
    simpa only [Function.update_of_ne hj] using congrFun he j
  have hsub : B ⊆ R ×ˢ Finset.univ ∪ G := by
    intro p hp
    by_cases h : p.1 ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product, Nat.succ_mul, ← Finset.card_univ]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hR) hG

variable [Fintype F] {σ : Type*}

open Classical in
/-- Exclude zeros of the prescribed vectors and points of degree below k. -/
def badEvaluationPairs (K : Type*) [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) (S : Finset σ) (A : σ → ι → F[X]) : Finset (K × (ι → K)) :=
  (S.biUnion fun j => badVectorEval K (A j)) ∪
    (badRoots K (standardCover F (k - 1)) ×ˢ Finset.univ)

theorem card_badEvaluationPairs (K : Type*) [Field K] [Fintype K] [Algebra F K]
    (k : ℕ) {S : Finset σ} {A : σ → ι → F[X]} {w : ℕ}
    (hne : ∀ j ∈ S, A j ≠ 0) (hd : ∀ j ∈ S, ∀ i, (A j i).natDegree ≤ w) :
    (badEvaluationPairs K k S A).card ≤
      (S.card * (w + 1) + projectiveThreshold (Fintype.card F) (k - 1) * (k - 1)) *
        Fintype.card (ι → K) := by
  classical
  have hlow := sum_degree_bound (d := k - 1) (S := standardCover F (k - 1))
    (fun _ hf => ((mem_standardCover F).mp hf).2)
  rw [card_standardCover] at hlow
  unfold badEvaluationPairs
  refine (Finset.card_union_le _ _).trans ?_
  rw [Nat.add_mul, Finset.card_product, Finset.card_univ]
  refine Nat.add_le_add (Finset.card_biUnion_le.trans ?_)
    (Nat.mul_le_mul_right _ ((card_badRoots K _).trans hlow))
  calc
    _ ≤ ∑ _j ∈ S, (w + 1) * Fintype.card (ι → K) :=
      Finset.sum_le_sum fun j hj => card_badVectorEval K (hne j hj) (hd j hj)
    _ = _ := by simp [Nat.mul_assoc]

theorem eval_of_good_pair {k : ℕ} {S : Finset σ} {A : σ → ι → F[X]} {p : K × (ι → K)}
    (hp : p ∉ badEvaluationPairs K k S A) :
    (∀ j ∈ S, vectorEval p.1 p.2 (A j) ≠ 0) ∧
      ∀ g : F[X], g ∈ degreeLT F k → g ≠ 0 → aeval p.1 g ≠ 0 := by
  classical
  rw [badEvaluationPairs, Finset.mem_union, not_or] at hp
  refine ⟨fun j hj he => hp.1 (Finset.mem_biUnion.mpr
    ⟨j, hj, mem_badVectorEval.mpr he⟩), low_eval_ne ?_⟩
  exact fun h => hp.2 (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)

omit [DecidableEq ι] in
theorem exists_vector_eval (K : Type*) [Field K] [Fintype K] [Algebra F K]
    {k w : ℕ} {S : Finset σ} {A : σ → ι → F[X]}
    (hne : ∀ j ∈ S, A j ≠ 0) (hd : ∀ j ∈ S, ∀ i, (A j i).natDegree ≤ w)
    (hb : S.card * (w + 1) + projectiveThreshold (Fintype.card F) (k - 1) * (k - 1) <
      Fintype.card K) :
    ∃ (t : K) (γ : ι → K), (∀ j ∈ S, vectorEval t γ (A j) ≠ 0) ∧
      ∀ g : F[X], g ∈ degreeLT F k → g ≠ 0 → aeval t g ≠ 0 := by
  classical
  have hlt : (badEvaluationPairs K k S A).card <
      (Finset.univ : Finset (K × (ι → K))).card := by
    rw [Finset.card_univ, Fintype.card_prod]
    exact (card_badEvaluationPairs K k hne hd).trans_lt
      (Nat.mul_lt_mul_of_pos_right hb Fintype.card_pos)
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨p.1, p.2, eval_of_good_pair hp⟩

omit [DecidableEq ι] in
theorem exists_vector_eval_of_threshold {k w : ℕ} {S : Finset σ} {A : σ → ι → F[X]}
    (hK : Fintype.card K = Fintype.card F ^ (k + 1))
    (hne : ∀ j ∈ S, A j ≠ 0) (hd : ∀ j ∈ S, ∀ i, (A j i).natDegree ≤ w)
    (hk : 1 ≤ k) (hsize : k ≤ Fintype.card F + 1) (hw : w + 3 ≤ Fintype.card F)
    (hn : S.card ≤ projectiveThreshold (Fintype.card F) k) :
    ∃ (t : K) (γ : ι → K), (∀ j ∈ S, vectorEval t γ (A j) ≠ 0) ∧
      ∀ g : F[X], g ∈ degreeLT F k → g ≠ 0 → aeval t g ≠ 0 := by
  apply exists_vector_eval K hne hd
  rw [hK]
  exact root_budget (by omega) hk hsize hw hn

/-- In an extension of degree k+1 the stronger condition on t, excluding
polynomials of degree up to and including k, still leaves half the pairs. -/
theorem exists_large_eval_set {k w : ℕ} {S : Finset σ} {A : σ → ι → F[X]}
    (hK : Fintype.card K = Fintype.card F ^ (k + 1))
    (hne : ∀ j ∈ S, A j ≠ 0) (hd : ∀ j ∈ S, ∀ i, (A j i).natDegree ≤ w)
    (hw : 2 * (w + k + 1) + 1 ≤ Fintype.card F)
    (hn : S.card ≤ projectiveThreshold (Fintype.card F) k) :
    ∃ T : Finset (K × (ι → K)),
      Fintype.card K * Fintype.card (ι → K) ≤ 2 * T.card ∧
      ∀ p ∈ T, (∀ j ∈ S, vectorEval p.1 p.2 (A j) ≠ 0) ∧
        ∀ g : F[X], g ∈ degreeLT F (k + 1) → g ≠ 0 → aeval p.1 g ≠ 0 := by
  classical
  let q := Fintype.card F
  have hq : 2 * (w + k + 1) + 1 ≤ q := hw
  have hbudget : 2 * (S.card * (w + 1) + projectiveThreshold q k * k) ≤
      Fintype.card K := by
    calc
      _ ≤ 2 * (projectiveThreshold q k * (w + 1) + projectiveThreshold q k * k) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_right _ hn) le_rfl)
      _ = projectiveThreshold q k * (2 * (w + k + 1)) := by ring
      _ ≤ projectiveThreshold q k * (q - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ Fintype.card K := by
        rw [hK, ← threshold_mul (by omega : 1 ≤ Fintype.card F) k]
        exact Nat.le_succ _
  let B := badEvaluationPairs K (k + 1) S A
  have hB : 2 * B.card ≤ Fintype.card K * Fintype.card (ι → K) := by
    refine (Nat.mul_le_mul_left 2 (card_badEvaluationPairs K (k + 1) hne hd)).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hbudget
  refine ⟨Finset.univ \ B, ?_, fun _ hp => eval_of_good_pair (Finset.mem_sdiff.mp hp).2⟩
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  rw [Finset.card_univ, Fintype.card_prod] at h
  omega

open Classical in
omit [Fintype F] in
/-- The conditional version of (20) on any set containing at least half
the pairs. Both sides are counts with denominators cleared. -/
theorem card_conditional_badVectorEval {A : ι → F[X]} {w : ℕ}
    {T : Finset (K × (ι → K))}
    (hT : Fintype.card K * Fintype.card (ι → K) ≤ 2 * T.card)
    (hne : A ≠ 0) (hd : ∀ i, (A i).natDegree ≤ w) :
    (T.filter fun p => vectorEval p.1 p.2 A = 0).card * Fintype.card K ≤
      2 * (w + 1) * T.card := by
  have hsub : (T.filter fun p => vectorEval p.1 p.2 A = 0) ⊆ badVectorEval K A :=
    fun _ hp => mem_badVectorEval.mpr (Finset.mem_filter.mp hp).2
  calc
    _ ≤ (w + 1) * Fintype.card (ι → K) * Fintype.card K :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (card_badVectorEval K hne hd))
    _ = (w + 1) * (Fintype.card K * Fintype.card (ι → K)) := by ring
    _ ≤ (w + 1) * (2 * T.card) := Nat.mul_le_mul_left _ hT
    _ = _ := by ring

open Classical in
omit [Fintype F] in
/-- Two different polynomial directions can project to the same direction
only on an exceptional set controlled by their cross difference. -/
theorem card_cross_collision {A A' : ι → F[X]} {U U' : F[X]} {d w : ℕ}
    {T : Finset (K × (ι → K))}
    (hT : Fintype.card K * Fintype.card (ι → K) ≤ 2 * T.card)
    (hne : (fun i => U * A' i - U' * A i) ≠ 0)
    (hu : U.natDegree ≤ d) (hu' : U'.natDegree ≤ d)
    (ha : ∀ i, (A i).natDegree ≤ w) (ha' : ∀ i, (A' i).natDegree ≤ w) :
    (T.filter fun p => aeval p.1 U * vectorEval p.1 p.2 A' =
      aeval p.1 U' * vectorEval p.1 p.2 A).card * Fintype.card K ≤
      2 * (d + w + 1) * T.card := by
  have hd (i : ι) : (U * A' i - U' * A i).natDegree ≤ d + w :=
    natDegree_sub_le _ _ |>.trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hu (ha' i)))
      (natDegree_mul_le.trans (Nat.add_le_add hu' (ha i))))
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
    (card_conditional_badVectorEval hT hne hd)
  intro p hp
  obtain ⟨hpT, he⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpT, ?_⟩
  rw [← sub_eq_zero] at he
  refine Eq.trans ?_ he
  unfold vectorEval
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sub, map_mul, map_mul]
  ring

end
end FunctionFieldLRC.Quadratic
