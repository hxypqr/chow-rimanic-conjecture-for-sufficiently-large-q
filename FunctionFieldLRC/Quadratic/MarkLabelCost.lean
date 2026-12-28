import FunctionFieldLRC.Quadratic.MarkTypes
import FunctionFieldLRC.Quadratic.MarkOrient

/-!
# Label costs and the orientation of a marked pair

Group labels first by degree, then by their cubic factor counts with
and without multiplicity. Each nonempty type contributes at most
16 raised to the negative degree. The resulting reciprocal costs form
a subprobability distribution at every vertex.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial UniqueFactorizationMonoid

variable {α F : Type*} [Field F] [Fintype F] {H a : F[X]}

private theorem label_degree_weight (e : ℕ) :
    ((e : ℝ) + 1) ^ 2 * (1 / (16 : ℝ) ^ e) ≤ (1 / 2 : ℝ) ^ e := by
  have h : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
    induction e with
    | zero => norm_num
    | succ e ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) e]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hs
  rw [← mul_div_assoc, mul_one, div_pow, one_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem label_degree_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ e ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ e) ≤ 1 := by
  let f := fun e : ℕ => -2 * (1 / 2 : ℝ) ^ e
  have he : (∑ e ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ e) = ∑ e ∈ Finset.Icc 1 n,
      (f (e + 1) - f e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold f
    rw [pow_succ]
    ring
  rw [he, Finset.sum_Icc_sub hn]
  unfold f
  linarith [show 0 ≤ (1 / 2 : ℝ) ^ (n + 1) by positivity]

private theorem label_type_sum (T : Finset α) (e M : ℕ) (cost : α → ℝ)
    (hc : ∀ a ∈ T, cost a = 16 ^ e * (M : ℝ)) (ht : T.card ≤ M) :
    (∑ a ∈ T, 1 / cost a) ≤ 1 / (16 : ℝ) ^ e := by
  rcases T.eq_empty_or_nonempty with rfl | h
  · rw [Finset.sum_empty]
    positivity
  have hm : (0 : ℝ) < M := by exact_mod_cast h.card_pos.trans_le ht
  have he : (∑ a ∈ T, 1 / cost a) = ∑ _ ∈ T, 1 / (16 ^ e * (M : ℝ)) :=
    Finset.sum_congr rfl fun a ha => by rw [hc a ha]
  rw [he, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  field_simp
  exact_mod_cast ht

omit [Fintype F] in
private theorem label_cubeCount_le (ha : a ≠ 0) :
    cubeCount a ≤ a.natDegree := by
  classical
  unfold cubeCount
  refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
  have he := prod_normalizedFactors ha
  have h := natDegree_le_of_dvd he.dvd ha
  rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors a)] at h
  refine le_trans ?_ h
  have ht := Multiset.sum_map_le_sum_map (s := normalizedFactors a)
    (Function.const F[X] 1) natDegree
    (fun p hp => (irreducible_of_normalized_factor p hp).natDegree_pos)
  simpa only [Multiset.map_const, Multiset.sum_replicate, smul_eq_mul, mul_one] using ht

noncomputable def labelCost (H a : F[X]) : ℝ :=
  16 ^ a.natDegree * ((labelType H a.natDegree (cubeCount a) (markOmega 3 a)).card : ℝ)

def LabelAllowed (H a : F[X]) : Prop :=
  a.Monic ∧ 0 < a.natDegree ∧ a ∣ H ∧
    ∀ p : F[X], Irreducible p → p ∣ a → 3 ≤ p.natDegree

theorem labelCost_one (ha : LabelAllowed H a) : 1 ≤ labelCost H a := by
  have hm : a ∈ labelType H a.natDegree (cubeCount a) (markOmega 3 a) :=
    mem_labelType.mpr ⟨ha.1, rfl, ha.2.2.1, rfl, rfl, ha.2.2.2⟩
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (by exact_mod_cast (Finset.card_pos.mpr ⟨a, hm⟩))

private theorem label_layer_sum (T : Finset F[X]) (e : ℕ)
    (ht : ∀ a ∈ T, LabelAllowed H a ∧ a.natDegree = e) :
    (∑ a ∈ T, 1 / labelCost H a) ≤ (1 / 2 : ℝ) ^ e := by
  classical
  let tag := fun a : F[X] => (cubeCount a, markOmega 3 a)
  let B := Finset.range (e + 1) ×ˢ Finset.range (e + 1)
  have hb (a) (ha : a ∈ T) : tag a ∈ B := by
    obtain ⟨ha, hd⟩ := ht a ha
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((label_cubeCount_le ha.1.ne_zero).trans hd.le)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((markOmega_le 3 ha.1.ne_zero).trans hd.le))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hb]
  calc
    _ ≤ ∑ _ ∈ B, 1 / (16 : ℝ) ^ e := by
      refine Finset.sum_le_sum fun z _ => label_type_sum _ _ (labelType H e z.1 z.2).card _ ?_ ?_
      · intro a ha
        obtain ⟨hat, hz⟩ := Finset.mem_filter.mp ha
        subst z
        unfold labelCost
        rw [(ht a hat).2]
      · refine Finset.card_le_card ?_
        intro a ha
        obtain ⟨hat, hz⟩ := Finset.mem_filter.mp ha
        obtain ⟨hm, hd⟩ := ht a hat
        subst z
        exact mem_labelType.mpr ⟨hm.1, hd, hm.2.2.1, rfl, rfl, hm.2.2.2⟩
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [B, Finset.card_product, Finset.card_range, Nat.cast_pow, Nat.cast_add,
        Nat.cast_one, ← sq]
      exact label_degree_weight e

theorem labelCost_sum (T : Finset F[X]) (ht : ∀ a ∈ T, LabelAllowed H a) :
    (∑ a ∈ T, 1 / labelCost H a) ≤ 1 := by
  have he (a) (ha : a ∈ T) : a.natDegree ∈ Finset.Icc 1 (T.sup natDegree + 1) :=
    Finset.mem_Icc.mpr ⟨(ht a ha).2.1, Nat.le_succ_of_le (Finset.le_sup ha)⟩
  rw [← Finset.sum_fiberwise_of_maps_to he]
  refine le_trans ?_ (label_degree_sum (by omega : 1 ≤ T.sup natDegree + 1))
  refine Finset.sum_le_sum fun e _ => label_layer_sum _ _ ?_
  intro a ha
  obtain ⟨ha, hd⟩ := Finset.mem_filter.mp ha
  exact ⟨ht a ha, hd⟩

open Classical in
/-- The reciprocal label costs turn the fibre-wise estimate into a
global bound on the symmetric pair weight. -/
theorem mark_label_orient (X : Finset α) (H : α → F[X]) (B : α → α → F[X])
    (W : α → α → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ x ∈ X, ∀ y ∈ X, W x y = W y x)
    (hw : ∀ x ∈ X, ∀ y ∈ X, 0 ≤ W x y)
    (hb : ∀ x ∈ X, ∀ y ∈ X, 0 < W x y → LabelAllowed (H x) (B x y))
    (hc : ∀ x ∈ X, ∀ a, (∃ y ∈ X, 0 < W x y ∧ B x y = a) →
      (∑ y ∈ X.filter (fun y => 0 < W x y ∧ B x y = a),
        W x y * labelCost (H y) (B y x)) ≤ K) :
    (∑ x ∈ X, ∑ y ∈ X, W x y) ≤ K * X.card := by
  classical
  let D := fun x => (X.filter fun y => 0 < W x y).image (B x)
  let p := fun x a => 1 / labelCost (H x) a
  have hd (x a) : a ∈ D x ↔ ∃ y ∈ X, 0 < W x y ∧ B x y = a := by
    simp only [D, Finset.mem_image, Finset.mem_filter, and_assoc]
  have ha (x) (hx : x ∈ X) (a) (ha : a ∈ D x) : LabelAllowed (H x) a := by
    obtain ⟨y, hy, hp, rfl⟩ := (hd x a).mp ha
    exact hb x hx y hy hp
  have hp (x) (hx : x ∈ X) (a) (h : a ∈ D x) : 0 < p x a :=
    one_div_pos.mpr (zero_lt_one.trans_le (labelCost_one (ha x hx a h)))
  have hm (x) (_ : x ∈ X) (y) (hy : y ∈ X) (h : 0 < W x y) : B x y ∈ D x :=
    (hd x _).mpr ⟨y, hy, h, rfl⟩
  refine mark_orient_cost X W B D p hs hw hm (fun x hx a h => (hp x hx a h).le)
    (fun x hx y hy h => hp x hx _ (hm x hx y hy h)) (fun _ _ => K) ?_ ?_
  · intro x hx a h
    refine le_trans (le_of_eq ?_) (hc x hx a ((hd x a).mp h))
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    rcases (hw x hx y hy).eq_or_lt with hz | hpos
    · simp [← hz]
    · simp [hpos, p, one_div, div_inv_eq_mul]
  · intro x hx
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hk (labelCost_sum (D x) (ha x hx))

end FunctionFieldLRC.Quadratic.LinearRange
