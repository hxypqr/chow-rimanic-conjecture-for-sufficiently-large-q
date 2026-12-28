import FunctionFieldLRC.Quadratic.MarkClass
import FunctionFieldLRC.Quadratic.MarkLabelBound

/-!
# Summing fixed-type bounds and orienting the small pairs

A row with a fixed label of degree e has at most (e+1)² types at the
opposite end. The type budget absorbs that factor. The reciprocal label
weights then allow the same uniform row bound to control the full sum.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Transition

variable {F : Type*} [Field F] [Fintype F] {D k J N : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b K : ℝ} {f x y a : F[X]}

/-- Group the opposite labels by cubic multiplicity and cubic support size. -/
theorem LabelRow.group (row : LabelRow D k J S C ν b f x a Y)
    (hd : FamilyInDegree D S) (hj : J ≤ k) (hK : 0 ≤ K)
    (hbudget : ∀ Z : Finset F[X], Z ⊆ Y → Z.Nonempty → ∀ h r : ℕ,
      3 ≤ a.natDegree → a.natDegree < k →
      (∀ y ∈ Z, pairLabel k f y x ∈ labelType (center f y) a.natDegree h r) →
      ((a.natDegree : ℝ) + 1) ^ 2 *
        (∑ y ∈ Z, labelCost (center f y) (pairLabel k f y x)) /
          (Fintype.card F : ℝ) ^ a.natDegree ≤ K) :
    (∑ y ∈ Y, lowCharge k J f x y * labelCost (center f y) (pairLabel k f y x)) ≤ K := by
  classical
  let A := fun y => pairLabel k f y x
  let tag := fun y => (cubeCount (A y), markOmega 3 (A y))
  let B := Finset.range (a.natDegree + 1) ×ˢ Finset.range (a.natDegree + 1)
  have hm (y) (hy : y ∈ Y) :
      A y ∈ labelType (center f y) a.natDegree (tag y).1 (tag y).2 := by
    obtain ⟨⟨hmon, _, hdiv, hpr⟩, he⟩ := row.opp hd hy
    exact mem_labelType.mpr ⟨hmon, he, hdiv, rfl, rfl, hpr⟩
  have ht (y) (hy : y ∈ Y) : tag y ∈ B := by
    obtain ⟨hr, he, _⟩ := labelType_spec (center_ne (hd f row.center_mem).1 _) (hm y hy)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.sum_fiberwise_of_maps_to ht]
  apply le_of_mul_le_mul_left _ (show 0 < ((a.natDegree : ℝ) + 1) ^ 2 by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ B, K := by
      refine Finset.sum_le_sum fun t _ => ?_
      let Z := Y.filter fun y => tag y = t
      have hz : Z ⊆ Y := Finset.filter_subset ..
      have hop (y) (hy : y ∈ Z) : A y ∈ labelType (center f y) a.natDegree t.1 t.2 := by
        rw [← (Finset.mem_filter.mp hy).2]
        exact hm y (hz hy)
      have hsum : (∑ y ∈ Z, lowCharge k J f x y * labelCost (center f y) (A y)) =
          (∑ y ∈ Z, labelCost (center f y) (A y)) / (Fintype.card F : ℝ) ^ a.natDegree := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [lowCharge, if_pos (row.low y (hz hy)), row.degree hd (hz hy),
          div_mul_eq_mul_div, one_mul]
      change ((a.natDegree : ℝ) + 1) ^ 2 *
        (∑ y ∈ Z, lowCharge k J f x y * labelCost (center f y) (A y)) ≤ K
      rcases Z.eq_empty_or_nonempty with h0 | hn
      · rw [h0, Finset.sum_empty, mul_zero]
        exact hK
      rw [hsum, ← mul_div_assoc]
      obtain ⟨y, hy⟩ := hn
      obtain ⟨_, he, _, hg, _⟩ := labelType_spec (center_ne (hd f row.center_mem).1 _) (hop y hy)
      have hp := (row.opp hd (hz hy)).1.2.1.trans_eq (row.opp hd (hz hy)).2
      have hk := (row.low y (hz hy)).2.2.2.1.trans_le hj
      rw [row.degree hd (hz hy)] at hk
      exact hbudget Z hz ⟨y, hy⟩ t.1 t.2 (by omega) hk hop
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      simp only [B, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, sq]

private theorem lowCharge_flip (hd : FamilyInDegree D S) (hf : f ∈ S)
    (hx : x ∈ S) (hy : y ∈ S) (hxf : 3 * k < pairHeight f x)
    (hyf : 3 * k < pairHeight f y) :
    lowCharge k J f x y = lowCharge k J f y x := by
  classical
  by_cases h : lowPair k J f x y
  · have he := mark_edge_symm hd hx hf hy h.2.1 (by
      rw [pairHeight_comm (hd x hx).1 (hd f hf).1]
      omega)
    rw [lowCharge, lowCharge, if_pos h, if_pos (h.flip hd hx hf hy hxf), he]
  · have h' : ¬ lowPair k J f y x := fun h' => h (h'.flip hd hy hf hx hyf)
    rw [lowCharge, lowCharge, if_neg h, if_neg h']

private theorem lowPair_of_pos (h : 0 < lowCharge k J f x y) : lowPair k J f x y := by
  by_contra hn
  rw [lowCharge, if_neg hn] at h
  exact lt_irrefl _ h


/-- A uniform bound on every nonempty, fixed-type subrow bounds all small pairs. -/
theorem smallSum_of_budget (hs : Screened D k N S) (ht : TypicalFamily D k S C G ν b)
    (hf : f ∈ G) (hj : J ≤ k) (hK : 0 ≤ K)
    (hbudget : ∀ (x a : F[X]) (Z : Finset F[X]), LabelRow D k J S C ν b f x a Z →
      Z.Nonempty → ∀ h r : ℕ, 3 ≤ a.natDegree → a.natDegree < k →
      (∀ y ∈ Z, pairLabel k f y x ∈ labelType (center f y) a.natDegree h r) →
      ((a.natDegree : ℝ) + 1) ^ 2 *
        (∑ y ∈ Z, labelCost (center f y) (pairLabel k f y x)) /
          (Fintype.card F : ℝ) ^ a.natDegree ≤ K) :
    smallSum k J f (markNeighbors D k S C G ν b f) ≤ K * S.card := by
  classical
  let X := markNeighbors D k S C G ν b f
  have hY : X ⊆ S := fun _ hx => (mem_markNeighbors.mp hx).2.1
  have htX (x) (hx : x ∈ X) : TypicalNeighbor D k S C ν b f x := (mem_markNeighbors.mp hx).2.2
  have hfar (x) (hx : x ∈ X) : 3 * k < pairHeight f x := lt_of_not_ge (htX x hx).short.1.2
  have hd := hs.near.degree
  have hfS := ht.core (ht.centers hf)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (X.card : ℝ) ≤ S.card by
    exact_mod_cast Finset.card_le_card hY) hK)
  refine mark_label_orient X (center f) (pairLabel k f) (lowCharge k J f) hK ?_ ?_ ?_ ?_
  · intro x hx y hy
    exact lowCharge_flip hd hfS (hY hx) (hY hy) (hfar x hx) (hfar y hy)
  · exact fun x _ y _ => lowCharge_nonneg k J f x y
  · intro x hx y _ hpos
    obtain ⟨hm, _, hp, hc, hr⟩ := (lowPair_of_pos hpos).label hd hfS (htX x hx)
    exact ⟨hm,hp,hc,hr⟩
  · intro x hx a _
    let Y' := X.filter (fun y => 0 < lowCharge k J f x y ∧ pairLabel k f x y = a)
    have hy : Y' ⊆ X := Finset.filter_subset ..
    have row : LabelRow D k J S C ν b f x a Y' :=
      ⟨hfS, hY hx, htX x hx, hy.trans hY, fun y hyv => htX y (hy hyv),
      fun y hyv => lowPair_of_pos (Finset.mem_filter.mp hyv).2.1,
      fun y hyv => (Finset.mem_filter.mp hyv).2.2⟩
    exact row.group hd hj hK (fun Z hz => hbudget x a Z (row.restrict hz))

end FunctionFieldLRC.Quadratic.LinearRange
