import FunctionFieldLRC.Quadratic.Walk
import FunctionFieldLRC.Quadratic.Cleaning
import FunctionFieldLRC.Quadratic.Pair

/-!
# A transition with two controlled marginals

Formula (10) uses the cleaned hits for one common coefficient vector.
The triple condition is a parameter. Both marginals are bounded by one
for every choice of that condition. The exact loss identity below separates
discarded pairs, deletion events, truncation and rejected third points.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Cleaning

noncomputable section

/-- The order, truncation threshold and relation test in (10). -/
structure Transition (F : Type*) [Field F] (D k : ℕ) where
  S : Finset F[X]
  idx : F[X] → ℕ
  m : ℕ
  good : F[X] → F[X] → F[X] → Prop

namespace Transition

variable {F : Type*} [Field F] {D k : ℕ} (A : Transition F D k)
  {f g u : F[X]} {x : CoeffSpace F (D + k)}

/-- The cleaning neighbourhood. -/
def closePair (k : ℕ) (f g : F[X]) : Prop := pairHeight f g ≤ k

/-- The set of surviving speeds for a fixed time. -/
def live (x : CoeffSpace F (D + k)) : Finset F[X] :=
  survivors D k A.S A.idx (closePair k) x

theorem live_hits : A.live x ⊆ hits D k A.S x := survivors_subset

theorem live_sub : A.live x ⊆ A.S := fun _ h ↦ (mem_hits.mp (A.live_hits h)).1

theorem live_hit (h : f ∈ A.live x) : InKernel D k f x := (mem_hits.mp (A.live_hits h)).2

/-- Cleaning forces the height bound, even when the third point is
held fixed and the second one varies. -/
theorem live_far (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hf : f ∈ A.live x) (hg : g ∈ A.live x) (hne : f ≠ g) :
    k < pairHeight f g := by
  have hfS := A.live_sub hf
  have hgS := A.live_sub hg
  apply lt_of_not_ge
  intro h
  rcases lt_trichotomy (A.idx f) (A.idx g) with hlt | heq | hgt
  · rw [pairHeight_comm (hd f hfS).1 (hd g hgS).1] at h
    exact (mem_survivors.mp hg).2 f (A.live_hits hf) hlt h
  · exact hne (hi hfS hgS heq)
  · exact (mem_survivors.mp hf).2 g (A.live_hits hg) hgt h

/-- The pair test in (10). -/
def far (k : ℕ) (f g : F[X]) : Prop := f ≠ g ∧ 2 * k < pairHeight f g

/-- The two endpoints are excluded before applying the relation test. -/
def allowed (f g u : F[X]) : Prop := u ≠ f ∧ u ≠ g ∧ A.good f g u

/-- Conditions on the pair and time, before the third point is tested. -/
def active (f g : F[X]) (x : CoeffSpace F (D + k)) : Prop :=
  far k f g ∧ f ∈ A.live x ∧ g ∈ A.live x ∧ A.m ≤ (A.live x).card

open Classical in
/-- The integrand in (10). -/
def weight (f g u : F[X]) (x : CoeffSpace F (D + k)) : ℝ :=
  if A.active f g x ∧ u ∈ A.live x ∧ A.allowed f g u then
    1 / ((A.live x).card : ℝ)
  else 0

theorem weight_nonneg (f g u : F[X]) (x : CoeffSpace F (D + k)) :
    0 ≤ A.weight f g u x := by
  unfold weight
  split <;> positivity

open Classical in
/-- A sum over a candidate endpoint is bounded by the indicator of
the two fixed original hits. -/
private theorem sum_weight_bound (x : CoeffSpace F (D + k)) (w : F[X] → ℝ)
    (b : Prop) [Decidable b]
    (hw : ∀ v, w v ≠ 0 → v ∈ A.live x ∧ b ∧ w v = 1 / ((A.live x).card : ℝ)) :
    ∑ v ∈ A.S, w v ≤ if b then 1 else 0 := by
  classical
  have h : ∑ v ∈ A.S, w v ≤
      ∑ v ∈ A.S, if v ∈ A.live x then (if b then 1 else 0 : ℝ) /
        ((A.live x).card : ℝ) else 0 := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : w v = 0
    · rw [hv]
      split_ifs <;> positivity
    · obtain ⟨hm, hb, he⟩ := hw v hv
      rw [he, if_pos hm, if_pos hb]
  refine h.trans ?_
  rw [← Finset.sum_filter, show A.S.filter (· ∈ A.live x) = A.live x by
    ext v; exact Finset.mem_filter.trans ⟨And.right, fun hv ↦ ⟨A.live_sub hv, hv⟩⟩,
    Finset.sum_const, nsmul_eq_mul]
  split
  · by_cases h0 : (A.live x).card = 0
    · simp [h0]
    · have hn : ((A.live x).card : ℝ) ≠ 0 := by exact_mod_cast h0
      exact le_of_eq (by field_simp)
  · simp

variable [Fintype F]

/-- Multiplication by this scale takes a sum over times to q^(2k)
times its uniform expectation. -/
def scale (F : Type*) [Field F] [Fintype F] (D k : ℕ) : ℝ :=
  (Fintype.card F : ℝ) ^ (2*k) / (Fintype.card F : ℝ) ^ (D+k)

theorem scale_pos : 0 < scale F D k := by
  unfold scale
  positivity

/-- The actual transition (10). -/
def P (f g u : F[X]) : ℝ :=
  scale F D k * ∑ x : CoeffSpace F (D + k), A.weight f g u x

theorem P_nonneg (f g u : F[X]) : 0 ≤ A.P f g u :=
  mul_nonneg scale_pos.le (Finset.sum_nonneg fun x _ ↦ A.weight_nonneg f g u x)

open Classical in
theorem scaled_pair (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hh : k ≤ pairHeight f g) :
    scale F D k * (∑ x : CoeffSpace F (D + k),
      if InKernel D k f x ∧ InKernel D k g x then (1 : ℝ) else 0) = 1 := by
  classical
  have h := pairHits_mul_of_disjoint hf hDf hg hDg (shiftBlock_inf_eq_bot hf hDf hg hDg hh)
  rw [pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hq : (Fintype.card F : ℝ) ^ (D + k) ≠ 0 := by positivity
  rw [Finset.sum_boole, scale, div_mul_eq_mul_div, div_eq_iff hq, one_mul, mul_comm]
  exact_mod_cast h

theorem row_le_one (hd : FamilyInDegree D A.S) (hf : f ∈ A.S) (hg : g ∈ A.S) :
    ∑ u ∈ A.S, A.P f g u ≤ 1 := by
  classical
  by_cases hfg : far k f g
  · have hh : k ≤ pairHeight f g := by have := hfg.2; omega
    unfold P
    rw [← Finset.mul_sum, Finset.sum_comm, ← scaled_pair (hd f hf).1 (hd f hf).2
      (hd g hg).1 (hd g hg).2 hh]
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    refine Finset.sum_le_sum fun x _ ↦ A.sum_weight_bound x (fun v ↦ A.weight f g v x)
      (InKernel D k f x ∧ InKernel D k g x) ?_
    intro v hv
    unfold weight at hv ⊢
    split
    · rename_i h
      exact ⟨h.2.1, ⟨A.live_hit h.1.2.1, A.live_hit h.1.2.2.1⟩, rfl⟩
    · rename_i h
      exact False.elim (hv (if_neg h))
  · simp [P, weight, active, hfg]

theorem column_le_one (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hf : f ∈ A.S) (hu : u ∈ A.S) :
    ∑ g ∈ A.S, A.P f g u ≤ 1 := by
  classical
  by_cases hh : k < pairHeight f u
  · unfold P
    rw [← Finset.mul_sum, Finset.sum_comm, ← scaled_pair (hd f hf).1 (hd f hf).2
      (hd u hu).1 (hd u hu).2 hh.le]
    apply mul_le_mul_of_nonneg_left _ scale_pos.le
    refine Finset.sum_le_sum fun x _ ↦ A.sum_weight_bound x (fun v ↦ A.weight f v u x)
      (InKernel D k f x ∧ InKernel D k u x) ?_
    intro v hv
    unfold weight at hv ⊢
    split
    · rename_i h
      exact ⟨h.1.2.2.1, ⟨A.live_hit h.1.2.1, A.live_hit h.2.1⟩, rfl⟩
    · rename_i h
      exact False.elim (hv (if_neg h))
  · have hzero (g : F[X]) (x : CoeffSpace F (D + k)) : A.weight f g u x = 0 := by
      unfold weight
      apply if_neg
      rintro ⟨h, hu', had⟩
      exact hh (A.live_far hd hi h.2.1 hu' had.1.symm)
    simp [P, hzero]

section Loss

/-- The row sum in (11). -/
def row (f g : F[X]) : ℝ := ∑ u ∈ A.S, A.P f g u

open Classical in
/-- One unit is discarded for each excluded ordered pair. -/
def discarded (k : ℕ) (f g : F[X]) : ℝ := if far k f g then 0 else 1

open Classical in
/-- Original pair hits lost to the cleaning procedure. -/
def deleted (f g : F[X]) (x : CoeffSpace F (D + k)) : ℝ :=
  if far k f g ∧ (InKernel D k f x ∧ InKernel D k g x) ∧
      ¬(f ∈ A.live x ∧ g ∈ A.live x) then 1 else 0

open Classical in
/-- Clean pair hits lost to the threshold R < m. -/
def cut (f g : F[X]) (x : CoeffSpace F (D + k)) : ℝ :=
  if far k f g ∧ f ∈ A.live x ∧ g ∈ A.live x ∧ (A.live x).card < A.m then 1 else 0

open Classical in
/-- Rejected third points, including the two endpoints and failed relation tests. -/
def rejected (f g : F[X]) (x : CoeffSpace F (D + k)) : ℝ :=
  ∑ u ∈ A.S, if A.active f g x ∧ u ∈ A.live x ∧ ¬ A.allowed f g u then
    1 / ((A.live x).card : ℝ) else 0

open Classical in
omit [Fintype F] in
theorem rejected_add_weights (f g : F[X]) (x : CoeffSpace F (D + k)) :
    A.rejected f g x + (∑ u ∈ A.S, A.weight f g u x) =
      if A.active f g x then 1 else 0 := by
  classical
  by_cases ha : A.active f g x
  · rw [if_pos ha, rejected, ← Finset.sum_add_distrib]
    have hcell (u : F[X]) :
        (if A.active f g x ∧ u ∈ A.live x ∧ ¬ A.allowed f g u then
          1 / ((A.live x).card : ℝ) else 0) + A.weight f g u x =
        if u ∈ A.live x then 1 / ((A.live x).card : ℝ) else 0 := by
      by_cases hu : A.allowed f g u <;> simp [weight, ha, hu]
    simp_rw [hcell]
    rw [← Finset.sum_filter, show A.S.filter (· ∈ A.live x) = A.live x by
      ext v; exact Finset.mem_filter.trans ⟨And.right, fun hv ↦ ⟨A.live_sub hv, hv⟩⟩,
      Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < ((A.live x).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨f, ha.2.1⟩
    field_simp
  · simp [weight, rejected, ha]

open Classical in
omit [Fintype F] in
theorem partition_pair (hfg : far k f g) (x : CoeffSpace F (D + k)) :
    (if InKernel D k f x ∧ InKernel D k g x then (1 : ℝ) else 0) =
      A.deleted f g x + A.cut f g x + A.rejected f g x +
        ∑ u ∈ A.S, A.weight f g u x := by
  classical
  rw [add_assoc, A.rejected_add_weights]
  by_cases hl : f ∈ A.live x ∧ g ∈ A.live x
  · have hf := A.live_hit hl.1
    have hg := A.live_hit hl.2
    rcases lt_or_ge (A.live x).card A.m with h | h
    · simp [deleted, cut, active, hfg, hf, hg, hl.1, hl.2, h, not_le.mpr h]
    · simp [deleted, cut, active, hfg, hf, hg, hl.1, hl.2, h, not_lt.mpr h]
  · have ha : ¬ A.active f g x := fun h ↦ hl ⟨h.2.1, h.2.2.1⟩
    have hc : A.cut f g x = 0 := if_neg fun h ↦ hl ⟨h.2.1, h.2.2.1⟩
    simp [deleted, ha, hc, hfg, hl]

/-- Exact decomposition of the deficit of a single row. -/
theorem row_loss (hd : FamilyInDegree D A.S) (hf : f ∈ A.S) (hg : g ∈ A.S) :
    1 - A.row f g = discarded k f g + scale F D k *
      ((∑ x, A.deleted f g x) + (∑ x, A.cut f g x) + (∑ x, A.rejected f g x)) := by
  classical
  by_cases hfg : far k f g
  · have hh : k ≤ pairHeight f g := by have := hfg.2; omega
    have h := scaled_pair (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2 hh
    simp_rw [A.partition_pair hfg, Finset.sum_add_distrib] at h
    rw [discarded, if_pos hfg, zero_add, row]
    unfold P
    rw [← Finset.mul_sum, Finset.sum_comm, sub_eq_iff_eq_add, ← mul_add]
    exact h.symm
  · simp [row, P, weight, discarded, active, deleted, cut, rejected, hfg]

/-- Doubly summing gives an identity before division by N², including
the full cost of the discarded ordered pairs. -/
theorem total_loss (hd : FamilyInDegree D A.S) :
    (∑ f ∈ A.S, ∑ g ∈ A.S, (1 - A.row f g)) =
      (∑ f ∈ A.S, ∑ g ∈ A.S, discarded k f g) + scale F D k *
      ((∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.deleted f g x) +
       (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.cut f g x) +
       (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.rejected f g x)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro g hg
  rw [A.row_loss hd hf hg]
  simp only [← Finset.sum_add_distrib, ← Finset.mul_sum]

end Loss

section LowCounts

omit [Fintype F] in
theorem cut_time_le (x : CoeffSpace F (D + k)) :
    (∑ f ∈ A.S, ∑ g ∈ A.S, A.cut f g x) ≤
      ((if (A.live x).card < A.m then (A.live x).card * ((A.live x).card - 1)
        else 0 : ℕ) : ℝ) := by
  classical
  by_cases hR : (A.live x).card < A.m
  · rw [if_pos hR]
    have hfilt : A.S.filter (· ∈ A.live x) = A.live x := by
      ext v
      exact Finset.mem_filter.trans ⟨And.right, fun hv ↦ ⟨A.live_sub hv, hv⟩⟩
    calc
      _ ≤ ∑ f ∈ A.S, if f ∈ A.live x then (((A.live x).card - 1 : ℕ) : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro f _
        by_cases hf : f ∈ A.live x
        · rw [if_pos hf]
          have hsub : A.S.filter (· ∈ (A.live x).erase f) = (A.live x).erase f := by
            ext g
            exact Finset.mem_filter.trans
              ⟨And.right, fun hg ↦ ⟨A.live_sub (Finset.mem_of_mem_erase hg), hg⟩⟩
          calc
            _ ≤ ∑ g ∈ A.S, if g ∈ (A.live x).erase f then (1 : ℝ) else 0 := by
              apply Finset.sum_le_sum
              intro g _
              unfold cut
              split
              · rename_i h
                rw [if_pos (Finset.mem_erase.mpr ⟨h.1.1.symm, h.2.2.1⟩)]
              · split <;> norm_num
            _ = _ := by rw [Finset.sum_boole, hsub, Finset.card_erase_of_mem hf]
        · simp [cut, hf]
      _ = _ := by rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
  · simp [cut, hR]

/-- The actual loss from applying the threshold is bounded by the
truncated second factorial moment of the cleaned count. -/
theorem total_cut_le :
    (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.cut f g x) ≤
      (A.m : ℝ) * totalExcess D k A.S := by
  have he : (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.cut f g x) =
      ∑ x, ∑ f ∈ A.S, ∑ g ∈ A.S, A.cut f g x := by
    rw [Finset.sum_comm (s := Finset.univ)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [he]
  have h := truncatedPairs_le D k A.idx (closePair k) A.S A.m
  refine le_trans ?_ (show ((truncatedPairs D k A.idx (closePair k) A.S A.m : ℕ) : ℝ) ≤
    (A.m : ℝ) * totalExcess D k A.S by exact_mod_cast h)
  rw [truncatedPairs, Nat.cast_sum]
  exact Finset.sum_le_sum fun x _ ↦ A.cut_time_le x

/-- For a cover, dividing the truncation loss by N² costs at most m times
the original mean excess. -/
theorem normalized_cut_le (hS : IsCoveringFamily D k A.S) :
    scale F D k * (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.cut f g x) / (A.S.card : ℝ)^2 ≤
      (A.m : ℝ) * (totalExcess D k A.S : ℝ) / (Fintype.card F : ℝ) ^ (D + k) := by
  have hq : (0 : ℝ) < Fintype.card F := by positivity
  have hnk : (Fintype.card F : ℝ) ^ k ≤ (A.S.card : ℝ) := by
    exact_mod_cast Rank.power_le_family_card_of_cover hS
  have hn := lt_of_lt_of_le (pow_pos hq k) hnk
  apply (div_le_iff₀ (pow_pos hn 2)).mpr
  refine (mul_le_mul_of_nonneg_left A.total_cut_le scale_pos.le).trans ?_
  rw [scale, mul_comm 2 k, pow_mul]
  have hsq := pow_le_pow_left₀ (by positivity) hnk 2
  calc
    _ = (A.m : ℝ) * (totalExcess D k A.S : ℝ) / (Fintype.card F : ℝ) ^ (D+k) *
        ((Fintype.card F : ℝ) ^ k) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end LowCounts

section Rejections

/-- Completeness needed from the relation test. Only triples that could
survive the cleaning are relevant. -/
def complete : Prop :=
  ∀ f ∈ A.S, ∀ g ∈ A.S, ∀ u ∈ A.S, far k f g → k < pairHeight f u →
    k < pairHeight g u →
    (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u ≠ ⊥ → A.good f g u

open Classical in
/-- Rejected mass at one candidate third point and one time. -/
def drop (f g u : F[X]) (x : CoeffSpace F (D + k)) : ℝ :=
  if A.active f g x ∧ u ∈ A.live x ∧ ¬ A.allowed f g u then
    1 / ((A.live x).card : ℝ) else 0

omit [Fintype F] in
private theorem drop_mul_le (h : A.active f g x ∧ u ∈ A.live x ∧ ¬ A.allowed f g u) :
    (A.m : ℝ) * A.drop f g u x ≤ 1 := by
  have hpos : (0 : ℝ) < (A.live x).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨u, h.2.1⟩
  rw [drop, if_pos h, ← mul_div_assoc, mul_one, div_le_iff₀ hpos, one_mul]
  exact_mod_cast h.1.2.2.2

open Classical in
private theorem scaled_unrelated (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hd : (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u = ⊥)
    (hp : scale F D k * (∑ x : CoeffSpace F (D + k),
      if InKernel D k f x ∧ InKernel D k g x then (1 : ℝ) else 0) = 1) :
    scale F D k * (∑ x : CoeffSpace F (D + k),
      if (InKernel D k f x ∧ InKernel D k g x) ∧ InKernel D k u x then (1 : ℝ) else 0)
      = 1 / (Fintype.card F : ℝ)^k := by
  classical
  have h := tripleHits_mul_of_disjoint hu hDu hd
  rw [tripleHits, pairHits, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [Finset.sum_boole] at hp
  rw [Finset.sum_boole, eq_div_iff (by positivity), mul_assoc, ← hp]
  congr 1
  exact_mod_cast h

open Classical in
theorem drop_le (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hc : A.complete) (hf : f ∈ A.S) (hg : g ∈ A.S) (hu : u ∈ A.S) :
    scale F D k * ∑ x, (A.m : ℝ) * A.drop f g u x ≤
      (if u = f then 1 else 0 : ℝ) + (if u = g then 1 else 0 : ℝ) +
        1 / (Fintype.card F : ℝ)^k := by
  classical
  by_cases h : ∃ x, A.active f g x ∧ u ∈ A.live x ∧ ¬ A.allowed f g u
  · obtain ⟨x, ha, hul, hbad⟩ := h
    have ht : k ≤ pairHeight f g := by have := ha.1.2; omega
    have hp := scaled_pair (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2 ht
    by_cases he : u = f ∨ u = g
    · have hb : (1 : ℝ) ≤ (if u = f then 1 else 0 : ℝ) + (if u = g then 1 else 0 : ℝ) +
          1 / (Fintype.card F : ℝ)^k := by
        have hpos : (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ)^k := by positivity
        split_ifs <;> first | linarith | tauto
      refine le_trans ?_ hb
      rw [← hp]
      apply mul_le_mul_of_nonneg_left _ scale_pos.le
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : A.active f g y ∧ u ∈ A.live y ∧ ¬ A.allowed f g u
      · rw [if_pos (And.intro (A.live_hit hy.1.2.1) (A.live_hit hy.1.2.2.1))]
        exact A.drop_mul_le hy
      · rw [drop, if_neg hy, mul_zero]
        split <;> norm_num
    · push Not at he
      have hdj : (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u = ⊥ := by
        by_contra hn
        exact hbad ⟨he.1, he.2, hc f hf g hg u hu ha.1
          (A.live_far hd hi ha.2.1 hul he.1.symm)
          (A.live_far hd hi ha.2.2.1 hul he.2.symm) hn⟩
      rw [if_neg he.1, if_neg he.2, zero_add, zero_add,
        ← scaled_unrelated (hd u hu).1 (hd u hu).2 hdj hp]
      apply mul_le_mul_of_nonneg_left _ scale_pos.le
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : A.active f g y ∧ u ∈ A.live y ∧ ¬ A.allowed f g u
      · rw [if_pos (And.intro (And.intro (A.live_hit hy.1.2.1) (A.live_hit hy.1.2.2.1))
          (A.live_hit hy.2.1))]
        exact A.drop_mul_le hy
      · rw [drop, if_neg hy, mul_zero]
        split <;> norm_num
  · have hz (x : CoeffSpace F (D + k)) : A.drop f g u x = 0 := if_neg fun h' ↦ h ⟨x, h'⟩
    simp only [hz, mul_zero, Finset.sum_const_zero]
    split_ifs <;> positivity

/-- Cost of both endpoints and every unrelated third point in one row.
Multiplication by m leaves the statement valid even at m = 0. -/
theorem rejected_le (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hc : A.complete) (hf : f ∈ A.S) (hg : g ∈ A.S) :
    (A.m : ℝ) * (scale F D k * ∑ x, A.rejected f g x) ≤
      2 + (A.S.card : ℝ) / (Fintype.card F : ℝ)^k := by
  classical
  have h := Finset.sum_le_sum (s := A.S) (fun u hu ↦ A.drop_le hd hi hc hf hg hu)
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos hf, if_pos hg, Finset.sum_const,
    nsmul_eq_mul] at h
  rw [mul_left_comm]
  simp_rw [← Finset.mul_sum] at h
  convert h using 1 <;> first | rfl | ring

end Rejections


/-- A polynomial form of (7), after removing the common polynomial
factor and choosing the largest actual degree for homogenisation. -/
def related (k : ℕ) (f g u : F[X]) : Prop :=
  ∃ a b c : F[X], a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ PrimitiveRelation a b c ∧
    f * a + g * b = u * c ∧ max a.natDegree (max b.natDegree c.natDegree) < k

omit [Fintype F] in
private theorem primitive_of_short {a b c : F[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ha' : a ∈ degreeLT F k) (hb' : b ∈ degreeLT F k) (hc' : c ∈ degreeLT F k)
    (he : f * a + g * b = u * c) : related k f g u := by
  classical
  let I : Ideal F[X] := Ideal.span {a, b, c}
  let w := Submodule.IsPrincipal.generator I
  have hgen (p : F[X]) (hp : p ∈ I) : ∃ v, p = v * w :=
    (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hp
  obtain ⟨a₀, ea⟩ := hgen a (Ideal.subset_span (by simp : a ∈ ({a, b, c} : Set F[X])))
  obtain ⟨b₀, eb⟩ := hgen b (Ideal.subset_span (by simp : b ∈ ({a, b, c} : Set F[X])))
  obtain ⟨c₀, ec⟩ := hgen c (Ideal.subset_span (by simp : c ∈ ({a, b, c} : Set F[X])))
  have hw : w ≠ 0 := fun h ↦ ha (ea.trans (by rw [h, mul_zero]))
  have hbound {p v : F[X]} (hp : p ≠ 0) (hp' : p ∈ degreeLT F k) (ep : p = v * w) :
      v.natDegree < k := by
    rw [mem_degreeLT, degree_eq_natDegree hp] at hp'
    exact (natDegree_le_of_dvd ⟨w, ep⟩ hp).trans_lt (WithBot.coe_lt_coe.mp hp')
  refine ⟨a₀, b₀, c₀, fun h ↦ ha (ea.trans (by rw [h, zero_mul])),
    fun h ↦ hb (eb.trans (by rw [h, zero_mul])), fun h ↦ hc (ec.trans (by rw [h, zero_mul])),
    ?_, ?_, max_lt (hbound ha ha' ea) (max_lt (hbound hb hb' eb) (hbound hc hc' ec))⟩
  · have hwI : w ∈ Ideal.span ({a, b, c} : Set F[X]) := Submodule.IsPrincipal.generator_mem I
    obtain ⟨r, z, hz, hr⟩ := Ideal.mem_span_insert.mp hwI
    obtain ⟨s, y, hy, hs⟩ := Ideal.mem_span_insert.mp hz
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hy
    have bez : w = r * (a₀ * w) + (s * (b₀ * w) + c₀ * w * t) := by
      rw [← ea, ← eb, ← ec, ← ht, ← hs, ← hr]
    refine ⟨r, s, t, mul_right_cancel₀ hw ?_⟩
    rw [one_mul]
    calc
      _ = r * (a₀ * w) + (s * (b₀ * w) + c₀ * w * t) := by ring
      _ = _ := bez.symm
  · apply mul_right_cancel₀ hw
    rw [add_mul, mul_assoc, mul_assoc g, mul_assoc u, ← ea, ← eb, ← ec]
    exact he

omit [Fintype F] in
theorem related_of_intersection (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hg : g ≠ 0) (hDg : g.natDegree ≤ D) (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hfu : k < pairHeight f u) (hgu : k < pairHeight g u)
    (hd : (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u ≠ ⊥) :
    related k f g u := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  let L : CoeffSpace F (D + k) →ₗ[F] F[X] := Rank.coefficientPolynomialLinear (D + k)
  have hv' : L v ∈ ((shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k u).map L :=
    ⟨v, hv, rfl⟩
  have hv'0 : L v ≠ 0 := fun h ↦ hv0
    (Rank.coefficientPolynomialLinear_injective _ (h.trans (map_zero L).symm))
  unfold L at hv'
  rw [Submodule.map_inf _ (Rank.coefficientPolynomialLinear_injective _), Submodule.map_sup,
    map_shiftBlock hf hDf, map_shiftBlock hg hDg, map_shiftBlock hu hDu,
    Submodule.mem_inf, Submodule.mem_sup] at hv'
  obtain ⟨⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩, ⟨c, hc, he⟩⟩ := hv'
  have heq : f * a + g * b = u * c := hab.trans he.symm
  have hc0 : c ≠ 0 := fun h ↦ hv'0 (he.symm.trans (by rw [h, map_zero]))
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at heq
    exact hc0 (short_relation_zero hg hu hgu.le hb hc heq).2
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at heq
    exact hc0 (short_relation_zero hf hu hfu.le ha hc heq).2
  exact primitive_of_short ha0 hb0 hc0 ha hb hc heq

/-- The concrete choice (7) discharges the completeness condition. -/
def ofRelated (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (m : ℕ) : Transition F D k :=
  ⟨S, idx, m, related k⟩

omit [Fintype F] in
theorem ofRelated_complete {S : Finset F[X]} (hd : FamilyInDegree D S)
    (k : ℕ) (idx : F[X] → ℕ) (m : ℕ) :
    (ofRelated D k S idx m).complete := by
  intro f hf g hg u hu _ hfu hgu h
  exact related_of_intersection (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2
    (hd u hu).1 (hd u hu).2 hfu hgu h

section Application

/-- Explicit upper bound for the sum of row deficits. The second term still
counts actual pair deletions and is independent of the third-point test. -/
def lossBound : ℝ :=
  (∑ f ∈ A.S, ∑ g ∈ A.S, discarded k f g) +
  scale F D k * (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.deleted f g x) +
  scale F D k * ((A.m : ℝ) * totalExcess D k A.S) +
  (A.S.card : ℝ) ^ 2 * ((2 + (A.S.card : ℝ) / (Fintype.card F : ℝ)^k) / A.m)

theorem total_loss_le (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hc : A.complete) (hm : 0 < A.m) :
    (∑ f ∈ A.S, ∑ g ∈ A.S, (1 - A.row f g)) ≤ A.lossBound := by
  have hm' : (0 : ℝ) < A.m := by exact_mod_cast hm
  have hr : scale F D k * (∑ f ∈ A.S, ∑ g ∈ A.S, ∑ x, A.rejected f g x) ≤
      (A.S.card : ℝ) ^ 2 * ((2 + (A.S.card : ℝ) / (Fintype.card F : ℝ)^k) / A.m) := by
    let b : ℝ := (2 + (A.S.card : ℝ) / (Fintype.card F : ℝ)^k) / A.m
    calc
      _ = ∑ f ∈ A.S, ∑ g ∈ A.S, scale F D k * (∑ x, A.rejected f g x) := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ _f ∈ A.S, ∑ _g ∈ A.S, b := by
        refine Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun g hg ↦ ?_
        apply (le_div_iff₀ hm').mpr
        rw [mul_comm]
        exact A.rejected_le hd hi hc hf hg
      _ = _ := by simp only [b, Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
  rw [A.total_loss hd, lossBound, mul_add, mul_add, ← add_assoc, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left A.total_cut_le scale_pos.le)) hr

/-- Interface to the iteration. The numerical hypothesis concerns only the
explicit cost above. The row and column hypotheses have already been discharged. -/
theorem walkBounds (hd : FamilyInDegree D A.S) (hi : Set.InjOn A.idx (A.S : Set F[X]))
    (hc : A.complete) (hm : 0 < A.m) (hb : 25 * A.lossBound ≤ (A.S.card : ℝ) ^ 2) :
    Walk.Bounds A.S A.P := by
  refine ⟨fun f _ g _ u _ ↦ A.P_nonneg f g u, fun _ hf _ hg ↦ A.row_le_one hd hf hg,
    fun _ hf _ hu ↦ A.column_le_one hd hi hf hu, ?_⟩
  have h := A.total_loss_le hd hi hc hm
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, row] at h
  unfold Walk.row
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith [sq_nonneg (A.S.card : ℝ)]

end Application

end Transition

end

end FunctionFieldLRC.Quadratic

