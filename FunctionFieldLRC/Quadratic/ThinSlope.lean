import FunctionFieldLRC.Quadratic.IsolatedOutput
import FunctionFieldLRC.Quadratic.Slope

/-!
# A single surviving output on each slope

Two outputs on one slope have height at most twice the shift length.
The original cleaning removes ties at small height. Isolation then
prevents simultaneous survival throughout the remaining interval.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Cleaning

variable {F : Type*} [Field F] {D k : ℕ}
    {S U : Finset F[X]} {idx : F[X] → ℕ} {f g u v : F[X]}

/-- Cross multiplication cancels the common slope coefficients. -/
theorem same_slope_height {e d : Edge F} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : e.Valid k f g u) (hd : d.Valid k f g v) (hs : e.A * d.B = e.B * d.A) :
    pairHeight u v ≤ 2 * k := by
  have hrel : u * (e.C * d.A) = v * (d.C * e.A) := by
    rw [← mul_assoc, ← he.relation, ← mul_assoc v, ← hd.relation,
      add_mul, add_mul, mul_assoc g, ← hs, mul_comm e.A d.B, ← mul_assoc g]
    ring
  have hdeg {a b : F[X]} (ha : a ≠ 0) (hb : b ≠ 0)
      (h₁ : a.natDegree < k) (h₂ : b.natDegree < k) :
      a * b ∈ degreeLT F (2 * k + 1) := by
    rw [mem_degreeLT, degree_eq_natDegree (mul_ne_zero ha hb), natDegree_mul ha hb]
    exact WithBot.coe_lt_coe.mpr (show a.natDegree + b.natDegree < 2 * k + 1 by omega)
  by_contra! h
  have hz := short_relation_zero (k := 2 * k + 1) hu hv h
    (hdeg he.C_ne hd.A_ne (he.C_le.trans_lt he.lt) (hd.A_le.trans_lt hd.lt))
    (hdeg hd.C_ne he.A_ne (hd.C_le.trans_lt hd.lt) (he.A_le.trans_lt he.lt)) hrel
  exact mul_ne_zero he.C_ne hd.A_ne hz.1

variable [Fintype F]

private theorem thinWeight_spec {x : CoeffSpace F (D + k)}
    (hp : thinWeight D k S idx f g u x ≠ 0) :
    let A := rationalKernel D k S idx
    isolated D k S u x ∧ A.active f g x ∧ u ∈ A.live x ∧
      thinWeight D k S idx f g u x = 1 / ((A.live x).card : ℝ) := by
  unfold thinWeight weight at *
  split at hp
  · rename_i hi
    split at hp
    · rename_i hw
      exact ⟨hi, hw.1, hw.2.1, by rw [if_pos hi, if_pos hw]⟩
    · exact (hp rfl).elim
  · exact (hp rfl).elim

open Classical in
private theorem thinWeight_sum (hd : FamilyInDegree D S)
    (hi : Set.InjOn idx (S : Set F[X]))
    (hsep : ∀ u ∈ U, ∀ v ∈ U, pairHeight u v ≤ 2 * k)
    (x : CoeffSpace F (D + k)) :
    (∑ u ∈ U, thinWeight D k S idx f g u x) ≤
      (if InKernel D k f x ∧ InKernel D k g x then (1 : ℝ) else 0) *
        (100 / (Fintype.card F : ℝ)) := by
  classical
  let A := rationalKernel D k S idx
  by_cases h : ∃ u ∈ U, thinWeight D k S idx f g u x ≠ 0
  · obtain ⟨u, hu, hp⟩ := h
    obtain ⟨his, ha, hul, he⟩ := thinWeight_spec hp
    have hzero : ∀ v ∈ U, v ≠ u → thinWeight D k S idx f g v x = 0 := by
      intro v hv hne
      by_contra hp'
      have hvl := (thinWeight_spec hp').2.2.1
      have hf := A.live_far hd hi hul hvl (Ne.symm hne)
      exact (hsep u hu v hv).not_gt (his v (A.live_hits hvl) hf)
    rw [Finset.sum_eq_single_of_mem u hu hzero, he,
      if_pos ⟨A.live_hit ha.2.1, A.live_hit ha.2.2.1⟩, one_mul]
    have hm : cutoff (Fintype.card F) ≤ (A.live x).card := ha.2.2.2
    have hq : Fintype.card F ≤ 100 * (A.live x).card := by unfold cutoff at hm; omega
    have hl : 0 < (A.live x).card := Finset.card_pos.mpr ⟨u, hul⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hq
  · push Not at h
    rw [Finset.sum_eq_zero h]
    split <;> positivity

/-- First application of the path argument, with constant 100. -/
theorem thinP_slope (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X])) :
    ∀ x ∈ S, ∀ g ∈ S, ∀ U ⊆ S, (∀ u ∈ U, 0 < thinP D k S idx x g u) →
      (∀ u ∈ U, ∀ v ∈ U,
        (edge k x g u).A * (edge k x g v).B = (edge k x g u).B * (edge k x g v).A) →
      (∑ u ∈ U, thinP D k S idx x g u) ≤ 100 / (Fintype.card F : ℝ) := by
  classical
  intro f hf g hg U hU hp hs
  have hsep : ∀ u ∈ U, ∀ v ∈ U, pairHeight u v ≤ 2 * k := by
    intro u hu v hv
    exact same_slope_height (hd u (hU hu)).1 (hd v (hU hv)).1
      (thinP_valid (hp u hu)) (thinP_valid (hp v hv)) (hs u hu v hv)
  by_cases hfar : far k f g
  · have hfg : k ≤ pairHeight f g := by have := hfar.2; omega
    have he := scaled_pair (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2 hfg
    unfold thinP
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ =>
      thinWeight_sum (f := f) (g := g) hd hi hsep x)) scale_pos.le)
    rw [← Finset.sum_mul, ← mul_assoc, he, one_mul]
  · simpa [thinP, thinWeight, weight, active, hfar] using
      (show (0 : ℝ) ≤ 100 / (Fintype.card F : ℝ) by positivity)

end FunctionFieldLRC.Quadratic.LinearRange
