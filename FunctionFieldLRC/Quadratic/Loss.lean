import FunctionFieldLRC.Quadratic.Directions

/-!
# Numerical losses for the rational-direction transition

For q at least 100000, the threshold ⌈q/100⌉ makes the low-count
and third-point costs at most 11/1000 and 4/1000, respectively.
Each discarded ordered pair lies in a one-generator exclusion set.
The remaining hypothesis is the actual cleaning loss for far pairs.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Cleaning

noncomputable section

variable {F : Type*} [Field F] {D k L : ℕ} {S : Finset F[X]} {f g : F[X]}

local instance directionGCD (F : Type*) [Field F] : GCDMonoid F[X] := by
  classical
  exact EuclideanDomain.gcdMonoid F[X]

private theorem singleton_direction {a b : F[X]} (hb : b ≠ 0)
    (ha' : a.natDegree ≤ L) (hb' : b.natDegree ≤ L) (he : f * a = g * b) :
    InDirections L [f] g := by
  refine ⟨b, fun _ ↦ a, hb, hb', fun _ ↦ ha', ?_⟩
  change (∑ i : Fin 1, [f].get i * a) = g * b
  rw [Fin.sum_univ_one]
  exact he

/-- The numerator and denominator are the two cofactors after cancelling
the gcd. The maximum in pairHeight takes care of the factor at infinity. -/
theorem inDirections_singleton_of_height (hf : f ≠ 0) (hh : pairHeight f g ≤ L) :
    InDirections L [f] g := by
  unfold pairHeight at hh
  have hd : GCDMonoid.gcd f g ≠ 0 := gcd_ne_zero_of_left hf
  refine singleton_direction (left_div_gcd_ne_zero hf) (max_le_iff.mp hh).2
    (max_le_iff.mp hh).1 ?_
  apply mul_left_cancel₀ hd
  rw [mul_left_comm _ f, EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right f g),
    mul_left_comm _ g, EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left f g), mul_comm]

namespace Transition

/-- The diagonal is also discarded, and is already in the exclusion set. -/
theorem excluded_of_not_far (hf : f ∈ S) (hg : g ∈ S) (hf0 : f ≠ 0) (h : ¬ far k f g) :
    g ∈ excluded (12*k) S [f] := by
  refine excluded_spec.mpr ⟨hg, by simpa using hf, ?_⟩
  by_cases he : f = g
  · subst g
    exact singleton_direction (a := 1) one_ne_zero (by simp) (by simp) rfl
  · have hh : pairHeight f g ≤ 2*k := le_of_not_gt fun ht ↦ h ⟨he, ht⟩
    exact inDirections_singleton_of_height hf0 (by omega)

/-- No one-point seed captures more than a thousandth of the family. -/
def smallSingletons (k : ℕ) (S : Finset F[X]) : Prop :=
  ∀ f ∈ S, 1000 * (excluded (12*k) S [f]).card ≤ S.card

theorem discarded_bound (hd : FamilyInDegree D S) (hs : smallSingletons k S) :
    1000 * (∑ f ∈ S, ∑ g ∈ S, discarded k f g) ≤ (S.card : ℝ) ^ 2 := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _f ∈ S, (S.card : ℝ) := by
      refine Finset.sum_le_sum fun f hf ↦ ?_
      have h : (∑ g ∈ S, discarded k f g) ≤ ((excluded (12*k) S [f]).card : ℝ) := by
        let B := excluded (12*k) S [f]
        have hB : S.filter (· ∈ B) = B := by
          ext g
          exact Finset.mem_filter.trans
            ⟨And.right, fun hg ↦ ⟨(excluded_spec.mp hg).1, hg⟩⟩
        calc
          _ ≤ ∑ g ∈ S, if g ∈ B then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun g hg ↦ ?_
            unfold discarded
            split
            · split <;> norm_num
            · rename_i hbad
              rw [if_pos (show g ∈ B from excluded_of_not_far hf hg (hd f hf).1 hbad)]
          _ = _ := by rw [Finset.sum_boole, hB]
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1000)).trans ?_
      exact_mod_cast hs f hf
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sq]

/-- Integer version of the rounding convention in (10). -/
def cutoff (q : ℕ) : ℕ := (q + 99) / 100

theorem cutoff_lower {q : ℕ} (hq : 100000 ≤ q) : 1000 ≤ cutoff q := by
  unfold cutoff
  omega

theorem cutoff_upper {q : ℕ} (hq : 100000 ≤ q) :
    1000 * cutoff q ≤ 11 * (q - 1) := by
  unfold cutoff
  omega

private theorem size_le_twice {q n k : ℕ} (hq : 2 ≤ q) (hn : n ≤ projectiveThreshold q k) :
    n ≤ 2 * q ^ k := by
  have h1 : 1 ≤ q - 1 := by omega
  have h2 := Nat.mul_le_mul_left (n - q ^ k) h1
  have h3 := size_excess_mul_le (by omega : 1 ≤ q) hn
  omega

theorem endpoint_budget {q n k : ℕ} (hq : 100000 ≤ q) (hn : n ≤ projectiveThreshold q k) :
    1000 * ((2 + (n : ℝ) / (q : ℝ) ^ k) / cutoff q) ≤ 4 := by
  have hm : (1000 : ℝ) ≤ cutoff q := by exact_mod_cast cutoff_lower hq
  have hp : (0 : ℝ) < (q : ℝ) ^ k := by
    have : 0 < q := by omega
    positivity
  have hn' : (n : ℝ) / (q : ℝ) ^ k ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast size_le_twice (by omega : 2 ≤ q) hn
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : (0 : ℝ) < cutoff q)]
  linarith

variable [Fintype F]

/-- The low-count term, with its original coefficient-space normalization. -/
theorem cutoff_budget (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F) :
    1000 * (scale F D k * ((cutoff (Fintype.card F) : ℝ) * totalExcess D k S)) ≤
      11 * (S.card : ℝ) ^ 2 := by
  have ht : 1000 * (cutoff (Fintype.card F) * totalExcess D k S) ≤
      11 * Fintype.card F ^ (D + k) := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ (cutoff_upper hq)).trans ?_
    rw [mul_assoc, mul_comm (Fintype.card F - 1)]
    exact Nat.mul_le_mul_left _ (totalExcess_mul_le hS hN)
  have htr : (1000 : ℝ) * (cutoff (Fintype.card F) * (totalExcess D k S : ℝ)) ≤
      11 * (Fintype.card F : ℝ) ^ (D + k) := by exact_mod_cast ht
  have hc : (Fintype.card F : ℝ) ^ k ≤ S.card := by
    exact_mod_cast Rank.power_le_family_card_of_cover hS
  have hp : (Fintype.card F : ℝ) ^ (D + k) ≠ 0 := by positivity
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left htr scale_pos.le).trans ?_
  rw [scale, mul_comm 2 k, pow_mul]
  calc
    _ = 11 * ((Fintype.card F : ℝ) ^ k) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 2) (by norm_num)

/-- The concrete transition (10), including the integer cut-off. -/
def rationalKernel (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) : Transition F D k :=
  ofRelated D k S idx (cutoff (Fintype.card F))

/-- The total loss due to deletion of far ordered pairs, scaled by q^(2k)
and divided by the number of times. Each deleted pair at a fixed time is
counted only once, even if both endpoints were removed. -/
def deletionCost (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) : ℝ :=
  scale F D k * (∑ f ∈ S, ∑ g ∈ S, ∑ x, (rationalKernel D k S idx).deleted f g x)

variable {idx : F[X] → ℕ}

/-- Before estimating the actual deletion loss, all other losses combined
cost at most 16/1000 of the number of ordered pairs. -/
theorem lossBound_without_deletion (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F)
    (hs : smallSingletons k S) (idx : F[X] → ℕ) :
    1000 * ((rationalKernel D k S idx).lossBound - deletionCost D k S idx) ≤
      16 * (S.card : ℝ) ^ 2 := by
  have hd := discarded_bound hS.1 hs
  have ht := cutoff_budget hS hN hq
  have he := mul_le_mul_of_nonneg_left (endpoint_budget hq hN) (sq_nonneg (S.card : ℝ))
  simp only [lossBound, deletionCost, rationalKernel, ofRelated]
  linarith only [hd, ht, he]

/-- The numerical part of (11), conditional only on the remaining cleaning
estimate and the absence of a large one-generator seed. -/
theorem lossBound_of_deletionCost (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F)
    (hs : smallSingletons k S)
    (hc : deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100) :
    25 * (rationalKernel D k S idx).lossBound ≤ (S.card : ℝ) ^ 2 := by
  linarith only [lossBound_without_deletion hS hN hq hs idx, hc, sq_nonneg (S.card : ℝ)]

theorem row_deficit_of_deletionCost (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X]))
    (hc : deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100) :
    25 * (∑ f ∈ S, ∑ g ∈ S, (1 - (rationalKernel D k S idx).row f g)) ≤ (S.card : ℝ) ^ 2 := by
  have hm : 0 < cutoff (Fintype.card F) := lt_of_lt_of_le (by decide) (cutoff_lower hq)
  have h := (rationalKernel D k S idx).total_loss_le hS.1 hi
    (ofRelated_complete hS.1 k idx _) hm
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 25)).trans
    (lossBound_of_deletionCost hS hN hq hs hc)

/-- Actual transition bounds for the generator iteration. -/
theorem walkBounds_of_deletionCost (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k) (hq : 100000 ≤ Fintype.card F)
    (hs : smallSingletons k S) (hi : Set.InjOn idx (S : Set F[X]))
    (hc : deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100) :
    Walk.Bounds S (rationalKernel D k S idx).P :=
  (rationalKernel D k S idx).walkBounds hS.1 hi (ofRelated_complete hS.1 k idx _)
    (lt_of_lt_of_le (by decide) (cutoff_lower hq)) (lossBound_of_deletionCost hS hN hq hs hc)

end Transition

end

end FunctionFieldLRC.Quadratic

