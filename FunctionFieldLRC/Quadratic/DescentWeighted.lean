import FunctionFieldLRC.Quadratic.DescentGap
import FunctionFieldLRC.Quadratic.DescentWalk

/-!
# Capturing generators for degree descent

We use the sixty-fourth root of the field size as the weight base.
A density of at least 1/A in the symmetric transition bound produces
a generator list capturing at least a 1/(8A) fraction of the set.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

theorem descent_base {q : ℕ} (hq : 1 ≤ q) : ∃ b : ℝ, 1 ≤ b ∧ b ^ 64 = (q : ℝ) := by
  refine ⟨(q : ℝ) ^ ((64 : ℝ)⁻¹), Real.one_le_rpow (by exact_mod_cast hq) (by norm_num), ?_⟩
  simpa using Real.rpow_inv_natCast_pow (x := (q : ℝ))
    (by positivity) (show (64 : ℕ) ≠ 0 by decide)

variable {F : Type*} [Field F] {q A k d l J : ℕ} {S : Finset F[X]}
  {P : F[X] → F[X] → F[X] → ℝ} {b : ℝ}

theorem descent_weighted (hk : 2 ≤ k) (hJ : 1 ≤ J) (hJk : J ≤ k)
    (hl : 128 * k ≤ l * J) (hl' : l ≤ 129 * k)
    (hq : 10 ^ 10 ≤ q) (hkq : k ≤ q) (ha : 1 ≤ A) (haq : (8 * A) ^ 516 ≤ q)
    (hS : FamilyInDegree d S) (hn : 0 < S.card) (hnq : S.card ≤ 2 * q ^ k)
    (hbase : 1 ≤ b) (hb : b ^ 64 = (q : ℝ))
    (h0 : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, 0 ≤ P x g u)
    (h1 : ∀ x ∈ S, ∀ g ∈ S, ∑ u ∈ S, P x g u ≤ 1)
    (hsym : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, P x g u = P u g x)
    (hm : 1 / (A : ℝ) * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ S, ∑ g ∈ S, ∑ u ∈ S, P x g u)
    (hsup : EdgeSupport S P k) (hslope : WeightedSlopeBound S P k b (b ^ J)⁻¹) :
    ∃ v : List F[X], v.length ≤ l ∧ (∀ f ∈ v, f ∈ S) ∧
      1 / (A : ℝ) * (S.card : ℝ) ≤ 8 * ((excluded (2048 * k) S v).card : ℝ) := by
  have ha1 : 1 ≤ (A : ℝ) := by exact_mod_cast ha
  have ha0 : 0 < (A : ℝ) := zero_lt_one.trans_le ha1
  have hg : 0 < 1 / (A : ℝ) := by positivity
  have hg1 : 1 / (A : ℝ) ≤ 1 := (div_le_one ha0).mpr ha1
  have hgq : (8 / (1 / (A : ℝ))) ^ 516 ≤ (q : ℝ) := by
    rw [one_div, div_inv_eq_mul]
    exact_mod_cast haq
  have hb0 := zero_lt_one.trans_le hbase
  have hr : 0 ≤ (b ^ J)⁻¹ := by positivity
  have hr1 : (b ^ J)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hbase)
  have hr' : (b ^ J)⁻¹ * b ^ J ≤ 1 := (inv_mul_cancel₀ (by positivity : b ^ J ≠ 0)).le
  have hgap := descent_gap (q := (q : ℝ)) hk hJ hJk hl hl' (by exact_mod_cast hq)
    (by exact_mod_cast hkq) (Nat.cast_nonneg S.card) (by exact_mod_cast hnq)
    hg hg1 hbase hb hr hr' hgq
  have hl1 : 1 ≤ l := by
    by_contra! h
    rw [show l = 0 by omega, zero_mul] at hl
    omega
  exact descent_walk (by omega) hS hn hl1 hg hg1 h0 h1 hsym hm hsup hslope hbase hr hr1 hgap

end FunctionFieldLRC.Quadratic.LinearRange
