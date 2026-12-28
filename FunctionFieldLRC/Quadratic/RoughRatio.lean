import FunctionFieldLRC.Quadratic.RoughPrimes
import FunctionFieldLRC.Quadratic.RoughBounds
import FunctionFieldLRC.Quadratic.RoughRecurrence

/-!
# Normalizing the recurrence for rough polynomial counts

Keeping only divisors of degree at least J costs at most the contribution
from proper divisors in Gauss's formula. Dividing the recurrence by q^r
therefore yields a coefficient within 2/q^⌈h/2⌉ of one at every index h.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {F : Type*} [Field F] [Fintype F] {J r : ℕ}

private noncomputable def roughMass (F : Type*) [Field F] [Fintype F] (J h : ℕ) : ℕ :=
  ∑ d ∈ h.divisors.filter (J ≤ ·), d * (roughPrimes F d).card

private theorem rough_mass_bounds {h : ℕ} (hJ : 2 ≤ J) (hq : 16 ≤ Fintype.card F) (hh : J ≤ h) :
    1 - 2 / (Fintype.card F : ℝ) ^ ((h + 1) / 2) ≤
      (roughMass F J h : ℝ) / (Fintype.card F : ℝ) ^ h ∧
      (roughMass F J h : ℝ) / (Fintype.card F : ℝ) ^ h ≤ 1 := by
  have hq₀ : 0 < (Fintype.card F : ℝ) := by positivity
  constructor
  · have hmem : h ∈ h.divisors.filter (J ≤ ·) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩, hh⟩
    have hle : h * (roughPrimes F h).card ≤ roughMass F J h :=
      Finset.single_le_sum (f := fun d => d * (roughPrimes F d).card)
        (fun _ _ => Nat.zero_le _) hmem
    have herror := rough_prime_error (F := F) (show 2 ≤ h by omega) (by omega)
    have he : (Fintype.card F : ℝ) ^ h ≤
        roughMass F J h + 2 * (Fintype.card F : ℝ) ^ (h / 2) := by
      exact_mod_cast (show Fintype.card F ^ h ≤
        roughMass F J h + 2 * Fintype.card F ^ (h / 2) by omega)
    have hpow : (Fintype.card F : ℝ) ^ h =
        (Fintype.card F : ℝ) ^ (h / 2) * (Fintype.card F : ℝ) ^ ((h + 1) / 2) := by
      rw [← pow_add, show h / 2 + (h + 1) / 2 = h by omega]
    rw [le_div_iff₀ (by positivity), sub_mul, one_mul]
    have hd : 2 / (Fintype.card F : ℝ) ^ ((h + 1) / 2) * (Fintype.card F : ℝ) ^ h =
        2 * (Fintype.card F : ℝ) ^ (h / 2) := by
      rw [hpow, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
    rw [hd]
    linarith
  · have hle : roughMass F J h ≤ Fintype.card F ^ h := by
      rw [← rough_gauss F (show 1 ≤ h by omega)]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    rw [div_le_one (by positivity)]
    exact_mod_cast hle

private theorem rough_normalize (F : Type*) [Field F] [Fintype F] {c : ℕ → ℕ}
    (hc : r * c r = ∑ h ∈ Finset.Icc J r, roughMass F J h * c (r - h)) :
    (r : ℝ) * ((c r : ℝ) / (Fintype.card F : ℝ) ^ r) =
      ∑ h ∈ Finset.Icc J r, ((roughMass F J h : ℝ) / (Fintype.card F : ℝ) ^ h) *
        ((c (r - h) : ℝ) / (Fintype.card F : ℝ) ^ (r - h)) := by
  rw [← mul_div_assoc, ← Nat.cast_mul, hc, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Nat.cast_mul, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).2]

/-- Uniform density bounds for any counting sequence satisfying the rough
polynomial recurrence at and above the threshold J. -/
theorem rough_ratio (F : Type*) [Field F] [Fintype F] (c : ℕ → ℕ)
    (hJ : 2 ≤ J) (hq : 16 ≤ Fintype.card F)
    (h0 : c 0 = 1) (hz : ∀ r, 0 < r → r < J → c r = 0)
    (hc : ∀ r, J ≤ r → r * c r = ∑ h ∈ Finset.Icc J r,
      (∑ d ∈ h.divisors.filter (J ≤ ·), d * (roughPrimes F d).card) * c (r - h))
    (hr : J ≤ r) :
    1 / (4 * (J : ℝ)) ≤ (c r : ℝ) / (Fintype.card F : ℝ) ^ r ∧
      (c r : ℝ) / (Fintype.card F : ℝ) ^ r ≤ 1 / (J : ℝ) := by
  let θ := fun n => (c n : ℝ) / (Fintype.card F : ℝ) ^ n
  have hθ : ∀ n, 0 ≤ θ n := by intro n; unfold θ; positivity
  have hrec (n : ℕ) (hn : J ≤ n) : (n : ℝ) * θ n =
      ∑ h ∈ Finset.Icc J n,
        ((roughMass F J h : ℝ) / (Fintype.card F : ℝ) ^ h) * θ (n - h) :=
    rough_normalize F (c := c) (hc n hn)
  refine rough_bounds θ hJ hq (by simp [θ, h0]) (fun n hn hn' => by simp [θ, hz n hn hn'])
    ?_ ?_ r hr
  · intro n hn
    rw [hrec n hn]
    refine Finset.sum_le_sum fun h hh => mul_le_of_le_one_left (hθ _) ?_
    exact (rough_mass_bounds hJ hq (Finset.mem_Icc.mp hh).1).2
  · intro n hn
    rw [hrec n hn]
    refine Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_right ?_ (hθ _)
    exact (rough_mass_bounds hJ hq (Finset.mem_Icc.mp hh).1).1

/-- The density of monic degree-r polynomials with no prime factor
of degree less than J lies between 1/(4J) and 1/J. -/
theorem roughLayer_ratio (F : Type*) [Field F] [Fintype F]
    (hJ : 2 ≤ J) (hq : 16 ≤ Fintype.card F) (hr : J ≤ r) :
    1 / (4 * (J : ℝ)) ≤ ((roughLayer F J r).card : ℝ) / (Fintype.card F : ℝ) ^ r ∧
      ((roughLayer F J r).card : ℝ) / (Fintype.card F : ℝ) ^ r ≤ 1 / (J : ℝ) :=
  rough_ratio F (fun n => (roughLayer F J n).card) hJ hq (roughLayer_zero F J)
    (fun _ hn hn' => roughLayer_small F hn hn')
    (fun n _ => rough_recurrence F hJ n) hr

/-- Integer form of the same bounds. -/
theorem roughLayer_card_bounds (F : Type*) [Field F] [Fintype F]
    (hJ : 2 ≤ J) (hq : 16 ≤ Fintype.card F) (hr : J ≤ r) :
    Fintype.card F ^ r ≤ 4 * J * (roughLayer F J r).card ∧
      J * (roughLayer F J r).card ≤ Fintype.card F ^ r := by
  have hJ' : 0 < (J : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := roughLayer_ratio F hJ hq hr
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (4 * (J : ℝ))] at hl
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (J : ℝ)] at hu
  exact_mod_cast And.intro hl hu

end FunctionFieldLRC.Quadratic.LinearRange
