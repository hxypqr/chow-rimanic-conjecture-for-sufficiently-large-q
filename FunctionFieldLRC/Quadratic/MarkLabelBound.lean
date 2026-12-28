import FunctionFieldLRC.Quadratic.MarkLabelCost
import FunctionFieldLRC.Quadratic.MarkTypes
import FunctionFieldLRC.Quadratic.MarkAux

/-!
# Label costs controlled by the prime statistics

The distinct cubic factors determine the factorial denominator. For a
nonzero cubic multiplicity, the corresponding count of available cubics
is at least one, allowing its exponent to increase from r to h.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

variable {F : Type*} [Field F] [Fintype F] {D k N e h r : ℕ} {S C G : Finset F[X]}
    {ν : F[X] → ℝ} {b : ℝ} {f y H a : F[X]}

private theorem label_combine {s t : ℕ} {L A X Y K m n T : ℝ}
    (hL : L ≤ A ^ e * X ^ r * Y ^ t) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hK : 1 ≤ K) (hm : 0 ≤ m) (hn : 0 ≤ n) (he : s + t ≤ e)
    (hx : X ^ r ≤ (K * m) ^ s) (hy : Y ≤ K * n) (ht : A * K ≤ T) :
    L ≤ T ^ e * (m ^ s * n ^ t) := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  calc
    _ ≤ A ^ e * (K * m) ^ s * (K * n) ^ t :=
      hL.trans (mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity))
        (pow_le_pow_left₀ hY hy t) (by positivity) (by positivity))
    _ = (A ^ e * K ^ (s + t)) * (m ^ s * n ^ t) := by rw [pow_add, mul_pow, mul_pow]; ring
    _ ≤ (A ^ e * K ^ e) * (m ^ s * n ^ t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK he) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht _) (by positivity)

private theorem labelCost_pre (hH : H ≠ 0) (ha : a ∈ labelType H e h r) :
    labelCost H a * (r.factorial : ℝ) ≤
      (1600 : ℝ) ^ e * (markOmega 3 H : ℝ) ^ r * (markOmega 4 H : ℝ) ^ ((e - 3 * h) / 4) := by
  obtain ⟨_, hd, _, hh, hr, _⟩ := mem_labelType.mp ha
  have hc : ((labelType H e h r).card : ℝ) * r.factorial ≤
      (100 : ℝ) ^ e * (markOmega 3 H : ℝ) ^ r * (markOmega 4 H : ℝ) ^ ((e - 3 * h) / 4) := by
    exact_mod_cast labelType_card hH (show (labelType H e h r).Nonempty from ⟨a, ha⟩)
  rw [labelCost, hd, hh, hr, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (16 : ℝ) ^ e)).trans_eq ?_
  rw [show (1600 : ℝ) = 16 * 100 by norm_num, mul_pow]
  ring

/-- The large-degree branch only needs the two counts to be O(q). -/
theorem labelCost_large (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hf : f ≠ 0) (hy : y ∈ S) (hty : TypicalNeighbor D k S C ν b f y)
    (ha : a ∈ labelType (center f y) e h r) (hq : 1000000 ≤ Fintype.card F)
    (hD : D ≤ Fintype.card F ^ 2) :
    labelCost (center f y) a ≤ (10 ^ 28 : ℝ) ^ e *
      (Fintype.card F : ℝ) ^ (r + (e - 3 * h) / 4) := by
  have hl (i : ℕ) : markMoment S C ν i y ≤ 10 ^ 8 * (Fintype.card F : ℝ) := by
    refine (ht.markMoment_le hs hq i hy).trans ?_
    rw [div_le_iff₀ (by positivity), mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD) (by positivity)
  have h3 : (markOmega 3 (center f y) : ℝ) ≤ 10 ^ 22 * (Fintype.card F : ℝ) := by
    linarith only [hty.cubic, hl 3]
  have h4 : (markOmega 4 (center f y) : ℝ) ≤ 10 ^ 22 * (Fintype.card F : ℝ) := by
    linarith only [hty.high, hl 4]
  obtain ⟨hr, he, _⟩ := labelType_spec (center_ne hf _) ha
  have hfac : 1 ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hc : 0 ≤ labelCost (center f y) a := by unfold labelCost; positivity
  rw [pow_add]
  refine (le_mul_of_one_le_right hc hfac).trans ?_
  exact label_combine (K := (10 : ℝ) ^ 22) (labelCost_pre (center_ne hf _) ha)
    (by norm_num) (by positivity) (by norm_num) (by positivity) (by positivity)
    (by omega) (pow_le_pow_left₀ (by positivity) h3 _) h4 (by norm_num)

omit [Fintype F] in
private theorem label_moment_nonneg (hν : ∀ f, 0 ≤ ν f) (i : ℕ) :
    0 ≤ markMoment S C ν i y := by
  classical
  rw [markMoment_filter]
  exact Finset.sum_nonneg fun p _ => markPrimeProb_nonneg C hν p

/-- The centered label cost, expressed in the masses available after
discarding shared and previously used primes. -/
theorem labelCost_moments (hν : ∀ f, 0 ≤ ν f) (hf : f ≠ 0)
    (hty : TypicalNeighbor D k S C ν b f y)
    (ha : a ∈ labelType (center f y) e h r) :
    labelCost (center f y) a * (r.factorial : ℝ) ≤ (10 ^ 35 : ℝ) ^ e *
      ((markMoment S C ν 3 y / 2) ^ h * (markMoment S C ν 4 y / 2) ^ ((e - 3 * h) / 4)) := by
  obtain ⟨hr, he, _, _, hp⟩ := labelType_spec (center_ne hf _) ha
  have h3 : (markOmega 3 (center f y) : ℝ) ≤ 2 * 10 ^ 14 * (markMoment S C ν 3 y / 2) := by
    linarith only [hty.cubic]
  have h4 : (markOmega 4 (center f y) : ℝ) ≤ 2 * 10 ^ 14 * (markMoment S C ν 4 y / 2) := by
    linarith only [hty.high]
  have hu : (markOmega 3 (center f y) : ℝ) ^ r ≤
      (2 * 10 ^ 14 * (markMoment S C ν 3 y / 2)) ^ h := by
    by_cases hz : h = 0
    · rw [hz, show r = 0 by omega, pow_zero, pow_zero]
    have hh : 1 ≤ (markOmega 3 (center f y) : ℝ) := by
      exact_mod_cast (show 1 ≤ markOmega 3 (center f y) from hp (Nat.pos_of_ne_zero hz))
    exact (pow_le_pow_right₀ hh hr).trans (pow_le_pow_left₀ (by positivity) h3 h)
  exact label_combine (K := (2 : ℝ) * 10 ^ 14) (labelCost_pre (center_ne hf _) ha)
    (by norm_num) (by positivity) (by norm_num)
    (div_nonneg (label_moment_nonneg hν 3) (by norm_num))
    (div_nonneg (label_moment_nonneg hν 4) (by norm_num))
    (by omega) hu h4 (by norm_num)

/-- At a typical centre, use the ambient degree budget for all primes
of degree at least four and the cubic population for the others. -/
theorem labelType_center (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hf : f ∈ G) (hn : (labelType f e h r).Nonempty) :
    ((labelType f e h r).card : ℝ) * r.factorial ≤ (10 ^ 17 : ℝ) ^ e *
      (markTotal S C ν 3 ^ r * (D : ℝ) ^ ((e - 3 * h) / 4)) := by
  have hf0 := (hs.near.degree f (ht.core (ht.centers hf))).1
  have hc : ((labelType f e h r).card : ℝ) * r.factorial ≤
      (100 : ℝ) ^ e * (markOmega 3 f : ℝ) ^ r * (markOmega 4 f : ℝ) ^ ((e - 3 * h) / 4) := by
    exact_mod_cast labelType_card hf0 hn
  obtain ⟨a, ha⟩ := hn
  obtain ⟨hr, he, _⟩ := labelType_spec hf0 ha
  have h3 := (ht.typical f hf).cubic
  have h4 : (markOmega 4 f : ℝ) ≤ 10 ^ 14 * (D : ℝ) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact_mod_cast (markOmega_le 4 hf0).trans_eq (ht.typical f hf).full
  have hm : 0 ≤ markTotal S C ν 3 :=
    Finset.sum_nonneg fun p _ => markPrimeProb_nonneg C ht.nonneg p
  exact label_combine (K := (10 : ℝ) ^ 14) hc (by norm_num) (by positivity)
    (by norm_num) hm (by positivity) (by omega)
    (pow_le_pow_left₀ (by positivity) h3 _) h4 (by norm_num)

end FunctionFieldLRC.Quadratic.LinearRange
