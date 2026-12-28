import FunctionFieldLRC.Quadratic.PrimeWeight
import FunctionFieldLRC.Quadratic.PrimeIncidence
import FunctionFieldLRC.Quadratic.RegularModel

/-!
# Trimming high prime weights

The first moment and the tail are measured relative to the original
family. This does not require covering in the new space.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {a : ℝ} {N d : ℕ}

theorem weight_mean (ha : 1 ≤ a) (hpow : a ^ 16 = (Fintype.card F : ℝ))
    (hD : D ≤ Fintype.card F ^ 6) (hd : FamilyInDegree D S) (hc : S.card ≤ N)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ r : ℕ, 0 < Q.natDegree + r →
      (homogeneousFibre D S Q r).card * (Fintype.card F - 1) ≤ 148 * N) :
    (∑ f ∈ S, primeWeight a f) * a ^ 9 ≤ 2073 * (N : ℝ) := by
  classical
  simp_rw [weight_split]
  rw [Finset.sum_add_distrib, add_mul]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hL (d : ℕ) (hd' : d ∈ Finset.range 7) :
      (∑ f ∈ S, (((primeSupport f).filter fun P => P.natDegree = d).card : ℝ) /
        a ^ (15 * d)) * a ^ 9 ≤ 296 * (N : ℝ) := by
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact low_weight_layer ha hpow hq (Finset.mem_range.mp hd') (prime_incidence hd hr)
  rw [Finset.sum_comm]
  have h1 := Finset.sum_le_sum hL
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := Finset.sum_le_sum (s := S) fun f hf =>
    high_weight ha hpow (hd f hf).1 ((hd f hf).2.trans hD)
  rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have hc' : (S.card : ℝ) ≤ N := by exact_mod_cast hc
  exact (add_le_add h1 (h2.trans hc')).trans (by norm_num; linarith)

theorem weight_tail (ha : 1 ≤ a) (hpow : a ^ 16 = (Fintype.card F : ℝ))
    (hD : D ≤ Fintype.card F ^ 6) (hd : FamilyInDegree D S) (hc : S.card ≤ N)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ r : ℕ, 0 < Q.natDegree + r →
      (homogeneousFibre D S Q r).card * (Fintype.card F - 1) ≤ 148 * N) :
    ((S.filter fun f => 1 < primeWeight a f).card : ℝ) * a ^ 9 ≤ 2073 * (N : ℝ) := by
  have ha' : 0 < a := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (weight_mean ha hpow hD hd hc hr)
  let T := S.filter fun f => 1 < primeWeight a f
  calc
    _ = ∑ _f ∈ T, (1 : ℝ) := by simp [T]
    _ ≤ ∑ f ∈ T, primeWeight a f :=
      Finset.sum_le_sum fun _ hf => (Finset.mem_filter.mp hf).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun f _ _ => Finset.sum_nonneg fun P _ => by positivity

def weightBase (q : ℕ) : ℝ := (q : ℝ) ^ ((16 : ℝ)⁻¹)

theorem weightBase_pow {q : ℕ} : weightBase q ^ 16 = (q : ℝ) := by
  simpa [weightBase] using Real.rpow_inv_natCast_pow (x := (q : ℝ))
    (by positivity) (show (16 : ℕ) ≠ 0 by decide)

theorem weightBase_ge {q : ℕ} (hq : 0 < q) : 1 ≤ weightBase q :=
  Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)

theorem weightBase_large {q : ℕ} (hq : 65536 ≤ q) : 2 ≤ weightBase q := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (zero_le_one.trans (weightBase_ge (by omega))) (by decide : 16 ≠ 0)
  rw [weightBase_pow] at h1
  norm_num at h1
  exact h1.not_ge (by exact_mod_cast hq)


end
end FunctionFieldLRC.Quadratic.LinearRange
