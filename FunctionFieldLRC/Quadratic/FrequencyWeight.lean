import FunctionFieldLRC.LinearQuadratic

/-!
# Average weight of the prime refinements

The first two affine degree layers are bounded by prime incidences.
Higher-degree primes are controlled by the total degree, and the
single factor at infinity costs at most one inverse field size.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal
noncomputable section

variable {F : Type*} [Field F] {D r N : ℕ} {E : Finset F[X]} {f P : F[X]}

open Classical in
def sievePrimes (D r : ℕ) (f : F[X]) : Finset F[X] :=
  (insert 1 (primeSupport f)).filter (Removal.relevant (D + r) r r f)

def sieveLoad [Fintype F] (D r : ℕ) (f : F[X]) : ℝ :=
  ∑ P ∈ sievePrimes D r f, ((Fintype.card F : ℝ)⁻¹) ^ primeDegree P

theorem mem_sievePrimes (hf : f ≠ 0) :
    P ∈ sievePrimes D r f ↔ Removal.relevant (D + r) r r f P := by
  classical
  rw [sievePrimes, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_insert.mpr ?_, h⟩⟩
  rcases h.1 with ⟨hm, hi, _⟩ | ⟨_, h1⟩
  · exact Or.inr ((mem_primeSupport hf).mpr ⟨hm, hi, h.2.2.1⟩)
  · exact Or.inl h1

variable [Fintype F]

theorem sieveLoad_nonneg (D r : ℕ) (f : F[X]) : 0 ≤ sieveLoad D r f :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem sieve_split (D r : ℕ) (hf : f ≠ 0) (hd : f.natDegree ≤ Fintype.card F ^ 2) :
    sieveLoad D r f ≤ 2 / (Fintype.card F : ℝ) +
      (((primeSupport f).filter fun P => P.natDegree = 1).card : ℝ) / (Fintype.card F : ℝ) ^ 1 +
      (((primeSupport f).filter fun P => P.natDegree = 2).card : ℝ) / (Fintype.card F : ℝ) ^ 2 := by
  classical
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast (Fintype.one_lt_card (α := F)).le
  have hp : 0 < q := zero_lt_one.trans_le hq
  have hn : (1 : F[X]) ∉ primeSupport f :=
    fun h => ((mem_primeSupport hf).mp h).2.1.ne_one rfl
  have hs : sieveLoad D r f ≤ ∑ P ∈ insert 1 (primeSupport f), (q⁻¹) ^ primeDegree P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  rw [Finset.sum_insert hn, show primeDegree (1 : F[X]) = 1 by simp [primeDegree], pow_one] at hs
  have hP (P : F[X]) (hP : P ∈ primeSupport f) :
      (q⁻¹) ^ primeDegree P ≤
        (if P.natDegree = 1 then 1 / q ^ 1 else 0) +
        (if P.natDegree = 2 then 1 / q ^ 2 else 0) + 1 / q ^ 3 := by
    have h := ((mem_primeSupport hf).mp hP).2.1.natDegree_pos
    rw [primeDegree, max_eq_right h, inv_pow, ← one_div]
    by_cases h₁ : P.natDegree = 1
    · rw [if_pos h₁, h₁, if_neg (by decide), add_zero]
      exact le_add_of_nonneg_right (by positivity)
    by_cases h₂ : P.natDegree = 2
    · rw [if_neg h₁, if_pos h₂, h₂, zero_add]
      exact le_add_of_nonneg_right (by positivity)
    rw [if_neg h₁, if_neg h₂, zero_add, zero_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq (by omega))
  have he := Finset.sum_le_sum hP
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, mul_one_div, mul_one_div, mul_one_div] at he
  have hc : ((primeSupport f).card : ℝ) ≤ q ^ 2 := by
    unfold q
    exact_mod_cast (primeSupport_le hf).trans hd
  have ht : ((primeSupport f).card : ℝ) / q ^ 3 ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) hp, one_mul, pow_succ q 2]
    exact mul_le_mul_of_nonneg_right hc hp.le
  rw [← one_div] at hs he
  change sieveLoad D r f ≤ 2 / q + _ / q ^ 1 + _ / q ^ 2
  rw [show 2 / q = 1 / q + 1 / q by ring]
  linarith only [hs, he, ht]

theorem sieve_avg (r : ℕ) (hd : FamilyInDegree D E) (hcard : E.card ≤ N)
    (hD : D ≤ Fintype.card F ^ 2)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre D E Q s).card * (Fintype.card F - 1) ≤ 148 * N) :
    (∑ f ∈ E, sieveLoad D r f) ≤ 1000 * (N : ℝ) / Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hL (d : ℕ) :
      (∑ f ∈ E, (((primeSupport f).filter fun P => P.natDegree = d).card : ℝ) /
        (Fintype.card F : ℝ) ^ d) ≤ 296 * (N : ℝ) / Fintype.card F := by
    rw [← Finset.sum_div, ← Nat.cast_sum, div_le_div_iff₀ (by positivity) (by positivity)]
    have inc := prime_incidence (d := d) hd hr
    have h := Nat.mul_le_mul_left
      (∑ f ∈ E, ((primeSupport f).filter fun P => P.natDegree = d).card)
      (show Fintype.card F ≤ 2 * (Fintype.card F - 1) by omega)
    norm_cast
    linarith only [h, inc]
  have hs := Finset.sum_le_sum (s := E) fun f hf =>
    sieve_split D r (hd f hf).1 ((hd f hf).2.trans hD)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hc : (E.card : ℝ) ≤ N := by exact_mod_cast hcard
  apply hs.trans
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) (hL 1))
    (hL 2)).trans ?_
  rw [← mul_div_assoc, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)

end
end FunctionFieldLRC.Quadratic.LinearRange
