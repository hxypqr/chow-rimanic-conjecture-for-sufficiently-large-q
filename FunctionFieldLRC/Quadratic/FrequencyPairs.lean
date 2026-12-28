import FunctionFieldLRC.Quadratic.FrequencyWeight

/-!
# Counting pairs sharing a small homogeneous prime

Count ordered pairs in each homogeneous fibre, keeping the factor of
one half in the count of quadratic primes. The affine degree-one primes
and the prime at infinity share the same coarse frequency bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] {D k N : ℕ} {S : Finset F[X]}

def sharesSmall (D : ℕ) (f g : F[X]) : Prop :=
  ∃ P : F[X], (primeDegree P = 1 ∨ primeDegree P = 2) ∧
    IsHomogeneousPrime (primeDegree P) P ∧ P ∣ f ∧ P ∣ g ∧
    (P = 1 → f.natDegree < D ∧ g.natDegree < D)

open Classical in
private def primeFibre (D : ℕ) (S : Finset F[X]) (P : F[X]) : Finset F[X] :=
  homogeneousFibre D S P (if P = 1 then 1 else 0)

variable [Fintype F]

open Classical in
private def layerPairs (D : ℕ) (S : Finset F[X]) (j : ℕ) : Finset (F[X] × F[X]) :=
  (homogeneousPrimes F j).biUnion fun P => primeFibre D S P ×ˢ primeFibre D S P

open Classical in
private theorem shared_pairs_le (hd : FamilyInDegree D S) :
    ((S ×ˢ S).filter fun z => sharesSmall D z.1 z.2).card ≤
      (layerPairs D S 1).card + (layerPairs D S 2).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  rintro ⟨f, g⟩ hz
  obtain ⟨hz, P, hp, hP, hf, hg, hinf⟩ := Finset.mem_filter.mp hz
  obtain ⟨hfS, hgS⟩ := Finset.mem_product.mp hz
  have hh : (f, g) ∈ layerPairs D S (primeDegree P) := by
    refine Finset.mem_biUnion.mpr ⟨P, mem_homogeneousPrimes.mpr hP,
      Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine mem_homogeneousFibre.mpr ⟨hfS, hf, ?_⟩
      split
      next he => exact (hinf he).1
      next => exact (hd f hfS).2
    · refine mem_homogeneousFibre.mpr ⟨hgS, hg, ?_⟩
      split
      next he => exact (hinf he).2
      next => exact (hd g hgS).2
  rcases hp with h | h
  · rw [h] at hh
    exact Finset.mem_union.mpr (Or.inl hh)
  · rw [h] at hh
    exact Finset.mem_union.mpr (Or.inr hh)

private theorem layer_pairs_bound {j A : ℕ}
    (h : ∀ P ∈ homogeneousPrimes F j, (primeFibre D S P).card * (100 * Fintype.card F) ≤
      A * Fintype.card F ^ k) :
    (layerPairs D S j).card * (100 * Fintype.card F) ^ 2 ≤
      (homogeneousPrimes F j).card * (A * Fintype.card F ^ k) ^ 2 := by
  classical
  unfold layerPairs
  refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _P ∈ homogeneousPrimes F j, (A * Fintype.card F ^ k) ^ 2 := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [Finset.card_product, ← sq, ← mul_pow]
      exact Nat.pow_le_pow_left (h P hP) _
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

private theorem combine_pairs {q n a b x y u : ℕ} (hq : 10 ^ 40 ≤ q)
    (ha : a ≤ q + 1) (hb : b * 2 ≤ q ^ 2)
    (hx : x * (100 * q) ^ 2 ≤ a * (60000 * n) ^ 2)
    (hy : y * (100 * q) ^ 2 ≤ b * (101 * n) ^ 2)
    (hu : u ≤ x + y) :
    100 * u ≤ 52 * n ^ 2 := by
  have hq' : 1000000000 ≤ q := by omega
  have h : 100 * (a * 60000 ^ 2 + b * 101 ^ 2) ≤ 52 * (100 * q) ^ 2 := by
    linarith only [ha, hb, Nat.mul_le_mul_right q hq', hq']
  have hq0 : 0 < q := by omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (100 * q) ^ 2 by positivity)
  linarith only [hx, hy, Nat.mul_le_mul_right (n ^ 2) h, Nat.mul_le_mul_right ((100 * q) ^ 2) hu]

open Classical in
theorem frequency_pairs (hd : FamilyInDegree D S) (hq : 10 ^ 40 ≤ Fintype.card F)
    (hN : N ≤ projectiveThreshold (Fintype.card F) k)
    (hr : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      (homogeneousFibre D S Q s).card * (Fintype.card F - 1) ≤ 148 * N)
    (hsharp : ∀ R : F[X], Irreducible R → R.natDegree = 2 →
      ((homogeneousFibre D S R 0).card : ℝ) / (Fintype.card F : ℝ) ^ k ≤
        (101 / 100) / (Fintype.card F : ℝ)) :
    100 * ((S ×ˢ S).filter fun z => sharesSmall D z.1 z.2).card ≤
      52 * (Fintype.card F ^ k) ^ 2 := by
  classical
  have h₁ : (homogeneousPrimes F 1).card ≤ Fintype.card F + 1 := by
    simpa using card_homogeneous_primes_mul_le (S := homogeneousPrimes F 1)
      (j := 1) le_rfl (fun _ hp => mem_homogeneousPrimes.mp hp)
  have h₂ : (homogeneousPrimes F 2).card * 2 ≤ Fintype.card F ^ 2 := by
    simpa using card_homogeneous_primes_mul_le (S := homogeneousPrimes F 2)
      (j := 2) (by decide) (fun _ hp => mem_homogeneousPrimes.mp hp)
  refine combine_pairs hq h₁ h₂ (layer_pairs_bound ?_) (layer_pairs_bound ?_) (shared_pairs_le hd)
  · intro P hP
    have hs : (primeFibre D S P).card * (Fintype.card F - 1) ≤ 148 * N := by
      unfold primeFibre
      rcases mem_homogeneousPrimes.mp hP with ⟨_, hp, hdeg⟩ | ⟨_, rfl⟩
      · exact hr P hp.ne_zero _ (by omega)
      · exact hr 1 one_ne_zero _ (by simp)
    have hm := Nat.mul_le_mul_left (primeFibre D S P).card
      (show Fintype.card F ≤ 2 * (Fintype.card F - 1) by omega)
    have hn := hN.trans (threshold_le_twice (by omega) k)
    linarith only [hs, hm, hn, Nat.zero_le (Fintype.card F ^ k)]
  · intro P hP
    obtain ⟨_, hp, hdeg⟩ :=
      (mem_homogeneousPrimes.mp hP).resolve_right (fun h => by have := h.1; omega)
    rw [primeFibre, if_neg hp.ne_one]
    have hs := hsharp P hp hdeg
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)] at hs
    exact_mod_cast hs

end
end FunctionFieldLRC.Quadratic.LinearRange
