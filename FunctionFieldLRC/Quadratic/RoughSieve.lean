import FunctionFieldLRC.Quadratic.RoughClean
import FunctionFieldLRC.Quadratic.RoughOrthogonal

/-!
# A degree-truncated sieve for polynomial primes

A clean monic polynomial is recovered from its distinct prime factors,
so its support encodes both the polynomial and its degree. For the
second-moment estimate we use all such supports up to degree J / 8.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Association
noncomputable section

variable {F Ω : Type*} [Field F] [Fintype F] [Fintype Ω]
  {J r : ℕ} {G f : F[X]}

private theorem clean_support (hf : f ∈ cleanLayer G r) :
    (∏ p ∈ primeSupport f, p) = f ∧ (∑ p ∈ primeSupport f, p.natDegree) = r ∧
    ∀ p ∈ primeSupport f, p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree ∧
      p.natDegree ≤ r ∧ ¬ p ∣ G := by
  classical
  unfold cleanLayer at hf
  obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hf
  obtain ⟨hm, hd, hl⟩ := mem_roughLayer.mp hf
  have h := support_reconstruct hm (fun p hp => (hc p hp).2)
  refine ⟨h, ?_, ?_⟩
  · rw [← natDegree_prod_of_monic _ (fun p => p)
      (fun _ hp => ((mem_primeSupport hm.ne_zero).mp hp).1), h, hd]
  · intro p hp
    obtain ⟨hpm, hi, hpf⟩ := (mem_primeSupport hm.ne_zero).mp hp
    exact ⟨hpm, hi, hl p hi hpf, (natDegree_le_of_dvd hpf hm.ne_zero).trans hd.le, (hc p hp).1⟩

open Classical in
private def cleanSupports (G : F[X]) (r : ℕ) : Finset (Finset F[X]) :=
  (cleanLayer G r).image primeSupport

open Classical in
private def sieveSupports (G : F[X]) (J : ℕ) : Finset (Finset F[X]) :=
  (Finset.Icc 2 (J / 8)).biUnion (cleanSupports G)

private theorem cleanSupports_degree {A : Finset F[X]} (hA : A ∈ cleanSupports G r) :
    (∑ p ∈ A, p.natDegree) = r := by
  classical
  unfold cleanSupports at hA
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hA
  exact (clean_support hf).2.1

private theorem sieveSupports_spec {A : Finset F[X]} (hA : A ∈ sieveSupports G J) :
    (∑ p ∈ A, p.natDegree) ≤ J / 8 ∧
    ∀ p ∈ A, p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree ∧ p.natDegree < J ∧ ¬ p ∣ G := by
  classical
  unfold sieveSupports at hA
  obtain ⟨r, hr, hA⟩ := Finset.mem_biUnion.mp hA
  obtain ⟨hr, hr'⟩ := Finset.mem_Icc.mp hr
  refine ⟨(cleanSupports_degree hA).trans_le hr', ?_⟩
  unfold cleanSupports at hA
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hA
  intro p hp
  obtain ⟨hm, hi, hl, hu, hn⟩ := (clean_support hf).2.2 p hp
  exact ⟨hm, hi, hl, by omega, hn⟩

private theorem cleanSupports_sum (hG : G ≠ 0) (hd : G.natDegree ≤ 2 * Fintype.card F)
    (hr : 2 ≤ r) (hrq : r ≤ Fintype.card F) (hq : 64 ≤ Fintype.card F) :
    (1 : ℝ) / 16 ≤ ∑ A ∈ cleanSupports G r,
      ∏ p ∈ A, (1 / (Fintype.card F : ℝ)) ^ p.natDegree := by
  classical
  have hi : Set.InjOn primeSupport (↑(cleanLayer G r) : Set F[X]) := by
    intro f hf g hg he
    have h1 := (clean_support hf).1
    rw [he, (clean_support hg).1] at h1
    exact h1.symm
  have hs : (∑ A ∈ cleanSupports G r,
        ∏ p ∈ A, (1 / (Fintype.card F : ℝ)) ^ p.natDegree) =
      ∑ _ ∈ cleanSupports G r, (1 / (Fintype.card F : ℝ)) ^ r := by
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.prod_pow_eq_pow_sum, cleanSupports_degree hA]
  rw [hs, Finset.sum_const, nsmul_eq_mul, cleanSupports, Finset.card_image_of_injOn hi,
    div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by norm_num) (by positivity),
    one_mul, mul_comm _ (16 : ℝ)]
  exact_mod_cast cleanLayer_large hG hd hr hrq hq

private theorem sieveSupports_sum (hG : G ≠ 0) (hd : G.natDegree ≤ 2 * Fintype.card F)
    (hJ : 128 ≤ J) (hJq : J ≤ Fintype.card F) (hq : 64 ≤ Fintype.card F) :
    (J : ℝ) ≤ 512 * ∑ A ∈ sieveSupports G J,
      ∏ p ∈ A, (1 / (Fintype.card F : ℝ)) ^ p.natDegree := by
  classical
  have hs : (↑(Finset.Icc 2 (J / 8)) : Set ℕ).PairwiseDisjoint (cleanSupports G) := by
    intro r _ s _ hne
    refine Finset.disjoint_left.mpr fun A hA hA' => ?_
    exact hne ((cleanSupports_degree hA).symm.trans (cleanSupports_degree hA'))
  have hm : (∑ _ ∈ Finset.Icc 2 (J / 8), (1 : ℝ) / 16) ≤
      ∑ A ∈ sieveSupports G J, ∏ p ∈ A, (1 / (Fintype.card F : ℝ)) ^ p.natDegree := by
    rw [sieveSupports, Finset.sum_biUnion hs]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
    exact cleanSupports_sum hG hd h1 (by omega) hq
  have hc : (J : ℝ) ≤ 32 * ((Finset.Icc 2 (J / 8)).card : ℝ) := by
    exact_mod_cast (show J ≤ 32 * (Finset.Icc 2 (J / 8)).card by rw [Nat.card_Icc]; omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hm
  linarith only [hm, hc]

/-- The degree-truncated orthogonal sieve. Only joint probabilities up to
twice the support degree cutoff are used. -/
theorem rough_sieve (μ : Law Ω) (E : F[X] → Ω → Prop) (R : Ω → Prop)
    (hq : 64 ≤ Fintype.card F) (hJ : 2 ≤ J) (hJq : J ≤ Fintype.card F)
    (hG : G ≠ 0) (hd : G.natDegree ≤ 2 * Fintype.card F)
    (h : ∀ U : Finset F[X],
      (∀ p ∈ U, p.Monic ∧ Irreducible p ∧ 2 ≤ p.natDegree ∧ p.natDegree < J ∧ ¬ p ∣ G) →
      (∑ p ∈ U, p.natDegree) ≤ 2 * (J / 8) →
      μ.prob (fun w => ∀ p ∈ U, E p w) =
        (1 / (Fintype.card F : ℝ)) ^ (∑ p ∈ U, p.natDegree))
    (hR : ∀ w, R w → ∀ p : F[X], p.Monic → Irreducible p →
      2 ≤ p.natDegree → p.natDegree < J → ¬ p ∣ G → ¬ E p w) :
    μ.prob R * (J : ℝ) ≤ 512 := by
  classical
  have hn (A : Ω → Prop) : 0 ≤ μ.prob A :=
    μ.expect_nonneg (by intro w; unfold Law.flag; split <;> norm_num)
  rcases lt_or_ge J 128 with hsmall | hlarge
  · have hle : μ.prob R ≤ 1 := by
      have hh := hn (fun w => ¬ R w)
      rw [μ.prob_not] at hh
      exact sub_nonneg.mp hh
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ (J : ℝ)) hle).trans ?_
    exact_mod_cast (show J ≤ 512 by omega)
  have hsum := sieveSupports_sum hG hd hlarge hJq hq
  let wt := fun p : F[X] => (1 / (Fintype.card F : ℝ)) ^ p.natDegree
  have hu : μ.prob R * (∑ A ∈ sieveSupports G J, ∏ p ∈ A, wt p) ≤ 1 := by
    apply rough_orthogonal μ (sieveSupports G J) wt E R
    · intro A hA B hB U hU
      obtain ⟨ha, hpa⟩ := sieveSupports_spec hA
      obtain ⟨hb, hpb⟩ := sieveSupports_spec hB
      unfold wt
      rw [Finset.prod_pow_eq_pow_sum]
      apply h
      · intro p hp
        exact (Finset.mem_union.mp (hU hp)).elim (hpa p) (hpb p)
      · have he := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := natDegree)
        refine (Finset.sum_le_sum_of_subset hU).trans ?_
        omega
    · intro w hw A hA p hp
      obtain ⟨hm, hi, hl, hu, hpg⟩ := (sieveSupports_spec hA).2 p hp
      exact hR w hw p hm hi hl hu hpg
  refine (mul_le_mul_of_nonneg_left hsum (hn R)).trans ?_
  unfold wt at hu
  linarith only [hu]

end

end FunctionFieldLRC.Quadratic.LinearRange
