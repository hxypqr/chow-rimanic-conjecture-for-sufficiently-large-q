import FunctionFieldLRC.LinearProjection

/-!
# Cancelling a coprime factor in a short annihilating block

The gcd of two annihilators has the minimum of their orders at infinity.
The block-sum identity includes the endpoint where the two original
blocks have zero intersection. For cancellation we can use any nonzero
short annihilator as a witness, since its gcd with AP divides A whenever
the witness is coprime to P.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Rank

attribute [local instance] coeffPolyGCD

variable {F : Type*} [Field F] {ξ : F[X] →ₗ[F] F}
  {n m i j : ℕ} {a b : F[X]}

def annihilates (ξ : F[X] →ₗ[F] F) (n : ℕ) (a : F[X]) (j : ℕ) : Prop :=
  ∀ p ∈ degreeLT F (n + 1 - j), ξ (a * p) = 0

theorem annihilates_iff_block :
    annihilates ξ n a i ↔ polynomialBlock (n + 1 - i) a ≤ LinearMap.ker ξ := by
  constructor
  · intro ha f hf
    obtain ⟨p, hp, rfl⟩ := mem_polynomialBlock.mp hf
    exact LinearMap.mem_ker.mpr (ha p hp)
  · intro h p hp
    exact LinearMap.mem_ker.mp (h (mem_polynomialBlock.mpr ⟨p, hp, rfl⟩))

theorem annihilates_gcd (ha : a ≠ 0) (hb : b ≠ 0) (hia : a.natDegree ≤ i)
    (hjb : b.natDegree ≤ j) (hij : i + j ≤ n + 1)
    (hA : annihilates ξ n a i) (hB : annihilates ξ n b j) :
    annihilates ξ n (center a b)
      ((center a b).natDegree + min (i - a.natDegree) (j - b.natDegree)) := by
  have hd := center_ne ha b
  have h₁ := EuclideanDomain.mul_div_cancel' hd (center_left a b)
  have h₂ := EuclideanDomain.mul_div_cancel' hd (center_right a b)
  have hx : a / center a b ≠ 0 := left_div_gcd_ne_zero ha
  have hy : b / center a b ≠ 0 := right_div_gcd_ne_zero hb
  have hd₁ := congrArg natDegree h₁
  have hd₂ := congrArg natDegree h₂
  rw [natDegree_mul hd hx] at hd₁
  rw [natDegree_mul hd hy] at hd₂
  have hs := block_sum (n := n + 1 - i) (m := n + 1 - j) hd hx hy
    (isCoprime_div_gcd_div_gcd hb) (by omega) (by omega)
  have hw : max (n + 1 - i + (a / center a b).natDegree)
      (n + 1 - j + (b / center a b).natDegree) =
      n + 1 - ((center a b).natDegree + min (i - a.natDegree) (j - b.natDegree)) := by
    omega
  rw [h₁, h₂, hw] at hs
  rw [annihilates_iff_block, ← hs]
  exact sup_le (annihilates_iff_block.mp hA) (annihilates_iff_block.mp hB)

theorem annihilates_of_dvd (ha : a ≠ 0) (hb : b ≠ 0) (hd : a ∣ b)
    (hij : i + b.natDegree ≤ j + a.natDegree) (h : annihilates ξ n a i) :
    annihilates ξ n b j := by
  obtain ⟨q, rfl⟩ := hd
  have hq : q ≠ 0 := fun e => hb (by rw [e, mul_zero])
  rw [natDegree_mul ha hq] at hij
  intro p hp
  rw [mul_assoc]
  apply h
  by_cases hp0 : p = 0
  · simp [hp0]
  have hdp := (natDegree_lt_iff_degree_lt hp0).mpr (mem_degreeLT.mp hp)
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hq hp0), natDegree_mul hq hp0]
  omega

theorem annihilates_cancel {G A P : F[X]} {g a : ℕ}
    (hG : G ≠ 0) (hg : G.natDegree ≤ g) (hξ : annihilates ξ n G g)
    (hA : A ≠ 0) (hP : P ≠ 0) (ha : A.natDegree ≤ a)
    (hdeg : g + (a + P.natDegree) ≤ n + 1)
    (hap : annihilates ξ n (A * P) (a + P.natDegree)) (hcp : IsCoprime G P) :
    annihilates ξ n A a := by
  have hd : center G (A * P) ∣ A :=
    (hcp.of_isCoprime_of_dvd_left (center_left _ _)).dvd_of_dvd_mul_right (center_right _ _)
  have hw := annihilates_gcd hG (mul_ne_zero hA hP) hg
    (show (A * P).natDegree ≤ a + P.natDegree by rw [natDegree_mul hA hP]; omega) hdeg hξ hap
  refine annihilates_of_dvd (center_ne hG _) hA hd ?_ hw
  rw [natDegree_mul hA hP]
  omega

theorem exists_rough_gcd (ξ : F[X] →ₗ[F] F) {n m : ℕ} (hm : 2 * m ≤ n + 1) :
    ∃ G : F[X], G ≠ 0 ∧ G.natDegree ≤ m ∧
      ∀ (A P : F[X]) (a : ℕ), A ≠ 0 → P ≠ 0 → A.natDegree ≤ a → a + P.natDegree ≤ m →
        annihilates ξ n (A * P) (a + P.natDegree) → IsCoprime G P → annihilates ξ n A a := by
  by_cases he : ∃ G : F[X], ∃ g ≤ m, G ≠ 0 ∧ G.natDegree ≤ g ∧ annihilates ξ n G g
  · obtain ⟨G, g, hgm, hG, hg, hξ⟩ := he
    exact ⟨G, hG, hg.trans hgm, fun A P a hA hP ha hdeg =>
      annihilates_cancel hG hg hξ hA hP ha (by omega)⟩
  · refine ⟨1, one_ne_zero, by simp, ?_⟩
    intro A P a hA hP ha hdeg hap _
    exact (he ⟨A * P, a + P.natDegree, hdeg, mul_ne_zero hA hP,
      by rw [natDegree_mul hA hP]; omega, hap⟩).elim

end FunctionFieldLRC.Quadratic.LinearRange
