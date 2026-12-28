import FunctionFieldLRC.Quadratic.ShiftSpan

/-!
# Necessary divisibility conditions for a small cover

Use all monic moduli of degree k+1, including reducible ones. If the cover
has fewer than Q_k speeds, a shift block is singular modulo every such
modulus. In particular every irreducible of degree k or k+1 occurs.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Compression
variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}

set_option maxHeartbeats 800000 in
-- Subtype maps unfold both the polynomial quotient and coefficient equivalence.
theorem lower_of_modulus (hc : IsCoveringFamily D k S)
    {P : F[X]} (hp : P.Monic) (hd : P.natDegree = k + 1)
    (ha : ∀ f ∈ S, ∀ g ∈ degreeLT F k, g ≠ 0 → ¬P ∣ g * f) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  let L : F[X] →ₗ[F] degreeLT F (k + 1) := (modByMonicHom P).codRestrict _
    (fun p => modByMonic_mem_degreeBlock hp hd p)
  let π := L.comp (polynomialOfCoeffLinear (D + k))
  apply projectiveThreshold_le_of_projection hc π (dim_degreeLT F (k + 1))
  intro f hf
  have heval (j : Fin k) :
      π (coeffVector (D + k) (X ^ j.val * f)) = L (X ^ j.val * f) := by
    change L (polynomialOfCoeffLinear (D + k)
      (coeffVectorLinear (D + k) (X ^ j.val * f))) = _
    exact congrArg L (polynomialOfCoeffLinear_coeffVectorLinear (n := D + k)
      (p := X ^ j.val * f) (shift_mem_degreeLT (D := D) (hc.1 f hf).2 j))
  apply Fintype.linearIndependent_iff.mpr
  intro a he j
  have hprod : L (Rank.coefficientPolynomialLinear k a * f) = 0 := by
    rw [Rank.coefficientPolynomialLinear_apply, Finset.sum_mul, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro i _
    rw [heval, mul_assoc, ← smul_eq_C_mul, map_smul]
  have hdvd : P ∣ Rank.coefficientPolynomialLinear k a * f := by
    apply (modByMonic_eq_zero_iff_dvd hp).mp
    exact congrArg Subtype.val hprod
  have hz : Rank.coefficientPolynomialLinear k a = 0 := by
    by_contra hn
    exact ha f hf _ (Rank.coefficientPolynomialLinear_mem_degreeLT k a) hn hdvd
  have ha0 : a = 0 := Rank.coefficientPolynomialLinear_injective k
    (hz.trans (map_zero _).symm)
  exact congrFun ha0 j

theorem hits_every_modulus (hc : IsCoveringFamily D k S)
    (hs : S.card < projectiveThreshold (Fintype.card F) k)
    {P : F[X]} (hp : P.Monic) (hd : P.natDegree = k + 1) :
    ∃ f ∈ S, ∃ g ∈ degreeLT F k, g ≠ 0 ∧ P ∣ g * f := by
  by_contra! bad
  exact hs.not_ge (lower_of_modulus hc hp hd bad)

theorem hits_every_prime (hc : IsCoveringFamily D k S)
    (hs : S.card < projectiveThreshold (Fintype.card F) k)
    {P : F[X]} (hp : P.Monic) (hi : Irreducible P)
    (hlo : k ≤ P.natDegree) (hhi : P.natDegree ≤ k + 1) :
    ∃ f ∈ S, P ∣ f := by
  let a : ℕ := k + 1 - P.natDegree
  have he : (P * X ^ a).natDegree = k + 1 := by
    rw [natDegree_mul hp.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow,
      Nat.add_sub_of_le hhi]
  obtain ⟨f, hf, g, hg, hn, hd⟩ := hits_every_modulus hc hs (hp.mul (monic_X_pow a)) he
  have hgf : P ∣ g * f := dvd_trans (dvd_mul_right P _) hd
  have hlt := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp hg)
  exact ⟨f, hf, (hi.prime.dvd_mul.mp hgf).resolve_left fun h =>
    hlt.not_ge (hlo.trans (natDegree_le_of_dvd h hn))⟩

end FunctionFieldLRC.Quadratic
