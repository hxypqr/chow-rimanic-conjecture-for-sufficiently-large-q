import FunctionFieldLRC.Quadratic.RoughRank
import FunctionFieldLRC.Quadratic.RoughSieve

/-!
# Roughness in the kernel of the multiplication pairing

The uniform measure on the annihilating space sees each sufficiently
short squarefree product coprime to the exceptional modulus with its
exact degree probability. The truncated sieve therefore bounds the
fraction of rough polynomials in that space.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank Module Association
noncomputable section

variable {F : Type*} [Field F] {ξ : F[X] →ₗ[F] F} {s r k J : ℕ} {P : F[X]}

private theorem rough_block_iff (hp : P ≠ 0) (u : roughSpace ξ s r) :
    u.val ∈ polynomialBlock (s + 1 - P.natDegree) P ↔ P ∣ u.val := by
  rw [mem_polynomialBlock]
  constructor
  · rintro ⟨v, _, he⟩
    exact ⟨v, he.symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_, hv.symm⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    have hu := roughSpace_le u.property
    rw [hv, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero hp hv0),
      natDegree_mul hp hv0] at hu
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hv0]
    omega

variable [Fintype F]

instance roughSpace_fintype (ξ : F[X] →ₗ[F] F) (s r : ℕ) :
    Fintype (roughSpace ξ s r) := by
  letI : Finite (roughSpace ξ s r) := Module.finite_of_finite F
  exact Fintype.ofFinite _

def roughSpaceLaw (ξ : F[X] →ₗ[F] F) (s r : ℕ) : Law (roughSpace ξ s r) :=
  Law.uniformOn Finset.univ Finset.univ_nonempty

theorem roughSpaceLaw_prob (E : roughSpace ξ s r → Prop) :
    (roughSpaceLaw ξ s r).prob E =
      (Nat.card {u // E u} : ℝ) / (Nat.card (roughSpace ξ s r) : ℝ) := by
  classical
  rw [roughSpaceLaw, Law.prob_uniformOn, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_univ]

private theorem roughSpaceLaw_div (hp : P ≠ 0)
    (hd : finrank F ↥(roughSpace ξ s r ⊓ polynomialBlock (s + 1 - P.natDegree) P) +
      P.natDegree = finrank F (roughSpace ξ s r)) :
    (roughSpaceLaw ξ s r).prob (fun u => P ∣ u.val) =
      (1 / (Fintype.card F : ℝ)) ^ P.natDegree := by
  let V := roughSpace ξ s r
  let B := polynomialBlock (s + 1 - P.natDegree) P
  let e : {u : V // P ∣ u.val} ≃ ↥(V ⊓ B) :=
    { toFun := fun u => ⟨u.val.val, u.val.property, (rough_block_iff hp u.val).mpr u.property⟩
      invFun := fun u => ⟨⟨u.val, u.property.1⟩,
        (rough_block_iff hp ⟨u.val, u.property.1⟩).mp u.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : FiniteDimensional F ↥(V ⊓ B) :=
    Submodule.finiteDimensional_of_le (show V ⊓ B ≤ V from inf_le_left)
  have hc : Nat.card {u : V // P ∣ u.val} * Fintype.card F ^ P.natDegree = Nat.card V := by
    rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F),
      Module.natCard_eq_pow_finrank (K := F) (V := V), Nat.card_eq_fintype_card, ← pow_add, hd]
  have hn : 0 < (Nat.card (roughSpace ξ s r) : ℝ) := by exact_mod_cast Nat.card_pos
  rw [roughSpaceLaw_prob, div_pow, one_pow, div_eq_div_iff (by positivity) (by positivity),
    one_mul]
  exact_mod_cast hc

theorem rough_space_sieve (ξ : F[X] →ₗ[F] F) (hq : 64 ≤ Fintype.card F)
    (hJ : 2 ≤ J) (hJk : J ≤ k) (hkq : k ≤ Fintype.card F) (hr : r ≤ k)
    (hs : 2 * k ≤ s) :
    (roughSpaceLaw ξ s r).prob
      (fun u => ∀ p : F[X], Irreducible p → p ∣ u.val → J ≤ p.natDegree) * (J : ℝ) ≤ 512 := by
  obtain ⟨G, hG, hdG, hc⟩ := rough_rank ξ hJ hJk hr hs
  apply rough_sieve _ (fun p u => p ∣ u.val) _ hq hJ (hJk.trans hkq) hG (by omega)
  · intro U hU hdeg
    let P := ∏ p ∈ U, p
    have hn : P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hU p hp).1.ne_zero
    have he : P.natDegree = ∑ p ∈ U, p.natDegree :=
      natDegree_prod_of_monic _ _ fun p hp => (hU p hp).1
    have hcop : IsCoprime G P := IsCoprime.prod_right fun p hp =>
      ((hU p hp).2.1.coprime_iff_not_dvd.mpr (hU p hp).2.2.2.2).symm
    have heq : (fun u : roughSpace ξ s r => ∀ p ∈ U, p ∣ u.val) =
        (fun u => P ∣ u.val) := by
      funext u
      apply propext
      constructor
      · apply Finset.prod_dvd_of_coprime
        intro p hp q hq hne
        have hpi := (hU p hp).2.1
        exact hpi.coprime_iff_not_dvd.mpr fun h =>
          hne (eq_of_monic_of_associated (hU p hp).1 (hU q hq).1
            (hpi.associated_of_dvd (hU q hq).2.1 h))
      · exact fun h p hp => (Finset.dvd_prod_of_mem (fun p => p) hp).trans h
    rw [heq, ← he]
    exact roughSpaceLaw_div hn (hc P hn hcop (he.le.trans hdeg)).2
  · exact fun u hu p _ hi _ hj _ hp => hj.not_ge (hu p hi hp)

theorem rough_space_card (ξ : F[X] →ₗ[F] F) (hq : 64 ≤ Fintype.card F)
    (hJ : 2 ≤ J) (hJk : J ≤ k) (hkq : k ≤ Fintype.card F) (hr : r ≤ k)
    (hs : 2 * k ≤ s) :
    Nat.card {u : roughSpace ξ s r // ∀ p : F[X], Irreducible p → p ∣ u.val → J ≤ p.natDegree} *
      J ≤ 512 * Nat.card (roughSpace ξ s r) := by
  have h := rough_space_sieve ξ hq hJ hJk hkq hr hs
  have hn : 0 < (Nat.card (roughSpace ξ s r) : ℝ) := by exact_mod_cast Nat.card_pos
  rw [roughSpaceLaw_prob, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

end
end FunctionFieldLRC.Quadratic.LinearRange
