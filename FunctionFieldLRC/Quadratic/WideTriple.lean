import FunctionFieldLRC.Quadratic.Pair
import FunctionFieldLRC.Quadratic.Transition
import FunctionFieldLRC.Quadratic.Loss

/-!
# Independence of a distant hit and a nearby pair

A relation of height at most b allows us to express both terms of the
nearby pair in one direction after clearing a common denominator. The
third speed is independent of their span as soon as its height from
the first speed is at least k + b. This also covers b = 2k.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Rank

variable {F : Type*} [Field F] {D k b : ℕ} {u v f : F[X]} {S : Finset F[X]}

theorem near_mem (hS : FamilyInDegree D S) (hu : u ∈ S) (hf : f ∈ S)
    (h : pairHeight u f ≤ b) : f ∈ excluded b S [u] :=
  excluded_spec.mpr ⟨hf, by simpa using hu, inDirections_singleton_of_height (hS _ hu).1 h⟩

private theorem mem_short_of_ne_zero {p : F[X]} (hp : p ≠ 0) :
    p ∈ degreeLT F k ↔ p.natDegree < k := by
  rw [mem_degreeLT, degree_eq_natDegree hp]
  exact WithBot.coe_lt_coe

private theorem mul_short {a z : F[X]} (ha : a.natDegree ≤ b)
    (hz : z ∈ degreeLT F k) : a * z ∈ degreeLT F (k + b) := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hz0 : z = 0
  · simp [hz0]
  rw [mem_short_of_ne_zero (mul_ne_zero ha0 hz0), natDegree_mul ha0 hz0]
  rw [mem_short_of_ne_zero hz0] at hz
  omega

theorem wide_block_disjoint (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hv : v ≠ 0) (hDv : v.natDegree ≤ D) (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hfar : k + b ≤ pairHeight u f) (hnear : pairHeight u v ≤ b) :
    (shiftBlock D k u ⊔ shiftBlock D k v) ⊓ shiftBlock D k f = ⊥ := by
  obtain ⟨B, A, hB, hb, ha, hrel⟩ := inDirections_singleton_of_height hu hnear
  change (∑ i : Fin 1, [u].get i * A i) = v * B at hrel
  rw [Fin.sum_univ_one] at hrel
  change u * A 0 = v * B at hrel
  apply Submodule.map_injective_of_injective (coefficientPolynomialLinear_injective (D + k))
  rw [Submodule.map_inf _ (coefficientPolynomialLinear_injective _), Submodule.map_sup,
    map_shiftBlock hu hDu, map_shiftBlock hv hDv, map_shiftBlock hf hDf, Submodule.map_bot]
  apply le_bot_iff.mp
  intro p h
  rw [Submodule.mem_inf, Submodule.mem_sup, mem_polynomialBlock] at h
  obtain ⟨⟨_, ⟨r, hr, rfl⟩, _, ⟨s, hs, rfl⟩, he⟩, ⟨t, ht, rfl⟩⟩ := h
  change r ∈ degreeLT F k at hr
  change s ∈ degreeLT F k at hs
  change u * r + v * s = f * t at he
  have hre : u * (B * r + A 0 * s) = f * (B * t) := by
    linear_combination B * he + s * hrel
  have hz := (short_relation_zero hu hf hfar
    ((degreeLT F _).add_mem (mul_short hb hr) (mul_short (ha 0) hs)) (mul_short hb ht) hre).2
  change f * t = 0
  rw [(mul_eq_zero.mp hz).resolve_left hB, mul_zero]

open Classical in
theorem scaled_wide_triple [Fintype F] (hu : u ≠ 0) (hDu : u.natDegree ≤ D)
    (hv : v ≠ 0) (hDv : v.natDegree ≤ D) (hf : f ≠ 0) (hDf : f.natDegree ≤ D)
    (hfar : 3 * k ≤ pairHeight u f) (hnear : pairHeight u v ≤ 2 * k)
    (hsep : k ≤ pairHeight u v) :
    Transition.scale F D k * (∑ x : CoeffSpace F (D + k),
      if InKernel D k u x ∧ InKernel D k v x ∧ InKernel D k f x then (1 : ℝ) else 0) =
        1 / (Fintype.card F : ℝ) ^ k := by
  have ht := tripleHits_mul_of_disjoint hf hDf
    (wide_block_disjoint (k := k) hu hDu hv hDv hf hDf (by omega) hnear)
  have hp := pairHits_mul_of_disjoint hu hDu hv hDv (shiftBlock_inf_eq_bot hu hDu hv hDv hsep)
  rw [← ht, tripleHits, Nat.card_eq_fintype_card, Fintype.card_subtype] at hp
  simp only [and_assoc] at hp
  rw [Finset.sum_boole, Transition.scale, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity), one_mul,
    mul_comm (_ ^ (2 * k)), mul_right_comm]
  exact_mod_cast hp

end FunctionFieldLRC.Quadratic.LinearRange
