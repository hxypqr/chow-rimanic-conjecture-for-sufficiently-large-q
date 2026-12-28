import FunctionFieldLRC.Quadratic.FibreTangent
import FunctionFieldLRC.Quadratic.NeighbourLower
import FunctionFieldLRC.Quadratic.CoprimeFamily

/-! # The positive-denominator family has less than half the mass -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable [Fintype F] {W : Submodule F F[X]} {G : F[X] → Finset F[X]}

theorem neighbour_upper (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hJ : J ⊆ S) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hq' : 12000 * k + 1 ≤ Fintype.card F)
    (hi : Set.InjOn idx (J : Set F[X])) (hG : ∀ g ∈ J, G g ⊆ J)
    (hself : ∀ g ∈ J, g ∉ G g)
    (hind : ∀ g ∈ J, ∀ u ∈ G g, ∀ v ∈ G g,
      (coeffSubspace (D + k) W ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓ shiftBlock D k g ≤
        coeffSubspace (D + k) W) :
    128 * (∑ y, neighbourMass D k W J idx G y) ≤ 8 * (Fintype.card F : ℝ) ^ (D + k) := by
  let U := coeffSubspace (D + k) W
  have hd : FamilyInDegree D J := fun g hg => hc.1 g (hJ hg)
  have hpt (y : CoeffSpace F (D + k)) :
      128 * neighbourMass D k W J idx G y ≤ avgFibre U (budgetAt D k J idx) y +
        4096 * ∑ g ∈ J, cond U (shared D k J g) y := by
    rw [neighbourMass, Finset.mul_sum]
    apply (Finset.sum_le_sum (fun g hg =>
      first_tangent hd hi hg (hG g hg) (hself g hg) (hind g hg) y)).trans
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hb := avgFibre_nonneg U (budgetAt_nonneg J idx) y
    exact add_le_add_left (mul_le_of_le_one_left hb (Z_le_one D k W hi y)) _
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun y _ => hpt y)).trans
  rw [Finset.sum_add_distrib, sum_avgFibre, ← Finset.mul_sum]
  linarith only [sum_cond_shared U hc hJ hN hq, budgetAt_sum hk hc hJ hN hq' idx,
    show (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (D + k) by positivity]

variable {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ} {s a L : ℕ}
    {U : Finset F[X]} {E : F[X] → F[X]} {e : F[X] → ℕ} {A : F[X] → ι → F[X]}

theorem positive_small (hk : 1 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000 ≤ Fintype.card F) (hq' : 12000 * k + 1 ≤ Fintype.card F)
    (hU : U ⊆ S) (hL : s + 3 * a + 2 * k ≤ L) (hi : Function.Injective (blocks b w (L + 1)))
    (hr : ∀ g ∈ U, e g ≤ a ∧ Reduced b w s g (e g) (E g) (A g))
    (hp : ∀ P : F[X], Irreducible P → 1000 * a * (denomIndices U E P).card < U.card)
    (ha : 0 < a) :
    2 * (U.filter (fun g => 0 < (E g).natDegree ∧ (E g).natDegree = e g)).card < S.card := by
  classical
  by_contra! hbig
  obtain ⟨hs, ho, hG, hn, he, hind⟩ := coprime_family hc.1 hU hk hL hi hr hp ha
  obtain ⟨idx, hidx⟩ := exists_numbering (U.filter (fun g =>
    0 < (E g).natDegree ∧ (E g).natDegree = e g))
  have hl := neighbour_lower hk hc hs hN hq hidx ho hbig hG he
  have hu := neighbour_upper hk hc hs hN hq hq' hidx hG hn hind
  linarith only [hl, hu, show (0 : ℝ) < (Fintype.card F : ℝ) ^ (D + k) by positivity]

end
end FunctionFieldLRC.Quadratic.LinearRange
