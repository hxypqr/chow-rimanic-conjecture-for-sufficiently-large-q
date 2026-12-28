import FunctionFieldLRC.Quadratic.GroupLaw
import FunctionFieldLRC.Quadratic.ExponentSum
import FunctionFieldLRC.Quadratic.GroupedExcess

/-! # Summed diagonal term in the conditional second moment -/

namespace FunctionFieldLRC.Quadratic.Numerator

open Polynomial Association Cleaning Removal

variable {F : Type*} [Field F] [Fintype F] {D k b : ℕ} {I S : Finset F[X]}
  {M : F[X]} {B : F[X] → F[X]}

theorem Group.bound (h : Group D b I M B) (hb : 1 ≤ b) (hbk : b ≤ k)
    (hn : 2 ≤ I.card) : GroupBound D k b I := by
  classical
  obtain ⟨τ, fi, d, e, hde⟩ := exponent_sum B (fun _ => b) I
    (fun _ hf => ⟨(h.denominators hf).1, (h.denominators hf).2.2⟩)
  have hcount := denominator_count h.ne B (b := b) (I := I) (fun f hf =>
    ⟨(h.members f hf).1, (h.members f hf).2.2⟩)
  refine grouped_estimate d e (h.samples_nonempty hbk) (h.samples_size hbk) hb hbk hn hcount ?_ ?_
  · intro g hg
    have hdeg := (h.denominators hg).2.2
    have he := hde {g} (Finset.singleton_subset_iff.mpr hg)
    have hn := (h.denominators hg).1
    have ha : Associated (B g) (normalize (B g)) := associated_normalize _
    have hnorm : (normalize (B g)).natDegree = (B g).natDegree :=
      le_antisymm (natDegree_le_of_dvd ha.symm.dvd hn)
        (natDegree_le_of_dvd ha.dvd (by simpa using hn))
    simpa [hnorm, Nat.add_sub_of_le hdeg] using he.symm
  · intro J hJ
    rw [h.probability hbk hJ]
    exact congrArg (fun n : ℕ => (Fintype.card F : ℝ)⁻¹ ^ n) (hde J hJ)

/-- The diagonal bound including singletons. The hypotheses are algebraic
group data, with no probabilistic independence assumptions. -/
theorem diagonal_bound {ι : Type*} {G : Finset ι} {I : ι → Finset F[X]}
    {b : ι → ℕ} (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (hb : ∀ j ∈ G, 1 ≤ b j ∧ b j ≤ k)
    (hg : ∀ j ∈ G, ∃ M B, Group D (b j) (I j) M B) :
    (∑ j ∈ G, (I j).card ^ 2 * Fintype.card F ^ (k - b j)) * (Fintype.card F - 1) ≤
      513 * Fintype.card F ^ (2 * k) := by
  refine grouped_excess_all hk hS hN hsub hdis (fun j hj => (hb j hj).1) ?_
  intro j hj hn
  obtain ⟨M, B, hm⟩ := hg j hj
  exact hm.bound (hb j hj).1 (hb j hj).2 hn

theorem diagonal_estimate {ι : Type*} {G : Finset ι} {I : ι → Finset F[X]}
    {b : ι → ℕ} (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hsub : ∀ j ∈ G, I j ⊆ S) (hdis : (G : Set ι).PairwiseDisjoint I)
    (hb : ∀ j ∈ G, 1 ≤ b j ∧ b j ≤ k)
    (hg : ∀ j ∈ G, ∃ M B, Group D (b j) (I j) M B) :
    (∑ j ∈ G, ((I j).card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (k + b j)) ≤
      513 / ((Fintype.card F : ℝ) - 1) := by
  refine diagonal_le hk hS hN hsub hdis (fun j hj => (hb j hj).1) ?_
  intro j hj hn
  obtain ⟨M, B, hm⟩ := hg j hj
  exact hm.bound (hb j hj).1 (hb j hj).2 hn

end FunctionFieldLRC.Quadratic.Numerator
