import FunctionFieldLRC.Quadratic.Conditional
import FunctionFieldLRC.Quadratic.Budget
import FunctionFieldLRC.Quadratic.ShiftDecomposition

/-!
# Enlargement and block coordinates in §3

The enlargement uses a numbering and the deletion estimate on the
captured subfamily itself. Passing to the blocks in (12) preserves
every denominator and adds the block width to each coefficient bound.
-/

namespace FunctionFieldLRC.Quadratic

open Polynomial Cleaning Transition ShiftDecomposition

variable {F : Type*} [Field F] {D k : ℕ} {S : Finset F[X]}

/-- The same tuple captures at least 1/1000 and 999/1000 of the family
at heights 12k and 37k, respectively. -/
def LargeSeed (k : ℕ) (S : Finset F[X]) : Prop :=
  ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
    S.card ≤ 1000 * (excluded (12 * k) S v).card ∧
    999 * S.card ≤ 1000 * (excluded (37 * k) S v).card

theorem largeSeed_of_captured [Fintype F] (hk : 1 ≤ k)
    (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hc : Captured k S) : LargeSeed k S := by
  obtain ⟨v, I, B, hlen, hv, hI, hsize, hr⟩ := hc
  have hsub : I ⊆ excluded (12 * k) S v := by
    intro f hf
    obtain ⟨hb, hd, A, ha, he⟩ := hr f hf
    exact excluded_spec.mpr ⟨hI hf, hv, B f, A, hb, hd, ha, he.symm.trans (mul_comm _ _)⟩
  have hsmall := hsize.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
  have hd : FamilyInDegree D (excluded (12 * k) S v) :=
    fun f hf ↦ hS.1 f (excluded_spec.mp hf).1
  obtain ⟨idx, hi⟩ := exists_numbering (excluded (12 * k) S v)
  exact ⟨v, hlen, hv, hsmall, Conditional.enlarged_large hS hN hq hsmall hi
    (pointwise_dedup hk hd idx)⟩

section Coordinates

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {b : ι → F[X]} {w : ι → ℕ}
  {v : κ → F[X]} {B : F[X] → F[X]} {a : ℕ}

/-- Rational block coordinates of height a. The widths apply to the
numerators only. -/
def RationalBlocks (S : Finset F[X]) (b : ι → F[X]) (w : ι → ℕ)
    (B : F[X] → F[X]) (a : ℕ) : Prop :=
  ∀ f ∈ S, B f ≠ 0 ∧ (B f).natDegree ≤ a ∧ ∃ A : ι → F[X],
    (∀ i, (A i).natDegree ≤ w i + a) ∧ B f * f = ∑ i, b i * A i

private theorem coefficient_degree {p : F[X]} {n : ℕ} (hp : p ∈ degreeLT F (n + 1)) :
    p.natDegree ≤ n := by
  rwa [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hp

/-- Multiplication by a polynomial of degree at most a increases the
allowed width in each block by at most a. -/
theorem mul_mem_blocks {p g : F[X]} (hp : p ∈ LinearMap.range (blocks b w 1))
    (hg : g.natDegree ≤ a) : p * g ∈ LinearMap.range (blocks b w (a + 1)) := by
  obtain ⟨C, rfl⟩ := hp
  change (∑ i, b i * (C i).val) * g ∈ _
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  rw [mul_assoc]
  apply block_term i
  have hC := coefficient_degree (C i).property
  rw [← Nat.add_assoc, degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
  exact natDegree_mul_le.trans (Nat.add_le_add hC hg)

/-- Substituting block coordinates into rational representations
keeps the original denominators. -/
theorem RationalFamily.toBlocks (hr : RationalFamily S v B a)
    (hv : ∀ j, v j ∈ LinearMap.range (blocks b w 1)) :
    RationalBlocks S b w B a := by
  intro f hf
  obtain ⟨hb, hd, A, ha, he⟩ := hr f hf
  have hm : B f * f ∈ LinearMap.range (blocks b w (a + 1)) := by
    rw [he]
    exact Submodule.sum_mem _ fun j _ ↦ mul_mem_blocks (hv j) (ha j)
  obtain ⟨C, hC⟩ := hm
  refine ⟨hb, hd, fun i ↦ (C i).val, ?_, hC.symm⟩
  intro i
  exact coefficient_degree (n := w i + a) (C i).property

end Coordinates

/-- Formula (12) with the resulting rational representations of all
captured speeds at the specified height. -/
def SeedBlocks (D L a : ℕ) (S : Finset F[X]) (v : List F[X]) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → F[X]) (w : ι → ℕ) (B : F[X] → F[X]),
    (∀ i, b i ≠ 0 ∧ (b i).natDegree + w i ≤ D) ∧
    (∀ j, v.get j ∈ LinearMap.range (blocks b w 1)) ∧
    (∀ l ≤ L, Function.Injective (blocks b w (l + 1))) ∧
    (∑ i, (w i + (L + 1))) ≤ v.length * (L + 1) ∧
    Fintype.card ι ≤ v.length ∧ RationalBlocks (excluded a S v) b w B a

theorem seedBlocks_of_tuple {v : List F[X]} (hd : FamilyInDegree D S)
    (hv : ∀ f ∈ v, f ∈ S) (L a : ℕ) : SeedBlocks D L a S v := by
  have hdeg (j : Fin v.length) : (v.get j).natDegree ≤ D :=
    (hd _ (hv _ (List.get_mem v j))).2
  obtain ⟨ι, fi, b, w, hb, hmem, hinj, hwidth, hcard⟩ := decomposition_tuple v.get hdeg L
  rw [Fintype.card_fin] at hwidth hcard
  obtain ⟨B, hr⟩ := represented_excluded S v a
  exact ⟨ι, fi, b, w, B, hb, hmem, hinj, hwidth, hcard, hr.toBlocks hmem⟩

/-- Choose the tuple first, so that the directness horizon L may depend
on its length. -/
theorem LargeSeed.decomposition (h : LargeSeed k S) (hd : FamilyInDegree D S) :
    ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
      S.card ≤ 1000 * (excluded (12 * k) S v).card ∧
      999 * S.card ≤ 1000 * (excluded (37 * k) S v).card ∧
      ∀ L, SeedBlocks D L (37 * k) S v := by
  obtain ⟨v, hlen, hv, hsmall, hlarge⟩ := h
  exact ⟨v, hlen, hv, hsmall, hlarge, fun L ↦ seedBlocks_of_tuple hd hv L _⟩

theorem seed_decomposition_of_captured [Fintype F] (hk : 1 ≤ k)
    (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hc : Captured k S) :
    ∃ v : List F[X], v.length ≤ 2 * k ∧ (∀ f ∈ v, f ∈ S) ∧
      S.card ≤ 1000 * (excluded (12 * k) S v).card ∧
      999 * S.card ≤ 1000 * (excluded (37 * k) S v).card ∧
      ∀ L, SeedBlocks D L (37 * k) S v :=
  (largeSeed_of_captured hk hS hN hq hc).decomposition hS.1

end FunctionFieldLRC.Quadratic
