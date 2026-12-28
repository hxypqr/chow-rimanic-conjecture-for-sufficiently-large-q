import FunctionFieldLRC.Quadratic.CoprimeBlocks
import FunctionFieldLRC.Quadratic.DenominatorEdges
import FunctionFieldLRC.Quadratic.WindowGap

/-!
# The coprime graph on positive reduced denominators

The vertices are the speeds with positive denominator degree and no
denominator factor at infinity. Non-edges, including the diagonal,
are controlled by the frequency bound for each irreducible factor.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection

variable {F ι : Type*} [Field F] [Fintype ι] {f : ι → F[X]} {w : ι → ℕ}
  {s a L k D : ℕ} {S U : Finset F[X]} {E : F[X] → F[X]} {e : F[X] → ℕ}
  {A : F[X] → ι → F[X]}

open Classical in
theorem coprime_family (hD : FamilyInDegree D S) (hU : U ⊆ S) (hk : 1 ≤ k)
    (hL : s + 3 * a + 2 * k ≤ L) (hi : Function.Injective (blocks f w (L + 1)))
    (hr : ∀ g ∈ U, e g ≤ a ∧ Reduced f w s g (e g) (E g) (A g))
    (hp : ∀ P : F[X], Irreducible P → 1000 * a * (denomIndices U E P).card < U.card)
    (ha : 0 < a) :
    let J := U.filter (fun g => 0 < (E g).natDegree ∧ (E g).natDegree = e g)
    let G := fun g => J.filter (fun u => IsCoprime (E g) (E u))
    let V := coeffSubspace (D + k) (space f w (s + k))
    J ⊆ S ∧ (∀ g ∈ J, Outside k (space f w (s + k)) g) ∧
    (∀ g ∈ J, G g ⊆ J) ∧ (∀ g ∈ J, g ∉ G g) ∧
    1000 * ((J ×ˢ J).filter (fun r => r.2 ∉ G r.1)).card ≤ S.card ^ 2 ∧
    ∀ g ∈ J, ∀ u ∈ G g, ∀ v ∈ G g,
      (V ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓ shiftBlock D k g ≤ V := by
  classical
  intro J G V
  have hJU : J ⊆ U := Finset.filter_subset _ _
  have hJS := hJU.trans hU
  have hpos : ∀ g ∈ J, 0 < (E g).natDegree := fun _ hg => (Finset.mem_filter.mp hg).2.1
  refine ⟨hJS, ?_, fun _ _ => Finset.filter_subset _ _,
    fun _ hg => not_mem_coprime_self hpos hg, ?_, ?_⟩
  · intro g hg
    obtain ⟨hga, hgr⟩ := hr g (hJU hg)
    apply outside_of_not_mem_space (hD g (hJS hg)).1 hk (by omega) hi
    intro hin
    have hz := (hgr.inner_iff (ShiftDecomposition.injective_mono (by omega) hi)).mp hin
    have hd := hgr.den
    have := hpos g hg
    omega
  · have hdeg (g) (hg : g ∈ U) : E g ≠ 0 ∧ (E g).natDegree ≤ a :=
      ⟨(hr g hg).2.ne, (hr g hg).2.den.trans (hr g hg).1⟩
    have he : (J ×ˢ J).filter (fun r => r.2 ∉ G r.1) =
        (J ×ˢ J).filter (fun r => ¬ IsCoprime (E r.1) (E r.2)) := by
      apply Finset.filter_congr
      intro p h
      simp [G, (Finset.mem_product.mp h).2]
    rw [he]
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← mul_assoc, mul_comm a 1000]
    apply (denominator_edges hJU hdeg hp).trans
    rw [mul_assoc, sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Finset.card_le_card hJS) (Finset.card_le_card hU))
  · intro g hg u hu v hv
    obtain ⟨huj, hgu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvj, hgv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hg0, hdg⟩ := hD g (hJS hg)
    obtain ⟨hu0, hdu⟩ := hD u (hJS huj)
    obtain ⟨hv0, hdv⟩ := hD v (hJS hvj)
    obtain ⟨hga, hgr⟩ := hr g (hJU hg)
    obtain ⟨hua, hur⟩ := hr u (hJU huj)
    obtain ⟨hva, hvr⟩ := hr v (hJU hvj)
    exact coprime_blocks hgr hur.toRep hvr.toRep hk hi (by omega) hgu hgv
      (Finset.mem_filter.mp hg).2.2 hg0 hdg hu0 hdu hv0 hdv

end FunctionFieldLRC.Quadratic.LinearRange

