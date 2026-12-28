import FunctionFieldLRC.Quadratic.DirectConcentration
import FunctionFieldLRC.Quadratic.TransferExcess
import FunctionFieldLRC.Quadratic.SpacedBlocks
import FunctionFieldLRC.Quadratic.BlockTransport

/-!
# Compression of a large subfamily and preservation of short relations

A common multiplier puts the retained speeds in a direct block space.
Disjoint monomial intervals implement the new block space. The lower
degree model comes with an explicit map on speeds and an equivalence on
all short relations. Covering itself is used only in the original space.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

open Module
variable [Fintype F] {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ}
  {s L n d C : ℕ} {M : F[X]}

/-- The equivalence is for each finite list of speeds and every choice
of polynomial coefficients of degree less than n. -/
def Preserves (n : ℕ) (I : Finset F[X]) (τ : F[X] → F[X]) : Prop :=
  ∀ (m : ℕ) (v c : Fin m → F[X]), (∀ i, v i ∈ I) → (∀ i, c i ∈ degreeLT F n) →
    ((∑ i, τ (v i) * c i) = 0 ↔ (∑ i, v i * c i) = 0)

open Classical in
def Model (k n d C : ℕ) (S : Finset F[X]) : Prop :=
  ∃ (I : Finset F[X]) (τ : F[X] → F[X]), I ⊆ S ∧ Set.InjOn τ (I : Set F[X]) ∧
    Preserves n I τ ∧ NearCover d k S.card C (I.image τ)

theorem packed_model (hc : IsCoveringFamily D k S) (hk : 1 ≤ k) (hn : k ≤ n)
    (hi : Function.Injective (blocks b w (s + n))) (hm : M ≠ 0) (hms : M.natDegree ≤ s)
    (hI : I ⊆ S) (hl : (S.card - I.card) * (Fintype.card F - 1) ≤ C * S.card)
    (hrep : ∀ g ∈ I, M * g ∈ space b w (s + 1)) :
    Model k n ((∑ i, (w i + (s + n))) + s) C S := by
  classical
  let N := ∑ i, (w i + (s + n))
  let A := I.image (fun g => M * g)
  let B := S.image (fun g => M * g)
  have ha : A ⊆ B := Finset.image_subset_image hI
  have hb := scale_cover hc hm hms
  have hb' : B.card = S.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have ha' : A.card = I.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hdeg : FamilyInDegree (D + s) A := fun g hg => hb.1 _ (ha hg)
  have hnear : NearCover (D + s) k S.card C A := by
    refine ⟨hdeg, by rw [ha']; exact Finset.card_le_card hI, by rwa [ha'], ?_⟩
    have he := totalExcess_mono (D + s) k ha
    apply he.trans
    exact (totalExcess_eq hb).trans_le (by rw [hb'])
  have hmem : ∀ g ∈ A, g ∈ space b w (s + 1) := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    exact hrep u hu
  obtain ⟨b', hi', hd'⟩ := spaced_blocks F w (s + n)
  obtain ⟨Φ, hin, he, hr, hΦ, ht⟩ := block_transport hi hi' hmem (hk.trans hn)
  have hdeg' : FamilyInDegree (N + s) (A.image Φ) := by
    intro g hg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg
    have h0 := mt (he u hu).2.mp (hdeg u hu).1
    have hbound (i) : (b' i).natDegree + w i ≤ N :=
      (Nat.le_add_right _ (s + n)).trans (hd' i).2
    have hm' := space_bound hbound (s + 1) (he u hu).1
    rw [← Nat.add_assoc, degreeLT_succ_eq_degreeLE, mem_degreeLE,
      ← natDegree_le_iff_degree_le] at hm'
    exact ⟨h0, hm'⟩
  let τ (g : F[X]) := Φ (M * g)
  have hA (g) (hg : g ∈ I) : M * g ∈ A := Finset.mem_image_of_mem _ hg
  refine ⟨I, τ, hI, fun u hu v hv h => mul_left_cancel₀ hm (hin (hA u hu) (hA v hv) h),
    ?_, ?_⟩
  · intro m v c hv hc'
    have hrel := transport_relation_iff hΦ ht (T := Finset.univ) (c := c)
      (p := fun i => M * v i) (fun i _ => hA _ (hv i)) (fun i _ => hc' i)
    simp only [mul_assoc, ← Finset.mul_sum, mul_eq_zero, hm, false_or] at hrel
    exact hrel
  · have htr := hnear.transfer_rank hin hdeg' (fun J hJ => hr J hJ k hn)
    rw [show I.image τ = A.image Φ from Finset.image_image.symm]
    exact htr

end
end FunctionFieldLRC.Quadratic.LinearRange
