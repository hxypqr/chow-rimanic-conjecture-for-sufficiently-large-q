import FunctionFieldLRC.Quadratic.ProjectArithmetic
import FunctionFieldLRC.Quadratic.ProjectClass
import FunctionFieldLRC.Quadratic.ProjectCollision
import FunctionFieldLRC.Quadratic.ProjectEvaluation
import FunctionFieldLRC.Quadratic.ProjectMass
import FunctionFieldLRC.Quadratic.ProjectPoint

/-!
# Small-width projection from a homogeneous common factor

Only the core has bounded residual degree. The exceptional speeds can
have arbitrary degree up to the ambient bound, with no restriction on
the degree of the initial common factor. We use the original cover
when extending the functionals.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F]

/-- A strict small cover cannot have all but a proportion 16/(q-1)
of its members in a common homogeneous fibre of residual width d. -/
theorem principal_projection (hk : 1 ≤ k) (hc : IsCoveringFamily (m + d) k S)
    (hM : M ≠ 0) (hm : M.natDegree ≤ m)
    (hq : 1000000 * (d + 2 * k + 1) ≤ Fintype.card F)
    (hcore : (S.card - (homogeneousFibre (m + d) S M (m - M.natDegree)).card) *
      (Fintype.card F - 1) ≤ 16 * S.card) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  classical
  by_cases hN : S.card ≤ projectiveThreshold (Fintype.card F) k
  · obtain ⟨A,B,b,hl⟩ := project_labels hM hm hc.1
    let I := S.filter fun f => b f = 0
    let O := S.filter fun f => 0 < b f
    have hI : I = homogeneousFibre (m + d) S M (m - M.natDegree) := by
      ext f
      unfold I
      rw [Finset.mem_filter]
      exact ⟨fun ⟨hf,hb⟩ => ((hl _ hf).zero_iff hf).mp hb, fun h =>
        ⟨homogeneousFibre_subset h, ((hl _ (homogeneousFibre_subset h)).zero_iff
          (homogeneousFibre_subset h)).mpr h⟩⟩
    have hIO : I.card + O.card = S.card := by
      simpa only [I, O, Nat.pos_iff_ne_zero] using
        S.card_filter_add_card_filter_not (fun f => b f = 0)
    have hO : O.card * (Fintype.card F - 1) ≤ 16 * S.card := by
      rw [← hI, show S.card - I.card = O.card by omega] at hcore
      exact hcore
    have hsub : O ⊆ S := Finset.filter_subset _ _
    let L := S.filter fun g => b g < k
    have hA : ∀ g ∈ L, A g ≠ 0 ∧ (A g).natDegree ≤ d + k := by
      intro g hg
      obtain ⟨hg',hb⟩ := Finset.mem_filter.mp hg
      exact ⟨(hl _ hg').A_ne, (hl _ hg').num.trans (Nat.add_le_add_left hb.le _)⟩
    obtain ⟨K,iF,iK,iA,hdim⟩ := project_extension F k
    obtain ⟨T,hT,ht⟩ := project_good_set K hdim hA
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans hN) (by omega)
    have hK : Fintype.card K = Fintype.card F ^ (k + 1) := by
      rw [Module.card_eq_pow_finrank (K := F), hdim]
    rw [hK] at hT
    let R := (Finset.univ : Finset K).erase 0
    have hR : R.card = Fintype.card F ^ (k + 1) - 1 := by
      rw [← hK, show R = Finset.univ.erase 0 from rfl, Finset.card_erase_of_mem
        (Finset.mem_univ _), Finset.card_univ]
    have hR0 : ∀ α ∈ R, α ≠ 0 := fun _ ha => (Finset.mem_erase.mp ha).1
    have htA : ∀ t ∈ T, ∀ g ∈ S, b g < k → aeval t (A g) ≠ 0 :=
      fun t ht' g hg hb => (ht _ ht').1 g (Finset.mem_filter.mpr ⟨hg,hb⟩)
    have htail := project_tail (by omega) hN hO
    apply project_arithmetic hk hq hN hIO hO hT
    refine project_mass (T := T) (A := A) (b := b) hk hR
      (fun _ hg => (Finset.mem_filter.mp hg).2) ?_ ?_ ?_
    · intro t ht' g hg
      have hgS := Finset.union_subset (show I ⊆ S from Finset.filter_subset _ _) hsub hg
      by_cases hb : b g < k
      · exact lit_count hR0 (htA _ ht' _ hgS hb)
      · simp [lit,hb]
    · intro g hg h hh
      exact project_collisions (fun hb t ht' => htA _ ht' g (hsub hg) hb)
        (hl _ (hsub hg)).num (hl _ (hsub hh)).num
    · intro t ht' α ha
      obtain ⟨ℓ,_,hℓ⟩ := exists_project_test hdim (ht _ ht').2
      obtain ⟨x,hx⟩ := exists_project_sample hM hm d k t α ℓ
      exact project_point hk hM hm hc.1 hc.2 hl rfl rfl htail hℓ hx
        (lit_compatible hM (fun f hf => hl _ (hsub hf))
          (fun f hf => htA _ ht' _ (hsub hf)) (hR0 _ ha) hℓ hx)
  · exact le_of_not_ge hN

end
end FunctionFieldLRC.Quadratic.LinearRange
