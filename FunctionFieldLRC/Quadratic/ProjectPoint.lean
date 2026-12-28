import FunctionFieldLRC.Quadratic.ProjectLit
import FunctionFieldLRC.Quadratic.ProjectCost
import FunctionFieldLRC.Quadratic.ProjectFibre
import FunctionFieldLRC.Quadratic.ProjectSingle

/-!
# Cost at one evaluation point and direction

When no core label is active, a cover forces almost unit mass among
the active outer labels. Any one class of equal rational ratios has a
common hit in the fibre. Its probability of a simultaneous miss therefore
forces positive mass in the other classes.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial BlockIntersection Removal Association

noncomputable section

private theorem project_rest {Ω ι : Type*} [Fintype Ω]
    (μ : Law Ω) (E : ι → Ω → Prop) {S O T : Finset ι} {w : ι → ℝ} {r : ℝ}
    (hc : ∀ y, ∃ g ∈ S, E g y) (hw : ∀ g, 0 ≤ w g) (hr : 0 ≤ r)
    (htail : (O.card : ℝ) * r ≤ 1 / 200)
    [DecidableEq ι]
    (hu : ∀ g ∈ S, μ.prob (E g) ≤ (if g ∈ T then w g else 0) +
      (if g ∈ O then r else 0)) (J : Finset ι) :
    μ.prob (fun y => ∀ g ∈ J, ¬ E g y) ≤ (∑ g ∈ T \ J, w g) + 1 / 200 := by
  refine (prob_miss_le_rest μ E hc hu).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ => hw g)
    intro g hg
    obtain ⟨h, ht⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_sdiff.mpr ⟨ht, (Finset.mem_sdiff.mp h).2⟩
  · refine le_trans ?_ htail
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (Finset.card_le_card fun _ hg => (Finset.mem_filter.mp hg).2)) hr

open Classical in
private theorem project_cross {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : Law Ω) (E : ι → Ω → Prop) {T : Finset ι} {w : ι → ℝ} (L : ι → ι → Prop)
    (hw : ∀ g, 0 ≤ w g)
    (hrest : ∀ J : Finset ι,
      μ.prob (fun y => ∀ g ∈ J, ¬ E g y) ≤ (∑ g ∈ T \ J, w g) + 1 / 200)
    (hmiss : (∑ g ∈ T, w g) ≤ 2 → ∀ i ∈ T,
      1 / 100 ≤ μ.prob (fun y => ∀ g ∈ T.filter (fun g => ¬ L i g), ¬ E g y)) :
    1 ≤ 3 / 4 * (∑ g ∈ T, w g) +
      100 * (∑ g ∈ T, ∑ h ∈ T, if L g h then w g * w h else 0) := by
  classical
  apply cross_cost (L := L) (fun g _ => hw g)
  · have h := hrest ∅
    simp [Law.prob, Law.flag] at h
    linarith
  · intro htot i hi
    have h := (hmiss htot i hi).trans (hrest _)
    have he : T \ T.filter (fun g => ¬ L i g) = T.filter (L i) := by
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [he, Finset.sum_filter] at h
    linarith

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {m d k : ℕ} {M : F[X]} {A B : F[X] → F[X]} {b : F[X] → ℕ}
    {S I O : Finset F[X]} {t α : K} {ℓ : K →ₗ[F] F}
    {x : CoeffSpace F (m + d + k)}

open Classical in
/-- Cost of a direction at a fixed evaluation point. -/
theorem project_point (hk : 1 ≤ k) (hM : M ≠ 0) (hm : M.natDegree ≤ m)
    (hd : FamilyInDegree (m + d) S)
    (hc : ∀ y, ∃ g ∈ S, InKernel (m + d) k g y)
    (hl : ∀ g ∈ S, ProjectLabel M g (A g) (B g) m d (b g))
    (hI : I = S.filter (fun g => b g = 0)) (hO : O = S.filter (fun g => 0 < b g))
    (htail : (O.card : ℝ) * ((Fintype.card F : ℝ)⁻¹) ^ k ≤ 1 / 200)
    (hℓ : ∀ j ≤ k, ∀ z : K, (∀ p ∈ degreeLT F (k - j), ℓ (z * aeval t p) = 0) ↔
      ∃ U ∈ degreeLT F (j + 1), aeval t U = z)
    (hx : ∀ p ∈ degreeLT F (d + k), coeffPairing x (coeffVector (m + d + k) (M * p)) =
      ℓ (α * aeval t p))
    (hcompat : ∀ g ∈ litSet k t α A b O,
      ∃ y, agrees (coeffSubspace (m + d + k) (polynomialBlock (d + k) M)) x y ∧
        ∀ h ∈ litSet k t α A b O, ¬ splitRatio k t α A b g h → InKernel (m + d) k h y) :
    1 ≤ ((litSet k t α A b I).card : ℝ) +
      3 / 4 * (∑ g ∈ litSet k t α A b O, ((Fintype.card F : ℝ)⁻¹) ^ b g) +
      100 * (∑ g ∈ litSet k t α A b O, ∑ h ∈ litSet k t α A b O,
        if splitRatio k t α A b g h then
          ((Fintype.card F : ℝ)⁻¹) ^ b g * ((Fintype.card F : ℝ)⁻¹) ^ b h else 0) := by
  classical
  let T := litSet k t α A b O
  let L := splitRatio k t α A b
  let w (g : F[X]) := ((Fintype.card F : ℝ)⁻¹) ^ b g
  have hw (g) : 0 ≤ w g := by unfold w; positivity
  by_cases hI0 : (litSet k t α A b I).Nonempty
  · apply le_add_of_le_of_nonneg
    · apply le_add_of_le_of_nonneg
      · exact_mod_cast (show 1 ≤ (litSet k t α A b I).card from Finset.card_pos.mpr hI0)
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ => hw g)
    · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ =>
        Finset.sum_nonneg fun h _ => ite_nonneg (mul_nonneg (hw g) (hw h)) le_rfl)
  rw [Finset.not_nonempty_iff_eq_empty.mp hI0, Finset.card_empty, Nat.cast_zero, zero_add]
  let μ := projectLaw (polynomialBlock (d + k) M) x
  have hu (g : F[X]) (hg : g ∈ S) :
      μ.prob (InKernel (m + d) k g) ≤ (if g ∈ T then w g else 0) +
        (if g ∈ O then ((Fintype.card F : ℝ)⁻¹) ^ k else 0) := by
    refine (project_single_le (hl g hg) (hd g hg).2 hℓ hx).trans ?_
    have ht : 0 ≤ (if g ∈ T then w g else 0) := ite_nonneg (hw g) le_rfl
    have ho : 0 ≤ (if g ∈ O then ((Fintype.card F : ℝ)⁻¹) ^ k else 0) :=
      ite_nonneg (by positivity) le_rfl
    by_cases hbk : b g < k
    · rw [if_pos hbk]
      by_cases ha : projectActive t α (A g) (b g)
      · have hp : 0 < b g := by
          by_contra! he
          have hi : g ∈ I := hI.symm ▸ Finset.mem_filter.mpr ⟨hg, by omega⟩
          exact hI0 ⟨g, mem_lit.mpr ⟨hi, hbk, ha⟩⟩
        have hgo : g ∈ O := hO.symm ▸ Finset.mem_filter.mpr ⟨hg, hp⟩
        have hgt : g ∈ T := mem_lit.mpr ⟨hgo, hbk, ha⟩
        rw [if_pos ha, if_pos hgt]
        exact le_add_of_nonneg_right ho
      rw [if_neg ha]
      exact add_nonneg ht ho
    · have hgo : g ∈ O := hO.symm ▸ Finset.mem_filter.mpr ⟨hg, by omega⟩
      rw [if_neg hbk, if_pos hgo]
      exact le_add_of_nonneg_left ht
  refine project_cross μ (InKernel (m + d) k) (T := T) (w := w) L hw
    (project_rest μ (InKernel (m + d) k) (O := O) (T := T) hc hw (by positivity) htail hu) ?_
  intro htot g hg
  let J := T.filter fun h => ¬ L g h
  have hj : J ⊆ T := Finset.filter_subset _ _
  have hjo (h) (hh : h ∈ J) : h ∈ S ∧ 0 < b h := by
    have ho := (mem_lit.mp (hj hh)).1
    rw [hO] at ho
    exact Finset.mem_filter.mp ho
  have hjl (h) (hh : h ∈ J) := hl h (hjo h hh).1
  obtain ⟨y, hy, hy'⟩ := hcompat g hg
  refine project_miss_bound (B := B) (b := b) (J := J) hM (by omega)
    (fun h hh => hd h (hjo h hh).1)
    (fun h hh => ⟨(hjl h hh).B_ne, (hjl h hh).dvd, (hjl h hh).den⟩)
    (fun h hh => ?_)
    (fun h hh => (hjl h hh).block_sup (mem_lit.mp (hj hh)).2.1.le)
    ⟨y, hy, fun h hh => hy' h (hj hh) (Finset.mem_filter.mp hh).2⟩
    (fun h hh => (hjo h hh).2)
    ((Finset.sum_le_sum_of_subset_of_nonneg hj (fun h _ _ => hw h)).trans htot)
  have := (hjl h hh).room
  omega

end
end FunctionFieldLRC.Quadratic.LinearRange
