import FunctionFieldLRC.Quadratic.ProjectLit

/-!
# Scalar evaluation and the count of collisions

An ordered numerator pair determines a polynomial whose roots include
all evaluation points where two distinct ratios collide. At each such
root the first numerator determines the test parameter uniquely.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

variable [Fintype F] {T : Finset K} {A : F[X] → F[X]} {b : F[X] → ℕ}
    {f : F[X]} {j w : ℕ}

open Classical in
def shortList (F : Type*) [Field F] [Fintype F] (j : ℕ) : Finset F[X] :=
  Finset.univ.image (coefficientPolynomialLinear (F := F) (j+1))

theorem shortList_mem_iff : f ∈ shortList F j ↔ f ∈ degreeLT F (j+1) := by
  classical
  constructor
  · intro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
    exact coefficientPolynomialLinear_mem_degreeLT _ _
  · intro h
    have he : coefficientPolynomialLinear (j+1) (coeffVector (j+1) f) = f := by
      have h1 : (⟨coefficientPolynomialLinear (j+1) (coeffVector (j+1) f),
          coefficientPolynomialLinear_mem_degreeLT _ _⟩ : degreeLT F (j+1)) = ⟨f,h⟩ := by
        apply (degreeLTEquiv F (j+1)).injective
        exact coeffVector_coefficientPolynomialLinear _ _
      exact congrArg Subtype.val h1
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, he⟩

theorem shortList_card (F : Type*) [Field F] [Fintype F] (j : ℕ) :
    (shortList F j).card = Fintype.card F ^ (j+1) := by
  classical
  rw [shortList, Finset.card_image_of_injective _ (coefficientPolynomialLinear_injective _)]
  simp [CoeffSpace]

open Classical in
theorem lit_count {R : Finset K} (hR : ∀ α ∈ R, α ≠ 0) (ha : aeval t f ≠ 0) :
    (R.filter fun α => lit k t α f j).card ≤ Fintype.card F ^ (j+1) - 1 := by
  classical
  rw [← shortList_card, ← Finset.card_erase_of_mem
    (show (0 : F[X]) ∈ shortList F j from shortList_mem_iff.mpr (Submodule.zero_mem _))]
  refine Finset.card_le_card_of_injOn (fun α => pick k t α f j) ?_ ?_
  · intro α h
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨pick_ne hl ha (hR _ hr), shortList_mem_iff.mpr (pick_spec hl).1⟩
  · intro α h β h' he
    have h1 := (pick_spec (Finset.mem_filter.mp h).2).2
    have h2 := (pick_spec (Finset.mem_filter.mp h').2).2
    exact mul_right_cancel₀ ha (h1.symm.trans ((congrArg (aeval t) he).trans h2))


open Classical in
theorem project_collisions {R : Finset K} {h : F[X]}
    (hA : b g < k → ∀ t ∈ T, aeval t (A g) ≠ 0)
    (hdg : (A g).natDegree ≤ d + b g)
    (hdh : (A h).natDegree ≤ d + b h) :
    ((T ×ˢ R).filter fun z => lit k z.1 z.2 (A g) (b g) ∧
      lit k z.1 z.2 (A h) (b h) ∧ splitRatio k z.1 z.2 A b g h).card ≤
        Fintype.card F ^ (b g + 1) * Fintype.card F ^ (b h + 1) * (d + 2*k) := by
  classical
  by_cases hg : b g < k
  · by_cases hh : b h < k
    · let L := shortList F (b g) ×ˢ shortList F (b h)
      let roots : F[X] × F[X] → Finset (K × K) := fun p =>
        (badRoots K {p.1 * A h - A g * p.2}).image
          (fun t => (t, aeval t p.1 / aeval t (A g)))
      refine (Finset.card_le_card (t := L.biUnion roots) ?_).trans
        (Finset.card_biUnion_le.trans ?_)
      · rintro ⟨t,α⟩ hmem
        obtain ⟨hTR,hg',hh',he⟩ := Finset.mem_filter.mp hmem
        change lit k t α (A g) (b g) at hg'
        change lit k t α (A h) (b h) at hh'
        obtain ⟨h1,h2⟩ := pick_spec hg'
        obtain ⟨h3,h4⟩ := pick_spec hh'
        refine Finset.mem_biUnion.mpr ⟨(_, _), Finset.mem_product.mpr
          ⟨shortList_mem_iff.mpr h1, shortList_mem_iff.mpr h3⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨t, ?_, Prod.ext rfl ?_⟩
        · by_contra hn
          apply eval_ne_of_avoids hn (Finset.mem_singleton_self _) (sub_ne_zero.mpr he)
          change aeval t (pick k t α (A g) (b g) * A h -
            A g * pick k t α (A h) (b h)) = 0
          rw [map_sub, map_mul, map_mul, h2, h4]
          ring
        · exact (div_eq_iff (hA hg t (Finset.mem_product.mp hTR).1)).mpr h2
      · have hcard : L.card = Fintype.card F ^ (b g + 1) * Fintype.card F ^ (b h + 1) := by
          simp [L, shortList_card]
        rw [← hcard, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => Finset.card_image_le.trans
          ((card_badRoots K _).trans ?_)
        rw [Finset.sum_singleton]
        obtain ⟨h1,h2⟩ := Finset.mem_product.mp hp
        have h3 := shortList_mem_iff.mp h1
        have h4 := shortList_mem_iff.mp h2
        rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at h3 h4
        exact (natDegree_sub_le _ _).trans (max_le
          (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    · simp [lit, hh]
  · simp [lit, hg]

end
end FunctionFieldLRC.Quadratic.LinearRange
