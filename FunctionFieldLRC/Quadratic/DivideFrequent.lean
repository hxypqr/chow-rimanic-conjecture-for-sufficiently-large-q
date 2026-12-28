import FunctionFieldLRC.Quadratic.Frequent

/-!
# Removing the common frequent factor

Multiplication by P identifies each homogeneous fibre in the residual
degree window with a fibre in the original family. Any positive degree
remaining factor would strictly increase the degree of the common factor,
so the dichotomy bounds its fibre by the small alternative.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {D : ℕ} {S T : Finset F[X]} {P Q : F[X]} {r s : ℕ}

open Classical in
/-- The subfamily divisible by the homogeneous factor (P, r), divided by it. -/
noncomputable def dividedFibre (D : ℕ) (S : Finset F[X]) (P : F[X]) (r : ℕ) :
    Finset F[X] :=
  (homogeneousFibre D S P r).image (fun g => g / P)

open Classical in
theorem image_dividedFibre (hP : P ≠ 0) :
    (dividedFibre D S P r).image (fun f => P * f) = homogeneousFibre D S P r := by
  unfold dividedFibre
  rw [Finset.image_image]
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro g hg
  exact EuclideanDomain.mul_div_cancel' hP (mem_homogeneousFibre.mp hg).2.1

open Classical in
theorem card_dividedFibre (hP : P ≠ 0) :
    (dividedFibre D S P r).card = (homogeneousFibre D S P r).card := by
  rw [← image_dividedFibre hP, Finset.card_image_of_injective _ (mul_right_injective₀ hP)]

open Classical in
theorem familyInDegree_dividedFibre (hD : FamilyInDegree D S) (hP : P ≠ 0) :
    FamilyInDegree (D - (P.natDegree + r)) (dividedFibre D S P r) := by
  intro f hf
  have hmem := Finset.mem_image_of_mem (fun f => P * f) hf
  rw [image_dividedFibre hP] at hmem
  obtain ⟨hS, _, hdeg⟩ := mem_homogeneousFibre.mp hmem
  have hf₀ := right_ne_zero_of_mul (hD _ hS).1
  rw [natDegree_mul hP hf₀] at hdeg
  exact ⟨hf₀, by omega⟩

open Classical in
/-- The exact correspondence includes the multiplicity at infinity. -/
theorem image_homogeneousFibre_divided (hD : FamilyInDegree D S) (hP : P ≠ 0)
    (hT : T.image (fun f => P * f) = homogeneousFibre D S P r) :
    (homogeneousFibre (D - (P.natDegree + r)) T Q s).image (fun f => P * f) =
      homogeneousFibre D S (P * Q) (r + s) := by
  ext g
  constructor
  · intro hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hfT, hQ, hfs⟩ := mem_homogeneousFibre.mp hf
    have hm := Finset.mem_image_of_mem (fun f => P * f) hfT
    rw [hT] at hm
    obtain ⟨hS, _, hfr⟩ := mem_homogeneousFibre.mp hm
    have hf₀ := right_ne_zero_of_mul (hD _ hS).1
    refine mem_homogeneousFibre.mpr ⟨hS, mul_dvd_mul_left _ hQ, ?_⟩
    rw [natDegree_mul hP hf₀] at hfr ⊢
    omega
  · intro hg
    obtain ⟨hS, hd, hdeg⟩ := mem_homogeneousFibre.mp hg
    have hm : g ∈ homogeneousFibre D S P r :=
      mem_homogeneousFibre.mpr ⟨hS, (dvd_mul_right _ _).trans hd, by omega⟩
    rw [← hT] at hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hm
    have hf₀ := right_ne_zero_of_mul (hD _ hS).1
    refine Finset.mem_image.mpr ⟨f, mem_homogeneousFibre.mpr
      ⟨hf, (mul_dvd_mul_iff_left hP).mp hd, ?_⟩, rfl⟩
    rw [natDegree_mul hP hf₀] at hdeg
    omega

private theorem twice_card_of_few_missing {q N n R : ℕ} (hr : 0 < R) (hq : 4 * R + 1 ≤ q)
    (h : (N - n) * (q - 1) ≤ R * N) : N ≤ 2 * n := by
  have := fourth_bound hr hq h
  omega

variable [Fintype F]

open Classical in
/-- Remove the common factor, retain all but a small exceptional set, and
bound every nonconstant homogeneous fibre in the resulting family. -/
theorem exists_divided_fibre {R : ℕ} (hD : FamilyInDegree D S) (hpos : 0 < S.card)
    (hr : 0 < R) (hq : 4 * R + 1 ≤ Fintype.card F)
    (hd : ∀ P : F[X], P ≠ 0 → ∀ r : ℕ,
      (homogeneousFibre D S P r).card * (Fintype.card F - 1) ≤ R * S.card ∨
      (S.card - (homogeneousFibre D S P r).card) * (Fintype.card F - 1) ≤ R * S.card) :
    ∃ (P : F[X]) (r : ℕ) (T : Finset F[X]), P ≠ 0 ∧ P.natDegree + r ≤ D ∧
      FamilyInDegree (D - (P.natDegree + r)) T ∧
      T.card = (homogeneousFibre D S P r).card ∧
      T.image (fun f => P * f) = homogeneousFibre D S P r ∧
      (S.card - T.card) * (Fintype.card F - 1) ≤ R * S.card ∧
      ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
        (homogeneousFibre (D - (P.natDegree + r)) T Q s).card *
          (Fintype.card F - 1) ≤ R * S.card := by
  obtain ⟨P, r, hP, hb, hmax⟩ := exists_frequent_lcm hD hpos hr hq hd
  have hPr := (frequent_degree hD hpos (twice_card_of_few_missing hr hq hb)).2
  refine ⟨P, r, dividedFibre D S P r, hP, hPr, familyInDegree_dividedFibre hD hP,
    card_dividedFibre hP, image_dividedFibre hP, by rwa [card_dividedFibre hP], ?_⟩
  intro Q hQ s hs
  have he := congrArg Finset.card (image_homogeneousFibre_divided (Q := Q) (s := s) hD hP
    (image_dividedFibre (r := r) hP))
  rw [Finset.card_image_of_injective _ (mul_right_injective₀ hP)] at he
  rw [he]
  have hpq := mul_ne_zero hP hQ
  rcases hd (P * Q) hpq (r + s) with h | h
  · exact h
  · obtain ⟨hdvd, hrs⟩ := hmax _ hpq _ (twice_card_of_few_missing hr hq h)
    have hdeg := natDegree_le_of_dvd hdvd hP
    rw [natDegree_mul hP hQ] at hdeg
    omega

end FunctionFieldLRC.Quadratic.LinearRange

