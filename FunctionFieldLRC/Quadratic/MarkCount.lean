import FunctionFieldLRC.Quadratic.MarkTag
import FunctionFieldLRC.Quadratic.MarkNumerator

/-! # The extra factor 1/J for low-degree relations -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Removal
noncomputable section

variable {F : Type*} [Field F] {k J : ℕ} {x y f z a b p r s : F[X]} {e : Edge F}

variable [Fintype F] {D : ℕ}

open Classical in
def roughVectors (F : Type*) [Field F] [Fintype F] (J n : ℕ) : Finset F[X] :=
  ((roughLayer F J n) ×ˢ (Finset.univ : Finset F)).image fun p => p.1 * C p.2

theorem roughVectors_card (F : Type*) [Field F] [Fintype F] {n : ℕ} (hJ : 2 ≤ J)
    (hq : 16 ≤ Fintype.card F) (hn : J ≤ n) :
    J * (roughVectors F J n).card ≤ Fintype.card F ^ (n + 1) := by
  classical
  refine (Nat.mul_le_mul_left J Finset.card_image_le).trans ?_
  rw [Finset.card_product, Finset.card_univ, ← mul_assoc, pow_succ]
  exact Nat.mul_le_mul_right _ (roughLayer_card_bounds F hJ hq hn).2

theorem mem_roughVectors {u : F[X]} (hu : u ≠ 0)
    (h : ∀ p : F[X], Irreducible p → p ∣ u → J ≤ p.natDegree) :
    u ∈ roughVectors F J u.natDegree := by
  classical
  have h' : u * C u.leadingCoeff⁻¹ * C u.leadingCoeff = u := by
    rw [mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hu), C_1, mul_one]
  refine Finset.mem_image.mpr ⟨(u * C u.leadingCoeff⁻¹,u.leadingCoeff),
    Finset.mem_product.mpr ⟨mem_roughLayer.mpr ⟨monic_mul_leadingCoeff_inv hu,?_,?_⟩,
      Finset.mem_univ _⟩,h'⟩
  · rw [natDegree_mul hu (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hu))),
      natDegree_C, add_zero]
  · exact fun p hp hd => h p hp (hd.trans ⟨_,h'.symm⟩)

theorem mark_numerator (hf : f ≠ 0) (hx : chartMark k J f x z) :
    numerator f x z ∈ roughVectors F J (pairHeight f x - k - 1) := by
  obtain ⟨u,he,hu⟩ := hx.2.rough
  have h := hx.2.top
  have hn := hx.2.nz
  rw [he] at hn h
  obtain ⟨hn',hu'⟩ := mul_ne_zero_iff.mp hn
  rw [natDegree_mul hn' hu'] at h
  rw [mod_eq_center_mul_numerator hf] at he
  have ht := height_add_center hf hx.2.nonzero
  rw [max_eq_left hx.2.degree] at ht
  rw [mul_left_cancel₀ hn' he,show pairHeight f x - k - 1 = u.natDegree by omega]
  exact mem_roughVectors hu' hu

def jointMarks (f x y : F[X]) (k J : ℕ) : Type _ :=
  {z : degreeLT F f.natDegree // chartMark k J f x z.val ∧ chartMark k J f y z.val}

theorem mark_count_tag (hf : f ≠ 0) (he : e.Valid k x f y) (J : ℕ) :
    Nat.card (jointMarks f x y k J) ≤
      (roughVectors F J (pairHeight f x - k - 1)).card *
        Fintype.card F ^ (center (center f x) (center f y)).natDegree := by
  classical
  let H := center (center f x) (center f y)
  let V := roughVectors F J (pairHeight f x - k - 1)
  let π : jointMarks f x y k J → V × (Fin H.natDegree → F) := fun z =>
    (⟨numerator f x z.val.val,mark_numerator hf z.property.1⟩,
      degreeLTEquiv F H.natDegree ⟨H * z.val.val / f, chart_tag_small hf z.val.property⟩)
  have hi : Function.Injective π := by
    intro z w h
    have hn : numerator f x z.val.val = numerator f x w.val.val :=
      congrArg Subtype.val (congrArg Prod.fst h)
    have ht := (degreeLTEquiv F H.natDegree).injective (congrArg Prod.snd h)
    refine Subtype.ext (Subtype.ext (mark_tag_inj hf he z.property.1 z.property.2
      w.property.1 w.property.2 ?_ (congrArg Subtype.val ht)))
    rw [mod_eq_center_mul_numerator hf, mod_eq_center_mul_numerator hf, hn]
  simpa only [Fintype.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_fin] using Nat.card_le_card_of_injective π hi

theorem mark_count_low (hf : f ≠ 0) (hJ : 2 ≤ J) (hjk : J ≤ k)
    (hq : 16 ≤ Fintype.card F) (hfar : 3 * k < pairHeight f x)
    (he : e.Valid k x f y) (hj : e.j < J) :
    J * Nat.card (jointMarks f x y k J) * Fintype.card F ^ e.j ≤
      Fintype.card F ^ (f.natDegree - k) := by
  cases isEmpty_or_nonempty (jointMarks f x y k J) with
  | inl h => simp
  | inr h =>
    obtain ⟨z,hx,hy⟩ := h
    have hC := (mark_shape hf hx.1 hx.2 hy.2 he hj).2.1
    have ha := (mark_center_shape hf hx.1 hx.2 hy.2 he hj).1
    have hh : (center f x).natDegree =
        (e.C * center (center f x) (center f y)).natDegree :=
      le_antisymm (natDegree_le_of_dvd ha.dvd (mul_ne_zero he.C_ne (center_ne (center_ne hf x) _)))
        (natDegree_le_of_dvd ha.symm.dvd (center_ne hf x))
    rw [natDegree_mul he.C_ne (center_ne (center_ne hf x) _),hC] at hh
    have hp := height_add_center hf hx.2.nonzero
    rw [max_eq_left hx.2.degree] at hp
    have hv := roughVectors_card F hJ hq (by omega : J ≤ pairHeight f x - k - 1)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J (mark_count_tag hf he J))).trans ?_
    rw [← mul_assoc J]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end
end FunctionFieldLRC.Quadratic.LinearRange
