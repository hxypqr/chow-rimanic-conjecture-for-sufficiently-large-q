import FunctionFieldLRC.Quadratic.SecantCoords
import FunctionFieldLRC.Quadratic.SecantRatio

/-!
# Two changes of variables for additive closure

Failure of the first ratio test is charged to the triangle with anchor
o. After turning, failure of the second test is charged to the triangle
with anchor f. Both bounds follow by taking images of the missing pairs.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {S C : Finset F[X]} {f g o w : F[X]}
    {p : F[X] × F[X]}

open Classical in
def starBoxMiss (S : Finset F[X]) (o f g : F[X]) : Finset (F[X] × F[X]) :=
  (((slopes S f o) ×ˢ (slopes S g o)).filter fun z => z.1 / z.2 ∉ slopes S f g).image
    (fun z => (z.1⁻¹ • f, z.2⁻¹ • g))

open Classical in
def turnedMiss (S : Finset F[X]) (o f w : F[X]) : Finset (F[X] × F[X]) :=
  (((slopes S o f) ×ˢ (slopes S w f)).filter fun z => z.1 / z.2 ∉ slopes S o w).image
    (fun z => (z.1 • f, z.1 • f - (z.1 / z.2) • w))

theorem starBoxMiss_card (S : Finset F[X]) (o f g : F[X]) :
    (starBoxMiss S o f g).card ≤ ratioMiss S o f g := by
  classical
  exact Finset.card_image_le

theorem turnedMiss_card (S : Finset F[X]) (o f w : F[X]) :
    (turnedMiss S o f w).card ≤ ratioMiss S f o w := by
  classical
  exact Finset.card_image_le

theorem starBox_cases (hm : ∀ u ∈ S, u.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hp : p ∈ starBox S o f g) :
    p ∈ starBoxMiss S o f g ∨
      ∃ w ∈ S, (slopes S f w).card = (slopes S f g).card ∧ p ∈ turned S o f w := by
  classical
  obtain ⟨⟨a,b⟩, h, rfl⟩ := Finset.mem_image.mp hp
  change (a,b) ∈ slopes S o f ×ˢ slopes S o g at h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  by_cases hr : b / a ∈ slopes S f g
  · exact Or.inr (turn_box hm hf hg ha hb hr)
  · refine Or.inl (Finset.mem_image.mpr ⟨(a⁻¹,b⁻¹), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨inverse_mem_slopes ha, inverse_mem_slopes hb⟩, ?_⟩, ?_⟩)
    · change a⁻¹ / b⁻¹ ∉ slopes S f g
      rwa [div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    · simp

theorem turned_cases (hc : w ∈ C) (hp : p ∈ turned S o f w) :
    p ∈ turnedMiss S o f w ∨ p.1 - p.2 ∈ star S C o := by
  classical
  obtain ⟨⟨a,b⟩, h, rfl⟩ := Finset.mem_image.mp hp
  change (a,b) ∈ slopes S o f ×ˢ slopes S f w at h
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
  by_cases hr : a * b ∈ slopes S o w
  · exact Or.inr (mem_star.mpr ⟨w,hc,a*b,hr,sub_sub_cancel _ _⟩)
  · refine Or.inl (Finset.mem_image.mpr ⟨(a,b⁻¹), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, inverse_mem_slopes hb⟩, ?_⟩, ?_⟩)
    · change a / b⁻¹ ∉ slopes S o w
      rwa [div_eq_mul_inv, inv_inv]
    · simp [div_eq_mul_inv]

end
end FunctionFieldLRC.Quadratic.LinearRange
