import FunctionFieldLRC.Quadratic.SecantSlopes

/-!
# Coordinates relative to an anchor

Each representative f contributes the scalar multiples labelled by
the slopes from o to f. Turning a pair around its first endpoint
replaces the second direction g by the direction w of the difference.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {S C : Finset F[X]} {f g o u w : F[X]} {a b : F}

open Classical in
def star (S C : Finset F[X]) (o : F[X]) : Finset F[X] :=
  C.biUnion (fun f => (slopes S o f).image (fun a => a • f))

theorem mem_star : u ∈ star S C o ↔ ∃ f ∈ C, ∃ a ∈ slopes S o f, u = a • f := by
  classical
  simp only [star, Finset.mem_biUnion, Finset.mem_image, eq_comm]

theorem star_card (hm : ∀ f ∈ S, f.Monic) (hC : C ⊆ S) (o : F[X]) :
    (star S C o).card = ∑ f ∈ C, (slopes S o f).card := by
  classical
  unfold star
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro f hf
    apply Finset.card_image_of_injective
    exact smul_left_injective F (hm _ (hC hf)).ne_zero
  · intro f hf g hg hne
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hu'
    exact hne (monic_reps_eq (hm _ (hC hf)) (hm _ (hC hg)) (mem_slopes.mp ha).2.1 he.symm)

open Classical in
def starBox (S : Finset F[X]) (o f g : F[X]) : Finset (F[X] × F[X]) :=
  ((slopes S o f) ×ˢ (slopes S o g)).image (fun z => (z.1 • f, z.2 • g))

open Classical in
theorem star_product (S C : Finset F[X]) (o : F[X]) :
    star S C o ×ˢ star S C o ⊆ (C ×ˢ C).biUnion (fun z => starBox S o z.1 z.2) := by
  classical
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
  change u ∈ star S C o at hu
  change v ∈ star S C o at hv
  obtain ⟨f,hf,a,ha,rfl⟩ := mem_star.mp hu
  obtain ⟨g,hg,b,hb,rfl⟩ := mem_star.mp hv
  exact Finset.mem_biUnion.mpr ⟨(f,g), Finset.mem_product.mpr ⟨hf,hg⟩,
    Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩⟩

open Classical in
def turned (S : Finset F[X]) (o f w : F[X]) : Finset (F[X] × F[X]) :=
  ((slopes S o f) ×ˢ (slopes S f w)).image
    (fun z => (z.1 • f, z.1 • f - (z.1 * z.2) • w))

theorem turn_box (hm : ∀ p ∈ S, p.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (ha : a ∈ slopes S o f) (hb : b ∈ slopes S o g) (hr : b / a ∈ slopes S f g) :
    ∃ w ∈ S, (slopes S f w).card = (slopes S f g).card ∧
      (a • f, b • g) ∈ turned S o f w := by
  classical
  obtain ⟨hfg, _, w, hw, c, hc, he⟩ := mem_slopes.mp hr
  have ha0 := (mem_slopes.mp ha).2.1
  have hr0 := div_ne_zero (mem_slopes.mp hb).2.1 ha0
  have hl := line_of_slope hr0 hc he
  have hfw := (hl.ne_left (hm _ hf) (hm _ hg) hfg).symm
  have hc' : c ∈ slopes S f w := mem_slopes.mpr
    ⟨hfw, hc, g, hg, b / a, hr0, sub_eq_iff_eq_add.mpr
      ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))⟩
  refine ⟨w,hw,(slopes_card_onLine hm hf hg hw hfg hfw hl).symm,
    Finset.mem_image.mpr ⟨(a,c), Finset.mem_product.mpr ⟨ha,hc'⟩, ?_⟩⟩
  change (a • f, a • f - (a * c) • w) = _
  rw [← smul_smul, ← he, smul_sub, smul_smul, mul_div_cancel₀ _ ha0, sub_sub_cancel]

end
end FunctionFieldLRC.Quadratic.LinearRange
