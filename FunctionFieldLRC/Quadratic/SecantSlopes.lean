import FunctionFieldLRC.Quadratic.SecantLines

/-!
# Slopes and line sizes in a monic family

The scalar a represents the direction of f - a • g. In a family of
monic representatives the nonzero slopes correspond bijectively to
the points of the projective line other than its two endpoints.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] {S : Finset F[X]} {f g h p u : F[X]} {a b c d : F}

def Direction (S : Finset F[X]) (p : F[X]) : Prop :=
  ∃ u ∈ S, ∃ c : F, c ≠ 0 ∧ p = c • u

theorem Direction.smul (h : Direction S p) (ha : a ≠ 0) : Direction S (a • p) := by
  obtain ⟨u,hu,c,hc,rfl⟩ := h
  exact ⟨u,hu,a*c,mul_ne_zero ha hc,smul_smul _ _ _⟩

theorem direction_smul_iff (ha : a ≠ 0) : Direction S (a • p) ↔ Direction S p := by
  refine ⟨fun h => ?_, fun h => h.smul ha⟩
  simpa [smul_smul, ha] using h.smul (inv_ne_zero ha)

theorem monic_smul_eq (hf : f.Monic) (hg : g.Monic) (he : f = a • g) : f = g := by
  have h := hf
  rw [Monic.def, he, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hg, mul_one] at h
  rw [he,h,one_smul]

theorem monic_reps_eq (hf : f.Monic) (hg : g.Monic) (ha : a ≠ 0)
    (he : a • f = b • g) : f = g := by
  apply monic_smul_eq (a := a⁻¹ * b) hf hg
  rw [← smul_smul, ← he, smul_smul, inv_mul_cancel₀ ha, one_smul]

theorem OnLine.ne_left (h : OnLine f g u) (hf : f.Monic) (hg : g.Monic)
    (hne : f ≠ g) : u ≠ f := by
  intro he
  subst u
  obtain ⟨a,b,hb,he⟩ := h
  have he' : b • g = (1 - a) • f := by
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]
    exact he.symm
  exact hne (monic_reps_eq hg hf hb he').symm

theorem line_of_slope (ha : a ≠ 0) (hc : c ≠ 0)
    (he : f - a • g = c • h) : OnLine f g h := by
  refine ⟨c⁻¹, -(c⁻¹ * a), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc) ha), ?_⟩
  rw [neg_smul, ← smul_smul, ← sub_eq_add_neg, ← smul_sub, he, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

theorem slope_ne_right (hf : f.Monic) (hg : g.Monic) (hne : f ≠ g)
    (he : f - a • g = c • h) : h ≠ g := by
  intro he'
  subst h
  exact hne (monic_smul_eq (a := c + a) hf hg (by
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp he))

theorem slope_unique (hf : f.Monic) (hg : g.Monic) (hh : h.Monic) (hne : f ≠ g)
    (he : f - a • g = c • h) (he' : f - b • g = d • h) : a = b := by
  by_contra hab
  apply slope_ne_right hf hg hne he
  have h0 : (a - b) • g = (d - c) • h := by
    rw [sub_smul, sub_smul, ← he, ← he']
    abel
  exact (monic_reps_eq hg hh (sub_ne_zero.mpr hab) h0).symm

variable [Fintype F]

open Classical in
def slopes (S : Finset F[X]) (f g : F[X]) : Finset F :=
  Finset.univ.filter fun a : F => f ≠ g ∧ a ≠ 0 ∧ Direction S (f - a • g)

theorem mem_slopes :
    a ∈ slopes S f g ↔ f ≠ g ∧ a ≠ 0 ∧ Direction S (f - a • g) := by
  classical
  simp [slopes]

@[simp] theorem slopes_self (S : Finset F[X]) (f : F[X]) : slopes S f f = ∅ := by
  ext a
  simp [mem_slopes]

theorem inverse_mem_slopes (ha : a ∈ slopes S f g) : a⁻¹ ∈ slopes S g f := by
  obtain ⟨hne, h0, h⟩ := mem_slopes.mp ha
  refine mem_slopes.mpr ⟨hne.symm, inv_ne_zero h0, ?_⟩
  have he : g - a⁻¹ • f = (-a⁻¹) • (f - a • g) := by
    rw [neg_smul, smul_sub, smul_smul, inv_mul_cancel₀ h0, one_smul, neg_sub]
  rw [he]
  exact h.smul (neg_ne_zero.mpr (inv_ne_zero h0))

theorem slopes_card_comm (S : Finset F[X]) (f g : F[X]) :
    (slopes S f g).card = (slopes S g f).card := by
  apply le_antisymm <;>
    exact Finset.card_le_card_of_injOn (fun a : F => a⁻¹)
      (fun _ ha => inverse_mem_slopes ha) inv_injective.injOn

open Classical in
def slopePoint (S : Finset F[X]) (f g : F[X]) (a : F) : F[X] :=
  if ha : a ∈ slopes S f g then (mem_slopes.mp ha).2.2.choose else 0

theorem slopePoint_spec (ha : a ∈ slopes S f g) :
    slopePoint S f g a ∈ S ∧
      ∃ c : F, c ≠ 0 ∧ f - a • g = c • slopePoint S f g a := by
  classical
  unfold slopePoint
  rw [dif_pos ha]
  exact (mem_slopes.mp ha).2.2.choose_spec

theorem slopePoint_ne (hm : ∀ u ∈ S, u.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (ha : a ∈ slopes S f g) :
    OnLine f g (slopePoint S f g a) ∧ slopePoint S f g a ≠ f ∧ slopePoint S f g a ≠ g := by
  obtain ⟨hne,ha',_⟩ := mem_slopes.mp ha
  obtain ⟨_, c, hc, he⟩ := slopePoint_spec ha
  have hl := line_of_slope ha' hc he
  exact ⟨hl, hl.ne_left (hm _ hf) (hm _ hg) hne, slope_ne_right (hm _ hf) (hm _ hg) hne he⟩

theorem slopePoint_injOn (hm : ∀ u ∈ S, u.Monic) (hf : f ∈ S) (hg : g ∈ S) :
    Set.InjOn (slopePoint S f g) (slopes S f g : Set F) := by
  intro a ha b hb he
  obtain ⟨hu, _, _, h⟩ := slopePoint_spec (show a ∈ slopes S f g from ha)
  obtain ⟨_, _, _, h'⟩ := slopePoint_spec (show b ∈ slopes S f g from hb)
  rw [← he] at h'
  exact slope_unique (hm _ hf) (hm _ hg) (hm _ hu) (mem_slopes.mp ha).1 h h'

theorem exists_slopePoint (hm : ∀ u ∈ S, u.Monic) (hg : g ∈ S) (hu : u ∈ S)
    (hne : f ≠ g) (hug : u ≠ g) (hl : OnLine f g u) :
    ∃ a ∈ slopes S f g, slopePoint S f g a = u := by
  obtain ⟨b, c, hc, he⟩ := hl
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, zero_smul, zero_add] at he
    exact hug (monic_smul_eq (hm _ hu) (hm _ hg) he)
  let a := -(b⁻¹ * c)
  have hs : f - a • g = b⁻¹ • u := by
    unfold a
    rw [he, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul,
      neg_smul, sub_neg_eq_add]
  have ha : a ∈ slopes S f g := mem_slopes.mpr ⟨hne,
    neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb) hc), u, hu, b⁻¹, inv_ne_zero hb, hs⟩
  obtain ⟨hv, d, hd, hv'⟩ := slopePoint_spec ha
  exact ⟨a, ha, monic_reps_eq (hm _ hv) (hm _ hu) hd (hv'.symm.trans hs)⟩

open Classical in
theorem slopes_card (hm : ∀ u ∈ S, u.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hne : f ≠ g) :
    (slopes S f g).card + 2 = (S.filter fun h => OnLine f g h ∨ h = f).card := by
  classical
  let L := S.filter fun h => OnLine f g h ∨ h = f
  have h1 : f ∈ L := Finset.mem_filter.mpr ⟨hf, Or.inr rfl⟩
  have h2 : g ∈ L.erase f := Finset.mem_erase.mpr ⟨hne.symm,
    Finset.mem_filter.mpr ⟨hg, Or.inl (OnLine.refl _ _)⟩⟩
  have he : (slopes S f g).image (slopePoint S f g) = (L.erase f).erase g := by
    ext u
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl,hf',hg'⟩ := slopePoint_ne hm hf hg ha
      exact Finset.mem_erase.mpr ⟨hg',Finset.mem_erase.mpr
        ⟨hf',Finset.mem_filter.mpr ⟨(slopePoint_spec ha).1, Or.inl hl⟩⟩⟩
    · intro h
      obtain ⟨hg', hu'⟩ := Finset.mem_erase.mp h
      obtain ⟨hf',hu''⟩ := Finset.mem_erase.mp hu'
      obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hu''
      exact Finset.mem_image.mpr (exists_slopePoint hm hg hu hne hg' (hl.resolve_right hf'))
  have hh := congrArg Finset.card he
  rw [Finset.card_image_of_injOn (slopePoint_injOn hm hf hg)] at hh
  have ht := Finset.card_erase_add_one h2
  have hu := Finset.card_erase_add_one h1
  change _ = L.card
  omega

theorem slopes_card_onLine (hm : ∀ u ∈ S, u.Monic) (hf : f ∈ S) (hg : g ∈ S)
    (hu : u ∈ S) (hfg : f ≠ g) (hfu : f ≠ u) (hl : OnLine f g u) :
    (slopes S f g).card = (slopes S f u).card := by
  classical
  apply Nat.add_right_cancel (m := 2)
  rw [slopes_card hm hf hg hfg, slopes_card hm hf hu hfu]
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ =>
    or_congr ⟨fun h => hl.symm.trans h, fun h => hl.trans h⟩ Iff.rfl

end
end FunctionFieldLRC.Quadratic.LinearRange
