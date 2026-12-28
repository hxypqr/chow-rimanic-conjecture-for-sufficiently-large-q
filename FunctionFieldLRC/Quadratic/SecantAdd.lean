import FunctionFieldLRC.LinearProjection

/-!
# From almost-closed differences to an additive subgroup

A translation defect is the number of points leaving the set.
It is symmetric and subadditive, so differences of good translations
are themselves very close to preserving the set. A second application
proves that these differences form a subgroup.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {G : Type*} [AddCommGroup G]

namespace AddClosure

variable [DecidableEq G] (A : Finset G)

def loss (z : G) : ℕ :=
  (A.filter fun y => y - z ∉ A).card

theorem loss_compl (z : G) :
    loss A z + (A.filter fun y => y - z ∈ A).card = A.card := by
  rw [loss, add_comm]
  exact A.card_filter_add_card_filter_not (fun y => y - z ∈ A)

theorem loss_neg (z : G) : loss A (-z) = loss A z := by
  have he : (A.filter fun y => y - -z ∈ A).image (fun y => y - -z) =
      A.filter (fun y => y - z ∈ A) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
      exact ⟨hy',by simpa using hy⟩
    · rintro ⟨hx,hx'⟩
      exact ⟨x - z, ⟨hx',by simpa using hx⟩,by simp⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at hc
  have h1 := loss_compl A z
  have := loss_compl A (-z)
  omega

theorem loss_add (x y : G) : loss A (x + y) ≤ loss A x + loss A y := by
  let U := A.filter fun z => z - (x + y) ∉ A
  let V := A.filter fun z => z - x ∉ A
  let W := A.filter fun z => z - y ∉ A
  have hsub : U ⊆ V ∪ W.image (fun w => w + x) := by
    intro z hz
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    by_cases h : z - x ∈ A
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z - x,
        Finset.mem_filter.mpr ⟨h, by rwa [sub_sub]⟩, sub_add_cancel _ _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz,h⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

theorem loss_sub (x y : G) : loss A (x - y) ≤ loss A x + loss A y := by
  simpa only [sub_eq_add_neg, loss_neg] using loss_add A x (-y)

def good : Finset G := A.filter fun z => 10 * loss A z ≤ A.card

def diff : Finset G := (good A ×ˢ good A).image (fun z => z.1 - z.2)

theorem loss_sum :
    ∑ z ∈ A, loss A z = ((A ×ˢ A).filter (fun z => z.1 - z.2 ∉ A)).card := by
  simp only [loss, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_comm

theorem good_large (hne : A.Nonempty)
    (h : 10000 * ((A ×ˢ A).filter (fun z => z.1 - z.2 ∉ A)).card ≤ A.card ^ 2) :
    1000 * (A \ good A).card ≤ A.card := by
  have hs : (A \ good A).card * A.card ≤ 10 * ∑ z ∈ A, loss A z := by
    have hm : A \ good A ⊆ A := Finset.sdiff_subset
    rw [Finset.mul_sum]
    calc
      _ = ∑ _ ∈ A \ good A, A.card := by simp
      _ ≤ ∑ z ∈ A \ good A, 10 * loss A z := by
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨hz1,hz2⟩ := Finset.mem_sdiff.mp hz
        exact le_of_not_ge fun h => hz2 (Finset.mem_filter.mpr ⟨hz1,h⟩)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ => Nat.zero_le _
  rw [← loss_sum] at h
  apply Nat.le_of_mul_le_mul_right _ (Finset.card_pos.mpr hne)
  rw [mul_assoc, ← sq]
  omega

theorem mem_diff (z : G) : z ∈ diff A ↔ ∃ x ∈ good A, ∃ y ∈ good A, x - y = z := by
  unfold diff
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩
    exact ⟨x,hx,y,hy,h⟩
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩

theorem loss_small {z : G} (hz : z ∈ diff A) : 5 * loss A z ≤ A.card := by
  obtain ⟨x,hx,y,hy,rfl⟩ := (mem_diff A _).mp hz
  have := (Finset.mem_filter.mp hx).2
  have h1 := (Finset.mem_filter.mp hy).2
  have h2 := loss_sub A x y
  omega

theorem mem_of_loss (hne : A.Nonempty) (h : 1000 * (A \ good A).card ≤ A.card)
    {z : G} (hz : 2 * loss A z ≤ A.card) : z ∈ diff A := by
  by_contra hn
  have hs : (A.filter fun y => y - z ∈ A) ⊆
      (A \ good A) ∪ (A \ good A).image (fun y => y + z) := by
    intro y hy
    obtain ⟨hyA, hyz⟩ := Finset.mem_filter.mp hy
    by_cases h : y ∈ good A
    · have h' : y - z ∉ good A := fun hh => hn ((mem_diff A z).mpr
        ⟨y,h,y-z,hh,by abel⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y-z,
        Finset.mem_sdiff.mpr ⟨hyz,h'⟩, sub_add_cancel _ _⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyA,h⟩)
  have hc := (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))
  have hp := Finset.card_pos.mpr hne
  have := loss_compl A z
  omega

theorem diff_large (hne : A.Nonempty)
    (h : 1000 * (A \ good A).card ≤ A.card) :
    A.card ≤ 2 * (diff A).card := by
  have hp := Finset.card_pos.mpr hne
  have hs : good A ⊆ A := Finset.filter_subset _ _
  have hc := Finset.card_sdiff_of_subset hs
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (good A).card by omega)
  have hsub : (good A).image (fun x => x - y) ⊆ diff A := by
    intro z hz
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
    exact (mem_diff A z).mpr ⟨x,hx,y,hy,he⟩
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)] at hh
  omega

end AddClosure

open AddClosure

/-- A finite almost difference-closed set admits an additive subgroup with
large overlaps at every translation, even in an infinite ambient group. -/
theorem secant_add [DecidableEq G] {A : Finset G} (hne : A.Nonempty)
    (h : 10000 * ((A ×ˢ A).filter (fun z => z.1 - z.2 ∉ A)).card ≤ A.card ^ 2) :
    ∃ B : Finset G, 0 ∈ B ∧ (∀ x ∈ B, ∀ y ∈ B, x - y ∈ B) ∧
      A.card ≤ 2 * B.card ∧ ∀ z ∈ B, A.card ≤ 2 * (A.filter fun y => y - z ∈ A).card := by
  have hg := good_large A hne h
  have h0 : AddClosure.loss A 0 = 0 := by
    apply Finset.card_eq_zero.mpr
    ext y
    simp
  refine ⟨AddClosure.diff A, mem_of_loss A hne hg (z := 0) (by rw [h0]; omega), ?_,
    diff_large A hne hg, ?_⟩
  · intro x hx y hy
    apply mem_of_loss A hne hg
    have hx' := loss_small A hx
    have hy' := loss_small A hy
    have := loss_sub A x y
    omega
  · intro z hz
    have := loss_small A hz
    have hc := loss_compl A z
    omega

end FunctionFieldLRC.Quadratic.LinearRange
