import FunctionFieldLRC.Quadratic.DeletionBound
import FunctionFieldLRC.Quadratic.RemovalEvents

/-!
# Deletion lists with one representative per event label

The label records the gcd up to associates and the height. Retaining the
height is essential when different homogeneous gcds dehomogenize to the
same polynomial. The last bounds convert a pointwise deletion estimate
to the total budget required in the transition.
-/

namespace FunctionFieldLRC.Quadratic.Transition

open Polynomial Cleaning Removal

noncomputable section

private theorem exists_representatives {α β : Type*} (s : Finset α) (key : α → β) :
    ∃ t : Finset α, t ⊆ s ∧ (∀ x ∈ s, ∃ y ∈ t, key x = key y) ∧
      Set.InjOn key (t : Set α) := by
  classical
  let I := s.image key
  have h : ∀ a : I, ∃ x ∈ s, key x = a.val := fun a ↦ Finset.mem_image.mp a.property
  choose r hr he using h
  refine ⟨I.attach.image r, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact hr a
  · intro x hx
    let a : I := ⟨key x, Finset.mem_image_of_mem _ hx⟩
    exact ⟨r a, Finset.mem_image_of_mem _ (Finset.mem_attach _ a), (he a).symm⟩
  · intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
    rw [he, he] at hxy
    exact congrArg r (Subtype.ext hxy)

variable {F : Type*} [Field F] {D k : ℕ} {S : Finset F[X]} {idx : F[X] → ℕ}
  {f g u : F[X]} {J : F[X] → Finset F[X]}

/-- A label retains both the affine centre and the homogeneous degree. -/
def removalLabel (f g : F[X]) : Associates F[X] × ℕ :=
  (Associates.mk (center f g), pairHeight f g)

theorem removalLabel_eq :
    removalLabel f g = removalLabel f u ↔
      Associated (center f g) (center f u) ∧ pairHeight f g = pairHeight f u := by
  simp only [removalLabel, Prod.mk.injEq, Associates.mk_eq_mk_iff_associated]

/-- Select a representative of each label from the original earlier neighbours. -/
def dedup (k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f : F[X]) : Finset F[X] :=
  Classical.choose (exists_representatives (allEarlier k S idx f) (removalLabel f))

theorem dedup_subset : dedup k S idx f ⊆ allEarlier k S idx f :=
  (Classical.choose_spec (exists_representatives (allEarlier k S idx f) (removalLabel f))).1

theorem dedup_rep (hg : g ∈ allEarlier k S idx f) :
    ∃ u ∈ dedup k S idx f,
      Associated (center f g) (center f u) ∧ pairHeight f g = pairHeight f u := by
  obtain ⟨u, hu, he⟩ :=
    (Classical.choose_spec
      (exists_representatives (allEarlier k S idx f) (removalLabel f))).2.1 g hg
  exact ⟨u, hu, removalLabel_eq.mp he⟩

theorem dedup_injOn (k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ) (f : F[X]) :
    Set.InjOn (removalLabel f) (dedup k S idx f : Set F[X]) :=
  (Classical.choose_spec (exists_representatives (allEarlier k S idx f) (removalLabel f))).2.2

theorem dedup_unique (hg : g ∈ dedup k S idx f) (hu : u ∈ dedup k S idx f)
    (hassoc : Associated (center f g) (center f u)) (hht : pairHeight f g = pairHeight f u) :
    g = u :=
  dedup_injOn k S idx f hg hu (removalLabel_eq.mpr ⟨hassoc, hht⟩)

/-- The representative table detects all removals, including a witness
that is itself removed at the current time. -/
theorem witnesses_dedup (hd : FamilyInDegree D S) (k : ℕ) (idx : F[X] → ℕ) :
    Witnesses D k S idx (dedup k S idx) := by
  have hall := witnesses_allEarlier D k S idx
  constructor
  · intro f hf g hg
    exact hall.earlier f hf g (dedup_subset hg)
  · intro f hf x hfx hdel
    obtain ⟨g, hg, hgx⟩ := hall.catches f hf x hfx hdel
    obtain ⟨u, hu, hassoc, hht⟩ := dedup_rep hg
    obtain ⟨hgs, _, hnear⟩ := hall.earlier f hf g hg
    have hus := (hall.earlier f hf u (dedup_subset hu)).1
    have hiff := removed_congr (hd f hf).1 (hd f hf).2 (hd g hgs).1 (hd g hgs).2
      (hd u hus).1 (hd u hus).2 hnear hassoc hht x
    exact ⟨u, hu, (hiff.mp ⟨hfx, hgx⟩).2⟩

variable [Fintype F]

/-- Exact union of centre events in the representative table. -/
theorem deletionEvent_iff_dedup (hd : FamilyInDegree D S) (hf : f ∈ S)
    (x : CoeffSpace F (D + k)) :
    x ∈ deletionEvent D k S idx (closePair k) f ↔
      ∃ g ∈ dedup k S idx f, event (center f g) (k + pairHeight f g) x := by
  classical
  have hj := witnesses_dedup hd k idx
  have hiff (g : F[X]) (hg : g ∈ dedup k S idx f) :
      (InKernel D k f x ∧ InKernel D k g x) ↔ event (center f g) (k + pairHeight f g) x := by
    obtain ⟨hgs, _, hnear⟩ := hj.earlier f hf g hg
    exact removed_iff (hd f hf).1 (hd f hf).2 (hd g hgs).1 (hd g hgs).2 hnear x
  constructor
  · intro hx
    have hr : f ∈ removed D k S idx (closePair k) x := (Finset.mem_filter.mp hx).2
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hr
    have hfx := (mem_hits.mp hm).2
    obtain ⟨g, hg, hgx⟩ := hj.catches f hf x hfx hn
    exact ⟨g, hg, (hiff g hg).mp ⟨hfx, hgx⟩⟩
  · rintro ⟨g, hg, h⟩
    obtain ⟨hfx, hgx⟩ := (hiff g hg).mpr h
    obtain ⟨hgs, hlt, hnear⟩ := hj.earlier f hf g hg
    exact mem_deletionEvent.mpr ⟨mem_hits.mpr ⟨hf, hfx⟩, g, mem_hits.mpr ⟨hgs, hgx⟩, hlt, hnear⟩

/-- The per-speed form of the weighted removal estimate, with q^k and
the kernel size q^D kept integral. -/
def PointwiseWeight (D k : ℕ) (S : Finset F[X]) (idx : F[X] → ℕ)
    (J : F[X] → Finset F[X]) : Prop :=
  ∀ f ∈ S, removalWeightNum k f (J f) * Fintype.card F ^ D ≤
    12 * k * Fintype.card F ^ k * (deletionEvent D k S idx (closePair k) f).card

/-- Conversion from the pointwise estimate to (5). -/
theorem weight_total_mul_le (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hp : PointwiseWeight D k S idx J) :
    (∑ f ∈ S, removalWeightNum k f (J f)) * (Fintype.card F - 1) ≤
      12 * k * Fintype.card F ^ k * Fintype.card F ^ k := by
  let q := Fintype.card F
  let W := ∑ f ∈ S, removalWeightNum k f (J f)
  let E := ∑ f ∈ S, (deletionEvent D k S idx (closePair k) f).card
  have hw : W * q ^ D ≤ 12 * k * q ^ k * E := by
    unfold W E
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum hp
  have he : E * (q - 1) ≤ q ^ (D + k) :=
    sum_deletionEvent_mul_le idx (closePair k) hS hN (Finset.Subset.refl S)
  have hq : 0 < q := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq D)
  calc
    W * (q - 1) * q ^ D = W * q ^ D * (q - 1) := by ac_rfl
    _ ≤ 12 * k * q ^ k * E * (q - 1) := Nat.mul_le_mul_right _ hw
    _ = 12 * k * q ^ k * (E * (q - 1)) := mul_assoc _ _ _
    _ ≤ 12 * k * q ^ k * q ^ (D + k) := Nat.mul_le_mul_left _ he
    _ = 12 * k * q ^ k * q ^ k * q ^ D := by rw [pow_add]; ac_rfl

/-- The constant 2400 is the product of the per-speed constant 12
and the 200 required for the pair-deletion budget. -/
theorem weight_total_of_pointwise (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 2400 * k + 1 ≤ Fintype.card F) (hp : PointwiseWeight D k S idx J) :
    200 * (∑ f ∈ S, removalWeightNum k f (J f)) ≤ S.card * Fintype.card F ^ k := by
  let q := Fintype.card F
  let W := ∑ f ∈ S, removalWeightNum k f (J f)
  have hq₁ : 2400 * k ≤ q - 1 := by unfold q; omega
  have hq₂ : 0 < q - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hn : q ^ k ≤ S.card := Rank.power_le_family_card_of_cover hS
  apply Nat.le_of_mul_le_mul_right _ hq₂
  calc
    200 * W * (q - 1) = 200 * (W * (q - 1)) := mul_assoc _ _ _
    _ ≤ 200 * (12 * k * q ^ k * q ^ k) :=
      Nat.mul_le_mul_left _ (weight_total_mul_le hS hN hp)
    _ = (2400 * k * q ^ k) * q ^ k := by ring
    _ ≤ ((q - 1) * S.card) * q ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul hq₁ hn)
    _ = S.card * q ^ k * (q - 1) := by ac_rfl

theorem deletionCost_of_dedup (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 2400 * k + 1 ≤ Fintype.card F)
    (hp : PointwiseWeight D k S idx (dedup k S idx)) :
    deletionCost D k S idx ≤ (S.card : ℝ) ^ 2 / 100 :=
  deletionCost_one_percent hS.1 (witnesses_dedup hS.1 k idx)
    (weight_total_of_pointwise hS hN hq hp)

end

end FunctionFieldLRC.Quadratic.Transition

