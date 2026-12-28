import FunctionFieldLRC.LinearProjection

/-!
# Recompression from a fixed fraction and an arbitrary tuple

The first enlargement pays a cost proportional to the reciprocal of
the captured fraction. A second enlargement restores the fixed loss
budget used in the regularization argument. Keeping the actual tuple
length in the packed degree gives a bound linear in both that length
and the order.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Conditional
noncomputable section

variable {F : Type*} [Field F] {D k C L M : ℕ} {S I J : Finset F[X]}
    {idx : F[X] → ℕ} {h : F[X]} {v : List F[X]}

private theorem descent_moment {α : Type*} (s : Finset α) (Y : α → ℕ)
    {B Q : ℕ} (h₁ : 3 * B ≤ 4 * ((∑ x ∈ s, Y x) * Q))
    (h₂ : (∑ x ∈ s, Y x ^ 2) * Q ≤ 3 * B) :
    B ≤ 6 * ((∑ x ∈ s, if 0 < Y x then 1 else 0) * Q) := by
  have ht : ∑ x ∈ s, 6 * Y x ≤ ∑ x ∈ s, (Y x ^ 2 + 9 * (if 0 < Y x then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    by_cases hy : 0 < Y x
    · rw [if_pos hy]
      have h : (6 : ℤ) * Y x ≤ (Y x : ℤ)^2 + 9 * 1 := by
        nlinarith [sq_nonneg ((Y x : ℤ) - 3)]
      exact_mod_cast h
    · simp [show Y x = 0 by omega]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  linarith only [h₁, h₂, Nat.mul_le_mul_right Q ht]

variable [Fintype F]

private theorem descent_excess (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hC : 1 ≤ C) (hq : 48 * C * k + 1 ≤ Fintype.card F) (hsize : S.card ≤ C * I.card) :
    4 * (12 * k * totalExcess D k S) ≤ I.card * Fintype.card F ^ D := by
  have hq' : 48 * C * k ≤ Fintype.card F - 1 := by omega
  apply Nat.le_of_mul_le_mul_left _ hC
  calc
    _ = totalExcess D k S * (48 * C * k) := by ring
    _ ≤ totalExcess D k S * (Fintype.card F - 1) := Nat.mul_le_mul_left _ hq'
    _ ≤ Fintype.card F ^ (D + k) := totalExcess_mul_le hS hN
    _ = Fintype.card F ^ k * Fintype.card F ^ D := by rw [pow_add, mul_comm]
    _ ≤ (C * I.card) * Fintype.card F ^ D :=
      Nat.mul_le_mul_right _ ((power_le_family_card_of_cover hS).trans hsize)
    _ = _ := mul_assoc _ _ _

private theorem descent_support (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hC : 1 ≤ C) (hq : 48 * C * k + 1 ≤ Fintype.card F) (hsize : S.card ≤ C * I.card)
    (hl : PairLaw D k I h) (hi : Set.InjOn idx (I : Set F[X]))
    (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    Fintype.card F ^ D ≤ 6 * C * (∑ x ∈ inKernelFinset D k h,
      if 0 < coveringMultiplicity D k I x then 1 else 0) := by
  let Q := Fintype.card F ^ k
  let M := Fintype.card F ^ D
  let T := inKernelFinset D k h
  let Y := cleanCount D k I idx (closePair k)
  have hq0 : 0 < Q := pow_pos Fintype.card_pos _
  have hd : FamilyInDegree D I := fun _ hf ↦ hS.1 _ (hI hf)
  have hβ : I.card ≤ 2 * Q :=
    (Finset.card_le_card hI).trans (hN.trans (threshold_le_twice Fintype.one_lt_card k))
  have h₁ : 3 * (I.card * M) ≤ 4 * ((∑ x ∈ T, Y x) * Q) := by
    have he := descent_excess hS hN hC hq hsize
    have ht := cleaned_first hS hI hl hp
    unfold M T Y Q
    omega
  have h₂ : (∑ x ∈ T, Y x ^ 2) * Q ≤ 3 * (I.card * M) := by
    apply Nat.le_of_mul_le_mul_right _ hq0
    refine (cleaned_second hl hd hi).trans ?_
    change I.card * (M * Q) + I.card * (I.card * M) ≤ 3 * (I.card * M) * Q
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left I.card (Nat.mul_le_mul_right M hβ)) _).trans ?_
    exact le_of_eq (by ring)
  have hc := descent_moment T Y h₁ h₂
  unfold Y at hc
  simp only [cleanCount_pos_iff] at hc
  apply Nat.le_of_mul_le_mul_right _ hq0
  calc
    M * Q ≤ M * (C * I.card) :=
      Nat.mul_le_mul_left _ ((power_le_family_card_of_cover hS).trans hsize)
    _ = C * (I.card * M) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left C hc).trans (by unfold T; exact le_of_eq (by ring))

private theorem descent_outside (hS : IsCoveringFamily D k S) (hI : I ⊆ S) (hJ : J ⊆ S)
    (hd : Disjoint I J) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hC : 1 ≤ C) (hq : 48 * C * k + 1 ≤ Fintype.card F) (hsize : S.card ≤ C * I.card)
    (hl : ∀ h ∈ J, PairLaw D k I h) (hi : Set.InjOn idx (I : Set F[X]))
    (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    J.card * (Fintype.card F - 1) ≤ 6 * C * S.card := by
  have hb : J.card * Fintype.card F ^ D ≤ 6 * C * totalExcess D k S := by
    have h := Finset.sum_le_sum (s := J)
      (fun _ hh ↦ descent_support hS hI hN hC hq hsize (hl _ hh) hi hp)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ (overlap_total hI hJ hd D k))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ D by positivity)
  calc
    _ = J.card * Fintype.card F ^ D * (Fintype.card F - 1) := by ac_rfl
    _ ≤ 6 * C * totalExcess D k S * (Fintype.card F - 1) := Nat.mul_le_mul_right _ hb
    _ ≤ 6 * C * Fintype.card F ^ (D + k) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (totalExcess_mul_le hS hN)
    _ = 6 * C * Fintype.card F ^ k * Fintype.card F ^ D := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (power_le_family_card_of_cover hS))

open Classical in
private theorem descent_enlarge (hk : 1 ≤ k) (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hC : 1 ≤ C) (hq : 48 * C * k + 1 ≤ Fintype.card F)
    (hsize : S.card ≤ C * (excluded L S v).card) (hbound : 2 * L + k ≤ M) :
    (S \ excluded M S v).card * (Fintype.card F - 1) ≤ 6 * C * S.card := by
  classical
  have hI : excluded L S v ⊆ S := fun _ he => (excluded_spec.mp he).1
  have hsub : excluded L S v ⊆ excluded M S v := Conditional.excluded_mono (by omega)
  obtain ⟨idx, hi⟩ := Cleaning.exists_numbering (excluded L S v)
  have hd : FamilyInDegree D (excluded L S v) := fun f hf => hS.1 f (hI hf)
  refine descent_outside hS hI Finset.sdiff_subset ?_ hN hC hq hsize ?_ hi
    (Transition.pointwise_dedup hk hd idx)
  · exact Finset.disjoint_left.mpr fun _ hf hh => (Finset.mem_sdiff.mp hh).2 (hsub hf)
  · intro h hh
    obtain ⟨hhS, hout⟩ := Finset.mem_sdiff.mp hh
    exact Conditional.pairLaw_of_disjoint (hS.1 h hhS).1 (hS.1 h hhS).2
      (fun _ hf _ hg => wide_outside_disjoint hS.1 hf hg hhS hout hbound)

open Classical in
private theorem descent_width (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hC : 1 ≤ C) (hq : 100000000 * C * k ≤ Fintype.card F)
    (hm : S.card ≤ C * (excluded (2048 * k) S v).card) :
    ∃ a, 0 < a ∧ a ≤ 8195 * k ∧ 20 * (1000 * a) ≤ Fintype.card F ∧
      (S \ excluded a S v).card * (Fintype.card F - 1) ≤ 6000 * S.card := by
  classical
  rw [mul_assoc] at hq
  have hck : k ≤ C * k := Nat.le_mul_of_pos_left _ hC
  by_cases h : C ≤ 1000
  · have hl := hm.trans (Nat.mul_le_mul_right _ h)
    exact ⟨4097 * k, by omega, by omega, by omega,
      wide_enlarge_of_bound (by omega) hc hN (by omega) hl (by omega)⟩
  have hbig := Nat.mul_le_mul_right k (show 1000 ≤ C by omega)
  have he := descent_enlarge (M := 4097 * k) (by omega) hc hN hC (by
    rw [mul_assoc]; omega) hm (by omega)
  have hsmall : 12 * C ≤ Fintype.card F - 1 := by
    have := Nat.le_mul_of_pos_right C (by omega : 0 < k)
    omega
  have hh := (Nat.mul_le_mul_left _ hsmall).trans he
  have ht : 2 * (S \ excluded (4097 * k) S v).card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 6 * C by omega)
    exact le_trans (le_of_eq (by ring)) hh
  have hu : excluded (4097 * k) S v ⊆ S := fun _ he => (excluded_spec.mp he).1
  rw [Finset.card_sdiff_of_subset hu] at ht
  have hl : S.card ≤ 1000 * (excluded (4097 * k) S v).card := by omega
  exact ⟨8195 * k, by omega, le_rfl, by omega,
    wide_enlarge_of_bound (by omega) hc hN (by omega) hl (by omega)⟩

section Window

variable {ι : Type*} [Fintype ι] {b : ι → F[X]} {w : ι → ℕ}
    {a R m : ℕ} {V : Finset F[X]} {E : F[X] → F[X]}
    {e : F[X] → ℕ} {A : F[X] → ι → F[X]}

private theorem descent_window (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) (hV : V ⊆ S) (hv : 95 * S.card ≤ 100 * V.card)
    (ha : 0 < a) (hR : 1000 * a ≤ R) (hL : 104 * a + 2048 * k ≤ L)
    (hi : Function.Injective (blocks b w (L + 1)))
    (hw : (∑ i, (w i + (L + 1))) ≤ m * (L + 1))
    (hr : ∀ g ∈ V, e g ≤ a ∧ Reduced b w 0 g (e g) (E g) (A g))
    (hgap : ∀ P : F[X], Irreducible P → ∀ j : ℕ,
      let t := (denomIndices V E (P ^ (j + 1))).card
      R * t < V.card ∨ V.card ≤ 100 * t) :
    ∃ d ≤ m * (L + 1) + 101 * a, Model k (2048 * k + 1) d 32 S := by
  classical
  have hn := (pow_pos Fintype.card_pos k).trans_le (power_le_family_card_of_cover hc)
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hd : FamilyInDegree D V := fun g hg => hc.1 g (hV hg)
  obtain ⟨M, s, C, c, H, hm, hms, hs, _, hred, hp, ht⟩ :=
    label_primitive_image (label_rational_blocks hr) hne ha hR hgap hd
  let S' := S.image (fun g => M * g)
  let V' := V.image (fun g => M * g)
  have hc' : IsCoveringFamily (D + s) k S' := scale_cover hc hm hms
  have hcs : S'.card = S.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hcv : V'.card = V.card := Finset.card_image_of_injective _ (mul_right_injective₀ hm)
  have hsub : V' ⊆ S' := Finset.image_subset_image hV
  have hinner := primitive_window (by omega) hc' (by rwa [hcs]) (by omega) (by omega)
    hsub (by omega) (by omega : s + 3 * a + 2 * k ≤ L) hi hred hp ha ht
  obtain ⟨I, his, hic, him⟩ :=
    pullback_space (S := S) (s := s) (f := b) (w := w) hm
      (S'.filter fun g => g ∈ space b w (s + 1)) (Finset.filter_subset _ _)
      (fun _ hg => (Finset.mem_filter.mp hg).2)
  rw [hcs, ← hic] at hinner
  have hshort : s + (2048 * k + 1) ≤ L + 1 := by omega
  have hdim : (∑ i, (w i + (s + (2048 * k + 1)))) ≤ m * (L + 1) :=
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.add_le_add_left hshort (w i))).trans hw
  exact ⟨_, Nat.add_le_add hdim hs, packed_model hc (by omega) (by omega)
    (ShiftDecomposition.injective_mono hshort hi) hm hms his hinner him⟩

end Window

/-- A short generator list capturing any fixed fraction gives a regular
model of degree at most a fixed multiple of the tuple length plus one,
times the order. The reciprocal fraction affects only the field bound. -/
theorem descent_compress (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k)
    (hC : 1 ≤ C) (hq : 100000000 * C * k ≤ Fintype.card F)
    (v : List F[X]) (hvs : ∀ f ∈ v, f ∈ S)
    (hm : S.card ≤ C * (excluded (2048 * k) S v).card) :
    ∃ d ≤ 10000000 * (v.length + 1) * k, RegularModel k (2048 * k + 1) d S := by
  classical
  obtain ⟨a, ha, hau, haq, he⟩ := descent_width hk hc hN.le hC hq hm
  rw [mul_assoc] at hq
  have hck : k ≤ C * k := Nat.le_mul_of_pos_left _ hC
  have hs := strict_small_singletons (by omega) hc hN (by omega)
  let R := 1000 * a
  let L := 104 * a + 2048 * k
  let U := excluded a S v
  have hU : U ⊆ S := fun _ h => (excluded_spec.mp h).1
  rw [Finset.card_sdiff_of_subset hU] at he
  obtain ⟨idx, hidx⟩ := exists_numbering S
  obtain ⟨V, M, hVU, hsize, hM, hgood, hrare⟩ :=
    cheap_core (by omega) hc hN.le (by omega) idx hU he
  have hV := hVU.trans hU
  obtain ⟨ι, fi, b, w, B, _, _, hi, hw, _, hr⟩ := seedBlocks_of_tuple hc.1 hvs L a
  obtain ⟨e, E, A, hr'⟩ := reduced_labels hVU hr
  have hgap := fun P (hP : Irreducible P) =>
    label_gap (by omega) hc hN.le hs haq hidx hV hsize hM hgood
      (hi L le_rfl) (by unfold L; omega) hr' hP (hrare P hP)
  obtain ⟨d, hd, h⟩ := descent_window hk hc hN.le (by omega) hV hsize
    ha (le_refl R) (le_refl L) (hi L le_rfl) hw hr' hgap
  obtain ⟨d', hd', hr⟩ := h.regularize hk hc hN.le (by omega)
  refine ⟨d', hd'.trans (hd.trans ?_), hr⟩
  have hL : L + 1 ≤ 10000000 * k := by unfold L; omega
  have hs' : 101 * a ≤ 10000000 * k := by omega
  exact (Nat.add_le_add (Nat.mul_le_mul_left v.length hL) hs').trans_eq (by ring)

end
end FunctionFieldLRC.Quadratic.LinearRange
