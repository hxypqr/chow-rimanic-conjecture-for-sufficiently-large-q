import FunctionFieldLRC.LinearQuadratic

/-!
# The remaining degree in a dense height ball

Remove the frequent homogeneous factors first. In the retained part of
the ball choose a polynomial of full degree, using rarity at infinity.
Each irreducible factor of this polynomial contributes to the degrees
of its gcds with at most half the retained members. Counting with
multiplicity gives a degree bound in terms of the original radius.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal
noncomputable section

variable {F : Type*} [Field F] {D k C r d : ℕ} {S T I : Finset F[X]} {f u v : F[X]}

open Classical in
private theorem center_step {p : F[X]} (hp : Irreducible p) (hu : u ≠ 0) (hv : v ≠ 0) :
    (center (p * u) v).natDegree ≤
      (center u v).natDegree + (if p ∣ v then p.natDegree else 0) := by
  split
  · have hd : center (p * u) v ∣ center u v * p := by
      apply (dvd_center_mul hu hv).mpr
      exact ⟨by rw [mul_comm]; exact center_left _ _,
        (center_right _ _).trans (dvd_mul_right _ _)⟩
    exact (natDegree_le_of_dvd hd (mul_ne_zero (center_ne hu _) hp.ne_zero)).trans
      natDegree_mul_le
  · next h =>
      have hn : ¬p ∣ center (p * u) v :=
        fun h' => h (h'.trans (center_right _ _))
      have hd := (hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left
        (center_left (p * u) v)
      exact natDegree_le_of_dvd (dvd_center.mpr ⟨hd, center_right _ _⟩) (center_ne hu v)

open Classical in
private theorem sum_center_bound (hI : ∀ v ∈ I, v ≠ 0)
    (hrare : ∀ p : F[X], Irreducible p → 2 * (I.filter fun v => p ∣ v).card ≤ I.card)
    (hu : u ≠ 0) :
    2 * (∑ v ∈ I, (center u v).natDegree) ≤ I.card * u.natDegree := by
  classical
  revert hu
  induction u using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro hu'
    have h0 := natDegree_le_of_dvd (show u ∣ (1 : F[X]) from hu.dvd) one_ne_zero
    rw [natDegree_one] at h0
    have hz : ∀ v ∈ I, (center u v).natDegree = 0 := fun v _ =>
      Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd (center_left u v) hu').trans h0)
    rw [Finset.sum_eq_zero hz, mul_zero]
    exact Nat.zero_le _
  | mul u p hu hp ih =>
    intro _
    have hsum := Finset.sum_le_sum (s := I) fun v hv => center_step hp hu (hI v hv)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at hsum
    rw [natDegree_mul hp.ne_zero hu]
    linarith only [hsum, ih hu, Nat.mul_le_mul_right p.natDegree (hrare p hp)]

private theorem ball_center_bound {P : F[X]} (hP : P ≠ 0) (hf : f ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hfu : pairHeight f (P * u) ≤ r) (hfv : pairHeight f (P * v) ≤ r) :
    u.natDegree ≤ (center u v).natDegree + 2 * r := by
  have h₁ := height_add_center hf (mul_ne_zero hP hu)
  have h₂ := height_add_center hf (mul_ne_zero hP hv)
  have hδ := center_delta hf (center_left f (P * u)) (center_left f (P * v))
  have hd : center (center f (P * u)) (center f (P * v)) ∣ center u v * P := by
    apply (dvd_center_mul hu hv).mpr
    rw [mul_comm u P, mul_comm v P]
    exact ⟨(center_left _ _).trans (center_right _ _),
      (center_right _ _).trans (center_right _ _)⟩
  have h₃ := (natDegree_le_of_dvd hd (mul_ne_zero (center_ne hu _) hP)).trans natDegree_mul_le
  rw [natDegree_mul hP hu] at h₁
  omega

private theorem retained_degree {P : F[X]} (hP : P ≠ 0) (hf : f ≠ 0)
    (hT : FamilyInDegree d T) (hI : I ⊆ T) (hpos : 0 < I.card)
    (hnear : ∀ u ∈ I, pairHeight f (P * u) ≤ r)
    (hrare : ∀ Q : F[X], Q ≠ 0 → ∀ s : ℕ, 0 < Q.natDegree + s →
      2 * (homogeneousFibre d T Q s).card ≤ I.card) :
    d ≤ 4 * r := by
  classical
  obtain ⟨u, hu, hd⟩ : ∃ u ∈ I, u.natDegree = d := by
    by_contra! h
    have hs : I ⊆ homogeneousFibre d T 1 1 := by
      intro v hv
      have := (hT v (hI hv)).2
      exact mem_homogeneousFibre.mpr ⟨hI hv, one_dvd _, by have := h v hv; omega⟩
    have := hrare 1 one_ne_zero 1 (by simp)
    have := Finset.card_le_card hs
    omega
  have hn : ∀ v ∈ I, v ≠ 0 := fun v hv => (hT v (hI hv)).1
  have hr : ∀ p : F[X], Irreducible p → 2 * (I.filter fun v => p ∣ v).card ≤ I.card := by
    intro p hp
    refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      (hrare p hp.ne_zero 0 (by simpa using hp.natDegree_pos))
    intro v hv
    obtain ⟨hv, hpv⟩ := Finset.mem_filter.mp hv
    exact mem_homogeneousFibre.mpr ⟨hI hv, hpv, (hT v (hI hv)).2⟩
  have hs := sum_center_bound hn hr (hn u hu)
  have hl := Finset.sum_le_sum (s := I) fun v hv =>
    ball_center_bound hP hf (hn u hu) (hn v hv) (hnear u hu) (hnear v hv)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at hl
  rw [← hd]
  apply Nat.le_of_mul_le_mul_left _ hpos
  linarith only [hs, hl]

variable [Fintype F]

/-- A positive proportion in a radius-r ball forces the retained family
after removal of the frequent factors to have degree at most 4r. -/
theorem project_degree (hk : 0 < k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hC : 0 < C) (hq : 1000 * C ≤ Fintype.card F) (hf : f ≠ 0)
    (hball : S.card ≤ C * (S.filter (fun g => pairHeight f g ≤ r)).card) :
    ∃ (m d : ℕ) (M : F[X]), D = m + d ∧ M ≠ 0 ∧ M.natDegree ≤ m ∧ d ≤ 4 * r ∧
      (S.card - (homogeneousFibre D S M (m - M.natDegree)).card) *
        (Fintype.card F - 1) ≤ 16 * S.card := by
  classical
  obtain ⟨P, s, T, hP, hD, he, ht, hr⟩ := remove_frequent hk hc hN (by omega)
  let B := S.filter (fun g => pairHeight f g ≤ r)
  let G := homogeneousFibre D S P s
  let I := T.filter (fun v => pairHeight f (P * v) ≤ r)
  change T.image (fun v => P * v) = G at he
  have hi : Function.Injective (fun v : F[X] => P * v) := fun _ _ => mul_left_cancel₀ hP
  have hG : G.card = T.card := he ▸ Finset.card_image_of_injective T hi
  have hI : I.image (fun v => P * v) = G ∩ B := by
    ext g
    constructor
    · intro hg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hv, hh⟩ := Finset.mem_filter.mp hv
      have hg : P * v ∈ G := he ▸ Finset.mem_image_of_mem _ hv
      exact Finset.mem_inter.mpr ⟨hg, Finset.mem_filter.mpr ⟨homogeneousFibre_subset hg, hh⟩⟩
    · intro hg
      obtain ⟨hg, hh⟩ := Finset.mem_inter.mp hg
      rw [← he] at hg
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hg
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
        ⟨hv, (Finset.mem_filter.mp hh).2⟩, rfl⟩
  have hsmall (n : ℕ) (hn : n * (Fintype.card F - 1) ≤ 16 * S.card) :
      4 * n ≤ B.card := by
    refine fourth_bound (R := 16 * C) (by omega) (by omega) (hn.trans ?_)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hball
  have hLoss : (S.card - G.card) * (Fintype.card F - 1) ≤ 16 * S.card := by
    rw [hG]
    simpa only [Nat.zero_add] using ht.loss
  have hB : B.card ≤ 2 * I.card := by
    have hu := Finset.card_le_card (show G ∪ B ⊆ S from
      Finset.union_subset homogeneousFibre_subset (Finset.filter_subset _ _))
    have heq := Finset.card_union_add_card_inter G B
    rw [← hI, Finset.card_image_of_injective I hi] at heq
    have := hsmall _ hLoss
    omega
  have hpos : 0 < I.card := by
    have hs := lt_of_lt_of_le (pow_pos Fintype.card_pos k) (Rank.power_le_family_card_of_cover hc)
    have hb : 0 < B.card := by
      have ho : 0 < C * B.card := hs.trans_le hball
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ho
      omega
    omega
  refine ⟨P.natDegree + s, D - (P.natDegree + s), P, by omega, hP, by omega, ?_, ?_⟩
  · apply retained_degree (I := I) hP hf ht.degree (Finset.filter_subset _ _) hpos
      (fun _ hv => (Finset.mem_filter.mp hv).2)
    intro Q hQ t hQt
    have := hsmall _ (hr Q hQ t hQt)
    omega
  · rw [Nat.add_sub_cancel_left]
    exact hLoss

end
end FunctionFieldLRC.Quadratic.LinearRange
