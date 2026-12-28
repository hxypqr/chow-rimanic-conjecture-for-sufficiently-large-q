import FunctionFieldLRC.Quadratic.Dedup
import FunctionFieldLRC.Quadratic.Outside

/-!
# Conditional moments after cleaning

The sample space for a fixed outside speed h consists of the q^D
coefficient vectors that hit h. All moments are unnormalised sums.
Pairwise independence from h is needed only for the original hits.
We use the tangent inequality 6Y ≤ Y² + 9·1_{Y>0} for the final
second-moment step, which keeps every estimate in the natural numbers.
-/

namespace FunctionFieldLRC.Quadratic.Conditional

open Polynomial Cleaning Transition Rank

noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {f g h : F[X]}
  {idx : F[X] → ℕ}

private theorem card_as_sum {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) : t.card = ∑ a ∈ s, if a ∈ t then 1 else 0 := by
  rw [← Finset.card_filter]
  congr 1
  ext a
  exact (Finset.mem_filter.trans ⟨And.right, fun ha ↦ ⟨ht ha, ha⟩⟩).symm

private theorem square_as_sum {α : Type*} [DecidableEq α] {s t : Finset α}
    (ht : t ⊆ s) :
    t.card ^ 2 = ∑ a ∈ s, ∑ b ∈ s, if a ∈ t ∧ b ∈ t then 1 else 0 := by
  rw [sq, card_as_sum ht, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ t <;> simp [ha]

variable [Fintype F]

/-- Independence of each original pair from the outside event. Taking
equal arguments also recovers the single-speed law. -/
def PairLaw (D k : ℕ) (I : Finset F[X]) (h : F[X]) : Prop :=
  ∀ f ∈ I, ∀ g ∈ I, tripleHits D k f g h * Fintype.card F ^ k = pairHits D k f g

theorem pairLaw_of_disjoint (hh : h ≠ 0) (hd : h.natDegree ≤ D)
    (hr : ∀ f ∈ I, ∀ g ∈ I,
      (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k h = ⊥) :
    PairLaw D k I h :=
  fun f hf g hg ↦ tripleHits_mul_of_disjoint hh hd (hr f hf g hg)

theorem PairLaw.single (hl : PairLaw D k I h) (hd : FamilyInDegree D I) (hf : f ∈ I) :
    pairHits D k f h * Fintype.card F ^ k = Fintype.card F ^ D := by
  have he := hl f hf f hf
  simp only [tripleHits, pairHits, and_self] at he
  exact he.trans (inKernel_card (k := k) (hd f hf).1 (hd f hf).2)

open Classical in
private theorem hit_count (D k : ℕ) (f h : F[X]) :
    (∑ x ∈ inKernelFinset D k h, if InKernel D k f x then 1 else 0) =
      pairHits D k f h := by
  classical
  rw [← Finset.card_filter, inKernelFinset, Finset.filter_filter, pairHits,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext
  simp only [Finset.mem_filter, and_comm]

open Classical in
private theorem joint_count (D k : ℕ) (f g h : F[X]) :
    (∑ x ∈ inKernelFinset D k h, if InKernel D k f x ∧ InKernel D k g x then 1 else 0) =
      tripleHits D k f g h := by
  classical
  rw [← Finset.card_filter, inKernelFinset, Finset.filter_filter, tripleHits,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext
  simp only [Finset.mem_filter, and_comm]

theorem raw_first (hl : PairLaw D k I h) (hd : FamilyInDegree D I) :
    (∑ x ∈ inKernelFinset D k h, coveringMultiplicity D k I x) * Fintype.card F ^ k =
      I.card * Fintype.card F ^ D := by
  classical
  simp only [coveringMultiplicity, Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_mul]
  calc
    _ = ∑ _ ∈ I, Fintype.card F ^ D := by
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [hit_count, hl.single hd hf]
    _ = _ := by simp

private theorem near_pair_count (hd : FamilyInDegree D I) (hf : f ∈ I)
    (hg : g ∈ I) (hnear : pairHeight f g ≤ k) :
    pairHits D k f g * Fintype.card F ^ k =
      Fintype.card F ^ D * Fintype.card F ^ (k - pairHeight f g) := by
  have hp := pairHits_mul_height (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2 k
  rw [min_eq_right hnear, pow_add, ← mul_assoc, pow_add] at hp
  apply mul_right_cancel₀ (show Fintype.card F ^ pairHeight f g ≠ 0 by positivity)
  rw [mul_assoc (Fintype.card F ^ D) _ (Fintype.card F ^ pairHeight f g),
    ← pow_add, Nat.sub_add_cancel hnear, hp]

private theorem far_count (hd : FamilyInDegree D I) (hf : f ∈ I)
    (hg : g ∈ I) (hfar : k ≤ pairHeight f g) :
    pairHits D k f g * Fintype.card F ^ k = Fintype.card F ^ D := by
  have hp := pairHits_mul_height (hd f hf).1 (hd f hf).2 (hd g hg).1 (hd g hg).2 k
  rw [min_eq_left hfar, pow_add, ← mul_assoc, pow_add] at hp
  exact mul_right_cancel₀ (pow_ne_zero _ Fintype.card_ne_zero) hp

open Classical in
/-- Sum the raw pair bounds over representatives before conditioning on
the outside speed. Its effect on each summand is exactly q^(-k). -/
theorem removed_at_speed (hl : PairLaw D k I h) (hd : FamilyInDegree D I)
    (hf : f ∈ I) (idx : F[X] → ℕ) :
    (∑ x ∈ inKernelFinset D k h,
        if f ∈ removed D k I idx (closePair k) x then 1 else 0) *
        Fintype.card F ^ k * Fintype.card F ^ k ≤
      removalWeightNum k f (dedup k I idx f) * Fintype.card F ^ D := by
  classical
  have hj := witnesses_dedup hd k idx
  have hu :
      (∑ x ∈ inKernelFinset D k h,
        if f ∈ removed D k I idx (closePair k) x then 1 else 0) ≤
      ∑ x ∈ inKernelFinset D k h, ∑ g ∈ dedup k I idx f,
        if InKernel D k f x ∧ InKernel D k g x then 1 else 0 := by
    apply Finset.sum_le_sum
    intro x _
    split
    · rename_i hr
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hr
      have hfx := (mem_hits.mp hm).2
      obtain ⟨g, hg, hgx⟩ := hj.catches f hf x hfx hn
      rw [← Finset.card_filter]
      exact Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, hfx, hgx⟩⟩
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)).trans ?_
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul, removalWeightNum, Finset.sum_mul]
  refine Finset.sum_le_sum fun g hg ↦ ?_
  obtain ⟨hgs, _, hnear⟩ := hj.earlier f hf g hg
  rw [joint_count, hl f hf g hgs, near_pair_count hd hf hgs hnear, mul_comm]

/-- First moment lost to cleaning, using the subfamily's own lists. -/
theorem removed_first (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hl : PairLaw D k I h) (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    (∑ x ∈ inKernelFinset D k h, (removed D k I idx (closePair k) x).card) *
        Fintype.card F ^ k ≤ 12 * k * totalExcess D k S := by
  classical
  have hd : FamilyInDegree D I := fun _ hf ↦ hS.1 _ (hI hf)
  have hs (x : CoeffSpace F (D + k)) : removed D k I idx (closePair k) x ⊆ I :=
    fun _ hg ↦ (mem_hits.mp (mem_removed.mp hg).1).1
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ k by positivity)
  simp_rw [fun x ↦ card_as_sum (hs x)]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  calc
    _ ≤ ∑ f ∈ I, 12 * k * Fintype.card F ^ k *
          (deletionEvent D k I idx (closePair k) f).card :=
      Finset.sum_le_sum fun f hf ↦ (removed_at_speed hl hd hf idx).trans (hp f hf)
    _ ≤ 12 * k * Fintype.card F ^ k * totalExcess D k S := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (sum_deletionEvent_le D k idx (closePair k) hI)
    _ = _ := by ac_rfl

/-- The analogue of E(Y | h) ≥ β - 12 k Δ. -/
theorem cleaned_first (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hl : PairLaw D k I h) (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    I.card * Fintype.card F ^ D ≤
      (∑ x ∈ inKernelFinset D k h, cleanCount D k I idx (closePair k) x) *
        Fintype.card F ^ k + 12 * k * totalExcess D k S := by
  have hd : FamilyInDegree D I := fun _ hf ↦ hS.1 _ (hI hf)
  have hm (x : CoeffSpace F (D + k)) : coveringMultiplicity D k I x =
      cleanCount D k I idx (closePair k) x + (removed D k I idx (closePair k) x).card := by
    rw [removed_card, Nat.add_sub_of_le cleanCount_le]
  rw [← raw_first hl hd]
  simp_rw [hm, Finset.sum_add_distrib, add_mul]
  exact Nat.add_le_add_left (removed_first hS hI hl hp) _

open Classical in
private theorem pair_second (hl : PairLaw D k I h) (hd : FamilyInDegree D I)
    (hi : Set.InjOn idx (I : Set F[X])) (hf : f ∈ I) (hg : g ∈ I) :
    (∑ x ∈ inKernelFinset D k h,
      if f ∈ survivors D k I idx (closePair k) x ∧
        g ∈ survivors D k I idx (closePair k) x then 1 else 0) *
        Fintype.card F ^ k * Fintype.card F ^ k ≤
      (if f = g then Fintype.card F ^ D * Fintype.card F ^ k else 0) +
        Fintype.card F ^ D := by
  classical
  let T := ofRelated D k I idx 0
  by_cases he : f = g
  · subst g
    rw [if_pos rfl]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.mul_le_mul_right _ ?_
    rw [← hl.single hd hf, ← hit_count]
    refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun x _ ↦ ?_)
    split
    · rename_i hx
      rw [if_pos (T.live_hit hx.1)]
    · exact Nat.zero_le _
  rw [if_neg he, zero_add]
  by_cases hfg : k < pairHeight f g
  · have hb := far_count hd hf hg hfg.le
    rw [← hl f hf g hg, ← joint_count] at hb
    refine le_trans ?_ hb.le
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun x _ ↦ ?_))
    split
    · rename_i hx
      rw [if_pos (And.intro (T.live_hit hx.1) (T.live_hit hx.2))]
    · exact Nat.zero_le _
  have hzero (x : CoeffSpace F (D + k)) :
      ¬ (f ∈ survivors D k I idx (closePair k) x ∧ g ∈ survivors D k I idx (closePair k) x) :=
    fun hh ↦ hfg (T.live_far hd hi hh.1 hh.2 he)
  simp only [hzero, if_false, Finset.sum_const_zero, zero_mul, Nat.zero_le]

/-- Precise second moment bound before any numerical estimates. -/
theorem cleaned_second (hl : PairLaw D k I h) (hd : FamilyInDegree D I)
    (hi : Set.InjOn idx (I : Set F[X])) :
    (∑ x ∈ inKernelFinset D k h, cleanCount D k I idx (closePair k) x ^ 2) *
        Fintype.card F ^ k * Fintype.card F ^ k ≤
      I.card * (Fintype.card F ^ D * Fintype.card F ^ k) +
        I.card * (I.card * Fintype.card F ^ D) := by
  classical
  have hs (x : CoeffSpace F (D + k)) : survivors D k I idx (closePair k) x ⊆ I :=
    fun _ hg ↦ (mem_hits.mp (survivors_subset hg)).1
  unfold cleanCount
  simp_rw [fun x ↦ square_as_sum (hs x)]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  calc
    _ ≤ ∑ f ∈ I, (Fintype.card F ^ D * Fintype.card F ^ k + I.card * Fintype.card F ^ D) := by
      refine Finset.sum_le_sum fun f hf ↦ ?_
      rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
      refine (Finset.sum_le_sum fun g hg ↦ pair_second hl hd hi hf hg).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hf]
      simp
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_add]

/-- The second-moment step. This is the tangent form of Cauchy--Schwarz
at 3. It suffices for a fixed positive fraction and needs no division. -/
private theorem moment_support {α : Type*} (s : Finset α) (Y : α → ℕ)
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

private theorem excess_small (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 48000 * k + 1 ≤ Fintype.card F) (hsize : S.card ≤ 1000 * I.card) :
    4 * (12 * k * totalExcess D k S) ≤ I.card * Fintype.card F ^ D := by
  have hq' : 48000 * k ≤ Fintype.card F - 1 := by omega
  have hna := (power_le_family_card_of_cover hS).trans hsize
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
  calc
    _ = totalExcess D k S * (48000 * k) := by ring
    _ ≤ totalExcess D k S * (Fintype.card F - 1) := Nat.mul_le_mul_left _ hq'
    _ ≤ Fintype.card F ^ (D + k) := totalExcess_mul_le hS hN
    _ = Fintype.card F ^ k * Fintype.card F ^ D := by rw [pow_add, mul_comm]
    _ ≤ (1000 * I.card) * Fintype.card F ^ D := Nat.mul_le_mul_right _ hna
    _ = _ := mul_assoc _ _ _

/-- A hit of the outside speed has conditional probability at least 1/6000
of coinciding with an original hit in I. -/
theorem support_lower (hS : IsCoveringFamily D k S) (hI : I ⊆ S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 48000 * k + 1 ≤ Fintype.card F) (hsize : S.card ≤ 1000 * I.card)
    (hl : PairLaw D k I h) (hi : Set.InjOn idx (I : Set F[X]))
    (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    Fintype.card F ^ D ≤ 6000 * (∑ x ∈ inKernelFinset D k h,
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
    have he := excess_small hS hN hq hsize
    have ht := cleaned_first hS hI hl hp
    unfold M T Y Q
    omega
  have h₂ : (∑ x ∈ T, Y x ^ 2) * Q ≤ 3 * (I.card * M) := by
    apply Nat.le_of_mul_le_mul_right _ hq0
    refine (cleaned_second hl hd hi).trans ?_
    change I.card * (M * Q) + I.card * (I.card * M) ≤ 3 * (I.card * M) * Q
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left I.card (Nat.mul_le_mul_right M hβ)) _).trans ?_
    exact le_of_eq (by ring)
  have hc := moment_support T Y h₁ h₂
  unfold Y at hc
  simp only [cleanCount_pos_iff] at hc
  apply Nat.le_of_mul_le_mul_right _ hq0
  calc
    M * Q ≤ M * (1000 * I.card) :=
      Nat.mul_le_mul_left _ ((power_le_family_card_of_cover hS).trans hsize)
    _ = 1000 * (I.card * M) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 1000 hc).trans (by unfold T; exact le_of_eq (by ring))

/-- A common hit with I leaves at most R₀ − 1 hits for J, as the two
families are disjoint. This controls the full multiplicity from J. -/
theorem overlap_total (hI : I ⊆ S) (hJ : J ⊆ S) (hd : Disjoint I J) (D k : ℕ) :
    (∑ h ∈ J, ∑ x ∈ inKernelFinset D k h, if 0 < coveringMultiplicity D k I x then 1 else 0)
      ≤ totalExcess D k S := by
  classical
  simp only [inKernelFinset, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : 0 < coveringMultiplicity D k I x
  · simp only [if_pos h, ← Finset.card_filter]
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (hits D k I x).card from h)
    have hlt : (hits D k J x).card < (hits D k S x).card := by
      apply Finset.card_lt_card
      refine ⟨hits_mono hJ, fun hsub ↦ ?_⟩
      exact Finset.disjoint_left.mp hd (mem_hits.mp hf).1
        (mem_hits.mp (hsub (hits_mono hI hf))).1
    change (hits D k J x).card ≤ (hits D k S x).card - 1
    omega
  · simp [h]

/-- Outside-family bound in §3. The assumption on q can be weakened to
48000 k + 1 at this stage of the argument. -/
theorem outside_card (hS : IsCoveringFamily D k S) (hI : I ⊆ S) (hJ : J ⊆ S)
    (hd : Disjoint I J) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 48000 * k + 1 ≤ Fintype.card F) (hsize : S.card ≤ 1000 * I.card)
    (hl : ∀ h ∈ J, PairLaw D k I h) (hi : Set.InjOn idx (I : Set F[X]))
    (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    J.card * (Fintype.card F - 1) ≤ 6000 * S.card := by
  have hb : J.card * Fintype.card F ^ D ≤ 6000 * totalExcess D k S := by
    have h := Finset.sum_le_sum (s := J)
      (fun _ hh ↦ support_lower hS hI hN hq hsize (hl _ hh) hi hp)
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h
    exact h.trans (Nat.mul_le_mul_left _ (overlap_total hI hJ hd D k))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Fintype.card F ^ D by positivity)
  calc
    _ = J.card * Fintype.card F ^ D * (Fintype.card F - 1) := by ac_rfl
    _ ≤ 6000 * totalExcess D k S * (Fintype.card F - 1) := Nat.mul_le_mul_right _ hb
    _ ≤ 6000 * Fintype.card F ^ (D + k) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (totalExcess_mul_le hS hN)
    _ = 6000 * Fintype.card F ^ k * Fintype.card F ^ D := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (power_le_family_card_of_cover hS))

theorem outside_card_of_disjoint (hS : IsCoveringFamily D k S) (hI : I ⊆ S) (hJ : J ⊆ S)
    (hd : Disjoint I J) (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F) (hsize : S.card ≤ 1000 * I.card)
    (hr : ∀ h ∈ J, ∀ f ∈ I, ∀ g ∈ I,
      (shiftBlock D k f ⊔ shiftBlock D k g) ⊓ shiftBlock D k h = ⊥)
    (hi : Set.InjOn idx (I : Set F[X]))
    (hp : PointwiseWeight D k I idx (dedup k I idx)) :
    J.card * (Fintype.card F - 1) ≤ 6000 * S.card :=
  outside_card hS hI hJ hd hN (by nlinarith) hsize
    (fun h hh ↦ pairLaw_of_disjoint (hS.1 h (hJ hh)).1 (hS.1 h (hJ hh)).2 (hr h hh)) hi hp

variable {v : List F[X]}

omit [Fintype F] in
theorem excluded_mono {L M : ℕ} (hl : L ≤ M) :
    excluded L S v ⊆ excluded M S v := by
  intro f hf
  obtain ⟨hfS, hv, B, A, hb, hb', ha, he⟩ := excluded_spec.mp hf
  exact excluded_spec.mpr ⟨hfS, hv, B, A, hb, hb'.trans hl, fun i ↦ (ha i).trans hl, he⟩

open Classical in
/-- Applying the geometric independence lemma discharges the pair-law
hypothesis for the two actual rational-direction families. -/
theorem outside_excluded_card (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hsize : S.card ≤ 1000 * (excluded (12 * k) S v).card)
    (hi : Set.InjOn idx (excluded (12 * k) S v : Set F[X]))
    (hp : PointwiseWeight D k (excluded (12 * k) S v) idx
      (dedup k (excluded (12 * k) S v) idx)) :
    (S \ excluded (37 * k) S v).card * (Fintype.card F - 1) ≤ 6000 * S.card := by
  classical
  have hI : excluded (12 * k) S v ⊆ S := fun _ he ↦ (excluded_spec.mp he).1
  have hsub : excluded (12 * k) S v ⊆ excluded (37 * k) S v := excluded_mono (by omega)
  refine outside_card_of_disjoint hS hI Finset.sdiff_subset ?_ hN hq hsize ?_ hi hp
  · exact Finset.disjoint_left.mpr fun _ hf hh ↦ (Finset.mem_sdiff.mp hh).2 (hsub hf)
  · intro h hh f hf g hg
    obtain ⟨hhS, houts⟩ := Finset.mem_sdiff.mp hh
    exact outside_excluded_disjoint hS.1 hf hg hhS houts

theorem enlarged_large (hS : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 100000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hsize : S.card ≤ 1000 * (excluded (12 * k) S v).card)
    (hi : Set.InjOn idx (excluded (12 * k) S v : Set F[X]))
    (hp : PointwiseWeight D k (excluded (12 * k) S v) idx
      (dedup k (excluded (12 * k) S v) idx)) :
    999 * S.card ≤ 1000 * (excluded (37 * k) S v).card := by
  classical
  have hb := outside_excluded_card hS hN hq hsize hi hp
  have hq' : 6000000 ≤ Fintype.card F - 1 := by
    have : 100000000 ≤ Fintype.card F := (Nat.le_mul_of_pos_right _ (by positivity)).trans hq
    omega
  have hsub : excluded (37 * k) S v ⊆ S := fun _ he ↦ (excluded_spec.mp he).1
  have h₁ := (Nat.mul_le_mul_left _ hq').trans hb
  have h₂ := Finset.card_sdiff_add_card_eq_card hsub
  omega

end

end FunctionFieldLRC.Quadratic.Conditional

