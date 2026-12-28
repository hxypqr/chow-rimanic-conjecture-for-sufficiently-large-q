import FunctionFieldLRC.LinearQuadratic

/-!
# Removing exceptional subevents in a finite law

For a base event X let N count the exceptional events that occur.
On X the indicator of no exceptions lies between 1 - N and (1 - N)².
For two base events, apply the second bound to the disjoint union of
their index sets. This requires only the pairwise intersection formulas
for the exceptions, conditional on the two base events.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Association Association.Law

variable {Ω ι κ : Type*} [Fintype Ω] {μ : Law Ω} {p : ℝ}
    {X Y : Ω → Prop} {I : Finset ι} {J : Finset κ}
    {E : ι → Ω → Prop} {G : κ → Ω → Prop} {a : ι → ℝ} {b : κ → ℝ}

/-- X occurs and none of its listed subevents occur. -/
def cleanEvent (X : Ω → Prop) (I : Finset ι) (E : ι → Ω → Prop) (x : Ω) : Prop :=
  X x ∧ ∀ i ∈ I, ¬ E i x

/-- The base probability and the relative probabilities of its subevents. -/
structure BadFamily (μ : Law Ω) (p : ℝ) (X : Ω → Prop) (I : Finset ι)
    (E : ι → Ω → Prop) (a : ι → ℝ) : Prop where
  base : μ.prob X = p
  sub : ∀ i ∈ I, ∀ x, E i x → X x
  prob : ∀ i ∈ I, μ.prob (E i) = p * a i

private theorem law_flag_nonneg (P : Prop) : 0 ≤ Law.flag P := by
  unfold Law.flag
  split <;> norm_num

private theorem law_mono (μ : Law Ω) (h : ∀ x, X x → Y x) : μ.prob X ≤ μ.prob Y := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
  by_cases hx : X x
  · simp [Law.flag, hx, h x hx]
  · simpa [Law.flag, hx] using law_flag_nonneg (Y x)

theorem BadFamily.clean_le (h : BadFamily μ p X I E a) :
    μ.prob (cleanEvent X I E) ≤ p :=
  (law_mono μ (Y := X) fun _ hx => hx.1).trans_eq h.base

theorem BadFamily.clean_lower (h : BadFamily μ p X I E a) :
    p * (1 - ∑ i ∈ I, a i) ≤ μ.prob (cleanEvent X I E) := by
  have hb : μ.prob X - ∑ i ∈ I, μ.prob (E i) ≤ μ.prob (cleanEvent X I E) := by
    unfold Law.prob Law.expect
    rw [Finset.sum_comm (s := I), ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    by_cases hx : ∀ i ∈ I, ¬ E i x
    · have hm : cleanEvent X I E x = X x := propext ⟨And.left, fun h => ⟨h, hx⟩⟩
      simp [hm, Finset.sum_eq_zero fun i hi =>
        show Law.flag (E i x) = 0 from if_neg (hx i hi)]
    · push Not at hx
      obtain ⟨i, hi, he⟩ := hx
      have ht : 1 ≤ ∑ j ∈ I, Law.flag (E j x) :=
        le_trans (by simp [Law.flag, he] : (1 : ℝ) ≤ Law.flag (E i x))
          (Finset.single_le_sum (f := fun j => Law.flag (E j x)) (fun _ _ => law_flag_nonneg _) hi)
      refine le_trans (sub_nonpos.mpr ?_) (law_flag_nonneg _)
      exact le_trans (by unfold Law.flag; split <;> norm_num : Law.flag (X x) ≤ 1) ht
  rw [h.base, Finset.sum_congr rfl h.prob, ← Finset.mul_sum] at hb
  simpa only [mul_sub, mul_one] using hb

private theorem prob_square (h : BadFamily μ p X I E a) :
    μ.prob (cleanEvent X I E) ≤ μ.prob X - (∑ i ∈ I, μ.prob (E i)) -
      (∑ i ∈ I, μ.prob (E i)) +
      ∑ i ∈ I, ∑ j ∈ I, μ.prob (fun x => E i x ∧ E j x) := by
  unfold Law.prob Law.expect
  rw [Finset.sum_comm (s := I) (t := Finset.univ)]
  have swap (f : ι → ι → Ω → ℝ) :
      (∑ i ∈ I, ∑ j ∈ I, ∑ x, f i j x) = ∑ x, ∑ i ∈ I, ∑ j ∈ I, f i j x := by
    simp_rw [Finset.sum_comm (s := I) (t := Finset.univ)]
  rw [swap, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← Finset.mul_sum, ← mul_add, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  have hflag (i j : ι) : Law.flag (E i x ∧ E j x) = Law.flag (E i x) * Law.flag (E j x) := by
    by_cases hi : E i x <;> by_cases hj : E j x <;> simp [Law.flag, hi, hj]
  simp only [hflag, ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases hx : X x
  · by_cases he : ∀ i ∈ I, ¬ E i x
    · have hz : ∑ i ∈ I, Law.flag (E i x) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (he i hi)
      rw [hz]
      have hh : cleanEvent X I E x := ⟨hx, he⟩
      simp [hh, hx, Law.flag]
    · rw [show Law.flag (cleanEvent X I E x) = 0 from if_neg (fun z => he z.2),
        show Law.flag (X x) = 1 from if_pos hx]
      nlinarith only [sq_nonneg (1 - ∑ i ∈ I, Law.flag (E i x))]
  · have hz : ∑ i ∈ I, Law.flag (E i x) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (fun he => hx (h.sub i hi x he))
    rw [hz]
    simp [cleanEvent, hx, Law.flag]

/-- The no-exception probability under pairwise relative independence. -/
theorem BadFamily.clean_upper (h : BadFamily μ p X I E a)
    (hpair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      μ.prob (fun x => E i x ∧ E j x) = p * a i * a j) :
    μ.prob (cleanEvent X I E) ≤ p - p * (∑ i ∈ I, a i) + p * (∑ i ∈ I, a i) ^ 2 := by
  classical
  have hp : 0 ≤ p := h.base ▸ μ.expect_nonneg (fun x => law_flag_nonneg (X x))
  have hbound : (∑ i ∈ I, ∑ j ∈ I, μ.prob (fun x => E i x ∧ E j x)) ≤
      (∑ i ∈ I, ∑ j ∈ I, (p * a i * a j + if j = i then μ.prob (E i) else 0)) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst j
      simp only [and_self, if_true, le_add_iff_nonneg_left]
      rw [mul_assoc, ← sq]
      exact mul_nonneg hp (sq_nonneg _)
    · rw [hpair i hi j hj hij, if_neg (Ne.symm hij), add_zero]
  have hdiag : (∑ i ∈ I, ∑ j ∈ I, if j = i then μ.prob (E i) else 0) =
      ∑ i ∈ I, μ.prob (E i) := by
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
  simp only [Finset.sum_add_distrib] at hbound
  rw [hdiag] at hbound
  have ht := prob_square h
  have hs : (∑ i ∈ I, μ.prob (E i)) = p * (∑ i ∈ I, a i) := by
    rw [Finset.sum_congr rfl h.prob, Finset.mul_sum]
  rw [hs] at hbound
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hbound
  rw [h.base, hs] at ht
  linarith only [hbound, ht]

private theorem clean_product (hX : BadFamily μ p X I E a) (hY : BadFamily μ p Y J G b) :
    p ^ 2 * (1 - ((∑ i ∈ I, a i) + ∑ j ∈ J, b j)) ≤
      μ.prob (cleanEvent X I E) * μ.prob (cleanEvent Y J G) := by
  have hp : 0 ≤ p := hX.base ▸ μ.expect_nonneg (fun x => law_flag_nonneg (X x))
  have h1 := mul_le_mul_of_nonneg_left hX.clean_lower hp
  have h2 := mul_le_mul_of_nonneg_left hY.clean_lower hp
  have h3 := mul_nonneg (sub_nonneg.mpr hX.clean_le) (sub_nonneg.mpr hY.clean_le)
  linarith only [h1, h2, h3]

/-- A linear error bound requires only independence of the two base events. -/
theorem clean_cov_linear (hX : BadFamily μ p X I E a) (hY : BadFamily μ p Y J G b)
    (hXY : μ.prob (fun x => X x ∧ Y x) = p ^ 2) :
    μ.prob (fun x => cleanEvent X I E x ∧ cleanEvent Y J G x) -
      μ.prob (cleanEvent X I E) * μ.prob (cleanEvent Y J G) ≤
        p ^ 2 * ((∑ i ∈ I, a i) + ∑ j ∈ J, b j) := by
  have h : μ.prob (fun x => cleanEvent X I E x ∧ cleanEvent Y J G x) ≤ p ^ 2 :=
    (law_mono μ (Y := fun x => X x ∧ Y x) fun _ hx => ⟨hx.1.1, hx.2.1⟩).trans_eq hXY
  linarith only [h, clean_product hX hY]

/-- Pairwise intersection identities for subevents inside the joint base event
give a quadratic bound. No higher intersection identities are needed. -/
theorem clean_cov_quadratic (hX : BadFamily μ p X I E a) (hY : BadFamily μ p Y J G b)
    (hXY : μ.prob (fun x => X x ∧ Y x) = p ^ 2)
    (hEY : ∀ i ∈ I, μ.prob (fun x => E i x ∧ Y x) = p ^ 2 * a i)
    (hXG : ∀ j ∈ J, μ.prob (fun x => X x ∧ G j x) = p ^ 2 * b j)
    (hEG : ∀ i ∈ I, ∀ j ∈ J, μ.prob (fun x => E i x ∧ G j x) = p ^ 2 * a i * b j)
    (hEEY : ∀ i ∈ I, ∀ l ∈ I, i ≠ l →
      μ.prob (fun x => E i x ∧ E l x ∧ Y x) = p ^ 2 * a i * a l)
    (hXGG : ∀ j ∈ J, ∀ l ∈ J, j ≠ l →
      μ.prob (fun x => X x ∧ G j x ∧ G l x) = p ^ 2 * b j * b l) :
    μ.prob (fun x => cleanEvent X I E x ∧ cleanEvent Y J G x) -
      μ.prob (cleanEvent X I E) * μ.prob (cleanEvent Y J G) ≤
        p ^ 2 * ((∑ i ∈ I, a i) + ∑ j ∈ J, b j) ^ 2 := by
  let C := fun x => X x ∧ Y x
  let U : ι ⊕ κ → Ω → Prop :=
    Sum.elim (fun i x => E i x ∧ Y x) (fun j x => X x ∧ G j x)
  let w := Sum.elim a b
  have hU : BadFamily μ (p ^ 2) C (I.disjSum J) U w := by
    refine ⟨hXY, ?_, ?_⟩
    · rintro (i | j) h x he
      · exact ⟨hX.sub i (Finset.inl_mem_disjSum.mp h) x he.1, he.2⟩
      · exact ⟨he.1, hY.sub j (Finset.inr_mem_disjSum.mp h) x he.2⟩
    · rintro (i | j) h
      · exact hEY i (Finset.inl_mem_disjSum.mp h)
      · exact hXG j (Finset.inr_mem_disjSum.mp h)
  have hcross (i : ι) (hi : i ∈ I) (j : κ) (hj : j ∈ J) :
      μ.prob (fun x => U (.inl i) x ∧ U (.inr j) x) = p ^ 2 * a i * b j := by
    rw [← hEG i hi j hj]
    apply congrArg μ.prob
    funext x
    apply propext
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h =>
      ⟨⟨h.1, hY.sub j hj x h.2⟩, ⟨hX.sub i hi x h.1, h.2⟩⟩⟩
  have hp : ∀ u ∈ I.disjSum J, ∀ v ∈ I.disjSum J, u ≠ v →
      μ.prob (fun x => U u x ∧ U v x) = p ^ 2 * w u * w v := by
    rintro (i | j) hu (l | m) hv hn
    · have hi := Finset.inl_mem_disjSum.mp hu
      have hl := Finset.inl_mem_disjSum.mp hv
      change _ = p ^ 2 * a i * a l
      rw [← hEEY i hi l hl (fun h => hn (congrArg _ h))]
      apply congrArg μ.prob
      funext x
      exact propext ⟨fun z => ⟨z.1.1, z.2⟩, fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩⟩
    · exact hcross i (Finset.inl_mem_disjSum.mp hu) m (Finset.inr_mem_disjSum.mp hv)
    · rw [mul_right_comm]
      rw [show (fun x => U (.inr j) x ∧ U (.inl l) x) =
        (fun x => U (.inl l) x ∧ U (.inr j) x) from funext fun _ => propext and_comm]
      exact hcross l (Finset.inl_mem_disjSum.mp hv) j (Finset.inr_mem_disjSum.mp hu)
    · have hj := Finset.inr_mem_disjSum.mp hu
      have hm := Finset.inr_mem_disjSum.mp hv
      change _ = p ^ 2 * b j * b m
      rw [← hXGG j hj m hm (fun h => hn (congrArg _ h))]
      apply congrArg μ.prob
      funext x
      exact propext ⟨fun z => ⟨z.1.1, z.1.2, z.2.2⟩,
        fun z => ⟨⟨z.1, z.2.1⟩, ⟨z.1, z.2.2⟩⟩⟩
  have heq : cleanEvent C (I.disjSum J) U =
      (fun x => cleanEvent X I E x ∧ cleanEvent Y J G x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨hx, hy⟩, h⟩
      exact ⟨⟨hx, fun i hi he => h (.inl i) (Finset.inl_mem_disjSum.mpr hi) ⟨he, hy⟩⟩,
        ⟨hy, fun j hj hg => h (.inr j) (Finset.inr_mem_disjSum.mpr hj) ⟨hx, hg⟩⟩⟩
    · rintro ⟨⟨hx, he⟩, ⟨hy, hg⟩⟩
      refine ⟨⟨hx, hy⟩, ?_⟩
      rintro (i | j) h hu
      · exact he i (Finset.inl_mem_disjSum.mp h) hu.1
      · exact hg j (Finset.inr_mem_disjSum.mp h) hu.2
  have hsum : (∑ u ∈ I.disjSum J, w u) = (∑ i ∈ I, a i) + ∑ j ∈ J, b j :=
    Finset.sum_disjSum I J w
  have hc := hU.clean_upper hp
  rw [heq, hsum] at hc
  linarith only [hc, clean_product hX hY]

end FunctionFieldLRC.Quadratic.LinearRange
