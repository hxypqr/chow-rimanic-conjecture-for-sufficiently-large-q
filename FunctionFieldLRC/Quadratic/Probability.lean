import FunctionFieldLRC.Quadratic.Twin

/-!
# Conditional probabilities on a common restriction

A uniform ambient coefficient vector represents a uniform restriction,
since all fibers have equal cardinality. The second-moment identity
therefore uses a sum over ambient vectors with no choice of basis on W.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial BlockIntersection Module

variable {F : Type*} [Field F] {n : ℕ}

noncomputable def cond (W : Submodule F (CoeffSpace F n)) (A : CoeffSpace F n → Prop)
    (y : CoeffSpace F n) : ℝ :=
  (Nat.card {x // agrees W y x ∧ A x} : ℝ) / size W

theorem cond_nonneg (W : Submodule F (CoeffSpace F n))
    (A : CoeffSpace F n → Prop) (y : CoeffSpace F n) : 0 ≤ cond W A y := by
  unfold cond
  positivity

theorem size_pos [Finite F] (W : Submodule F (CoeffSpace F n)) : 0 < size W := by
  letI := Fintype.ofFinite F
  rw [size, kills_card]
  positivity

theorem cond_univ [Finite F] (W : Submodule F (CoeffSpace F n)) (y : CoeffSpace F n) :
    cond W (fun _ => True) y = 1 := by
  simp only [cond, and_true, agrees_card]
  exact div_self (by exact_mod_cast (size_pos W).ne')

theorem cond_mono [Finite F] (W : Submodule F (CoeffSpace F n))
    {A B : CoeffSpace F n → Prop} (h : ∀ x, A x → B x) (y : CoeffSpace F n) :
    cond W A y ≤ cond W B y := by
  unfold cond
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine Nat.card_le_card_of_injective (fun x => ⟨x.val, x.property.1, h _ x.property.2⟩) ?_
  intro x z he
  have h' := congrArg Subtype.val he
  exact Subtype.ext h'

theorem cond_le_one [Finite F] (W : Submodule F (CoeffSpace F n))
    (A : CoeffSpace F n → Prop) (y : CoeffSpace F n) : cond W A y ≤ 1 :=
  (cond_mono W (B := fun _ => True) (fun _ _ => trivial) y).trans_eq (cond_univ W y)

theorem sum_cond_disjoint [Finite F] {ι : Type*} (W : Submodule F (CoeffSpace F n))
    (s : Finset ι) (B : ι → CoeffSpace F n → Prop)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, B i x → ¬ B j x) (y : CoeffSpace F n) :
    (∑ i ∈ s, cond W (B i) y) = cond W (fun x => ∃ i ∈ s, B i x) y := by
  classical
  letI := Fintype.ofFinite F
  let T := fun i => Finset.univ.filter (fun x => agrees W y x ∧ B i x)
  have h : (s : Set ι).PairwiseDisjoint T := by
    intro i hi j hj hn
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    exact hd i hi j hj hn x (Finset.mem_filter.mp hxi).2.2 (Finset.mem_filter.mp hxj).2.2
  simp only [cond, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_div,
    ← Nat.cast_sum]
  rw [← Finset.card_biUnion h]
  congr 3
  ext x
  simp only [Finset.mem_biUnion, T, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, he, hb⟩ => ⟨he, i, hi, hb⟩,
    fun ⟨he, i, hi, hb⟩ => ⟨i, hi, he, hb⟩⟩

theorem cond_one_of_forall [Finite F] (W : Submodule F (CoeffSpace F n))
    (A : CoeffSpace F n → Prop) (y : CoeffSpace F n)
    (h : ∀ x, agrees W y x → A x) : cond W A y = 1 := by
  have hcard : Nat.card {x // agrees W y x ∧ A x} = Nat.card {x // agrees W y x} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨And.left, fun hx => ⟨hx, h x hx⟩⟩)
  rw [cond, hcard, agrees_card]
  exact div_self (by exact_mod_cast (size_pos W).ne')

variable [Fintype F]

theorem cond_product (W : Submodule F (CoeffSpace F n))
    (A B : CoeffSpace F n → Prop) :
    (∑ y, cond W A y * cond W B y) / (Fintype.card F : ℝ) ^ n =
      (joint W A B : ℝ) / ((size W : ℝ) * (Fintype.card F : ℝ) ^ n) := by
  have hs : (0 : ℝ) < size W := by exact_mod_cast size_pos W
  simp only [cond, div_mul_div_comm, ← Nat.cast_mul, ← Finset.sum_div,
    ← Nat.cast_sum, joint_moment]
  simp only [Nat.cast_mul]
  field_simp

theorem cond_mean (W : Submodule F (CoeffSpace F n))
    (A : CoeffSpace F n → Prop) :
    (∑ y, cond W A y) / (Fintype.card F : ℝ) ^ n =
      (Nat.card {x // A x} : ℝ) / (Fintype.card F : ℝ) ^ n := by
  have hs : (0 : ℝ) < size W := by exact_mod_cast size_pos W
  have h := cond_product W A (fun _ => True)
  simp only [cond_univ, mul_one, joint_univ_right, Nat.cast_mul] at h
  rw [h]
  field_simp

/-- A hit with positive extra rank costs at most one factor of 1/q
on every restriction, even where the restricted equations are compatible. -/
theorem cond_kills_le_inv (W V : Submodule F (CoeffSpace F n))
    (h : finrank F ↥(W ⊓ V) < finrank F V) (y : CoeffSpace F n) :
    cond W (kills V) y ≤ 1 / (Fintype.card F : ℝ) := by
  classical
  have hp : (0 : ℝ) < size W := by exact_mod_cast size_pos W
  have hc := conditional_count W V y
  rw [agrees_card] at hc
  rw [cond, div_le_div_iff₀ hp (by positivity), one_mul]
  have hq : Fintype.card F ≤ Fintype.card F ^ (finrank F V - finrank F ↥(W ⊓ V)) :=
    le_self_pow₀ Fintype.card_pos (Nat.sub_ne_zero_of_lt h)
  have hh : Nat.card {x // agrees W y x ∧ kills V x} * Fintype.card F ≤ size W := by
    refine (Nat.mul_le_mul_left _ hq).trans ?_
    rw [hc]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  exact_mod_cast hh

end FunctionFieldLRC.Quadratic.LinearRange
