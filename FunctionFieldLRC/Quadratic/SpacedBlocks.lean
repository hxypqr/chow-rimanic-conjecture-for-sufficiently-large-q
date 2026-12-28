import FunctionFieldLRC.Quadratic.Blocks

/-!
# Packing independent shift windows into monomial intervals

Each coordinate is placed immediately after the preceding intervals.
The final interval cannot cancel any term of lower degree. Empty intervals
are allowed, even when the whole family has total length zero.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {ι : Type*} (F : Type*) [Field F]

private theorem short {A : F[X]} {m : ℕ} (h : A ≠ 0) :
    A ∈ degreeLT F m ↔ A.natDegree < m := by
  rw [mem_degreeLT, degree_eq_natDegree h]
  exact WithBot.coe_lt_coe

private theorem spaced_intervals (s : Finset ι) (l : ι → ℕ) :
    ∃ e : ι → ℕ, (∀ i ∈ s, e i + l i ≤ ∑ j ∈ s, l j) ∧
      ∀ A : ι → F[X], (∀ i ∈ s, A i ∈ degreeLT F (l i)) →
        (∑ i ∈ s, X ^ e i * A i) = 0 → ∀ i ∈ s, A i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e, he, hd⟩ := ih
    let m := ∑ j ∈ s, l j
    let d (j : ι) := if j = i then m else e j
    have de (j) (hj : j ∈ s) : d j = e j :=
      if_neg (fun h : j = i => hi (h ▸ hj))
    have di : d i = m := if_pos rfl
    refine ⟨d, ?_, ?_⟩
    · rw [Finset.sum_insert hi]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [di, add_comm]
      · rw [de j hj]
        exact (he j hj).trans (Nat.le_add_left _ _)
    intro A ha hz
    have ha' (j) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, di,
      Finset.sum_congr (s₁ := s) (s₂ := s) (g := fun j => X ^ e j * A j)
        rfl (fun j hj => by rw [de j hj])] at hz
    have hs : (∑ j ∈ s, X ^ e j * A j) ∈ degreeLT F m := by
      apply Submodule.sum_mem
      intro j hj
      by_cases h : A j = 0
      · simp [h]
      have hh := ha' j hj
      rw [short F h] at hh
      rw [short F (mul_ne_zero (pow_ne_zero _ X_ne_zero) h),
        natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow]
      exact (Nat.add_lt_add_left hh _).trans_le (he j hj)
    have hz' : X ^ m * A i ∈ degreeLT F m := by
      rw [eq_neg_of_add_eq_zero_left hz]
      exact Submodule.neg_mem _ hs
    have hai : A i = 0 := by
      by_contra h
      rw [short F (mul_ne_zero (pow_ne_zero _ X_ne_zero) h),
        natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow] at hz'
      omega
    rw [hai, mul_zero, zero_add] at hz
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hai
    · exact hd A ha' hz j hj

/-- Independent blocks with the smallest ambient dimension permitted
by the dimension of their direct sum. -/
theorem spaced_blocks [Fintype ι] (w : ι → ℕ) (n : ℕ) :
    ∃ b : ι → F[X], Function.Injective (blocks b w n) ∧
      ∀ i, b i ≠ 0 ∧ (b i).natDegree + w i + n ≤ ∑ j, (w j + n) := by
  obtain ⟨e, he, hd⟩ := spaced_intervals F Finset.univ (fun i => w i + n)
  refine ⟨fun i => X ^ e i, ?_, ?_⟩
  · intro u v huv
    apply sub_eq_zero.mp
    have hz := (map_sub (blocks (fun i => X ^ e i) w n) u v).trans (sub_eq_zero.mpr huv)
    have h := hd (fun i => (u - v) i) (fun i _ => ((u - v) i).property) hz
    exact funext fun i => Subtype.ext (h i (Finset.mem_univ i))
  · intro i
    refine ⟨pow_ne_zero _ X_ne_zero, ?_⟩
    rw [natDegree_X_pow, add_assoc]
    exact he i (Finset.mem_univ i)

end FunctionFieldLRC.Quadratic.LinearRange
