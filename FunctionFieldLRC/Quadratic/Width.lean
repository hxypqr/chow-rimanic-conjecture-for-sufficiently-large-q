import FunctionFieldLRC.Quadratic.Blocks

/-!
# Width estimate for the parameters of Sections 3 and 5

This file verifies the deterministic end of the argument. Its input
is a common polynomial representation for every speed. The existence
of that representation is the separate combinatorial problem.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial

def shiftLength (k a : ℕ) : ℕ := 380375 * k + 64 * a ^ 2

/-- Integer formulation of the two choices of a. In the second case
(a-1)^2 r ≤ k^2 suffices, so no real square root is needed. -/
def WidthChoice (k r a : ℕ) : Prop :=
  (r ≤ 10000 ∧ a = 37 * k) ∨ (r > 10000 ∧ r * (a - 1) ^ 2 ≤ k ^ 2)

theorem width_estimate {k r a : ℕ} (hk : 2 ≤ k) (hr : r ≤ 2 * k)
    (ha : WidthChoice k r a) :
    r * (shiftLength k a + 1) ≤ 877000000 * k ^ 2 := by
  have hra : r * a ^ 2 ≤ 13690000 * k ^ 2 := by
    rcases ha with ⟨hr', rfl⟩ | ⟨_, ha'⟩
    · calc
        _ ≤ 10000 * (37 * k) ^ 2 := Nat.mul_le_mul_right _ hr'
        _ = _ := by ring
    · have he : a ^ 2 ≤ 2 * (a - 1) ^ 2 + 2 := by
        cases a with
        | zero => decide
        | succ a =>
          rw [Nat.succ_sub_one]
          nlinarith [sq_nonneg ((a : ℤ) - 1)]
      have h := Nat.mul_le_mul_left r he
      rw [mul_add, ← mul_assoc, mul_comm r 2, mul_assoc] at h
      nlinarith
  have h1 : r * k ≤ 2 * k ^ 2 := by
    simpa [sq, mul_assoc] using Nat.mul_le_mul_right k hr
  unfold shiftLength
  nlinarith

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}

/-- The total dimension inequality (12) implies the exact lower bound as
soon as the common representation covers the whole family. -/
theorem lower_of_section_five {m r a s : ℕ} {b : Fin m → F[X]} {d : Fin m → ℕ}
    (hc : IsCoveringFamily D k S) (hk : 2 ≤ k)
    (hq : 877000000 * (k + 1) ^ 2 ≤ Fintype.card F)
    (hr : r ≤ 2 * k) (ha : WidthChoice k r a)
    (hs : s ≤ 370000 * k + 64 * a ^ 2)
    (hd : (∑ i, (d i + shiftLength k a + 1)) ≤ r * (shiftLength k a + 1))
    (hall : Represented S b (fun i => d i + s)) :
    projectiveThreshold (Fintype.card F) k ≤ S.card := by
  have hw := width_estimate hk hr ha
  apply lower_of_represented hc hk (by nlinarith) hall
  have hsub : (∑ i, (d i + s + (k - 1))) ≤ ∑ i, (d i + shiftLength k a + 1) := by
    exact Finset.sum_le_sum fun i _ => by unfold shiftLength; omega
  have hsmall := hsub.trans (hd.trans hw)
  have hlarge : 877000000 * k ^ 2 + 2 ≤ Fintype.card F := by nlinarith
  exact (Nat.add_le_add_right hsmall 2).trans (hlarge.trans (Nat.le_add_right _ _))

end FunctionFieldLRC.Quadratic
