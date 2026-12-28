import FunctionFieldLRC.Quadratic.SecantLines

/-!
# Secant reduction in the covering inequality

The base event A is supported on hits of z. At every point of A the
original cover supplies a hit. Replacing it by a representative on the
same line through z preserves the hit.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal Association Association.Law

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}

theorem secant_cover (hc : IsCoveringFamily D k S) (z : F[X])
    (A : CoeffSpace F (D + k) → Prop) (ha : ∀ y, A y → event z k y)
    (μ : Association.Law (CoeffSpace F (D + k))) :
    ∃ T ⊆ S, 2 * T.card + (secants z S).card ≤ 2 * S.card ∧
      μ.prob A ≤ ∑ f ∈ T, μ.prob (fun y => A y ∧ event f k y) := by
  classical
  obtain ⟨T, ht, hsize, hline⟩ := secant_representatives z S
  refine ⟨T, ht, hsize, ?_⟩
  unfold Law.prob Law.expect
  rw [Finset.sum_comm (s := T)]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg y)
  dsimp only
  have hp (P : Prop) : 0 ≤ Law.flag P := by unfold Law.flag; split <;> norm_num
  by_cases h : A y
  · obtain ⟨f, hf, hx⟩ := hc.2 y
    obtain ⟨g, hg, he⟩ := hline f hf
    have hh := (he.event_iff (ha y h)).mp
      ((Removal.event_iff_inKernel (hc.1 f hf).1 (hc.1 f hf).2 y).mpr hx)
    apply le_trans _ (Finset.single_le_sum
      (f := fun g => Law.flag (A y ∧ event g k y)) (fun _ _ => hp _) hg)
    simp [Law.flag, h, hh]
  · rw [Law.flag_eq, if_neg h]
    exact Finset.sum_nonneg fun _ _ => hp _

end FunctionFieldLRC.Quadratic.LinearRange
