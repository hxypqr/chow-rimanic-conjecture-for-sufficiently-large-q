import FunctionFieldLRC.Quadratic.MarkCubicPoly
import FunctionFieldLRC.Quadratic.MarkFiber

/-!
# Terminal estimate after fixing common prime divisors

After removal of the common modulus, partition the quotients by
their high coefficients. On each part all additional cubic congruences
descend to the cubic parameter, by coprimality.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F α : Type*} [Field F] [Fintype F] {e a : ℕ} {Y : Finset α}
    {U R : Finset F[X]} {L : α → F[X]} {Inc : F[X] → α → Prop} {p : F[X] → ℝ}
    {u : α → ℝ} {M : ℝ}

theorem mark_terminal [∀ r y, Decidable (Inc r y)]
    (hinj : Set.InjOn L (Y : Set α)) (hL : ∀ y ∈ Y, (L y).natDegree ≤ e)
    (hU : ∀ r ∈ U, r.Monic ∧ Irreducible r)
    (hd : ∀ r ∈ U, ∀ y ∈ Y, ∀ z ∈ Y, r ∣ L y - L z)
    (he : 3 + a ≤ e) (ha : a ≤ ∑ r ∈ U, r.natDegree)
    (hr : ∀ r ∈ R, r.Monic ∧ Irreducible r ∧ r.natDegree = 3)
    (hdis : Disjoint R U) (hp : ∀ r ∈ R, 0 ≤ p r)
    (hi : ∀ r ∈ R, ∀ y ∈ Y, ∀ z ∈ Y, Inc r y → Inc r z → r ∣ L y - L z)
    (hu : ∀ y ∈ Y, (∑ r ∈ R, (p r) ^ 2) ≤ u y ∧ 0 < u y ∧
      u y / 2 ≤ ∑ r ∈ R, if Inc r y then p r else 0)
    (hM : 0 ≤ M) (hT : (∑ r ∈ R, p r) ^ 2 ≤ M ^ 3) :
    (∑ y ∈ Y, u y) ≤ 10 ^ 10 * (Fintype.card F : ℝ) ^ (e - 2 - a) * M := by
  classical
  obtain ⟨T, π, V, ht, hπ, hV, hv⟩ := mark_fiber_cubic hinj hL hU hd ha
  have hc (r) (h : r ∈ R) : IsCoprime r (∏ P ∈ U, P) := by
    obtain ⟨hm, hi, _⟩ := hr r h
    refine IsCoprime.prod_right fun P hP => hi.coprime_iff_not_dvd.mpr fun hd => ?_
    have he := eq_of_monic_of_associated hm (hU P hP).1 (hi.associated_of_dvd (hU P hP).2 hd)
    exact Finset.disjoint_left.mp hdis h (he.symm ▸ hP)
  have hpart (b) (hb : b ∈ T) :
      (∑ y ∈ Y.filter (fun y => π y = b), u y) ≤ 10 ^ 10 * (Fintype.card F : ℝ) * M := by
    let B := Y.filter (fun y => π y = b)
    have hB : B ⊆ Y := Finset.filter_subset _ _
    have hinc (r) (h : r ∈ R) (y) (hy : y ∈ B) (z) (hz : z ∈ B)
        (hiy : Inc r y) (hiz : Inc r z) : r ∣ V y - V z := by
      have hdiv := hi r h y (hB hy) z (hB hz) hiy hiz
      rw [(hV y (hB hy)).1, (hV z (hB hz)).1, (Finset.mem_filter.mp hy).2,
        (Finset.mem_filter.mp hz).2, add_sub_add_left_eq_sub, ← mul_sub] at hdiv
      exact (hc r h).dvd_of_dvd_mul_left hdiv
    have hcube := mark_cubic_poly (hv b hb) (fun y hy => (hV y (hB hy)).2) hr hp hinc
      (fun y hy => hu y (hB hy))
    by_contra! h
    have hlt := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
    apply hlt.not_ge
    refine hcube.trans ?_
    rw [mul_pow, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left hT (by positivity)
  rw [← Finset.sum_fiberwise_of_maps_to hπ u]
  refine (Finset.sum_le_sum hpart).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have htc : (T.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (e - 3 - a) := by exact_mod_cast ht
  refine (mul_le_mul_of_nonneg_right htc (by positivity)).trans_eq ?_
  rw [show e - 2 - a = e - 3 - a + 1 by omega, pow_succ]
  ring

end FunctionFieldLRC.Quadratic.LinearRange
