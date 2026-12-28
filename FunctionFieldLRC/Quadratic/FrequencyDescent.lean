import FunctionFieldLRC.LinearQuadratic

/-!
# Minimal regular models and strict descent

When q dominates k and d is at least q / C, each of the three terms in
the degree bound for the next model costs at most a quarter of d.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

theorem descent_arithmetic {C q k d e : ℕ} (hC : 1 ≤ C) (hk : 1 ≤ k)
    (hq : 4 * C * C * k ≤ q) (hd : q ≤ C * d)
    (he : e * q ^ 2 ≤ C * (k * q ^ 2 + k ^ 2 * q + k ^ 2 * d)) : e < d := by
  have hq' : 4 * C * k ≤ q := by
    apply le_trans _ hq
    exact Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right _ hC)
  have hd' : 4 * C * k ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hC
    rw [show C * (4 * C * k) = 4 * C * C * k by ring]
    exact hq.trans hd
  have hkq : k ≤ q := (Nat.le_mul_of_pos_left k (by positivity : 0 < 4 * C)).trans hq'
  have hpos : 0 < d * q ^ 2 := by
    have : 0 < 4 * C * k := by positivity
    have hd0 := this.trans_le hd'
    have hq0 := this.trans_le hq'
    positivity
  have h1 := Nat.mul_le_mul_right (q ^ 2) hd'
  have h2 := Nat.mul_le_mul_right q (Nat.mul_le_mul hd' hkq)
  have h3 := Nat.mul_le_mul_right d (Nat.mul_le_mul hq' hkq)
  suffices hlt : e * q ^ 2 < d * q ^ 2 from Nat.lt_of_mul_lt_mul_right hlt
  linarith only [he, h1, h2, h3, hpos]

theorem minimal_regular {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}
    (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 6 ^ 16 ≤ Fintype.card F) (hlin : 100000000 * k ≤ Fintype.card F) :
    ∃ d ≤ 2000000 * k ^ 2, RegularModel k (2048 * k + 1) d S ∧
      ∀ e, RegularModel k (2048 * k + 1) e S → d ≤ e := by
  classical
  obtain ⟨d, hd, hm⟩ := quadratic_model hk hc hN hq hlin
  have h : ∃ e, RegularModel k (2048 * k + 1) e S := ⟨d, hm⟩
  exact ⟨Nat.find h, (Nat.find_min' h hm).trans hd, Nat.find_spec h,
    fun _ he => Nat.find_min' h he⟩

end FunctionFieldLRC.Quadratic.LinearRange
