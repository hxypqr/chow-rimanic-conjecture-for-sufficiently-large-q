import FunctionFieldLRC.Quadratic.Outer

/-!
# Necessary overlap of the remaining speeds

Use a restriction avoided by the core and count every outer hit in its
fiber. If the core contains every speed with full intersection, each
nonfree outer speed contributes at most q^(k-1) in the scaled count.
-/

namespace FunctionFieldLRC.Quadratic
open Polynomial Module

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S I : Finset F[X]}

noncomputable def overlaps (k : ℕ) (I S : Finset F[X]) : Finset F[X] := by
  classical
  exact (S \ I).filter (fun g => shifts k I ⊓ polynomialBlock k g ≠ ⊥)

open Classical in
theorem overlap_count (hS : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k) (hk : 2 ≤ k)
    (hq : k ≤ Fintype.card F + 1) (hI : I ⊆ S)
    (hshort : finrank F (shifts (k - 1) I) + 2 ≤ Fintype.card F + (k - 1))
    (hfull : ∀ g ∈ S \ I, finrank F ↥(shifts k I ⊓ polynomialBlock k g) < k) :
    Fintype.card F ^ k ≤ (S \ I).card +
      (overlaps k I S).card * Fintype.card F ^ (k - 1) := by
  obtain ⟨y, _, hy⟩ := outer_mass_of_short hS hN hk hq hI hshort
  apply hy.trans
  let q := Fintype.card F
  let W := shifts k I
  calc
    _ ≤ ∑ g ∈ S \ I, (1 + if W ⊓ polynomialBlock k g ≠ ⊥ then q ^ (k-1) else 0) := by
      refine Finset.sum_le_sum fun g hg => ?_
      unfold outerWeight
      split
      · by_cases he : W ⊓ polynomialBlock k g = ⊥
        · change q ^ finrank F ↥(W ⊓ polynomialBlock k g) ≤ _
          rw [he, finrank_bot, pow_zero]
          exact Nat.le_add_right _ _
        · rw [if_pos he]
          apply le_trans _ (Nat.le_add_left _ _)
          exact Nat.pow_le_pow_right Fintype.card_pos (by have := hfull g hg; omega)
      · exact Nat.zero_le _
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      rfl

theorem large_core_gap {N q i r : ℕ} (hk : 2 ≤ k) (hq : 2001 ≤ q)
    (hN : N ≤ projectiveThreshold q k) (hi : N ≤ 1000 * i)
    (hcount : q ^ k + i ≤ N + r * q ^ (k - 1)) :
    q ≤ 2000 * r := by
  have hn : N * (q-1) ≤ q ^ k * q := by
    have h := threshold_mul (by omega : 1 ≤ q) k
    rw [pow_succ] at h
    exact (Nat.mul_le_mul_right _ hN).trans (by omega)
  have hgap : 2000 * N ≤ 2001 * q ^ k := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q-1 by omega)
    calc
      _ = 2000 * (N * (q-1)) := by ring
      _ ≤ 2000 * (q ^ k * q) := Nat.mul_le_mul_left _ hn
      _ = q ^ k * (2000*q) := by ring
      _ ≤ q ^ k * (2001*(q-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hr : q ^ k ≤ 2000 * (r * q ^ (k - 1)) := by omega
  have hp : 0 < q ^ (k - 1) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ k by omega), mul_assoc]
  exact hr

open Classical in
/-- A small cover with a saturated core occupying at least a thousandth
of the speeds must contain at least q/2000 distinct partial overlaps. -/
theorem many_overlaps (hS : IsCoveringFamily D k S)
    (hN : S.card < projectiveThreshold (Fintype.card F) k) (hk : 2 ≤ k)
    (hq : k ≤ Fintype.card F + 1) (hq' : 2001 ≤ Fintype.card F) (hI : I ⊆ S)
    (hi : S.card ≤ 1000 * I.card)
    (hshort : finrank F (shifts (k - 1) I) + 2 ≤ Fintype.card F + (k - 1))
    (hfull : ∀ g ∈ S \ I, finrank F ↥(shifts k I ⊓ polynomialBlock k g) < k) :
    Fintype.card F ≤ 2000 * (overlaps k I S).card := by
  have h := overlap_count hS hN hk hq hI hshort hfull
  refine large_core_gap hk hq' hN.le hi ?_
  have hc := Finset.card_sdiff_add_card_eq_card hI
  omega

end FunctionFieldLRC.Quadratic
