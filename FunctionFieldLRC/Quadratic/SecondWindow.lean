import FunctionFieldLRC.Quadratic.CoarseModel
import FunctionFieldLRC.Quadratic.WideCapture

/-!
# Compression from a capture in a linear degree window

Clearing two denominators enlarges the initial window of size 2048k to
4097k. The degree bound is cubic because the directness horizon is
quadratic and the list has length at most 2k + 1.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}

theorem second_model {v : List F[X]} (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) (hv : ∀ f ∈ v, f ∈ S)
    (hlen : v.length ≤ 2 * k + 1) (hsize : S.card ≤ 1000 * (excluded (2048 * k) S v).card) :
    ∃ d ≤ 200000000000 * k ^ 3, Model k (2048 * k + 1) d 32 S := by
  classical
  let a := 4097 * k
  let L := 1000 * a * a + 3 * a + 2048 * k
  have he := wide_enlarge_of_bound (M := a) (by omega) hc hN (by omega) hsize
    (by unfold a; omega)
  have hsub : excluded a S v ⊆ S := fun _ hx => (excluded_spec.mp hx).1
  rw [Finset.card_sdiff_of_subset hsub] at he
  have hu : 7 * S.card ≤ 8 * (excluded a S v).card := by
    have he' := (Nat.mul_le_mul_left (S.card - (excluded a S v).card)
      (show 48000 ≤ Fintype.card F - 1 by omega)).trans he
    omega
  obtain ⟨d, hd, h⟩ := seed_model (a := a) (L := L) (n := 2048 * k + 1) hk hc hN hq
    (by unfold a; omega) (by omega) (by unfold L; omega) (by unfold L; omega) hu
    (seedBlocks_of_tuple hc.1 hv L a)
  refine ⟨d, hd.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ hlen) le_rfl).trans ?_), h⟩
  dsimp [L, a]
  have hpow := fun (j : ℕ) (h : j ≤ 3) => Nat.pow_le_pow_right (show 0 < k by omega) h
  nlinarith only [hpow 0 (by decide), hpow 1 (by decide), hpow 2 (by decide),
    Nat.zero_le (k ^ 3)]

theorem second_degree_le {q : ℕ} (hq : 50000 * k ≤ q) :
    200000000000 * k ^ 3 ≤ q ^ 3 := by
  refine le_trans ?_ (Nat.pow_le_pow_left hq 3)
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (by decide)

end
end FunctionFieldLRC.Quadratic.LinearRange
