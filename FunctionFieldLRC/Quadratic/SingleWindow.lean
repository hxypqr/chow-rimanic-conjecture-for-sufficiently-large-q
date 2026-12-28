import FunctionFieldLRC.Quadratic.SecondWindow

/-!
# A quadratic model from a single generator

A large singleton neighbourhood at height 12k expands to almost all
labels at height 25k. The one-element list incurs the quadratic
directness bound only once.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ} {S : Finset F[X]}

theorem single_window (hk : 2 ≤ k) (hc : IsCoveringFamily D k S)
    (hN : S.card ≤ projectiveThreshold (Fintype.card F) k)
    (hq : 50000 * k ≤ Fintype.card F) (hs : ¬ smallSingletons k S) :
    ∃ d ≤ 2000000 * k ^ 2, Model k (2048 * k + 1) d 32 S := by
  classical
  unfold smallSingletons at hs
  push Not at hs
  obtain ⟨f, hf, hsize⟩ := hs
  let a := 25 * k
  let L := 1000 * a * a + 2048 * k
  have he := wide_enlarge_of_bound (M := a) (by omega) hc hN (by omega) hsize.le
    (by unfold a; omega)
  have hsub : excluded a S [f] ⊆ S := fun _ hx => (excluded_spec.mp hx).1
  rw [Finset.card_sdiff_of_subset hsub] at he
  have hu : 7 * S.card ≤ 8 * (excluded a S [f]).card := by
    have hl := (Nat.mul_le_mul_left (S.card - (excluded a S [f]).card)
      (show 48000 ≤ Fintype.card F - 1 by omega)).trans he
    omega
  have hv : ∀ g ∈ [f], g ∈ S := by simpa using hf
  obtain ⟨d, hd, h⟩ := seed_model (a := a) (L := L) (n := 2048 * k + 1) hk hc hN hq
    (by unfold a; omega) (by omega) (by unfold L a; omega) (by unfold L; omega) hu
    (seedBlocks_of_tuple hc.1 hv L a)
  refine ⟨d, hd.trans ?_, h⟩
  simp only [List.length_singleton, one_mul, L, a]
  nlinarith [Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 2 by decide)]

end FunctionFieldLRC.Quadratic.LinearRange
