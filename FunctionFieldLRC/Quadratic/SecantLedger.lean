import FunctionFieldLRC.LinearProjection

/-!
# Total failures of the difference test

Four disjointness-free upper bounds suffice. The anchor has scale M
and A counts its lifts over the C retained directions out of N.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

theorem secant_ledger {M C N A E B W W₁ W₂ W₃ W₄ : ℕ}
    (_hM : 10 ^ 30 ≤ M) (_hC : C ≤ N) (hN : N ≤ 200 * C) (hA : M * C ≤ 2 * A)
    (hE : 10 ^ 15 * E ≤ N) (hB : 10 ^ 20 * B ≤ N ^ 2)
    (hW : W ≤ W₁ + W₂ + W₃ + W₄)
    (h₁ : W₁ ≤ B * (2 * M) ^ 2)
    (h₂ : 10 ^ 12 * W₂ ≤ N ^ 2 * (2 * M) ^ 2)
    (h₃ : W₃ ≤ (B + N * E) * (2 * M) * (4 * M))
    (h₄ : 10 ^ 12 * W₄ ≤ N ^ 2 * (2 * M) * (4 * M)) :
    10000 * W ≤ A ^ 2 := by
  have hsize : M * N ≤ 400 * A := by
    calc
      _ ≤ M * (200 * C) := Nat.mul_le_mul_left _ hN
      _ = 200 * (M * C) := by ring
      _ ≤ 200 * (2 * A) := Nat.mul_le_mul_left _ hA
      _ = _ := by ring
  have hu := Nat.pow_le_pow_left hsize 2
  have hb := Nat.mul_le_mul_right (M ^ 2) hB
  have he := Nat.mul_le_mul_right (N * M ^ 2) hE
  linarith only [hu, hb, he, hW, h₁, h₂, h₃, h₄, Nat.zero_le (M ^ 2 * N ^ 2)]

end FunctionFieldLRC.Quadratic.LinearRange
