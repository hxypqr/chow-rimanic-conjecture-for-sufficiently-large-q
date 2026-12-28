import FunctionFieldLRC.LinearProjection

/-!
# Choosing the scale and converting the cost of a walk

The last admissible scale either equals the order or violates the
budget at its successor. The latter case loses at most a factor of two.
The number of transitions can be taken just above the quotient of 128k
by this scale, without any real-valued rounding.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

theorem descent_scale {A q k d B : ℕ} (hB : 1 ≤ B) (hBk : B ≤ k)
    (h : A * B * (q + d) ≤ q ^ 2) :
    ∃ J : ℕ, (J = k ∨ q ^ 2 ≤ 2 * A * J * (q + d)) ∧ B ≤ J ∧ J ≤ k ∧
      A * J * (q + d) ≤ q ^ 2 := by
  let test (j : ℕ) := A * j * (q + d) ≤ q ^ 2
  letI : DecidablePred test := fun j => inferInstanceAs (Decidable (A * j * (q + d) ≤ q ^ 2))
  let J := Nat.findGreatest test k
  have hJ : B ≤ J := Nat.le_findGreatest hBk (show test B from h)
  have hu : J ≤ k := Nat.findGreatest_le _
  refine ⟨J, ?_, hJ, hu, Nat.findGreatest_spec hBk (show test B from h)⟩
  by_cases he : J = k
  · exact Or.inl he
  have hnext : ¬ test (J + 1) :=
    Nat.findGreatest_is_greatest (P := test) (Nat.lt_succ_self J) (by omega)
  right
  refine (lt_of_not_ge hnext).le.trans (Nat.mul_le_mul_right _ ?_)
  rw [mul_assoc 2 A J, mul_left_comm 2 A J]
  exact Nat.mul_le_mul_left A (by omega)

theorem descent_cost {A q k d J : ℕ} (hA : 1 ≤ A) (hk : 2 ≤ k) (_hq : 1 ≤ q)
    (hJ : 1 ≤ J) (hJk : J ≤ k) (halt : J = k ∨ q ^ 2 ≤ A * J * (q + d)) :
    ∃ l : ℕ, 1 ≤ l ∧ 128 * k ≤ l * J ∧ l ≤ 129 * k ∧
      ∀ e : ℕ, e ≤ 10000000 * (l + 1) * k →
        e * q ^ 2 ≤ (10 ^ 11 * A) * (k * q ^ 2 + k ^ 2 * q + k ^ 2 * d) := by
  let l := 128 * k / J + 1
  have hdiv : 128 * k / J * J + 128 * k % J = 128 * k := by
    rw [mul_comm, Nat.div_add_mod]
  have hmod := Nat.mod_lt (128 * k) hJ
  have hlen := Nat.div_le_self (128 * k) J
  have hl : (l + 1) * J ≤ 130 * k := by
    unfold l
    rw [add_mul, add_mul, one_mul]
    omega
  refine ⟨l, Nat.succ_pos _, ?_, by unfold l; omega, ?_⟩
  · unfold l
    rw [add_mul, one_mul]
    omega
  intro e he
  rcases halt with heq | hq
  · subst J
    have hl' : l + 1 ≤ 130 := Nat.le_of_mul_le_mul_right hl (by omega)
    have hA' : 10000000 * (l + 1) ≤ 10 ^ 11 * A := by omega
    have he' := he.trans (Nat.mul_le_mul_right k hA')
    exact (Nat.mul_le_mul_right (q ^ 2) he').trans
      (by rw [mul_assoc _ k]; exact Nat.mul_le_mul_left _ (by omega))
  · have he' : e * J ≤ 10 ^ 11 * k ^ 2 := by
      calc
        _ ≤ 10000000 * (l + 1) * k * J := Nat.mul_le_mul_right J he
        _ = 10000000 * ((l + 1) * J) * k := by ring
        _ ≤ 10000000 * (130 * k) * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ hl)
        _ ≤ _ := by
          rw [← mul_assoc, mul_assoc _ k k, ← sq]
          exact Nat.mul_le_mul_right _ (by decide)
    calc
      _ ≤ e * (A * J * (q + d)) := Nat.mul_le_mul_left _ hq
      _ = A * (e * J) * (q + d) := by ring
      _ ≤ A * (10 ^ 11 * k ^ 2) * (q + d) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he')
      _ = (10 ^ 11 * A) * (k ^ 2 * q + k ^ 2 * d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem descent_room {A B q k d : ℕ} (hk : 1 ≤ k) (hkq : k ≤ q)
    (hd : d ≤ 2000000 * k ^ 2) (hlin : 2000001 * A * B * k ≤ q) :
    A * B * (q + d) ≤ q ^ 2 := by
  have h1 : q ≤ k * q := Nat.le_mul_of_pos_left _ hk
  have h2 : k ^ 2 ≤ k * q := by rw [sq]; exact Nat.mul_le_mul_left _ hkq
  calc
    _ ≤ A * B * (2000001 * (k * q)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2000001 * A * B * k * q := by ring
    _ ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hlin

end FunctionFieldLRC.Quadratic.LinearRange
