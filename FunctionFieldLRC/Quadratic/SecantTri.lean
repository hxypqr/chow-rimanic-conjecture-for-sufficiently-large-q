import FunctionFieldLRC.Quadratic.SecantRatio
import FunctionFieldLRC.Quadratic.SecantCenter

/-!
# Comparison of the three slope counts on a good triangle
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] [Fintype F] {L : ℕ}
    {S : Finset F[X]} {o f g : F[X]}

theorem tri_good (hL : 0 < L) (hn : ¬ triBad (ratioBad L S) o f g)
    (hf : 2 * L ≤ (slopes S o f).card) (hg : 2 * L ≤ (slopes S o g).card) :
    (slopes S o f).card ≤ 2 * (slopes S o g).card ∧
    (slopes S o g).card ≤ 2 * (slopes S o f).card ∧
    (slopes S o f).card ≤ 2 * (slopes S f g).card ∧
    (slopes S f g).card ≤ 2 * (slopes S o f).card := by
  have h₁ : ¬ ratioBad L S o f g := fun h => hn (.inl h)
  have h₂ : ¬ ratioBad L S f o g := fun h => hn (.inr (.inr (.inl h)))
  have h₃ : ¬ ratioBad L S g o f := fun h => hn (.inr (.inr (.inr (.inr (.inl h)))))
  have hf' : L ≤ (slopes S f o).card := by rw [slopes_card_comm]; omega
  have hg' : L ≤ (slopes S g o).card := by rw [slopes_card_comm]; omega
  have h₁' := (ratio_good hL h₁ hf' hg').1
  rw [slopes_card_comm S f o] at h₁'
  have hfg : L ≤ (slopes S f g).card := by omega
  have hgf : L ≤ (slopes S g f).card := by rw [slopes_card_comm]; exact hfg
  have h₂' := ratio_good hL h₂ (by omega) hgf
  have h₃' := ratio_good hL h₃ (by omega) hfg
  exact ⟨h₂'.1,h₃'.1,h₁',h₃'.2.1⟩

end FunctionFieldLRC.Quadratic.LinearRange
