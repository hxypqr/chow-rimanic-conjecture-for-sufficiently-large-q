import FunctionFieldLRC.Quadratic.SecantSlopes

/-!
# Ratio tests for an anchored triangle

A successful quotient determines either input once the other input is
known. Hence a vanishing fraction of misses forces the third slope set
to be almost as large as either of the two input sets.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {L : ℕ}
    {S : Finset F[X]} {x f g : F[X]}

open Classical in
def ratioMiss (S : Finset F[X]) (x f g : F[X]) : ℕ :=
  ((slopes S f x ×ˢ slopes S g x).filter fun z => z.1 / z.2 ∉ slopes S f g).card

def ratioBad (L : ℕ) (S : Finset F[X]) (x f g : F[X]) : Prop :=
  L ≤ (slopes S f x).card ∧ L ≤ (slopes S g x).card ∧
    (slopes S f x).card * (slopes S g x).card ≤ 10 ^ 12 * ratioMiss S x f g

omit [Fintype F] in
open Classical in
theorem ratio_success {A B C : Finset F} (ha : ∀ a ∈ A, a ≠ 0) (hb : ∀ b ∈ B, b ≠ 0) :
    let U := (A ×ˢ B).filter fun z => z.1 / z.2 ∈ C
    U.card ≤ C.card * B.card ∧ U.card ≤ A.card * C.card := by
  classical
  intro U
  have hu : ∀ z ∈ U, z.1 ∈ A ∧ z.2 ∈ B ∧ z.1 / z.2 ∈ C := by
    intro z hz
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
    exact ⟨(Finset.mem_product.mp h1).1,(Finset.mem_product.mp h1).2,h2⟩
  constructor
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun z => (z.1 / z.2, z.2))
      (fun z hz => Finset.mem_product.mpr ⟨(hu z hz).2.2,(hu z hz).2.1⟩) ?_
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
    have he' := congrArg Prod.snd he
    change b = b' at he'
    subst b'
    have hd : a / b = a' / b := congrArg Prod.fst he
    have hb' : b ≠ 0 := hb _ (hu _ h).2.1
    exact Prod.ext ((div_eq_iff hb').mp hd |>.trans (div_mul_cancel₀ _ hb')) rfl
  · rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun z => (z.1, z.1 / z.2))
      (fun z hz => Finset.mem_product.mpr ⟨(hu z hz).1,(hu z hz).2.2⟩) ?_
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' he
    have he' := congrArg Prod.fst he
    change a = a' at he'
    subst a'
    have hd : a / b = a / b' := congrArg Prod.snd he
    simp only [div_eq_mul_inv] at hd
    exact Prod.ext rfl (inv_injective (mul_left_cancel₀ (ha a (hu _ h).1) hd))

theorem ratio_good (hL : 0 < L) (hn : ¬ ratioBad L S x f g)
    (hf : L ≤ (slopes S f x).card) (hg : L ≤ (slopes S g x).card) :
    (slopes S f x).card ≤ 2 * (slopes S f g).card ∧
    (slopes S g x).card ≤ 2 * (slopes S f g).card ∧
    10 ^ 12 * ratioMiss S x f g < (slopes S f x).card * (slopes S g x).card := by
  classical
  have hm := lt_of_not_ge (fun h => hn ⟨hf,hg,h⟩)
  have he := (slopes S f x ×ˢ slopes S g x).card_filter_add_card_filter_not
    (fun z => z.1 / z.2 ∈ slopes S f g)
  rw [Finset.card_product] at he
  obtain ⟨hu,hv⟩ := ratio_success (A := slopes S f x) (B := slopes S g x)
    (C := slopes S f g) (fun _ h => (mem_slopes.mp h).2.1) (fun _ h => (mem_slopes.mp h).2.1)
  refine ⟨?_,?_,hm⟩
  · apply Nat.le_of_mul_le_mul_right _ (hL.trans_le hg)
    rw [mul_assoc]
    unfold ratioMiss at hm
    omega
  · apply Nat.le_of_mul_le_mul_left _ (hL.trans_le hf)
    rw [mul_left_comm]
    unfold ratioMiss at hm
    omega

end
end FunctionFieldLRC.Quadratic.LinearRange
