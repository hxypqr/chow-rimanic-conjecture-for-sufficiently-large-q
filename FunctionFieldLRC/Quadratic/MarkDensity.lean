import FunctionFieldLRC.Quadratic.MarkCell

/-! # Choosing the cutoff and charging both discarded regions -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Slope MarkRow
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J : ℕ} {S U : Finset F[X]}
    {x g : F[X]} {t : ℝ} {H : F[X] → CoeffSpace F (D + k) → Prop}
    {L : F[X] → F[X] → Prop}

variable {B : ℝ} {A : ℕ}

def markCut (B : ℝ) (D q : ℕ) : ℝ := 4 * B ^ 2 * (1 + (D : ℝ) / q)

theorem markCut_one (hB : 1 ≤ B) (D q : ℕ) : 1 ≤ markCut B D q := by
  apply one_le_mul_of_one_le_of_one_le
  · nlinarith
  · exact le_add_of_nonneg_right (by positivity)

private theorem markCut_bound {q : ℕ} (hq : 0 < q)
    (hA : 16 * B ^ 4 ≤ (A : ℝ)) (hr : A * J * (q + D) ≤ q ^ 2) :
    4 * B * (markCut B D q * (B * J / q)) ≤ 1 := by
  have hr' : (A : ℝ) * J * (q + (D : ℝ)) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hr
  calc
    _ = 16 * B ^ 4 * J * (q + (D : ℝ)) / (q : ℝ) ^ 2 := by
      unfold markCut
      field_simp
      ring
    _ ≤ 1 := (div_le_one (by positivity)).mpr <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity))
        (by positivity)).trans hr'

open Classical in
def pairWaste (S : Finset F[X]) (H : F[X] → CoeffSpace F (D + k) → Prop)
    (L : F[X] → F[X] → Prop) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, if L x y then 0 else
    mass (fun _ => 1) (fun w => H x w ∧ H y w)

open Classical in
theorem mark_density (hj : 0 < J) (hB : 1 ≤ B) (hA : 16 * B ^ 4 ≤ (A : ℝ))
    (hr : A * J * (Fintype.card F + D) ≤ Fintype.card F ^ 2)
    (hl : (S.card : ℝ) ≤ B * (markWeight (Fintype.card F) D k J *
      ∑ x ∈ S, mass (fun _ => 1) (H x)))
    (hm : markWeight (Fintype.card F) D k J *
      mass (fun _ => 1) (fun w => 0 < MarkRow.R S H w) ≤
      B * J / (Fintype.card F : ℝ) * S.card)
    (hp : markWeight (Fintype.card F) D k J * pairWaste S H L ≤
      B * (1 + (D : ℝ) / Fintype.card F) * S.card) :
    (S.card : ℝ) ≤ 2 * B * (∑ x ∈ S, ∑ y ∈ S,
      markEntry S J (markCut B D (Fintype.card F)) H L x y) := by
  classical
  let q := Fintype.card F
  let W := markWeight q D k J
  let t := markCut B D q
  have hb := zero_lt_one.trans_le hB
  have ht : 0 < t := zero_lt_one.trans_le (markCut_one hB ..)
  have hw : 0 < W := markWeight_pos Fintype.card_pos hj
  let V := mass (fun _ => 1) (fun w => 0 < MarkRow.R S H w)
  have h₁ : 4 * B * (W * t * V) ≤ S.card := by
    calc
      _ = 4 * B * t * (W * V) := by ring
      _ ≤ 4 * B * t * (B * J / (q : ℝ) * S.card) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 4 * B * (t * (B * J / (q : ℝ))) * S.card := by ring
      _ ≤ S.card := mul_le_of_le_one_left (by positivity)
        (markCut_bound Fintype.card_pos hA hr)
  have h₂ : 4 * B * (W / t * pairWaste S H L) ≤ S.card := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ ht]
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * B)).trans ?_
    unfold t markCut q
    exact le_of_eq (by ring)
  have h := MarkRow.total (T := S) (H := H) (L := L) (μ := fun _ => 1)
    (fun _ => by norm_num) hw ht
  change W * _ ≤ (∑ x ∈ S, ∑ y ∈ S, markEntry S J t H L x y) +
    W * t * V + W / t * pairWaste S H L at h
  have h₃ := hl.trans (mul_le_mul_of_nonneg_left h hb.le)
  change (S.card : ℝ) ≤ 2 * B * (∑ x ∈ S, ∑ y ∈ S, markEntry S J t H L x y)
  linarith only [h₁,h₂,h₃]

end
end FunctionFieldLRC.Quadratic.LinearRange
