import FunctionFieldLRC.Quadratic.MarkTypeSum
import FunctionFieldLRC.Quadratic.MarkLabelBound

/-! # Summing the cost of all outputs with the same label statistics -/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Removal Transition
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {D k J N e h r t : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f x y z a : F[X]}

private theorem label_product {Z V U W T : ℝ} (he : 1 ≤ e)
    (hZ : Z * (r.factorial : ℝ) ≤ ((10 : ℝ) ^ 35) ^ e * V)
    (hV : V ≤ U * (10 ^ 10 * W))
    (hU : U * (r.factorial : ℝ) ≤ ((10 : ℝ) ^ 17) ^ e * T)
    (hw : 0 ≤ W) (ht : 0 ≤ T) :
    Z ≤ ((10 : ℝ) ^ 80) ^ e * W * T / (r.factorial : ℝ) ^ 2 := by
  have hp : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [le_div_iff₀ (by positivity), sq, ← mul_assoc]
  have hc : ((10 : ℝ) ^ 35) ^ e * 10 ^ 10 * ((10 : ℝ) ^ 17) ^ e ≤ (10 ^ 80) ^ e := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (((10 : ℝ) ^ 35) ^ e * (U * (10 ^ 10 * W))) * r.factorial :=
      mul_le_mul_of_nonneg_right (hZ.trans (mul_le_mul_of_nonneg_left hV (by positivity))) hp.le
    _ = ((10 : ℝ) ^ 35) ^ e * 10 ^ 10 * W * (U * r.factorial) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hU
      (by positivity : 0 ≤ ((10 : ℝ) ^ 35) ^ e * 10 ^ 10 * W)).trans
        (by rw [← mul_assoc,mul_right_comm _ W]; gcongr)

theorem LabelRow.product_bound (row : LabelRow D k J S C ν b f x a Y)
    (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hk : 2 ≤ k) (hq : 10 ^ 40 * k ≤ Fintype.card F)
    (hf : f ∈ G) (ha : a.natDegree = e) (hek : e < k) (he : 3 ≤ e)
    (ht' : t = (e - 3 * h) / 4) (hne : Y.Nonempty)
    (hop : ∀ y ∈ Y, pairLabel k f y x ∈ labelType (center f y) e h r)
    {M : ℝ} (hM : 0 ≤ M) (hT : (markTotal S C ν 3) ^ 2 ≤ M ^ 3) :
    (∑ y ∈ Y, labelCost (center f y) (pairLabel k f y x)) ≤
      ((10 : ℝ) ^ 80) ^ e * ((Fintype.card F : ℝ) ^ (e + 1 - (3 * h + 4 * t)) *
        (if h = 0 then 1 else M * markTotal S C ν 3 ^ (h - 1)) * (D : ℝ) ^ t) *
        (markTotal S C ν 3 ^ r * (D : ℝ) ^ t) / (r.factorial : ℝ) ^ 2 := by
  classical
  subst t
  have hf0 := (hs.near.degree f row.center_mem).1
  obtain ⟨y,hy⟩ := hne
  have hh := (labelType_spec (center_ne hf0 _) (hop y hy)).2.1
  have hν : 0 ≤ markTotal S C ν 3 := Finset.sum_nonneg
    (fun p _ => markPrimeProb_nonneg C ht.nonneg p)
  have hcnt : (labelType f e h r).Nonempty := by
    obtain ⟨hm,he,hd,hh,hr,hp⟩ := mem_labelType.mp (hop y hy)
    exact ⟨_,mem_labelType.mpr ⟨hm,he,hd.trans (center_left ..),hh,hr,hp⟩⟩
  have hw := row.allocate ht hs hk hq hf ha hek
    (by omega : 3 * h + 4 * ((e - 3 * h) / 4) ≤ e) hop hM hT
  have hl := Finset.sum_le_sum (s := Y) (fun y hy =>
    labelCost_moments ht.nonneg hf0 (row.typical y hy) (hop y hy))
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hl
  refine label_product (by omega) hl ?_ (labelType_center ht hs hf hcnt) ?_ (by positivity)
  · simpa only [mul_assoc] using hw
  · split <;> positivity

end
end FunctionFieldLRC.Quadratic.LinearRange
