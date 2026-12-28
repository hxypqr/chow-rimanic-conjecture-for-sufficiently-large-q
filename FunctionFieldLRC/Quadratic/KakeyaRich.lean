import FunctionFieldLRC.Quadratic.KakeyaBox
import FunctionFieldLRC.Quadratic.KakeyaLift

/-!
# Rich affine lines in dimension four or five

Projecting a line to its first coordinate preserves its number of points.
For t ≥ d + 1 take m = ⌊t/(d+1)⌋, then combine the independent direction
monomials with the m independent lifts on the point set. For smaller t the
number of directions alone suffices.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

variable {F β : Type*} [Field F] {d : ℕ} {L : Finset β} {v : β → Fin d → F}

open Classical in
/-- Point count along the graph of an affine map in one variable. -/
noncomputable def kakCount (Y : Finset (F × (Fin d → F))) (a v : β → Fin d → F)
    (i : β) : ℕ :=
  (Y.filter (fun x => x.2 = fun j => a i j + x.1 * v i j)).card

private theorem kakeya_parameters (Y : Finset (F × (Fin d → F))) (a v : β → Fin d → F)
    (i : β) : ∃ R : Finset F, kakCount Y a v i = R.card ∧
      ∀ r ∈ R, (r, fun j => a i j + r * v i j) ∈ Y := by
  classical
  let U := Y.filter (fun x => x.2 = fun j => a i j + x.1 * v i j)
  have hi : Set.InjOn Prod.fst (U : Set (F × (Fin d → F))) := by
    intro x hx y hy he
    apply Prod.ext he
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, he]
  refine ⟨U.image Prod.fst, (Finset.card_image_of_injOn hi).symm, ?_⟩
  intro r hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hY, h⟩ := Finset.mem_filter.mp hx
  rw [← h]
  exact hY

private theorem kakeya_budget {m t q n e y : ℕ} (hd : d = 3 ∨ d = 4)
    (ht : t ≤ 10 * m) (htq : t ≤ q) (hn : n ≤ (q / m + 1) ^ d * e) (he : e * m ≤ y) :
    t ^ (d + 1) * n ≤ 10 ^ 10 * q ^ d * y := by
  have hq : t * (q / m + 1) ≤ 20 * q := by
    rw [Nat.mul_add, Nat.mul_one]
    have h : t * (q / m) ≤ 10 * q := by
      refine (Nat.mul_le_mul_right _ ht).trans ?_
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    omega
  have hc : 20 ^ d * 10 ≤ (10 : ℕ) ^ 10 := by rcases hd with rfl | rfl <;> norm_num
  calc
    _ ≤ t ^ (d + 1) * ((q / m + 1) ^ d * e) := Nat.mul_le_mul_left _ hn
    _ = (t * (q / m + 1)) ^ d * (e * t) := by rw [pow_succ, mul_pow]; ring
    _ ≤ (20 * q) ^ d * (e * (10 * m)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hq _) (Nat.mul_le_mul_left _ ht)
    _ = (20 ^ d * 10) * q ^ d * (e * m) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) he

/-- Count lines with distinct directions meeting the given set at least t times. -/
theorem kakeya_rich [Fintype F] (hd : d = 3 ∨ d = 4) (hv : Set.InjOn v (L : Set β))
    (Y : Finset (F × (Fin d → F))) (a : β → Fin d → F) (t : ℕ) :
    t ^ (d + 1) * (L.filter fun i => t ≤ kakCount Y a v i).card ≤
      10 ^ 10 * Fintype.card F ^ d * Y.card := by
  classical
  let T := L.filter fun i => t ≤ kakCount Y a v i
  change t ^ (d + 1) * T.card ≤ _
  rcases T.eq_empty_or_nonempty with h0 | ⟨i, hi⟩
  · simp [h0]
  have hvT : Function.Injective (fun i : T => v i) := by
    intro i j hij
    exact Subtype.ext (hv (Finset.mem_filter.mp i.property).1
      (Finset.mem_filter.mp j.property).1 hij)
  have ht := (Finset.mem_filter.mp hi).2
  by_cases hsmall : t ≤ d
  · have hn : T.card ≤ Fintype.card F ^ d := by
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_le_of_injective _ hvT
    by_cases hz : t = 0
    · simp [hz]
    have hY : 1 ≤ Y.card := (show 1 ≤ t by omega).trans
      (ht.trans (Finset.card_filter_le _ _))
    have hc : t ^ (d + 1) ≤ 10 ^ 10 :=
      (Nat.pow_le_pow_left (by omega : t ≤ 10) _).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_le_mul hc hn).trans (Nat.le_mul_of_pos_right _ hY)
  have hline : ∀ j : T, ∃ R : Finset F, t ≤ R.card ∧
      ∀ r ∈ R, (r, fun l => a j l + r * v j l) ∈ Y := by
    intro j
    obtain ⟨R, hR, hh⟩ := kakeya_parameters Y a v j
    exact ⟨R, (Finset.mem_filter.mp j.property).2.trans_eq hR, hh⟩
  obtain ⟨R, hR, _⟩ := hline ⟨i, hi⟩
  let m := t / (d + 1)
  have hm : 1 ≤ m := by unfold m; rcases hd with rfl | rfl <;> omega
  have htm : t ≤ 10 * m := by unfold m; rcases hd with rfl | rfl <;> omega
  obtain ⟨E, hE, hin, hcard⟩ := kakeya_box hvT hm
  have hY := kakeya_lift (a := fun j : T => a j) (v := fun j : T => v j)
    hline hE hin (Nat.mul_div_le t (d + 1)) hm
  rw [Fintype.card_coe] at hcard
  exact kakeya_budget hd htm (hR.trans R.card_le_univ) hcard hY

end FunctionFieldLRC.Quadratic.LinearRange
