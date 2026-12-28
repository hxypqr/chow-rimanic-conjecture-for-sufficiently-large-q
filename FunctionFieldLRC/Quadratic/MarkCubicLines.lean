import FunctionFieldLRC.Quadratic.KakeyaWeighted

/-!
# Cubic bound for a variable incidence threshold

Start each layer at the smallest weight among the remaining points.
Removing all points with weight below eight times that minimum leaves
a strict subset, and the new threshold pays a factor of eight in the
cubic estimate. The elementary convexity inequality for two cubes
then closes the induction with a uniform constant.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

private theorem cubic_join {a b t C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t)
    (ha' : a ^ 3 * t ≤ 8192 * C) (hb' : b ^ 3 * (8 * t) ≤ 65536 * C) :
    (a + b) ^ 3 * t ≤ 65536 * C := by
  have h : 0 ≤ (a + b) * (a - b) ^ 2 * t := by positivity
  linarith only [h, ha', hb']

private theorem cubic_layer {α : Type*} (Y : Finset α) (u : α → ℝ) {C t : ℝ}
    (hC : 0 ≤ C)
    (hcap : ∀ Z ⊆ Y, ∀ m : ℝ, 0 < m → (∀ y ∈ Z, m ≤ u y / 2) →
      (m * Z.card) ^ 3 * m ≤ C)
    (ht : 0 < t) (hy : ∀ y ∈ Y, t ≤ u y) :
    (∑ y ∈ Y, u y) ^ 3 * t ≤ 65536 * C := by
  classical
  induction Y using Finset.strongInductionOn generalizing t with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with he | hn
    · subst Y
      rw [Finset.sum_empty, zero_pow (by decide : 3 ≠ 0), zero_mul]
      positivity
    obtain ⟨w, hw, hmin⟩ := Y.exists_min_image u hn
    have hw0 := ht.trans_le (hy w hw)
    let U := Y.filter fun y => 8 * u w ≤ u y
    let Z := Y \ U
    have hu : U ⊆ Y := Finset.filter_subset _ _
    have hstrict : U ⊂ Y := by
      refine ⟨hu, fun hs => ?_⟩
      have h := (Finset.mem_filter.mp (hs hw)).2
      linarith
    have hz : Z ⊆ Y := Finset.sdiff_subset
    have hb : (∑ y ∈ U, u y) ^ 3 * (8 * u w) ≤ 65536 * C := by
      refine ih U hstrict (fun V hv => hcap V (hv.trans hu)) (by positivity) ?_
      exact fun y h => (Finset.mem_filter.mp h).2
    have hl := hcap Z hz (u w / 2) (by positivity)
      (fun y h => div_le_div_of_nonneg_right (hmin y (hz h)) (by norm_num))
    have hsum : ∑ y ∈ Z, u y ≤ 8 * u w * Z.card := by
      rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun y hy => ?_
      obtain ⟨hyY, hyU⟩ := Finset.mem_sdiff.mp hy
      exact le_of_not_ge fun h => hyU (Finset.mem_filter.mpr ⟨hyY, h⟩)
    have hnZ : 0 ≤ ∑ y ∈ Z, u y :=
      Finset.sum_nonneg fun y h => ht.le.trans (hy y (hz h))
    have hnU : 0 ≤ ∑ y ∈ U, u y :=
      Finset.sum_nonneg fun y h => ht.le.trans (hy y (hu h))
    have ha : (∑ y ∈ Z, u y) ^ 3 * u w ≤ 8192 * C := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnZ hsum 3) hw0.le).trans ?_
      calc
        _ = 8192 * ((u w / 2 * Z.card) ^ 3 * (u w / 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by norm_num)
    rw [← Finset.sum_sdiff hu]
    change ((∑ y ∈ Z, u y) + ∑ y ∈ U, u y) ^ 3 * t ≤ _
    exact (mul_le_mul_of_nonneg_left (hy w hw) (by positivity)).trans
      (cubic_join hnZ hnU hw0 ha hb)

open Classical in
theorem mark_cubic_lines {F β : Type*} [Field F] [Fintype F]
    (Y : Finset (F × (Fin 3 → F))) (L : Finset β) (a v : β → Fin 3 → F)
    (p : β → ℝ) (u : F × (Fin 3 → F) → ℝ)
    (hv : Set.InjOn v (L : Set β)) (hp : ∀ i ∈ L, 0 ≤ p i)
    (hy : ∀ y ∈ Y, (∑ i ∈ L, (p i) ^ 2) ≤ u y ∧ 0 < u y ∧
      u y / 2 ≤ ∑ i ∈ L, if y.2 = (fun j => a i j + y.1 * v i j) then p i else 0) :
    (∑ y ∈ Y, u y) ^ 3 ≤ 10 ^ 30 * (Fintype.card F : ℝ) ^ 3 * (∑ i ∈ L, p i) ^ 2 := by
  classical
  rcases Y.eq_empty_or_nonempty with he | ⟨w, hw⟩
  · subst Y
    rw [Finset.sum_empty, zero_pow (by decide : 3 ≠ 0)]
    positivity
  let S := ∑ i ∈ L, (p i) ^ 2
  let T := ∑ i ∈ L, p i
  let C := 10 ^ 20 * (Fintype.card F : ℝ) ^ 3 * T ^ 2 * S
  have hs : 0 < S := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ?_
    by_contra! h
    have hw' := (half_pos (hy w hw).2.1).trans_le (hy w hw).2.2
    refine hw'.not_ge (Finset.sum_nonpos fun i hi => ?_)
    split
    · nlinarith only [h i hi]
    · exact le_rfl
  have hcap (Z) (hz : Z ⊆ Y) (m : ℝ) (hm : 0 < m) (h : ∀ y ∈ Z, m ≤ u y / 2) :
      (m * Z.card) ^ 3 * m ≤ C := by
    exact kakeya_weighted Z L a v p (Or.inl rfl) hv hp hm fun y hzy =>
      (h y hzy).trans (hy y (hz hzy)).2.2
  apply le_of_mul_le_mul_right _ hs
  refine (cubic_layer Y u (by unfold C; positivity) hcap hs (fun y h => (hy y h).1)).trans ?_
  unfold C
  change _ ≤ 10 ^ 30 * (Fintype.card F : ℝ) ^ 3 * T ^ 2 * S
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num

end FunctionFieldLRC.Quadratic.LinearRange
