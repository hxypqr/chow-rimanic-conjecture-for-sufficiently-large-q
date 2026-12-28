import FunctionFieldLRC.Quadratic.ProjectLit

/-!
# Total mass of the projected directions

Sum the pointwise lower bound over the test grid. Each speed contributes
according to the number of directions it lights. Pairs with distinct
ratios can be paid for by their incidences over the whole grid.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
    {T R : Finset K} {I O : Finset F[X]} {d k : ℕ}
    {A : F[X] → F[X]} {b : F[X] → ℕ}

private theorem sum_weights {ι κ : Type*} (S : Finset ι) (D : Finset κ)
    (P : ι → κ → Prop) [inst : ∀ x e, Decidable (P x e)] (f : κ → ℝ) {c : ℝ}
    (hw : ∀ e ∈ D, ((@Finset.filter ι (fun x => P x e) (fun x => inst x e) S).card : ℝ) * f e ≤ c) :
    (∑ x ∈ S, ∑ e ∈ @Finset.filter κ (P x) (inst x) D, f e) ≤ c * D.card := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm, mul_comm c, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact hw e he

open Classical in
private theorem lit_pair (k : ℕ) (t α : K) (A : F[X] → F[X]) (b : F[X] → ℕ)
    (O : Finset F[X]) (w : F[X] → ℝ) :
    (∑ g ∈ litSet k t α A b O, ∑ h ∈ litSet k t α A b O,
      if splitRatio k t α A b g h then w g * w h else 0) =
    ∑ e ∈ (O ×ˢ O).filter (fun e => lit k t α (A e.1) (b e.1) ∧
      lit k t α (A e.2) (b e.2) ∧ splitRatio k t α A b e.1 e.2), w e.1 * w e.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [litSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : lit k t α (A g) (b g)
  · rw [if_pos hg]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hh : lit k t α (A h) (b h) <;> simp [hg, hh]
  · simp [hg]

private theorem mul_weight (q : ℝ) (hq : q ≠ 0) (b : ℕ) :
    q ^ (b + 1) * q⁻¹ ^ b = q := by
  rw [pow_succ', inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), mul_one]

variable [Fintype F]

open Classical in
/-- The total lower bound on the test grid forces this inequality for the
numbers of inner and outer speeds. -/
theorem project_mass (_hk : 1 ≤ k) (hR : R.card = Fintype.card F ^ (k + 1) - 1)
    (hI : ∀ g ∈ I, b g = 0)
    (hcount : ∀ t ∈ T, ∀ g ∈ I ∪ O,
      (R.filter fun α => lit k t α (A g) (b g)).card ≤ Fintype.card F ^ (b g + 1) - 1)
    (hcross : ∀ g ∈ O, ∀ h ∈ O, ((T ×ˢ R).filter fun z =>
      lit k z.1 z.2 (A g) (b g) ∧ lit k z.1 z.2 (A h) (b h) ∧
      splitRatio k z.1 z.2 A b g h).card ≤
        Fintype.card F ^ (b g + 1) * Fintype.card F ^ (b h + 1) * (d + 2 * k))
    (hpoint : ∀ t ∈ T, ∀ α ∈ R, 1 ≤ ((litSet k t α A b I).card : ℝ) +
      3 / 4 * (∑ g ∈ litSet k t α A b O, ((Fintype.card F : ℝ)⁻¹) ^ b g) +
      100 * (∑ g ∈ litSet k t α A b O, ∑ h ∈ litSet k t α A b O,
        if splitRatio k t α A b g h then
          ((Fintype.card F : ℝ)⁻¹) ^ b g * ((Fintype.card F : ℝ)⁻¹) ^ b h else 0)) :
    (T.card : ℝ) * ((Fintype.card F : ℝ) ^ (k + 1) - 1) ≤
      (T.card : ℝ) * ((Fintype.card F : ℝ) - 1) * I.card +
      3 / 4 * ((T.card : ℝ) * Fintype.card F * O.card) +
      100 * ((O.card : ℝ) * O.card * (Fintype.card F : ℝ) ^ 2 * (d + 2 * (k : ℝ))) := by
  let q := (Fintype.card F : ℝ)
  let w : F[X] → ℝ := fun g => q⁻¹ ^ b g
  have hq : 0 < q := by unfold q; positivity
  have hinner :
      (∑ z ∈ T ×ˢ R, ((litSet k z.1 z.2 A b I).card : ℝ)) ≤
        (T.card : ℝ) * (q - 1) * I.card := by
    rw [Finset.sum_product, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    have h := sum_weights R I (fun α g => lit k t α (A g) (b g)) (fun _ => 1) (c := q - 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    apply h
    intro g hg
    have hc := hcount t ht g (Finset.mem_union_left _ hg)
    rw [hI g hg, Nat.zero_add, pow_one] at hc
    rw [hI g hg]
    have hh := Nat.cast_le (α := ℝ) |>.mpr hc
    rwa [Nat.cast_sub (Fintype.card_pos (α := F)), Nat.cast_one] at hh
  have houter :
      (∑ z ∈ T ×ˢ R, ∑ g ∈ litSet k z.1 z.2 A b O, w g) ≤
        (T.card : ℝ) * q * O.card := by
    rw [Finset.sum_product, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun t ht => ?_
    apply sum_weights R O (fun α g => lit k t α (A g) (b g)) w
    intro g hg
    have hc := (hcount t ht g (Finset.mem_union_right _ hg)).trans (Nat.sub_le _ _)
    have hh := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [Nat.cast_pow] at hh
    refine (mul_le_mul_of_nonneg_right hh (show 0 ≤ w g by unfold w; positivity)).trans ?_
    exact (mul_weight q hq.ne' (b g)).le
  have hpairs :
      (∑ z ∈ T ×ˢ R, ∑ g ∈ litSet k z.1 z.2 A b O, ∑ h ∈ litSet k z.1 z.2 A b O,
        if splitRatio k z.1 z.2 A b g h then w g * w h else 0) ≤
        (O.card : ℝ) * O.card * q ^ 2 * (d + 2 * (k : ℝ)) := by
    simp_rw [lit_pair k _ _ A b O w]
    have hc := sum_weights (T ×ˢ R) (O ×ˢ O)
      (fun z e => lit k z.1 z.2 (A e.1) (b e.1) ∧ lit k z.1 z.2 (A e.2) (b e.2) ∧
        splitRatio k z.1 z.2 A b e.1 e.2)
      (fun e => w e.1 * w e.2) (c := q ^ 2 * (d + 2 * (k : ℝ)))
    refine le_trans (hc ?_) ?_
    · rintro ⟨g, h⟩ he
      obtain ⟨hg, hh⟩ := Finset.mem_product.mp he
      have hgh := Nat.cast_le (α := ℝ) |>.mpr (hcross g hg h hh)
      push_cast at hgh
      refine (mul_le_mul_of_nonneg_right hgh
        (show 0 ≤ w g * w h by unfold w; positivity)).trans ?_
      apply le_of_eq
      calc
        _ = (q ^ (b g + 1) * q⁻¹ ^ b g) * (q ^ (b h + 1) * q⁻¹ ^ b h) *
              (d + 2 * (k : ℝ)) := by unfold w q; ac_rfl
        _ = q ^ 2 * (d + 2 * (k : ℝ)) := by
          rw [mul_weight q hq.ne', mul_weight q hq.ne', sq]
    · rw [Finset.card_product, Nat.cast_mul]
      exact le_of_eq (by ac_rfl)
  have hsum := Finset.sum_le_sum (s := T ×ˢ R) fun z hz =>
    hpoint z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
  have hpow : 1 ≤ Fintype.card F ^ (k + 1) :=
    Nat.one_le_pow _ _ (Fintype.card_pos (α := F))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_product, Nat.cast_mul, hR,
    Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  exact hsum.trans (add_le_add (add_le_add hinner
    (mul_le_mul_of_nonneg_left houter (by norm_num)))
    (mul_le_mul_of_nonneg_left hpairs (by norm_num)))

end FunctionFieldLRC.Quadratic.LinearRange
