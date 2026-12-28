import FunctionFieldLRC.Quadratic.SlopeEuler
import FunctionFieldLRC.Quadratic.WeightedPath

/-!
# Slope bound for marked steps

A denominator cell of degree j contributes at most q / b^(63j) after weighting.
Two powers of b per degree are reserved for the geometric series over assigned
degrees. At its starting degree m ≥ J, the numerator costs at most b^m. This
leaves b^(-J) from the series in addition to the b^(-J) from the row bound.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial

variable {F : Type*} [Field F] {k J : ℕ} {S U : Finset F[X]} {x g : F[X]}
    {P : F[X] → F[X] → F[X] → ℝ} {b : ℝ}

open Classical in
private theorem mark_euler {A B : F[X]} {e : ℕ} (hb : 2 ≤ b)
    (hw : ∀ u ∈ U, J ≤ (edge k x g u).j ∧ u ≠ 0 ∧ primeWeight (b ^ 4) u ≤ 1)
    (hv : ∀ u ∈ U, (edge k x g u).Valid k x g u)
    (hG : ∀ u ∈ U, Slope.InGroup x g A B e (edge k x g u).j (edge k x g u).C u) :
    (∑ p ∈ U.image (fun u => ((edge k x g u).j, (edge k x g u).C)),
      1 / (b ^ 2) ^ (31 * p.1)) ≤ 2 * Real.exp 2 / b ^ J := by
  classical
  have hb₀ : 0 < b := by linarith
  have hb₁ : 1 ≤ b := by linarith
  have hb₂ : 2 ≤ b ^ 2 := by nlinarith
  have hb₄ : 2 ≤ (b ^ 2) ^ 2 := by nlinarith
  by_cases hn : U.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.image_empty, Finset.sum_empty]
    positivity
  let E := edge k x g
  let T := U.image fun u => ((E u).j, (E u).C)
  obtain ⟨v, hvU, hmin⟩ := Finset.exists_min_image U (fun u => (E u).j) hn
  have hdeg (p) (hm : p ∈ T) : (E v).j ≤ p.1 ∧ p.2.natDegree ≤ p.1 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨hmin u hu, (hv u hu).C_le⟩
  have hp : Preserves (2048 * k + 1) U id := fun _ _ _ _ _ => Iff.rfl
  have hd (p) (hm : p ∈ T.image Prod.snd) : p.Monic ∧ p ∣ (E v).C * v := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    have hdiv := transport_divisor hp hu hvU (hv u hu).lt (hv v hvU).lt (hG u hu) (hG v hvU)
    exact ⟨(hv u hu).C_monic, hdiv⟩
  obtain ⟨hvj, hvz, hvw⟩ := hw v hvU
  have hC := (hv v hvU).C_ne
  have hw' : primeWeight ((b ^ 2) ^ 2) v ≤ 1 := by rw [← pow_mul]; exact hvw
  have he := (sum_divisors_le_euler (by linarith : 1 < (b ^ 2) ^ 2)
    (mul_ne_zero hC hvz) hd).trans (weight_product hb₄ hC hvz hw')
  have hle : (2 : ℝ) ^ (E v).C.natDegree * b ^ J ≤ (b ^ 2) ^ (E v).j := by
    rw [← pow_mul, two_mul, pow_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by norm_num) hb _).trans
      (pow_le_pow_right₀ hb₁ (hv v hvU).C_le)) (pow_le_pow_right₀ hb₁ hvj)
      (by positivity) (by positivity)
  apply (degree_fibre_bound hb₂ hdeg).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 / (b ^ 2) ^ (E v).j)).trans
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 2 * Real.exp 2 * (2 ^ (E v).C.natDegree * b ^ J) := by unfold E; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

private theorem mark_cell {q X : ℝ} {j : ℕ} (hb : 2 ≤ b) (hpow : b ^ 64 = q)
    (hj : J ≤ j) (hcap : X ≤ q / q ^ j) :
    X * b ^ j ≤ (q / b ^ J) * (1 / (b ^ 2) ^ (31 * j)) := by
  have hb₀ : 0 < b := by linarith
  have hq : 0 < q := hpow ▸ by positivity
  have he : q ^ j = b ^ j * (b ^ j * (b ^ 2) ^ (31 * j)) := by
    rw [← hpow, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 64 * j = j + (j + 2 * (31 * j)) by omega]
  calc
    _ ≤ (q / q ^ j) * b ^ j := mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = (q / b ^ j) * (1 / (b ^ 2) ^ (31 * j)) := by
      rw [div_mul_eq_mul_div, div_mul_div_comm, mul_one,
        div_eq_div_iff (by positivity) (by positivity), he, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hq.le (by positivity)
        (pow_le_pow_right₀ (by linarith : 1 ≤ b) hj)) (by positivity)

private theorem mark_rate {q : ℝ} (hb : 2 ≤ b) (hpow : b ^ 64 = q) (hJ : 128 ≤ J) :
    (q / b ^ J) * (2 * Real.exp 2 / b ^ J) ≤ (b ^ J)⁻¹ := by
  have hb₀ : 0 < b := by linarith
  have hq : 0 < q := hpow ▸ by positivity
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le Real.exp_one_lt_three.le).trans
      (by norm_num)
  have hn : q * (2 * Real.exp 2) ≤ b ^ J := by
    calc
      _ ≤ q * b ^ 5 := mul_le_mul_of_nonneg_left
        ((show 2 * Real.exp 2 ≤ (2 : ℝ) ^ 5 by linarith).trans
          (pow_le_pow_left₀ (by norm_num) hb _)) hq.le
      _ = b ^ (64 + 5) := by rw [pow_add, hpow]
      _ ≤ _ := pow_le_pow_right₀ (by linarith : 1 ≤ b) (by omega)
  rw [div_mul_div_comm, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- A row cap per slope and denominator, together with the prime weight bound
on positive outputs, gives a uniform weighted slope estimate for long steps. -/
theorem mark_slope [Fintype F] (hb : 2 ≤ b) (hpow : b ^ 64 = (Fintype.card F : ℝ))
    (hJ : 128 ≤ J) (hsup : EdgeSupport S P k)
    (hw : ∀ x ∈ S, ∀ g ∈ S, ∀ u ∈ S, 0 < P x g u →
      J ≤ (edge k x g u).j ∧ u ≠ 0 ∧ primeWeight (b ^ 4) u ≤ 1)
    (hcap : ∀ x ∈ S, ∀ g ∈ S, ∀ U ⊆ S, (∀ u ∈ U, 0 < P x g u) →
      (∀ u ∈ U, ∀ v ∈ U, (edge k x g u).A * (edge k x g v).B =
        (edge k x g u).B * (edge k x g v).A) →
      ∀ (j : ℕ) (C : F[X]), (∀ u ∈ U, (edge k x g u).j = j ∧ (edge k x g u).C = C) →
        (∑ u ∈ U, P x g u) ≤ (Fintype.card F : ℝ) / (Fintype.card F : ℝ) ^ j) :
    WeightedSlopeBound S P k b (b ^ J)⁻¹ := by
  classical
  intro x hx g hg U hU hpos hs
  have hb₀ : 0 < b := by linarith
  rcases U.eq_empty_or_nonempty with h0 | ⟨v, hvU⟩
  · rw [h0, Finset.sum_empty]
    positivity
  have hv := fun u (hu : u ∈ U) => hsup x hx g hg u (hU hu) (hpos u hu)
  have hwU := fun u (hu : u ∈ U) => hw x hx g hg u (hU hu) (hpos u hu)
  obtain ⟨A, B, ha, hb', hab, href⟩ := (hv v hvU).slope
  have hG (u) (hu : u ∈ U) : Slope.InGroup x g A B (max A.natDegree B.natDegree)
      (edge k x g u).j (edge k x g u).C u := by
    have hr := (hv v hvU).transfer_slope href (hs u hu v hvU)
    obtain ⟨_, _, _, _, _, h⟩ := (hv u hu).factor ha hb' hab hr
    exact h
  have he := mark_euler hb hwU hv hG
  let E := edge k x g
  let π := fun u => ((E u).j, (E u).C)
  let T := U.image π
  have hm : ∀ u ∈ U, π u ∈ T := fun u hu => Finset.mem_image_of_mem _ hu
  let w (u : F[X]) := P x g u * b ^ (E u).j
  change (∑ u ∈ U, w u) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hm w]
  calc
    _ ≤ ∑ p ∈ T, ((Fintype.card F : ℝ) / b ^ J) * (1 / (b ^ 2) ^ (31 * p.1)) := by
      apply Finset.sum_le_sum
      rintro ⟨j, C⟩ hp
      let V := U.filter (fun u => π u = (j, C))
      have hV (u : F[X]) (hu : u ∈ V) : u ∈ U ∧ (E u).j = j ∧ (E u).C = C := by
        obtain ⟨hu, heq⟩ := Finset.mem_filter.mp hu
        exact ⟨hu, Prod.mk.inj heq⟩
      have hj : J ≤ j := by
        obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hp
        exact (hwU r hr).1.trans_eq (Prod.mk.inj heq).1
      have hc := hcap x hx g hg V (fun u hu => hU (hV u hu).1)
        (fun u hu => hpos u (hV u hu).1)
        (fun u hu r hr => hs u (hV u hu).1 r (hV r hr).1)
        j C (fun u hu => (hV u hu).2)
      apply le_trans _ (mark_cell hb hpow hj hc)
      rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl fun u hu => by unfold w; rw [(hV u hu).2.1])
    _ ≤ ((Fintype.card F : ℝ) / b ^ J) * (2 * Real.exp 2 / b ^ J) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := mark_rate hb hpow hJ

end FunctionFieldLRC.Quadratic.LinearRange
