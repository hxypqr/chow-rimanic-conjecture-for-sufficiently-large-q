import FunctionFieldLRC.Quadratic.ThinSlope

/-!
# Weighted transition along one slope

For the denominator cell (j,c), the cleaned triple-hit count contributes
a factor q^(-j). Multiplying by b^j, where q = b^32, leaves b^(-31j).
The weight is summed once per cell even when many outputs use that cell.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Transition Slope

variable {F : Type*} [Field F] [Fintype F] {D k : ℕ}
    {S U : Finset F[X]} {idx : F[X] → ℕ} {x g : F[X]}
    {T : Finset (ℕ × F[X])} {b : ℝ}

private theorem weighted_cell_rate {m q X : ℝ} {j : ℕ}
    (hb : 0 < b) (hq : 0 < q) (hpow : b ^ 32 = q)
    (hm : q ≤ 100 * m) (hx : 0 ≤ X) (hcap : m * X * q ^ j ≤ 1) :
    X * b ^ j ≤ 100 / q * (1 / b ^ (31 * j)) := by
  have h : b ^ j * b ^ (31 * j) = q ^ j := by
    rw [← pow_add, ← hpow, ← pow_mul, show j + 31 * j = 32 * j by omega]
  rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
  calc
    _ = q * X * (b ^ j * b ^ (31 * j)) := by ring
    _ = q * X * q ^ j := by rw [h]
    _ ≤ 100 * m * X * q ^ j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hx) (by positivity)
    _ = 100 * (m * X * q ^ j) := by ring
    _ ≤ 100 := by linarith

/-- The denominator cap already applies to the original transition.
Thinning can only decrease the contribution of a cell. -/
theorem thinP_weighted_cell {a d c : F[X]} {j : ℕ}
    (hb : 0 < b) (hpow : b ^ 32 = (Fintype.card F : ℝ))
    (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hx : x ∈ S) (hg : g ∈ S)
    (ha : a ≠ 0) (hd' : d ≠ 0) (had : IsCoprime a d) (hc : c ≠ 0) (hj : j < k)
    (hgroup : ∀ u ∈ U, InGroup x g a d (max a.natDegree d.natDegree) j c u) :
    (∑ u ∈ U, thinP D k S idx x g u) * b ^ j ≤
      100 / (Fintype.card F : ℝ) * (1 / b ^ (31 * j)) := by
  let A := rationalKernel D k S idx
  have hcap := transition_group_cap A hd hi hx hg ha hd' had hc rfl hj hgroup
  have hm : (Fintype.card F : ℝ) ≤ 100 * (A.m : ℝ) := by
    have h : Fintype.card F ≤ 100 * cutoff (Fintype.card F) := by unfold cutoff; omega
    change (Fintype.card F : ℝ) ≤ 100 * (cutoff (Fintype.card F) : ℝ)
    exact_mod_cast h
  have hsub : (∑ u ∈ U, thinP D k S idx x g u) ≤ ∑ u ∈ U, A.P x g u :=
    Finset.sum_le_sum fun _ _ => thinP_le _ _ _ _ _ _ _
  apply (mul_le_mul_of_nonneg_right hsub (pow_nonneg hb.le j)).trans
  exact weighted_cell_rate hb (by positivity) hpow hm
    (Finset.sum_nonneg fun u _ => A.P_nonneg x g u) hcap

/-- The same-slope condition is given by cross products of the chosen edges.
The finite set T may contain additional denominator cells. -/
theorem thinP_weighted_row
    (hb : 2 ≤ b) (hpow : b ^ 32 = (Fintype.card F : ℝ))
    (hd : FamilyInDegree D S) (hi : Set.InjOn idx (S : Set F[X]))
    (hx : x ∈ S) (hg : g ∈ S)
    (hp : ∀ u ∈ U, 0 < thinP D k S idx x g u)
    (hslope : ∀ u ∈ U, ∀ v ∈ U,
      (edge k x g u).A * (edge k x g v).B = (edge k x g u).B * (edge k x g v).A)
    (hT : ∀ u ∈ U, ((edge k x g u).j, (edge k x g u).C) ∈ T)
    (hsum : (∑ p ∈ T, 1 / b ^ (31 * p.1)) ≤ 2 * Real.exp 2) :
    (∑ u ∈ U, thinP D k S idx x g u * b ^ (edge k x g u).j) ≤
      200 * Real.exp 2 / (Fintype.card F : ℝ) := by
  classical
  have hb₀ : 0 < b := by linarith
  rcases U.eq_empty_or_nonempty with h0 | ⟨v, hv⟩
  · rw [h0, Finset.sum_empty]
    positivity
  let E := edge k x g
  let π := fun u => ((E u).j, (E u).C)
  have he (u : F[X]) (hu : u ∈ U) : (E u).Valid k x g u := thinP_valid (hp u hu)
  obtain ⟨a, d, ha, hd', had, href⟩ := (he v hv).slope
  have hgroup (u : F[X]) (hu : u ∈ U) :
      InGroup x g a d (max a.natDegree d.natDegree) (E u).j (E u).C u := by
    have hratio := (he v hv).transfer_slope (e' := E u) href (hslope u hu v hv)
    obtain ⟨_, _, _, _, _, h⟩ := (he u hu).factor ha hd' had hratio
    exact h
  have hm : ∀ u ∈ U, π u ∈ T := hT
  let w (u : F[X]) := thinP D k S idx x g u * b ^ (E u).j
  change (∑ u ∈ U, w u) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hm w]
  calc
    _ ≤ ∑ p ∈ T, 100 / (Fintype.card F : ℝ) * (1 / b ^ (31 * p.1)) := by
      apply Finset.sum_le_sum
      rintro ⟨j, c⟩ _
      let V := U.filter (fun u => π u = (j, c))
      change (∑ u ∈ V, w u) ≤ 100 / (Fintype.card F : ℝ) * (1 / b ^ (31 * j))
      have hV (u : F[X]) (hu : u ∈ V) : u ∈ U ∧ (E u).j = j ∧ (E u).C = c := by
        obtain ⟨hu, heq⟩ := Finset.mem_filter.mp hu
        exact ⟨hu, Prod.mk.inj heq⟩
      rcases V.eq_empty_or_nonempty with h0 | ⟨r, hr⟩
      · rw [h0, Finset.sum_empty]
        positivity
      obtain ⟨hrU, hrj, hrc⟩ := hV r hr
      have hc : c ≠ 0 := hrc ▸ (he r hrU).C_ne
      have hj : j < k := hrj ▸ (he r hrU).lt
      have hvgroup : ∀ u ∈ V, InGroup x g a d (max a.natDegree d.natDegree) j c u := by
        intro u hu
        obtain ⟨huU, huj, huc⟩ := hV u hu
        rw [← huj, ← huc]
        exact hgroup u huU
      apply le_trans _ (thinP_weighted_cell hb₀ hpow hd hi hx hg ha hd' had hc hj hvgroup)
      rw [Finset.sum_mul]
      exact le_of_eq (Finset.sum_congr rfl fun u hu => by unfold w; rw [(hV u hu).2.1])
    _ ≤ 100 / (Fintype.card F : ℝ) * (2 * Real.exp 2) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end FunctionFieldLRC.Quadratic.LinearRange
