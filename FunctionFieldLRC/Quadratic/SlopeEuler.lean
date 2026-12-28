import FunctionFieldLRC.Quadratic.EulerDivisors
import FunctionFieldLRC.Quadratic.WeightProduct
import FunctionFieldLRC.Quadratic.DegreeFibre
import FunctionFieldLRC.Quadratic.ThinSlope
import FunctionFieldLRC.Quadratic.ModelLift

/-!
# Divisor weight on a single slope

Only the two outputs of a comparison need to be in the model. Eliminating
the common numerator first gives a short relation between these outputs.
After transport, their primitive coefficient pairs force divisibility.
The two endpoints of a step can stay in the original covering family.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable {a c : F[X]} {b : ℝ} {τ : F[X] → F[X]} {U : Finset F[X]}

theorem Preserves.cross {n : ℕ} (hp : Preserves n I τ) (hu : u ∈ I) (hv : v ∈ I)
    (ha : a.natDegree < n) (hc : c.natDegree < n) (he : u * a = v * c) :
    τ u * a = τ v * c := by
  have h1 : a ∈ degreeLT F n :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ha))
  have h2 : c ∈ degreeLT F n :=
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hc))
  have h3 := hp 2 ![u, v] ![a, -c] (by intro i; fin_cases i <;> assumption)
    (by
      intro i
      fin_cases i
      · exact h1
      · exact (degreeLT F n).neg_mem h2)
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, ← sub_eq_add_neg, sub_eq_zero, he, iff_true] using h3

theorem transport_divisor {e j l : ℕ} {p r A B : F[X]} (hp : Preserves (2048 * k + 1) I τ)
    (hu : u ∈ I) (hv : v ∈ I) (hj : j < k) (hl : l < k)
    (h1 : Slope.InGroup f g A B e j p u) (h2 : Slope.InGroup f g A B e l r v) :
    p ∣ r * τ v := by
  obtain ⟨w, _, hw, hj', hwu⟩ := h1
  obtain ⟨z, _, _, hl', hzv⟩ := h2
  have he : u * (p * z) = v * (r * w) := by
    rw [← mul_assoc, ← hwu, ← mul_assoc v, ← hzv, mul_right_comm]
  have h := hp.cross hu hv (a := p * z) (c := r * w)
    (natDegree_mul_le.trans_lt (by omega)) (natDegree_mul_le.trans_lt (by omega)) he
  apply hw.symm.dvd_of_dvd_mul_right
  rw [mul_comm r, mul_assoc, ← h]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

open Classical in
theorem slope_euler {A B : F[X]} {e : ℕ}
    (hb : 2 ≤ b) (hp : Preserves (2048 * k + 1) I τ)
    (hU : U ⊆ I) (hz : ∀ u ∈ U, τ u ≠ 0) (hw : ∀ u ∈ U, primeWeight (b ^ 2) (τ u) ≤ 1)
    (hv : ∀ u ∈ U, (edge k f g u).Valid k f g u)
    (hG : ∀ u ∈ U, Slope.InGroup f g A B e (edge k f g u).j (edge k f g u).C u) :
    (∑ p ∈ U.image (fun u => ((edge k f g u).j, (edge k f g u).C)),
      1 / b ^ (31 * p.1)) ≤ 2 * Real.exp 2 := by
  classical
  by_cases hn : U.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn, (Real.exp_pos _).le]
  let E := edge k f g
  let T := U.image fun u => ((E u).j, (E u).C)
  obtain ⟨v, hvU, hmin⟩ := Finset.exists_min_image U (fun u => (E u).j) hn
  have hdeg (p) (hm : p ∈ T) : (E v).j ≤ p.1 ∧ p.2.natDegree ≤ p.1 := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨hmin u hu, (hv u hu).C_le⟩
  have hd (P) (hP : P ∈ T.image Prod.snd) : P.Monic ∧ P ∣ (E v).C * τ v := by
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hpT
    exact ⟨(hv u hu).C_monic, transport_divisor hp (hU hu) (hU hvU)
      (hv u hu).lt (hv v hvU).lt (hG u hu) (hG v hvU)⟩
  have hb' : 2 ≤ b ^ 2 := by nlinarith
  have hC := (hv v hvU).C_ne
  have he := (sum_divisors_le_euler (by linarith : 1 < b ^ 2)
    (mul_ne_zero hC (hz v hvU)) hd).trans (weight_product hb' hC (hz v hvU) (hw v hvU))
  have hpos : 0 < b := by linarith
  have hle : (2 : ℝ) ^ (E v).C.natDegree ≤ b ^ (E v).j :=
    (pow_le_pow_left₀ (by norm_num) hb _).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ b) (hv v hvU).C_le)
  apply (degree_fibre_bound hb hdeg).trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 / b ^ (E v).j)).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_assoc _ _ _).symm.le.trans
    (mul_le_mul_of_nonneg_left hle (by positivity))


end
end FunctionFieldLRC.Quadratic.LinearRange
