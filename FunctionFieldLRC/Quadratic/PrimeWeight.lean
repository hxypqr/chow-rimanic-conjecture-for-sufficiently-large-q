import FunctionFieldLRC.Quadratic.PrimeSupport

/-!
# The prime weight used before the second walk

Write q = a^16, so a^(-15d) is q^(-15d/16).
For the high degrees we only use the input degree bound q^6.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] {D k : ℕ} {S I J : Finset F[X]} {idx : F[X] → ℕ}
    {f g u v : F[X]} {x : CoeffSpace F (D + k)}

variable {a : ℝ} {N q d : ℕ}

def primeWeight (a : ℝ) (f : F[X]) : ℝ :=
  ∑ P ∈ primeSupport f, 1 / a ^ (15 * P.natDegree)

theorem weight_split (a : ℝ) (f : F[X]) :
    primeWeight a f =
      (∑ d ∈ Finset.range 7,
        (((primeSupport f).filter fun P => P.natDegree = d).card : ℝ) / a ^ (15 * d)) +
      ∑ P ∈ primeSupport f with ¬ P.natDegree < 7, 1 / a ^ (15 * P.natDegree) := by
  let w := fun P : F[X] => 1 / a ^ (15 * P.natDegree)
  let t := (primeSupport f).filter fun P => P.natDegree < 7
  have hm : ∀ P ∈ t, P.natDegree ∈ Finset.range 7 :=
    fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  unfold primeWeight
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun P : F[X] => P.natDegree < 7)]
  apply congrArg (· + _)
  change ∑ P ∈ t, w P = _
  rw [← Finset.sum_fiberwise_of_maps_to hm w]
  apply Finset.sum_congr rfl
  intro d hd
  have he : (t.filter fun P => P.natDegree = d) =
      (primeSupport f).filter fun P => P.natDegree = d := by
    ext P
    simp only [t, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ Finset.mem_range.mp hd⟩, h.2⟩⟩
  rw [he]
  calc
    _ = ∑ _P ∈ (primeSupport f).filter (fun P => P.natDegree = d), 1 / a ^ (15 * d) :=
      Finset.sum_congr rfl fun P hp => by dsimp [w]; rw [(Finset.mem_filter.mp hp).2]
    _ = _ := by simp [div_eq_mul_inv]

theorem high_weight (ha : 1 ≤ a) (hpow : a ^ 16 = (q : ℝ))
    (hf : f ≠ 0) (hd : f.natDegree ≤ q ^ 6) :
    (∑ P ∈ primeSupport f with ¬ P.natDegree < 7, 1 / a ^ (15 * P.natDegree)) * a ^ 9 ≤ 1 := by
  have ha' : 0 < a := by linarith
  let t := (primeSupport f).filter fun P => ¬ P.natDegree < 7
  have hcard : (t.card : ℝ) ≤ a ^ 96 := by
    have ht : t.card ≤ q ^ 6 := (Finset.card_filter_le _ _).trans ((primeSupport_le hf).trans hd)
    rw [show 96 = 16 * 6 by decide, pow_mul, hpow]
    exact_mod_cast ht
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _P ∈ t, 1 / a ^ 96 := by
      apply Finset.sum_le_sum
      intro P hp
      have hl : 7 ≤ P.natDegree := le_of_not_gt (Finset.mem_filter.mp hp).2
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← pow_add]
      exact pow_le_pow_right₀ ha (by omega)
    _ = (t.card : ℝ) / a ^ 96 := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr hcard

theorem low_weight_layer {m : ℕ} (ha : 1 ≤ a) (hpow : a ^ 16 = (q : ℝ))
    (hq : 2 ≤ q) (hd : d < 7)
    (hc : m * (q - 1) ≤ q ^ d * (148 * N)) :
    (m : ℝ) / a ^ (15 * d) * a ^ 9 ≤ 296 * (N : ℝ) := by
  have ha' : 0 < a := by linarith
  have h0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h1 : (m : ℝ) * q ≤ (q : ℝ) ^ d * (296 * (N : ℝ)) := by
    have h1' : m * q ≤ q ^ d * (296 * N) := calc
      _ ≤ m * (2 * (q - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (m * (q - 1)) := by ring
      _ ≤ 2 * (q ^ d * (148 * N)) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
    exact_mod_cast h1'
  have h2 : (q : ℝ) ^ d * a ^ 9 ≤ a ^ (15 * d) * q := by
    rw [← hpow, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ ha (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h0
  calc
    _ = (m : ℝ) * q * a ^ 9 := by ring
    _ ≤ ((q : ℝ) ^ d * (296 * N)) * a ^ 9 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 296 * (N : ℝ) * ((q : ℝ) ^ d * a ^ 9) := by ring
    _ ≤ 296 * (N : ℝ) * (a ^ (15 * d) * q) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring


end
end FunctionFieldLRC.Quadratic.LinearRange
