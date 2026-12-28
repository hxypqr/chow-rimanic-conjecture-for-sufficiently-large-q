import FunctionFieldLRC.Quadratic.FrequencySeparation
import FunctionFieldLRC.Quadratic.FrequencyEvents

/-!
# Uniform probabilities on coefficient spaces
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial Transition Cleaning Removal BlockIntersection Rank Module
noncomputable section

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]
  {D m d k : ℕ} {S I J : Finset F[X]} {M g u v : F[X]} {t α : K}

open Association Association.Law
variable [Fintype F] {n r i : ℕ} {f P : F[X]}

def coeffLaw (F : Type*) [Field F] [Fintype F] (n : ℕ) : Law (CoeffSpace F n) :=
  uniformOn Finset.univ Finset.univ_nonempty

theorem coeffLaw_prob (E : CoeffSpace F n → Prop) :
    (coeffLaw F n).prob E =
      (Nat.card {x // E x} : ℝ) / (Fintype.card F : ℝ)^n := by
  classical
  rw [coeffLaw, prob_uniformOn, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

theorem coeffLaw_cost {E : CoeffSpace F n → Prop}
    (hc : Nat.card {x // E x} * Fintype.card F ^ i = Fintype.card F ^ n) :
    (coeffLaw F n).prob E = ((Fintype.card F : ℝ)⁻¹)^i := by
  rw [coeffLaw_prob, inv_pow, div_eq_iff (by positivity), inv_mul_eq_div,
    eq_div_iff (by positivity)]
  exact_mod_cast hc

theorem coeffLaw_event (hf : f ≠ 0) (hd : f.natDegree + r ≤ n) :
    (coeffLaw F n).prob (event f r) = ((Fintype.card F : ℝ)⁻¹)^r := by
  apply coeffLaw_cost
  rw [event_card hf hd, ← pow_add, Nat.sub_add_cancel (by omega : r ≤ n)]

theorem sieve_refinement (hf : f ≠ 0) (hdf : f.natDegree ≤ D)
    (hP : relevant (D + r) r k f P) :
    (∀ x : CoeffSpace F (D + r), refineEvent r f P x → event f r x) ∧
    (coeffLaw F (D + r)).prob (refineEvent r f P) =
      ((Fintype.card F : ℝ)⁻¹)^r * ((Fintype.card F : ℝ)⁻¹)^primeDegree P := by
  have hp := hP.2.2.1
  have hp0 := ne_zero_of_dvd_ne_zero hf hp
  have he := EuclideanDomain.mul_div_cancel' hp0 hp
  have hn := (mul_ne_zero_iff.mp (show P * (f / P) ≠ 0 by rwa [he])).2
  have hv := congrArg natDegree he
  rw [natDegree_mul hp0 hn] at hv
  have hl : P.natDegree ≤ primeDegree P := le_max_right _ _
  have hu := frequency_prime_bound hdf hP
  constructor
  · exact frequency_base hf hp hl
  · rw [← pow_add]
    exact coeffLaw_event hn (by omega)

end
end FunctionFieldLRC.Quadratic.LinearRange
