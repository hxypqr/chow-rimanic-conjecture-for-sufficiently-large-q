import FunctionFieldLRC.Quadratic.FibreIndependence
import FunctionFieldLRC.Quadratic.PairBill

/-!
# Averaging over extensions of one restriction

Each restriction has the same number of extensions. The sum of the
conditional averages over all ambient vectors is the original sum.
Independence in the quotient is used separately for each pair of
kernel tests in a list.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial BlockIntersection Rank
noncomputable section

variable {F : Type*} [Field F] [Fintype F] {n D k : ℕ}

open Classical in
def flag (b : Prop) : ℝ := if b then 1 else 0

theorem flag_nonneg (b : Prop) : 0 ≤ flag b := by
  unfold flag
  split <;> norm_num

theorem flag_le_one (b : Prop) : flag b ≤ 1 := by
  unfold flag
  split <;> norm_num

theorem flag_mul (a b : Prop) : flag a * flag b = flag (a ∧ b) := by
  unfold flag
  split_ifs <;> simp_all

open Classical in
def avgFibre (U : Submodule F (CoeffSpace F n)) (L : CoeffSpace F n → ℝ)
    (y : CoeffSpace F n) : ℝ :=
  (∑ x ∈ Finset.univ.filter (agrees U y), L x) / size U

theorem avgFibre_flag (U : Submodule F (CoeffSpace F n)) (A : CoeffSpace F n → Prop)
    (y : CoeffSpace F n) :
    avgFibre U (fun x => flag (A x)) y = cond U A y := by
  classical
  simp only [avgFibre, flag, Finset.sum_boole, Finset.filter_filter,
    cond, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_avgFibre (U : Submodule F (CoeffSpace F n)) (L : CoeffSpace F n → ℝ) :
    (∑ y, avgFibre U L y) = ∑ x, L x := by
  classical
  have hs : (size U : ℝ) ≠ 0 := by exact_mod_cast (size_pos U).ne'
  simp only [avgFibre, ← Finset.sum_div, Finset.sum_filter]
  rw [Finset.sum_comm, div_eq_iff hs, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (Finset.univ.filter fun y => agrees U y x).card = size U := by
    have hh : (Finset.univ.filter fun y => agrees U y x) =
        Finset.univ.filter (agrees U x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨agrees_swap, agrees_swap⟩
    rw [hh, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, agrees_card]
    rfl
  rw [← Finset.sum_filter, Finset.sum_const, he, nsmul_eq_mul, mul_comm]

theorem avgFibre_sum {ι : Type*} (U : Submodule F (CoeffSpace F n)) (s : Finset ι)
    (L : ι → CoeffSpace F n → ℝ) (y : CoeffSpace F n) :
    avgFibre U (fun x => ∑ i ∈ s, L i x) y = ∑ i ∈ s, avgFibre U (L i) y := by
  simp only [avgFibre, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem avgFibre_mono (U : Submodule F (CoeffSpace F n)) {L R : CoeffSpace F n → ℝ}
    (h : ∀ x, L x ≤ R x) (y : CoeffSpace F n) : avgFibre U L y ≤ avgFibre U R y := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun x _ => h x

theorem avgFibre_nonneg (U : Submodule F (CoeffSpace F n)) {L : CoeffSpace F n → ℝ}
    (h : ∀ x, 0 ≤ L x) (y : CoeffSpace F n) : 0 ≤ avgFibre U L y :=
  div_nonneg (Finset.sum_nonneg fun x _ => h x) (by positivity)

theorem avgFibre_add (U : Submodule F (CoeffSpace F n)) (L R : CoeffSpace F n → ℝ)
    (y : CoeffSpace F n) :
    avgFibre U (fun x => L x + R x) y = avgFibre U L y + avgFibre U R y := by
  simp only [avgFibre, Finset.sum_add_distrib, add_div]

theorem avgFibre_sub (U : Submodule F (CoeffSpace F n)) (L R : CoeffSpace F n → ℝ)
    (y : CoeffSpace F n) :
    avgFibre U (fun x => L x - R x) y = avgFibre U L y - avgFibre U R y := by
  simp only [avgFibre, Finset.sum_sub_distrib, sub_div]

theorem avgFibre_const_mul (U : Submodule F (CoeffSpace F n)) (c : ℝ)
    (L : CoeffSpace F n → ℝ) (y : CoeffSpace F n) :
    avgFibre U (fun x => c * L x) y = c * avgFibre U L y := by
  simp only [avgFibre, ← Finset.mul_sum, mul_div_assoc]

theorem avgFibre_mul_const (U : Submodule F (CoeffSpace F n)) (L : CoeffSpace F n → ℝ)
    (c : ℝ) (y : CoeffSpace F n) :
    avgFibre U (fun x => L x * c) y = avgFibre U L y * c := by
  simp only [avgFibre, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem avgFibre_const (U : Submodule F (CoeffSpace F n)) (c : ℝ)
    (y : CoeffSpace F n) : avgFibre U (fun _ => c) y = c := by
  classical
  have hs : (size U : ℝ) ≠ 0 := by exact_mod_cast (size_pos U).ne'
  rw [avgFibre, Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    agrees_card, nsmul_eq_mul, div_eq_iff hs, mul_comm]
  rfl

omit [Fintype F] in
theorem bill_flags (D k : ℕ) (I : Finset F[X]) (R : F[X] → Finset F[X])
    (x : CoeffSpace F (D + k)) :
    (bill D k I R x : ℝ) = ∑ u ∈ I, ∑ v ∈ R u, flag (InKernel D k u x ∧ InKernel D k v x) := by
  classical
  simp only [bill, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold flag
  split <;> simp_all

theorem avgFibre_bill (U : Submodule F (CoeffSpace F (D + k))) (g : F[X])
    (I : Finset F[X]) (R : F[X] → Finset F[X])
    (h : ∀ u ∈ I, ∀ v ∈ R u, (U ⊔ (shiftBlock D k u ⊔ shiftBlock D k v)) ⊓
      shiftBlock D k g ≤ U) (y : CoeffSpace F (D + k)) :
    avgFibre U (fun x => flag (InKernel D k g x) * (bill D k I R x : ℝ)) y =
      cond U (InKernel D k g) y * avgFibre U (fun x => (bill D k I R x : ℝ)) y := by
  simp only [bill_flags, Finset.mul_sum, flag_mul, avgFibre_sum, avgFibre_flag]
  refine Finset.sum_congr rfl fun u hu => ?_
  exact Finset.sum_congr rfl fun v hv => fibre_pair U g u v (h u hu v hv) y

theorem avgFibre_count (U : Submodule F (CoeffSpace F (D + k))) (I : Finset F[X])
    (y : CoeffSpace F (D + k)) :
    avgFibre U (fun x => (coveringMultiplicity D k I x : ℝ)) y =
      ∑ u ∈ I, cond U (InKernel D k u) y := by
  simp only [← bill_diag, bill_flags, Finset.sum_singleton, and_self, avgFibre_sum, avgFibre_flag]

theorem avgFibre_hit_count (U : Submodule F (CoeffSpace F (D + k))) (g : F[X])
    (I : Finset F[X]) (h : ∀ u ∈ I, (U ⊔ shiftBlock D k u) ⊓ shiftBlock D k g ≤ U)
    (y : CoeffSpace F (D + k)) :
    avgFibre U (fun x => flag (InKernel D k g x) * (coveringMultiplicity D k I x : ℝ)) y =
      cond U (InKernel D k g) y * ∑ u ∈ I, cond U (InKernel D k u) y := by
  simp only [← bill_diag, bill_flags, Finset.sum_singleton, and_self, Finset.mul_sum,
    flag_mul, avgFibre_sum, avgFibre_flag]
  exact Finset.sum_congr rfl fun u hu => fibre_single U g u (h u hu) y

end
end FunctionFieldLRC.Quadratic.LinearRange
