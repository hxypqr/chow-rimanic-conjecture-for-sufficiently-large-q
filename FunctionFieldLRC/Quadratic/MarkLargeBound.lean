import FunctionFieldLRC.Quadratic.MarkLarge
import FunctionFieldLRC.Quadratic.MarkLabelBound
import FunctionFieldLRC.Quadratic.MarkAux
import FunctionFieldLRC.Quadratic.MarkClass

/-!
# Label costs in the large cubic energy regime

The incidence estimate bounds the number of retained outputs by D.
The cost for a label of degree e grows as q raised to at most e/3.
After allowing D ≤ q², every two further powers of the absolute degree
constant can be paid for by one power of q.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange

open Polynomial Removal

private theorem large_label_prefactor {q : ℝ} {e w : ℕ}
    (hq : 10 ^ 1000 ≤ q) (he : 3 ≤ e) (hw : 3 * w ≤ e) :
    ((e : ℝ) + 1) ^ 2 * (10 ^ 28 : ℝ) ^ e ≤
      Real.exp (10 ^ 1000) * q ^ (e - w - 2) := by
  have hn : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
    clear he hw
    induction e with
    | zero => norm_num
    | succ e ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) e]
  have hs := pow_le_pow_left₀ (by positivity) hn 2
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hs
  have hp : (10 : ℝ) ^ 1000 ≤ Real.exp (10 ^ 1000) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hq' : ((10 : ℝ) ^ 100) ^ 2 ≤ q := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (by decide : 100 * 2 ≤ 1000)).trans hq
  calc
    _ ≤ ((2 : ℝ) ^ 2) ^ e * (10 ^ 28 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ ((10 : ℝ) ^ 100) ^ e := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ ((10 : ℝ) ^ 100) ^ (3 + 2 * (e - w - 2)) :=
      pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    _ ≤ _ := by
      rw [pow_add, pow_mul]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hq' _) (by positivity)
        (Real.exp_pos _).le
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (by norm_num) (by decide : 100 * 3 ≤ 1000)).trans hp

private theorem large_label_numeric {q D Z : ℝ} {e w : ℕ}
    (hq : 10 ^ 1000 ≤ q) (hD : 0 ≤ D) (he : 3 ≤ e) (hw : 3 * w ≤ e)
    (hZ : Z ≤ q ^ 2 * ((10 ^ 28 : ℝ) ^ e * q ^ w)) :
    ((e : ℝ) + 1) ^ 2 * Z / q ^ e ≤ Real.exp (10 ^ 1000) * (1 + D / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le
    (le_add_of_nonneg_right (by positivity)))
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((e : ℝ) + 1) ^ 2 * (q ^ 2 * ((10 ^ 28 : ℝ) ^ e * q ^ w)) :=
      mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = (((e : ℝ) + 1) ^ 2 * (10 ^ 28 : ℝ) ^ e) * q ^ (w + 2) := by rw [pow_add]; ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right
        (large_label_prefactor hq he hw) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← pow_add, show e - w - 2 + (w + 2) = e by omega]

variable {F : Type*} [Field F] [Fintype F] {D k J N e h r : ℕ}
    {S C G Y : Finset F[X]} {ν : F[X] → ℝ} {b : ℝ} {f x a : F[X]}

private theorem large_label_card (row : LabelRow D k J S C ν b f x a Y)
    (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hq : 10 ^ 40 * k ≤ Fintype.card F) (hk : 2 ≤ k) (hf : f ∈ G)
    (heq : a.natDegree = e) (he : 3 ≤ e) (hh : 0 < h)
    (hl : ∀ y ∈ Y, pairLabel k f y x ∈ labelType (center f y) e h r)
    (hen : 16 * (e : ℝ) ≤ markSquare S C ν 3) :
    (Y.card : ℝ) ≤ (D : ℝ) := by
  classical
  let v (y : F[X]) := (markPrimes S 3).filter fun p => p ∣ y ∧ ¬ p ∣ f
  let A (y : F[X]) := pairLabel k f y x
  let L := labelNumerator k f x
  have hn (p) (hp : p ∈ S) := (hs.near.degree p hp).1
  have hv (y) (_ : y ∈ Y) : v y ⊆ markPrimes S 3 := Finset.filter_subset _ _
  have hpr (y) (hy : y ∈ Y) (p) (hp : p ∈ v y) :
      p.Monic ∧ Irreducible p ∧ ¬ p ∣ f ∧ p ∣ x * A y + f * L y := by
    obtain ⟨hp, hpy, hpf⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm, hi, _⟩ := markPrimes_spec hn hp
    exact ⟨hm, hi, hpf, row.divisor hs.near.degree hy hpy⟩
  have hd (y) (hy : y ∈ Y) : (v y).card ≤ D := by
    obtain ⟨hy0, hdy⟩ := hs.near.degree y (row.sub hy)
    refine (Finset.card_le_card ?_).trans ((primeSupport_le hy0).trans hdy)
    intro p hp
    obtain ⟨hm, hi, _⟩ := hpr y hy p hp
    exact (mem_primeSupport hy0).mpr ⟨hm, hi, (Finset.mem_filter.mp hp).2.1⟩
  have ha (y) (hy : y ∈ Y) : (A y).natDegree ≤ e :=
    (mem_labelType.mp (hl y hy)).2.1.le
  have hL (y) (hy : y ∈ Y) : (L y).natDegree ≤ e :=
    (row.output hs.near.degree hy).2.2.1.trans_eq heq
  have hi := mark_large_inter ha hL
    (fun _ hy _ hz hne => row.cross hs.near.degree hs.distinct hy hz hne) hpr
  have hm (y) (hy : y ∈ Y) :
      markSquare S C ν 3 / 2 ≤ ∑ p ∈ v y, markPrimeProb C ν p := by
    have hpos := (labelType_spec (center_ne (hn f row.center_mem) _) (hl y hy)).2.2.2.2 hh
    refine (div_le_div_of_nonneg_right
      (row.typical y hy).energy (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    simpa [v] using ht.mark_aux hs hk hq (ht.core (ht.centers hf)) (row.sub hy)
      (row.typical y hy) (Or.inl rfl) hpos ∅ (by simp)
  have hb : (Y.card : ℝ) * markSquare S C ν 3 ≤ 8 * (D : ℝ) :=
    mark_large (by omega : 1 ≤ e) hv hd hi hen hm
  have hmin : (8 : ℝ) ≤ markSquare S C ν 3 := by
    have he' : (3 : ℝ) ≤ e := by exact_mod_cast he
    linarith only [hen, he']
  linarith only [hb, mul_le_mul_of_nonneg_left hmin (Nat.cast_nonneg (α := ℝ) Y.card)]

set_option exponentiation.threshold 1024 in
theorem large_label_bound (row : LabelRow D k J S C ν b f x a Y)
    (ht : TypicalFamily D k S C G ν b) (hs : Screened D k N S)
    (hD : D ≤ Fintype.card F ^ 2) (hq : 10 ^ 1000 * k ≤ Fintype.card F)
    (hk : 2 ≤ k) (hf : f ∈ G)
    (heq : a.natDegree = e) (he : 3 ≤ e) (_hek : e < k) (hh : 0 < h)
    (hl : ∀ y ∈ Y, pairLabel k f y x ∈ labelType (center f y) e h r)
    (hen : 16 * (e : ℝ) ≤ markSquare S C ν 3) :
    ((e : ℝ) + 1) ^ 2 * (∑ y ∈ Y, labelCost (center f y) (pairLabel k f y x)) /
      (Fintype.card F : ℝ) ^ e ≤
      Real.exp (10 ^ 1000) * (1 + (D : ℝ) / Fintype.card F) := by
  have hq' : 10 ^ 1000 ≤ Fintype.card F :=
    (Nat.le_mul_of_pos_right _ (show 0 < k by omega)).trans hq
  have hqR : (10 : ℝ) ^ 1000 ≤ Fintype.card F := by exact_mod_cast hq'
  rcases Y.eq_empty_or_nonempty with hem | ⟨z, hz⟩
  · rw [hem, Finset.sum_empty, mul_zero, zero_div]
    positivity
  have hf0 := (hs.near.degree f row.center_mem).1
  obtain ⟨hr, hh3, _⟩ := labelType_spec (center_ne hf0 z) (hl z hz)
  have hq1 : 10 ^ 40 * k ≤ Fintype.card F :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 10)
      (by decide : 40 ≤ 1000))).trans hq
  have hq2 : 1000000 ≤ Fintype.card F :=
    (show 10 ^ 6 ≤ 10 ^ 1000 from Nat.pow_le_pow_right (by decide) (by decide)).trans hq'
  have hc := large_label_card row ht hs hq1 hk hf heq he hh hl hen
  refine large_label_numeric (w := r + (e - 3 * h) / 4) hqR (by positivity) he (by omega) ?_
  have hp (y) (hy : y ∈ Y) :=
    labelCost_large ht hs hf0 (row.sub hy) (row.typical y hy) (hl y hy) hq2 hD
  refine (Finset.sum_le_sum hp).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hc.trans (by exact_mod_cast hD)) (by positivity)

end FunctionFieldLRC.Quadratic.LinearRange
