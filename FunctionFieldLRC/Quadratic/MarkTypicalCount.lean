import FunctionFieldLRC.Quadratic.MarkUnion
import FunctionFieldLRC.Quadratic.WeightTail
import FunctionFieldLRC.Quadratic.SecantTransport

/-!
# Exceptional vertices for the marked graph

We discard degree defects, large low-degree prime counts, large weight,
and excessive multiple-hit counts. Their combined density is at most
one in a million, allowing later sampling with a capped density.
-/

namespace FunctionFieldLRC.Quadratic.LinearRange
open Polynomial

variable {F : Type*} [Field F] {D k N d : ℕ} {S : Finset F[X]} {b : ℝ}

/-- The fourth bin includes all distinct factors of degree at least four. -/
noncomputable def markOmega (d : ℕ) (x : F[X]) : ℕ :=
  ((primeSupport x).filter fun p => min p.natDegree 4 = d).card

variable [Fintype F]

structure TypicalBase (D k : ℕ) (S : Finset F[X]) (b : ℝ) (x : F[X]) : Prop where
  full : x.natDegree = D
  linear : markOmega 1 x ≤ 10 ^ 14
  quadratic : markOmega 2 x ≤ 10 ^ 14 * Fintype.card F
  light : primeWeight (b ^ 4) x ≤ 1
  double : (Fintype.card F : ℝ) * doubleCount D k S x ≤
    10 ^ 14 * S.card * (Fintype.card F : ℝ) ^ D / (Fintype.card F : ℝ) ^ k

private theorem mark_low_factors (h : Screened D k N S) (hq : 2 ≤ Fintype.card F)
    (hd : d ≤ 1) :
    ∑ f ∈ S, markOmega (d + 1) f ≤ 296 * N * Fintype.card F ^ d := by
  have he (f : F[X]) : markOmega (d + 1) f =
      ((primeSupport f).filter fun p => p.natDegree = d + 1).card := by
    unfold markOmega
    congr 1
    ext p
    simp only [Finset.mem_filter]
    by_cases hp : p.natDegree ≤ 4
    · rw [min_eq_left hp]
    · rw [min_eq_right (by omega)]
      simp [show (4 : ℕ) ≠ d + 1 by omega, show p.natDegree ≠ d + 1 by omega]
  simp_rw [he]
  have hinc := prime_incidence (d := d + 1) h.near.degree h.rare
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < Fintype.card F from Fintype.card_pos)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega : Fintype.card F ≤ (Fintype.card F - 1) * 2)
    _ ≤ Fintype.card F ^ (d + 1) * (148 * N) * 2 := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hinc
    _ = _ := by rw [pow_succ]; ring

open Classical in
private theorem mark_factor_tail (h : Screened D k N S) (hq : 10 ^ 60 ≤ Fintype.card F)
    (hd : d ≤ 1) :
    10 ^ 7 * (S.filter (fun x => ¬ markOmega (d + 1) x ≤
      10 ^ 14 * Fintype.card F ^ d)).card ≤ S.card := by
  classical
  let A := S.filter (fun x => ¬ markOmega (d + 1) x ≤ 10 ^ 14 * Fintype.card F ^ d)
  have hsum : 10 ^ 14 * A.card * Fintype.card F ^ d ≤ 296 * N * Fintype.card F ^ d := by
    refine le_trans ?_ (mark_low_factors h (by omega) hd)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (show A ⊆ S from Finset.filter_subset _ _))
    rw [mul_comm _ A.card, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le
  have hl := Nat.le_of_mul_le_mul_right hsum (pow_pos Fintype.card_pos _)
  have := near_full_size h.near (by omega)
  change 10 ^ 7 * A.card ≤ S.card
  omega

open Classical in
private theorem mark_degree_tail (h : Screened D k N S) (hq : 10 ^ 60 ≤ Fintype.card F) :
    10 ^ 7 * (S.filter fun x => ¬ x.natDegree = D).card ≤ S.card := by
  classical
  have hs : S.filter (fun x => ¬ x.natDegree = D) ⊆ homogeneousFibre D S 1 1 := by
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    have := (h.near.degree x hx).2
    exact mem_homogeneousFibre.mpr ⟨hx, one_dvd _, by omega⟩
  have hr := h.rare 1 one_ne_zero 1 (by simp)
  have he := (Nat.mul_le_mul_left _ (show 10 ^ 11 ≤ Fintype.card F - 1 by omega)).trans hr
  have := near_full_size h.near (by omega)
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans (by omega)

open Classical in
private theorem mark_weight_tail (h : Screened D k N S) (hq : 10 ^ 60 ≤ Fintype.card F)
    (hD : D ≤ Fintype.card F ^ 2) (hb : 2 ≤ b) (hbq : b ^ 64 = (Fintype.card F : ℝ)) :
    10 ^ 7 * (S.filter fun x => ¬ primeWeight (b ^ 4) x ≤ 1).card ≤ S.card := by
  classical
  have ha : 1 ≤ b ^ 4 := one_le_pow₀ (by linarith)
  have he : (b ^ 4) ^ 16 = (Fintype.card F : ℝ) := by rw [← pow_mul]; exact hbq
  have ht := weight_tail ha he (hD.trans
    (Nat.pow_le_pow_right (show 0 < Fintype.card F from Fintype.card_pos)
      (by decide : 2 ≤ 6))) h.near.degree h.near.card h.rare
  have hp : (2 : ℝ) ^ 36 ≤ (b ^ 4) ^ 9 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hb _
  have hu := (mul_le_mul_of_nonneg_left hp (by positivity)).trans ht
  have hs : (99 : ℝ) * N ≤ 100 * S.card := by exact_mod_cast near_full_size h.near (by omega)
  simp only [not_le]
  have hm : (10 : ℝ) ^ 7 * ((S.filter fun x => 1 < primeWeight (b ^ 4) x).card : ℝ) ≤
      S.card := by linarith only [hu, hs, Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast hm

open Classical in
private theorem mark_double_tail (h : Screened D k N S) (hq : 10 ^ 60 ≤ Fintype.card F)
    (hn : Fintype.card F ^ k ≤ N) (hN : N ≤ projectiveThreshold (Fintype.card F) k) :
    10 ^ 7 * (S.filter fun x => ¬ (Fintype.card F : ℝ) * doubleCount D k S x ≤
      10 ^ 14 * S.card * (Fintype.card F : ℝ) ^ D / (Fintype.card F : ℝ) ^ k).card ≤ S.card := by
  classical
  let q := Fintype.card F
  let A := S.filter fun x => ¬ (q : ℝ) * doubleCount D k S x ≤
    10 ^ 14 * S.card * (q : ℝ) ^ D / (q : ℝ) ^ k
  have hq' : 0 < q := Fintype.card_pos
  have hs := near_full_size h.near (by omega)
  have h0 : 0 < S.card := by
    have hp := (pow_pos Fintype.card_pos k).trans_le hn
    omega
  have ha (x) (hx : x ∈ A) :
      10 ^ 14 * S.card * q ^ D ≤ doubleCount D k S x * q * q ^ k := by
    have hlt := (not_le.mp (Finset.mem_filter.mp hx).2).le
    rw [div_le_iff₀ (by positivity), mul_comm (q : ℝ) (doubleCount D k S x : ℝ)] at hlt
    exact_mod_cast hlt
  have huv := (Finset.sum_le_sum ha).trans (Finset.sum_le_sum_of_subset
    (show A ⊆ S from Finset.filter_subset _ _))
  rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul] at huv
  have hu : 10 ^ 14 * A.card * (S.card * q ^ D) ≤ 10 * q ^ k * (S.card * q ^ D) := by
    calc
      _ = A.card * (10 ^ 14 * S.card * q ^ D) := by ring
      _ ≤ _ := huv
      _ ≤ 10 * S.card * q ^ D * q ^ k :=
        Nat.mul_le_mul_right _ (sum_doubleCount_weighted h (by omega) hn hN)
      _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_right hu (Nat.mul_pos h0 (pow_pos hq' _))
  change 10 ^ 7 * A.card ≤ S.card
  change q ^ k ≤ N at hn
  omega

open Classical in
theorem typical_base_tail (h : Screened D k N S) (hq : 10 ^ 60 ≤ Fintype.card F)
    (hD : D ≤ Fintype.card F ^ 2) (hb : 2 ≤ b) (hbq : b ^ 64 = (Fintype.card F : ℝ))
    (hn : Fintype.card F ^ k ≤ N) (hN : N ≤ projectiveThreshold (Fintype.card F) k) :
    10 ^ 6 * (S.filter fun x => ¬ TypicalBase D k S b x).card ≤ S.card := by
  classical
  have h1 := mark_degree_tail h hq
  have h2 := mark_factor_tail h hq (by decide : 0 ≤ 1)
  have h3 := mark_factor_tail h hq (by decide : 1 ≤ 1)
  simp only [pow_zero, pow_one, mul_one, zero_add] at h2 h3
  have h4 := mark_weight_tail h hq hD hb hbq
  have h5 := mark_double_tail h hq hn hN
  let A := S.filter fun x => ¬ x.natDegree = D
  let B := S.filter fun x => ¬ markOmega 1 x ≤ 10 ^ 14
  let C := S.filter fun x => ¬ markOmega 2 x ≤ 10 ^ 14 * Fintype.card F
  let E := S.filter fun x => ¬ primeWeight (b ^ 4) x ≤ 1
  let U := S.filter fun x => ¬ (Fintype.card F : ℝ) * doubleCount D k S x ≤
    10 ^ 14 * S.card * (Fintype.card F : ℝ) ^ D / (Fintype.card F : ℝ) ^ k
  have hsub : S.filter (fun x => ¬ TypicalBase D k S b x) ⊆ A ∪ B ∪ C ∪ E ∪ U := by
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
    simp only [A, B, C, E, U, Finset.mem_union, Finset.mem_filter, hx, true_and]
    by_contra! ht
    exact he ⟨ht.1.1.1.1, ht.1.1.1.2, ht.1.1.2, ht.1.2, ht.2⟩
  have hu := Finset.card_le_card hsub
  have ha := Finset.card_union_le A B
  have hb' := Finset.card_union_le (A ∪ B) C
  have hc := Finset.card_union_le (A ∪ B ∪ C) E
  have he := Finset.card_union_le (A ∪ B ∪ C ∪ E) U
  change 10 ^ 7 * A.card ≤ S.card at h1
  change 10 ^ 7 * B.card ≤ S.card at h2
  change 10 ^ 7 * C.card ≤ S.card at h3
  change 10 ^ 7 * E.card ≤ S.card at h4
  change 10 ^ 7 * U.card ≤ S.card at h5
  omega

end FunctionFieldLRC.Quadratic.LinearRange
